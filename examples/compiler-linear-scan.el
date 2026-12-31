;;; compiler-linear-scan.el --- Linear scan register allocation and its bounds -*- lexical-binding: t; -*-

;; A classic JIT-compiler problem: allocate K registers to a list of live
;; intervals, sorted by start, with the linear-scan algorithm.  The algorithm
;; keeps the currently active intervals in registers, expires intervals that
;; ended before the next interval starts, and when all K registers are busy
;; spills the interval with the farthest end (the current interval or an
;; active one).
;;
;; The main results are:
;;
;; - linear-scan-valid: the result is conflict-free and every assigned
;;   register is below K;
;; - scan-length and linear-scan-spill-upper: every input interval gets one
;;   placement, so the number of spills is at most the number of intervals;
;; - live-spill-lower-bound: for any conflict-free allocation with K
;;   registers, at any program point with m live placements at least m - K
;;   of them are spilled (written live-count <= K + spilled-live-count);
;; - linear-scan-live-lower-bound: the linear-scan result meets that bound;
;; - linear-scan-example-valid and linear-scan-example-spills: concrete
;;   three-overlapping-interval sanity checks.


(require 'tel)

(tel-type interval (or (iv nat nat nat))) ; id start end
(tel-type slot (or (slot interval nat)))  ; interval register
(tel-type placement (or (in-reg interval nat) (spilled interval)))
(tel-type retired (or (retired (list slot) (list placement))))
(tel-type free-result (or free-none (free-reg nat)))

(defun iv-start (iv)
  "Start of interval IV."
  (pcase iv (`(iv ,_ ,s ,_) s)))
(tel-declare iv-start ((iv interval)) :returns nat)

(defun iv-end (iv)
  "End of interval IV."
  (pcase iv (`(iv ,_ ,_ ,e) e)))
(tel-declare iv-end ((iv interval)) :returns nat)

(defun slot-iv (s)
  "Interval of slot S."
  (pcase s (`(slot ,iv ,_) iv)))
(tel-declare slot-iv ((s slot)) :returns interval)

(defun slot-reg (s)
  "Register of slot S."
  (pcase s (`(slot ,_ ,r) r)))
(tel-declare slot-reg ((s slot)) :returns nat)

(defun retire (active now done)
  "Remove expired slots from ACTIVE and add them to DONE as in-reg placements."
  (if (null active)
      (list 'retired nil done)
    (pcase (car active)
      (`(slot ,iv ,r)
       (if (< (iv-end iv) now)
           (retire (cdr active) now (cons (list 'in-reg iv r) done))
         (pcase (retire (cdr active) now done)
           (`(retired ,kept ,done2)
            (list 'retired (cons (car active) kept) done2))))))))
(tel-declare retire
  ((active (list slot)) (now nat) (done (list placement)))
  :returns retired
  :termination-by (length active))

(defun retired-kept (r)
  "The kept active slots of retire result R."
  (pcase r (`(retired ,kept ,_) kept)))
(tel-declare retired-kept ((r retired)) :returns (list slot))

(defun retired-done (r)
  "The updated done placements of retire result R."
  (pcase r (`(retired ,_ ,done) done)))
(tel-declare retired-done ((r retired)) :returns (list placement))


(defun used-p (active r)
  "Whether register R is used in ACTIVE."
  (if (null active)
      nil
    (pcase (car active)
      (`(slot ,_ ,q)
       (or (= q r) (used-p (cdr active) r))))))
(tel-declare used-p ((active (list slot)) (r nat)) :returns bool
  :termination-by (length active))

(defun find-free (active r k)
  "Find a register in [R, K) not used in ACTIVE, if there is one."
  (cond
   ((>= r k) 'free-none)
   ((used-p active r) (find-free active (+ r 1) k))
   (t (list 'free-reg r))))
(tel-declare find-free
  ((active (list slot)) (r nat) (k nat))
  :returns free-result
  :requires (<= r k)
  :termination-by (- k r))

(defun latest-slot (active)
  "Return the active slot with the latest end.  ACTIVE must be nonempty."
  (if (null (cdr active))
      (car active)
    (let ((best (latest-slot (cdr active))))
      (if (< (iv-end (slot-iv (car active)))
             (iv-end (slot-iv best)))
          best
        (car active)))))
(tel-declare latest-slot
  ((active (list slot)))
  :returns slot
  :requires (consp active)
  :termination-by (length active))

(defun remove-reg (active r)
  "Remove the slot using register R from ACTIVE."
  (if (null active)
      nil
    (pcase (car active)
      (`(slot ,_ ,q)
       (if (= q r)
           (cdr active)
         (cons (car active) (remove-reg (cdr active) r)))))))
(tel-declare remove-reg
  ((active (list slot)) (r nat))
  :returns (list slot)
  :termination-by (length active))

(defun active-placements (active)
  "Turn active slots into in-reg placements."
  (if (null active)
      nil
    (pcase (car active)
      (`(slot ,iv ,r)
       (cons (list 'in-reg iv r) (active-placements (cdr active)))))))
(tel-declare active-placements
  ((active (list slot)))
  :returns (list placement)
  :termination-by (length active))

(defun scan (k pending active done)
  "Linear-scan register allocation from PENDING with ACTIVE slots and DONE placements."
  (if (null pending)
      (append done (active-placements active))
    (let* ((iv (car pending))
           (now (iv-start iv))
           (rr (retire active now done))
           (active1 (retired-kept rr))
           (done1 (retired-done rr)))
      (pcase (find-free active1 0 k)
        (`(free-reg ,r)
         (scan k (cdr pending)
               (cons (list 'slot iv r) active1)
               done1))
        ('free-none
         (if (null active1)
             (scan k (cdr pending) nil
                   (cons (list 'spilled iv) done1))
           (let ((victim (latest-slot active1)))
             (pcase victim
               (`(slot ,viv ,vr)
                (if (< (iv-end iv) (iv-end viv))
                    (scan k (cdr pending)
                          (cons (list 'slot iv vr)
                                (remove-reg active1 vr))
                          (cons (list 'spilled viv) done1))
                  (scan k (cdr pending) active1
                        (cons (list 'spilled iv) done1)))))))))))
)

(tel-declare scan
  ((k nat) (pending (list interval)) (active (list slot))
   (done (list placement)))
  :returns (list placement)
  :termination-by (length pending))

(defun linear-scan (k intervals)
  "Allocate K registers to INTERVALS, sorted by start, using linear scan."
  (scan k intervals nil nil))
(tel-declare linear-scan
  ((k nat) (intervals (list interval)))
  :returns (list placement))

(defun overlaps-p (a b)
  "Whether intervals A and B overlap."
  (and (<= (iv-start a) (iv-end b))
       (<= (iv-start b) (iv-end a))))
(tel-declare overlaps-p ((a interval) (b interval)) :returns bool)

(defun conflicts-p (p q)
  "Whether placements P and Q assign overlapping intervals the same register."
  (pcase p
    (`(in-reg ,a ,r)
     (pcase q
       (`(in-reg ,b ,s) (and (= r s) (overlaps-p a b)))
       (`(spilled ,_) nil)))
    (`(spilled ,_) nil)))
(tel-declare conflicts-p ((p placement) (q placement)) :returns bool)

(defun conflicts-with-any (p ps)
  "Whether placement P conflicts with some placement in PS."
  (if (null ps)
      nil
    (or (conflicts-p p (car ps))
        (conflicts-with-any p (cdr ps)))))
(tel-declare conflicts-with-any
  ((p placement) (ps (list placement)))
  :returns bool
  :termination-by (length ps))

(defun conflict-free (ps)
  "Whether no two placements in PS conflict."
  (if (null ps)
      t
    (and (not (conflicts-with-any (car ps) (cdr ps)))
         (conflict-free (cdr ps)))))
(tel-declare conflict-free
  ((ps (list placement)))
  :returns bool
  :termination-by (length ps))

(defun regs-below (k ps)
  "Whether every register used in PS is below K."
  (if (null ps)
      t
    (pcase (car ps)
      (`(in-reg ,_ ,r) (and (< r k) (regs-below k (cdr ps))))
      (`(spilled ,_) (regs-below k (cdr ps))))))
(tel-declare regs-below
  ((k nat) (ps (list placement)))
  :returns bool
  :termination-by (length ps))

(defun starts-sorted (ivs)
  "Whether the intervals IVS are sorted by nondecreasing start."
  (if (null ivs)
      t
    (if (null (cdr ivs))
        t
      (and (<= (iv-start (car ivs)) (iv-start (cadr ivs)))
           (starts-sorted (cdr ivs))))))
(tel-declare starts-sorted
  ((ivs (list interval)))
  :returns bool
  :termination-by (length ivs))

(defun well-formed (ivs)
  "Whether every interval in IVS has start <= end."
  (if (null ivs)
      t
    (and (<= (iv-start (car ivs)) (iv-end (car ivs)))
         (well-formed (cdr ivs)))))
(tel-declare well-formed
  ((ivs (list interval)))
  :returns bool
  :termination-by (length ivs))

(defun slots-distinct (active)
  "Whether the registers in ACTIVE are pairwise distinct."
  (if (null active)
      t
    (pcase (car active)
      (`(slot ,_ ,r)
       (and (not (used-p (cdr active) r))
            (slots-distinct (cdr active)))))))
(tel-declare slots-distinct
  ((active (list slot)))
  :returns bool
  :termination-by (length active))

(defun slots-below (k active)
  "Whether every register in ACTIVE is below K."
  (if (null active)
      t
    (pcase (car active)
      (`(slot ,_ ,r)
       (and (< r k) (slots-below k (cdr active)))))))
(tel-declare slots-below
  ((k nat) (active (list slot)))
  :returns bool
  :termination-by (length active))

(defun active-starts-before (limit active)
  "Whether every interval in ACTIVE starts at or before T."
  (if (null active)
      t
    (pcase (car active)
      (`(slot ,iv ,_)
       (and (<= (iv-start iv) limit)
            (active-starts-before limit (cdr active)))))))
(tel-declare active-starts-before
  ((limit nat) (active (list slot)))
  :returns bool
  :termination-by (length active))

(defun done-ends-before (limit done)
  "Whether every in-reg interval in DONE ends before T."
  (if (null done)
      t
    (pcase (car done)
      (`(in-reg ,iv ,_)
       (and (< (iv-end iv) limit)
            (done-ends-before limit (cdr done))))
      (`(spilled ,_)
       (done-ends-before limit (cdr done))))))
(tel-declare done-ends-before
  ((limit nat) (done (list placement)))
  :returns bool
  :termination-by (length done))

(defun done-reg-before (done r limit)
  "Whether every in-reg placement in DONE on register R ends before T."
  (if (null done)
      t
    (pcase (car done)
      (`(in-reg ,iv ,q)
       (and (if (= q r) (< (iv-end iv) limit) t)
            (done-reg-before (cdr done) r limit)))
      (`(spilled ,_)
       (done-reg-before (cdr done) r limit)))))
(tel-declare done-reg-before
  ((done (list placement)) (r nat) (limit nat))
  :returns bool
  :termination-by (length done))

(defun done-before-active (done active)
  "Whether every done interval on a register ends before the active interval on it starts."
  (if (null active)
      t
    (pcase (car active)
      (`(slot ,iv ,r)
       (and (done-reg-before done r (iv-start iv))
            (done-before-active done (cdr active)))))))
(tel-declare done-before-active
  ((done (list placement)) (active (list slot)))
  :returns bool
  :termination-by (length active))

(tel-theorem overlaps-symmetric ((a interval) (b interval))
  :prop (iff (overlaps-p a b) (overlaps-p b a))
  :by ((cases a ((iv ia sa ea)
        (cases b ((iv ib sb eb)
                  (simp overlaps-p)
                  (grind)))))))

(tel-theorem conflicts-symmetric ((p placement) (q placement))
  :prop (iff (conflicts-p p q) (conflicts-p q p))
  :by ((cases p
         ((in-reg a r)
          (cases q
            ((in-reg b s)
             (simp conflicts-p)
             (have sym :from (overlaps-symmetric a b))
             (grind))
            ((spilled b) (simp conflicts-p))))
         ((spilled a)
          (cases q
            ((in-reg b s) (simp conflicts-p))
            ((spilled b) (simp conflicts-p)))))))

(tel-theorem append-cons-placement
    ((x placement) (xs (list placement)) (ys (list placement)))
  :prop (equal (append (cons x xs) ys) (cons x (append xs ys)))
  :by ((simp)))

(tel-theorem conflicts-with-any-append
    ((p placement) (xs (list placement)) (ys (list placement)))
  :prop (iff (conflicts-with-any p (append xs ys))
             (or (conflicts-with-any p xs)
                 (conflicts-with-any p ys)))
  :by ((induction xs
         (nil (rw (conflicts-with-any p nil)) (simp))
         ((cons x rest ih)
          (rw (append-cons-placement x rest ys))
          (rw (conflicts-with-any p (cons x (append rest ys))))
          (rw (conflicts-with-any p (cons x rest)))
          (grind)))))

(defun no-cross (xs ys)
  "Whether no placement in XS conflicts with any placement in YS."
  (if (null xs)
      t
    (and (not (conflicts-with-any (car xs) ys))
         (no-cross (cdr xs) ys))))
(tel-declare no-cross
  ((xs (list placement)) (ys (list placement)))
  :returns bool
  :termination-by (length xs))

(tel-theorem conflict-free-append
    ((xs (list placement)) (ys (list placement)))
  :prop (implies (conflict-free xs) (conflict-free ys) (no-cross xs ys)
                 :then (conflict-free (append xs ys)))
  :by ((intro hx hy hcross)
       (induction xs
         (nil (exact hy))
         ((cons x rest ih)
          (rw (conflict-free (cons x rest)) :at hx)
          (rw (no-cross (cons x rest) ys) :at hcross)
          (rw (append-cons-placement x rest ys))
          (rw (conflict-free (cons x (append rest ys))))
          (have hx2 (conflict-free rest) :by (grind))
          (have hc2 (no-cross rest ys) :by (grind))
          (have ih2 :from (ih hx2 hc2))
          (have hna :from (conflicts-with-any-append x rest ys))
          (have hn1 (not (conflicts-with-any x rest)) :by (grind))
          (have hn2 (not (conflicts-with-any x ys)) :by (grind))
          (have hnx (not (conflicts-with-any x (append rest ys))) :by (grind))
          (grind)))))

(tel-theorem retire-kept-live
    ((active (list slot)) (now nat) (done (list placement)) (s slot))
  :prop (implies (member s (retired-kept (retire active now done)))
                 :then (and (member s active)
                            (<= now (iv-end (slot-iv s)))))
  :by ((intro h)
       (induction active :generalizing (done)
         (nil (simp retire retired-kept :at h))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv r) rest) now done) :at h)
                (simp he retired-kept :at h)
                (have h2 :from (ih (cons (list 'in-reg iv r) done) h))
                (grind))
               (nil
                (rw (retire (cons (list 'slot iv r) rest) now done) :at h)
                (simp he retired-kept :at h)
                (cases h
                  ((inl heq)
                   (simp heq retired-kept slot-iv iv-end)
                   (simp iv-end :at he)
                   (omega))
                  ((inr hm)
                   (have h2 :from (ih done hm))
                   (grind)))))))))))

(tel-theorem used-p-member
    ((active (list slot)) (s slot) (r nat))
  :prop (implies (member s active) (= (slot-reg s) r)
                 :then (used-p active r))
  :by ((intro hm heq)
       (induction active
         (nil (grind))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (simp (used-p (cons (list 'slot iv q) rest) r))
             (have hs (= (slot-reg (list 'slot iv q)) q) :by (rfl))
             (cases hm
               ((head)
                (rw hs :at heq)
                (grind))
               ((tail)
                (have hmrest (member s rest) :by (assumption))
                (have h2 :from (ih hmrest))
                (grind)))))))))

(tel-theorem used-p-sound
    ((active (list slot)) (r nat))
  :prop (implies (used-p active r)
                 :then (exists ((s slot)) (and (member s active)
                                                (= (slot-reg s) r))))
  :by ((intro hu)
       (induction active
         (nil (simp (used-p nil r) :at hu))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (simp (used-p (cons (list 'slot iv q) rest) r) :at hu)
             (have hs (= (slot-reg (list 'slot iv q)) q) :by (rfl))
             (cases hu
               ((inl heq)
                (exists (list 'slot iv q))
                (grind))
               ((inr htail)
                (have hmemrest (used-p rest r) :by (grind))
                (obtain ((s slot) (hm hreg)) (ih hmemrest))
                (exists s)
                (grind)))))))))

(tel-theorem retire-kept-used-p
    ((active (list slot)) (now nat) (done (list placement)) (r nat))
  :prop (implies (used-p (retired-kept (retire active now done)) r)
                 :then (used-p active r))
  :by ((intro hu)
       (obtain ((s slot) (hm hreg))
               (used-p-sound (retired-kept (retire active now done)) r hu))
       (have hm2 :from (retire-kept-live active now done s hm))
       (have hmem (member s active) :by (grind))
       (have hu2 :from (used-p-member active s r hmem hreg))
       (exact hu2)))

(tel-theorem slots-distinct-cons ((s slot) (rest (list slot)))
  :prop (iff (slots-distinct (cons s rest))
             (and (not (used-p rest (slot-reg s)))
                  (slots-distinct rest)))
  :by ((cases s
         ((slot iv r)
          (have hs (= (slot-reg (list 'slot iv r)) r) :by (rfl))
          (rw hs)
          (simp (slots-distinct (cons (list 'slot iv r) rest)))))))

(tel-theorem retire-kept-distinct
    ((active (list slot)) (now nat) (done (list placement)))
  :prop (implies (slots-distinct active)
                 :then (slots-distinct (retired-kept (retire active now done))))
  :by ((intro hd)
       (induction active :generalizing (done)
         (nil (simp retire retired-kept slots-distinct))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (slots-distinct (cons (list 'slot iv r) rest)) :at hd)
             (have hr (slots-distinct rest) :by (grind))
             (have hnu (not (used-p rest r)) :by (grind))
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-kept)
                (have ans :from (ih (cons (list 'in-reg iv r) done) hr))
                (exact ans))
               (nil
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-kept)
                (have ans :from (ih done hr))
                (have hk (slots-distinct (retired-kept (retire rest now done))) :by (exact ans))
                (have hnot (not (used-p (retired-kept (retire rest now done)) r))
                      :by ((intro hu)
                           (have hbad :from (retire-kept-used-p rest now done r hu))
                           (grind)))
                (simp retired-kept :at hk)
                (simp retired-kept :at hnot)
                (have hcons :from (slots-distinct-cons (list 'slot iv r)
                                                       (retired-kept (retire rest now done))))
                (simp retired-kept slot-reg :at hcons)
                (grind)))))))))


(tel-theorem slots-below-cons ((k nat) (s slot) (rest (list slot)))
  :prop (iff (slots-below k (cons s rest))
             (and (< (slot-reg s) k) (slots-below k rest)))
  :by ((cases s
         ((slot iv r)
          (have hs (= (slot-reg (list 'slot iv r)) r) :by (rfl))
          (rw hs)
          (simp (slots-below k (cons (list 'slot iv r) rest)))))))

(tel-theorem active-starts-before-cons
    ((limit nat) (s slot) (rest (list slot)))
  :prop (iff (active-starts-before limit (cons s rest))
             (and (<= (iv-start (slot-iv s)) limit)
                  (active-starts-before limit rest)))
  :by ((cases s
         ((slot iv r)
          (have hs (equal (slot-iv (list 'slot iv r)) iv) :by (rfl))
          (rw hs)
          (simp (active-starts-before limit (cons (list 'slot iv r) rest)))))))

(tel-theorem retire-kept-below
    ((active (list slot)) (now nat) (done (list placement)) (k nat))
  :prop (implies (slots-below k active)
                 :then (slots-below k (retired-kept (retire active now done))))
  :by ((intro hb)
       (induction active :generalizing (done)
         (nil (rw (retire nil now done)) (simp retired-kept) (simp (slots-below k nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (slots-below k (cons (list 'slot iv r) rest)) :at hb)
             (have hr (slots-below k rest) :by (grind))
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-kept)
                (exact (ih (cons (list 'in-reg iv r) done) hr)))
               (nil
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-kept)
                (have htail :from (ih done hr))
                (have ht (slots-below k (retired-kept (retire rest now done))) :by (exact htail))
                (have hcons :from (slots-below-cons k (list 'slot iv r)
                                                      (retired-kept (retire rest now done))))
                (have hrv (< r k) :by (grind))
                (have hs (= (slot-reg (list 'slot iv r)) r) :by (rfl))
                (rw hs :at hcons)
                (simp retired-kept :at hcons)
                (simp retired-kept :at ht)
                (grind)))))))))

(tel-theorem retire-kept-starts-before
    ((active (list slot)) (limit nat) (now nat) (done (list placement)))
  :prop (implies (active-starts-before limit active)
                 :then (active-starts-before limit
                                             (retired-kept (retire active now done))))
  :by ((intro hb)
       (induction active :generalizing (done)
         (nil (rw (retire nil now done)) (simp retired-kept) (simp (active-starts-before limit nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (active-starts-before limit (cons (list 'slot iv r) rest)) :at hb)
             (have hr (active-starts-before limit rest) :by (grind))
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-kept)
                (exact (ih (cons (list 'in-reg iv r) done) hr)))
               (nil
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-kept)
                (have htail :from (ih done hr))
                (have ht (active-starts-before limit (retired-kept (retire rest now done))) :by (exact htail))
                (have hcons :from (active-starts-before-cons limit (list 'slot iv r)
                                                              (retired-kept (retire rest now done))))
                (have hstart (<= (iv-start iv) limit) :by (grind))
                (have hs (equal (slot-iv (list 'slot iv r)) iv) :by (rfl))
                (rw hs :at hcons)
                (simp retired-kept :at hcons)
                (simp retired-kept :at ht)
                (grind)))))))))


(tel-theorem done-ends-before-in-reg-cons
    ((limit nat) (iv interval) (r nat) (done (list placement)))
  :prop (iff (done-ends-before limit (cons (list 'in-reg iv r) done))
             (and (< (iv-end iv) limit)
                  (done-ends-before limit done)))
  :by ((simp (done-ends-before limit (cons (list 'in-reg iv r) done))) (grind)))

(tel-theorem regs-below-in-reg-cons
    ((k nat) (iv interval) (r nat) (done (list placement)))
  :prop (iff (regs-below k (cons (list 'in-reg iv r) done))
             (and (< r k) (regs-below k done)))
  :by ((simp (regs-below k (cons (list 'in-reg iv r) done))) (grind)))

(tel-theorem retire-done-ends-before
    ((active (list slot)) (now nat) (done (list placement)))
  :prop (implies (done-ends-before now done)
                 :then (done-ends-before now (retired-done (retire active now done))))
  :by ((intro hd)
       (induction active :generalizing (done)
         (nil (rw (retire nil now done)) (simp retired-done) (exact hd))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-done)
                (have hnew (< (iv-end iv) now) :by (grind))
                (have hcons :from (done-ends-before-in-reg-cons now iv r done))
                (have hdone (done-ends-before now (cons (list 'in-reg iv r) done)) :by (grind))
                (exact (ih (cons (list 'in-reg iv r) done) hdone)))
               (nil
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-done)
                (exact (ih done hd))))))))))

(tel-theorem retire-done-regs-below
    ((active (list slot)) (now nat) (done (list placement)) (k nat))
  :prop (implies (slots-below k active) (regs-below k done)
                 :then (regs-below k (retired-done (retire active now done))))
  :by ((intro hb hd)
       (induction active :generalizing (done)
         (nil (rw (retire nil now done)) (simp retired-done) (exact hd))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (slots-below k (cons (list 'slot iv r) rest)) :at hb)
             (have hr (slots-below k rest) :by (grind))
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-done)
                (have hrv (< r k) :by (grind))
                (have hcons :from (regs-below-in-reg-cons k iv r done))
                (have hdone (regs-below k (cons (list 'in-reg iv r) done)) :by (grind))
                (exact (ih (cons (list 'in-reg iv r) done) hr hdone)))
               (nil
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-done)
                (exact (ih done hr hd))))))))))

(tel-theorem conflicts-with-any-cons
    ((p placement) (q placement) (ps (list placement)))
  :prop (iff (conflicts-with-any p (cons q ps))
             (or (conflicts-p p q) (conflicts-with-any p ps)))
  :by ((simp (conflicts-with-any p (cons q ps)))))

(tel-theorem conflict-free-cons
    ((p placement) (ps (list placement)))
  :prop (iff (conflict-free (cons p ps))
             (and (not (conflicts-with-any p ps)) (conflict-free ps)))
  :by ((simp (conflict-free (cons p ps)))))

(tel-theorem done-reg-before-in-reg-cons
    ((iv interval) (r nat) (q nat) (limit nat) (done (list placement)))
  :prop (iff (done-reg-before (cons (list 'in-reg iv r) done) q limit)
             (and (if (= r q) (< (iv-end iv) limit) t)
                  (done-reg-before done q limit)))
  :by ((simp (done-reg-before (cons (list 'in-reg iv r) done) q limit))))

(tel-theorem done-reg-before-no-conflict-any
    ((done (list placement)) (r nat) (iv interval))
  :prop (implies (done-reg-before done r (iv-start iv))
                 :then (not (conflicts-with-any (list 'in-reg iv r) done)))
  :by ((intro h)
       (induction done
         (nil (simp (conflicts-with-any (list 'in-reg iv r) nil)))
         ((cons p rest ih)
          (simp (conflicts-with-any (list 'in-reg iv r) (cons p rest)))
          (cases p
            ((in-reg iv2 r2)
             (simp (done-reg-before (cons (list 'in-reg iv2 r2) rest) r (iv-start iv)) :at h)
             (have hrest (done-reg-before rest r (iv-start iv)) :by (grind))
             (have hnot (not (conflicts-with-any (list 'in-reg iv r) rest)) :by (exact (ih hrest)))
             (have hhead (not (conflicts-p (list 'in-reg iv r) (list 'in-reg iv2 r2)))
                   :by ((intro hc)
                        (simp conflicts-p overlaps-p :at hc)
                        (grind)))
             (grind))
            ((spilled iv2)
             (simp (done-reg-before (cons (list 'spilled iv2) rest) r (iv-start iv)) :at h)
             (have hrest (done-reg-before rest r (iv-start iv)) :by (grind))
             (have hnot (not (conflicts-with-any (list 'in-reg iv r) rest)) :by (exact (ih hrest)))
             (have hhead (not (conflicts-p (list 'in-reg iv r) (list 'spilled iv2)))
                   :by ((simp conflicts-p)))
             (grind)))))))

(tel-theorem done-before-active-in-reg-cons
    ((done (list placement)) (iv interval) (r nat) (active (list slot)))
  :prop (implies (done-before-active done active)
                 (not (used-p active r))
                 :then (done-before-active (cons (list 'in-reg iv r) done) active))
  :by ((intro hba hnu)
       (induction active
         (nil (simp done-before-active))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv2 q)
             (simp (done-before-active done (cons (list 'slot iv2 q) rest)) :at hba)
             (simp (used-p (cons (list 'slot iv2 q) rest) r) :at hnu)
             (have hrest (done-before-active done rest) :by (grind))
             (have hnu2 (not (used-p rest r)) :by (grind))
             (have hq (not (= q r)) :by (grind))
             (have hbahead (done-reg-before done q (iv-start iv2)) :by (grind))
             (have hdr (done-before-active (cons (list 'in-reg iv r) done) rest)
                   :by (exact (ih hrest hnu2)))
             (have hcons :from (done-reg-before-in-reg-cons iv r q (iv-start iv2) done))
             (have hhead (done-reg-before (cons (list 'in-reg iv r) done) q (iv-start iv2))
                   :by (grind))
             (simp (done-before-active (cons (list 'in-reg iv r) done)
                                       (cons (list 'slot iv2 q) rest)))
             (grind)))))))

(tel-theorem retire-done-conflict-free
    ((active (list slot)) (now nat) (done (list placement)))
  :prop (implies (slots-distinct active)
                 (conflict-free done)
                 (done-before-active done active)
                 :then (conflict-free (retired-done (retire active now done))))
  :by ((intro hd hcf hba)
       (induction active :generalizing (done)
         (nil (rw (retire nil now done)) (simp retired-done) (exact hcf))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (slots-distinct (cons (list 'slot iv r) rest)) :at hd)
             (have hr (slots-distinct rest) :by (grind))
             (have hnu (not (used-p rest r)) :by (grind))
             (simp (done-before-active done (cons (list 'slot iv r) rest)) :at hba)
             (have hba_rest (done-before-active done rest) :by (grind))
             (have hdr (done-reg-before done r (iv-start iv)) :by (grind))
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-done)
                (have hnot :from (done-reg-before-no-conflict-any done r iv hdr))
                (have hcons :from (conflict-free-cons (list 'in-reg iv r) done))
                (have hcf2 (conflict-free (cons (list 'in-reg iv r) done)) :by (grind))
                (have hba2 (done-before-active (cons (list 'in-reg iv r) done) rest)
                      :by (exact (done-before-active-in-reg-cons done iv r rest hba_rest hnu)))
                (exact (ih (cons (list 'in-reg iv r) done) hr hcf2 hba2)))
               (nil
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-done)
                (exact (ih done hr hcf hba_rest))))))))))

(tel-theorem done-reg-before-retire
    ((active (list slot)) (now nat) (done (list placement))
     (r nat) (limit nat))
  :prop (implies (done-reg-before done r limit)
                 (not (used-p active r))
                 :then (done-reg-before (retired-done (retire active now done))
                                        r limit))
  :by ((intro hd hnu)
       (induction active :generalizing (done)
         (nil (rw (retire nil now done)) (simp retired-done) (exact hd))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (simp (used-p (cons (list 'slot iv q) rest) r) :at hnu)
             (have hq (not (= q r)) :by (grind))
             (have hnu2 (not (used-p rest r)) :by (grind))
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv q) rest) now done))
                (simp he retired-done)
                (have hcons :from (done-reg-before-in-reg-cons iv q r limit done))
                (have hdone (done-reg-before (cons (list 'in-reg iv q) done) r limit)
                      :by (grind))
                (exact (ih (cons (list 'in-reg iv q) done) hdone hnu2)))
               (nil
                (rw (retire (cons (list 'slot iv q) rest) now done))
                (simp he retired-done)
                (exact (ih done hd hnu2))))))))))

(tel-theorem done-before-active-cons
    ((done (list placement)) (s slot) (rest (list slot)))
  :prop (iff (done-before-active done (cons s rest))
             (and (done-reg-before done (slot-reg s) (iv-start (slot-iv s)))
                  (done-before-active done rest)))
  :by ((cases s
         ((slot iv r)
          (have hs (= (slot-reg (list 'slot iv r)) r) :by (rfl))
          (have hi (equal (slot-iv (list 'slot iv r)) iv) :by (rfl))
          (rw hs)
          (rw hi)
          (simp (done-before-active done (cons (list 'slot iv r) rest)))))))

(tel-theorem retire-done-before-active
    ((active (list slot)) (now nat) (done (list placement)))
  :prop (implies (slots-distinct active)
                 (done-before-active done active)
                 :then (done-before-active (retired-done (retire active now done))
                                           (retired-kept (retire active now done))))
  :by ((intro hd hba)
       (induction active :generalizing (done)
         (nil (rw (retire nil now done)) (simp retired-done retired-kept done-before-active))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (slots-distinct (cons (list 'slot iv r) rest)) :at hd)
             (have hr (slots-distinct rest) :by (grind))
             (have hnu (not (used-p rest r)) :by (grind))
             (simp (done-before-active done (cons (list 'slot iv r) rest)) :at hba)
             (have hba_rest (done-before-active done rest) :by (grind))
             (have hba_head (done-reg-before done r (iv-start iv)) :by (grind))
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-done retired-kept)
                (have hba2 :from (done-before-active-in-reg-cons done iv r rest hba_rest hnu))
                (exact (ih (cons (list 'in-reg iv r) done) hr hba2)))
               (nil
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-done retired-kept)
                (have htail2 :from (ih done hr hba_rest))
                (have hreg2 :from (done-reg-before-retire rest now done r (iv-start iv) hba_head hnu))
                (have hcons :from (done-before-active-cons
                                   (retired-done (retire rest now done))
                                   (list 'slot iv r)
                                   (retired-kept (retire rest now done))))
                (simp retired-done retired-kept :at htail2)
                (simp retired-done retired-kept :at hreg2)
                (simp retired-done retired-kept slot-reg slot-iv :at hcons)
                (grind)))))))))

(tel-theorem conflicts-with-any-member
    ((q placement) (p placement) (ps (list placement)))
  :prop (implies (member p ps) (conflicts-p q p)
                 :then (conflicts-with-any q ps))
  :by ((intro hm hc)
       (induction ps
         (nil (grind))
         ((cons p0 rest ih)
          (simp (conflicts-with-any q (cons p0 rest)))
          (cases hm
            ((head) (grind))
            ((tail)
             (have hmrest (member p rest) :by (assumption))
             (have h2 :from (ih hmrest))
             (grind)))))))

(tel-theorem done-reg-before-tail
    ((p placement) (rest (list placement)) (r nat) (limit nat))
  :prop (implies (done-reg-before (cons p rest) r limit)
                 :then (done-reg-before rest r limit))
  :by ((intro h)
       (cases p
         ((in-reg iv q)
          (simp (done-reg-before (cons (list 'in-reg iv q) rest) r limit) :at h)
          (grind))
         ((spilled iv)
          (simp (done-reg-before (cons (list 'spilled iv) rest) r limit) :at h)
          (grind)))))

(tel-theorem done-reg-before-member-no-conflict
    ((done (list placement)) (r nat) (iv interval) (p placement))
  :prop (implies (done-reg-before done r (iv-start iv))
                 (member p done)
                 :then (not (conflicts-p p (list 'in-reg iv r))))
  :by ((intro hd hm hc)
       (have hca (not (conflicts-with-any (list 'in-reg iv r) done))
             :by (exact (done-reg-before-no-conflict-any done r iv hd)))
       (have hsym :from (conflicts-symmetric p (list 'in-reg iv r)))
       (have hq (conflicts-p (list 'in-reg iv r) p) :by (grind))
       (have hmem (conflicts-with-any (list 'in-reg iv r) done)
             :by (exact (conflicts-with-any-member (list 'in-reg iv r) p done hm hq)))
       (grind)))

(tel-theorem no-cross-nil-right ((xs (list placement)))
  :prop (no-cross xs nil)
  :by ((induction xs
         (nil (simp (no-cross nil nil)))
         ((cons x rest ih)
          (simp (no-cross (cons x rest) nil))
          (simp (conflicts-with-any x nil))
          (exact ih)))))

(tel-theorem conflicts-with-any-nil ((p placement))
  :prop (not (conflicts-with-any p nil))
  :by ((simp (conflicts-with-any p nil))))

(tel-theorem no-cross-cons-right
    ((xs (list placement)) (q placement) (ys (list placement)))
  :prop (iff (no-cross xs (cons q ys))
             (and (no-cross xs (cons q nil))
                  (no-cross xs ys)))
  :by ((induction xs
         (nil (simp (no-cross nil (cons q ys)))
              (simp (no-cross nil (cons q nil)))
              (simp (no-cross nil ys)))
         ((cons x rest ih)
          (simp (no-cross (cons x rest) (cons q ys)))
          (simp (no-cross (cons x rest) (cons q nil)))
          (simp (no-cross (cons x rest) ys))
          (have hca :from (conflicts-with-any-cons x q ys))
          (have hcn :from (conflicts-with-any-cons x q nil))
          (have hnil :from (conflicts-with-any-nil x))
          (grind)))))

(tel-theorem done-reg-before-no-cross-single
    ((done (list placement)) (r nat) (iv interval))
  :prop (implies (done-reg-before done r (iv-start iv))
                 :then (no-cross done (cons (list 'in-reg iv r) nil)))
  :by ((intro hd)
       (induction done
         (nil (simp (no-cross nil (cons (list 'in-reg iv r) nil))))
         ((cons p rest ih)
          (simp (no-cross (cons p rest) (cons (list 'in-reg iv r) nil)))
          (have hrest (done-reg-before rest r (iv-start iv))
                :by (exact (done-reg-before-tail p rest r (iv-start iv) hd)))
          (have hm (member p (cons p rest)) :by (grind))
          (have hnc (not (conflicts-p p (list 'in-reg iv r)))
                :by (exact (done-reg-before-member-no-conflict (cons p rest) r iv p hd hm)))
          (have hany (not (conflicts-with-any p (cons (list 'in-reg iv r) nil)))
                :by ((simp (conflicts-with-any p (cons (list 'in-reg iv r) nil)))
                     (simp (conflicts-with-any p nil))
                     (grind)))
          (have her (no-cross rest (cons (list 'in-reg iv r) nil)) :by (exact (ih hrest)))
          (grind)))))

(tel-theorem active-placements-cons ((s slot) (rest (list slot)))
  :prop (equal (active-placements (cons s rest))
               (cons (list 'in-reg (slot-iv s) (slot-reg s))
                     (active-placements rest)))
  :by ((cases s
         ((slot iv r)
          (have hi (equal (slot-iv (list 'slot iv r)) iv) :by (rfl))
          (have hs (= (slot-reg (list 'slot iv r)) r) :by (rfl))
          (rw hi)
          (rw hs)
          (simp (active-placements (cons (list 'slot iv r) rest)))))))

(tel-theorem active-placements-head-no-conflict
    ((rest (list slot)) (iv interval) (r nat))
  :prop (implies (not (used-p rest r))
                 :then (not (conflicts-with-any (list 'in-reg iv r)
                                                (active-placements rest))))
  :by ((intro hnu)
       (induction rest
         (nil (rw (active-placements nil)) (exact (conflicts-with-any-nil (list 'in-reg iv r))))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv2 q)
             (simp (used-p (cons (list 'slot iv2 q) rest) r) :at hnu)
             (have hq (not (= q r)) :by (grind))
             (have hnu2 (not (used-p rest r)) :by (grind))
             (rw (active-placements-cons (list 'slot iv2 q) rest))
             (simp slot-iv slot-reg)
             (simp (conflicts-with-any (list 'in-reg iv r)
                                       (cons (list 'in-reg iv2 q) (active-placements rest))))
             (have htail (not (conflicts-with-any (list 'in-reg iv r) (active-placements rest)))
                   :by (exact (ih hnu2)))
             (have hhead (not (conflicts-p (list 'in-reg iv r) (list 'in-reg iv2 q)))
                   :by ((simp conflicts-p) (grind)))
             (grind)))))))

(tel-theorem active-placements-conflict-free
    ((active (list slot)))
  :prop (implies (slots-distinct active)
                 :then (conflict-free (active-placements active)))
  :by ((intro hd)
       (induction active
         (nil (rw (active-placements nil)) (simp (conflict-free nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (slots-distinct (cons (list 'slot iv r) rest)) :at hd)
             (have hr (slots-distinct rest) :by (grind))
             (have hnu (not (used-p rest r)) :by (grind))
             (rw (active-placements-cons (list 'slot iv r) rest))
             (simp slot-iv slot-reg)
             (have hcf :from (conflict-free-cons (list 'in-reg iv r)
                                                 (active-placements rest)))
             (have hnot :from (active-placements-head-no-conflict rest iv r hnu))
             (have htail :from (ih hr))
             (grind)))))))

(tel-theorem active-placements-regs-below
    ((active (list slot)) (k nat))
  :prop (implies (slots-below k active)
                 :then (regs-below k (active-placements active)))
  :by ((intro hb)
       (induction active
         (nil (rw (active-placements nil)) (simp (regs-below k nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (slots-below k (cons (list 'slot iv r) rest)) :at hb)
             (have hr (slots-below k rest) :by (grind))
             (have hrv (< r k) :by (grind))
             (rw (active-placements-cons (list 'slot iv r) rest))
             (simp slot-iv slot-reg)
             (have htail :from (ih hr))
             (have hcons :from (regs-below-in-reg-cons k iv r (active-placements rest)))
             (grind)))))))

(tel-theorem active-placements-length ((active (list slot)))
  :prop (= (length (active-placements active)) (length active))
  :by ((induction active
         (nil (simp (active-placements nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (rw (active-placements-cons (list 'slot iv r) rest))
             (simp slot-iv slot-reg)
             (grind)))))))

(tel-theorem done-active-no-cross
    ((done (list placement)) (active (list slot)))
  :prop (implies (done-before-active done active)
                 :then (no-cross done (active-placements active)))
  :by ((intro hba)
       (induction active
         (nil (rw (active-placements nil)) (exact (no-cross-nil-right done)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (done-before-active done (cons (list 'slot iv r) rest)) :at hba)
             (have hreg (done-reg-before done r (iv-start iv)) :by (grind))
             (have hrest (done-before-active done rest) :by (grind))
             (have hsingle :from (done-reg-before-no-cross-single done r iv hreg))
             (have htail :from (ih hrest))
             (rw (active-placements-cons (list 'slot iv r) rest))
             (simp slot-iv slot-reg)
             (have hcons :from (no-cross-cons-right done (list 'in-reg iv r)
                                                     (active-placements rest)))
             (grind)))))))

(defun pending-ready (pending active done)
  "Whether ACTIVE and DONE are ready for the first interval of PENDING."
  (if (null pending)
      t
    (and (active-starts-before (iv-start (car pending)) active)
         (done-ends-before (iv-start (car pending)) done))))
(tel-declare pending-ready
  ((pending (list interval)) (active (list slot))
   (done (list placement)))
  :returns bool)

(tel-theorem active-starts-before-monotone
    ((limit1 nat) (limit2 nat) (active (list slot)))
  :prop (implies (<= limit1 limit2)
                 (active-starts-before limit1 active)
                 :then (active-starts-before limit2 active))
  :by ((intro hle h)
       (induction active
         (nil (simp (active-starts-before limit2 nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (simp (active-starts-before limit1 (cons (list 'slot iv r) rest)) :at h)
             (have hr (active-starts-before limit1 rest) :by (grind))
             (have htail :from (ih hr))
             (simp (active-starts-before limit2 (cons (list 'slot iv r) rest)))
             (grind)))))))

(tel-theorem done-ends-before-monotone
    ((limit1 nat) (limit2 nat) (done (list placement)))
  :prop (implies (<= limit1 limit2)
                 (done-ends-before limit1 done)
                 :then (done-ends-before limit2 done))
  :by ((intro hle h)
       (induction done
         (nil (simp (done-ends-before limit2 nil)))
         ((cons p rest ih)
          (cases p
            ((in-reg iv r)
             (simp (done-ends-before limit1 (cons (list 'in-reg iv r) rest)) :at h)
             (have hr (done-ends-before limit1 rest) :by (grind))
             (have htail :from (ih hr))
             (simp (done-ends-before limit2 (cons (list 'in-reg iv r) rest)))
             (grind))
            ((spilled iv)
             (simp (done-ends-before limit1 (cons (list 'spilled iv) rest)) :at h)
             (have hr (done-ends-before limit1 rest) :by (grind))
             (have htail :from (ih hr))
             (simp (done-ends-before limit2 (cons (list 'spilled iv) rest)))
             (grind)))))))

(tel-theorem done-ends-before-implies-done-reg-before
    ((limit nat) (done (list placement)) (r nat))
  :prop (implies (done-ends-before limit done)
                 :then (done-reg-before done r limit))
  :by ((intro hd)
       (induction done
         (nil (simp (done-reg-before nil r limit)))
         ((cons p rest ih)
          (cases p
            ((in-reg iv q)
             (simp (done-ends-before limit (cons (list 'in-reg iv q) rest)) :at hd)
             (have hrest (done-ends-before limit rest) :by (grind))
             (have hend (< (iv-end iv) limit) :by (grind))
             (have htail :from (ih hrest))
             (simp (done-reg-before (cons (list 'in-reg iv q) rest) r limit))
             (grind))
            ((spilled iv)
             (simp (done-ends-before limit (cons (list 'spilled iv) rest)) :at hd)
             (have hrest (done-ends-before limit rest) :by (grind))
             (have htail :from (ih hrest))
             (simp (done-reg-before (cons (list 'spilled iv) rest) r limit))
             (grind)))))))

(tel-theorem done-reg-before-spilled-cons
    ((iv interval) (done (list placement)) (r nat) (limit nat))
  :prop (iff (done-reg-before (cons (list 'spilled iv) done) r limit)
             (done-reg-before done r limit))
  :by ((simp (done-reg-before (cons (list 'spilled iv) done) r limit))))

(tel-theorem done-before-active-spilled-cons
    ((done (list placement)) (iv interval) (active (list slot)))
  :prop (iff (done-before-active (cons (list 'spilled iv) done) active)
             (done-before-active done active))
  :by ((induction active
         (nil (simp (done-before-active (cons (list 'spilled iv) done) nil))
              (simp (done-before-active done nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv2 r)
             (simp (done-before-active (cons (list 'spilled iv) done)
                                       (cons (list 'slot iv2 r) rest)))
             (simp (done-before-active done (cons (list 'slot iv2 r) rest)))
             (have hs :from (done-reg-before-spilled-cons iv done r (iv-start iv2)))
             (have hi :from ih)
             (grind)))))))

(tel-theorem remove-reg-member
    ((active (list slot)) (r nat) (s slot))
  :prop (implies (member s (remove-reg active r)) :then (member s active))
  :by ((intro hm)
       (induction active
         (nil (simp (remove-reg nil r) :at hm))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (by-cases he (= q r)
               (t
                (rw (remove-reg (cons (list 'slot iv q) rest) r) :at hm)
                (simp he :at hm)
                (grind))
               (nil
                (rw (remove-reg (cons (list 'slot iv q) rest) r) :at hm)
                (simp he :at hm)
                (cases hm
                  ((inl) (grind))
                  ((inr)
                   (have hm2 (member s (remove-reg rest r)) :by (assumption))
                   (have h2 :from (ih hm2))
                   (grind)))))))))))

(tel-theorem remove-reg-used-p
    ((active (list slot)) (r nat) (q nat))
  :prop (implies (used-p (remove-reg active r) q) :then (used-p active q))
  :by ((intro hu)
       (obtain ((s slot) (hm hreg)) (used-p-sound (remove-reg active r) q hu))
       (have hm2 (member s active) :by (exact (remove-reg-member active r s hm)))
       (have hu2 :from (used-p-member active s q hm2 hreg))
       (exact hu2)))

(tel-theorem remove-reg-distinct
    ((active (list slot)) (r nat))
  :prop (implies (slots-distinct active)
                 :then (slots-distinct (remove-reg active r)))
  :by ((intro hd)
       (induction active
         (nil (simp (remove-reg nil r) (slots-distinct nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (simp (slots-distinct (cons (list 'slot iv q) rest)) :at hd)
             (have hnu (not (used-p rest q)) :by (grind))
             (have hr (slots-distinct rest) :by (grind))
             (by-cases he (= q r)
               (t
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (exact hr))
               (nil
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (have ht :from (ih hr))
                (have hnot (not (used-p (remove-reg rest r) q))
                :by ((intro hu)
                     (have hbad :from (remove-reg-used-p rest r q hu))
                     (grind)))
                (have hcons :from (slots-distinct-cons (list 'slot iv q)
                                                       (remove-reg rest r)))
                (have hs (= (slot-reg (list 'slot iv q)) q) :by (rfl))
                (rw hs :at hcons)
                (grind)))))))))

(tel-theorem remove-reg-no-used
    ((active (list slot)) (r nat))
  :prop (implies (slots-distinct active)
                 :then (not (used-p (remove-reg active r) r)))
  :by ((intro hd)
       (induction active
         (nil (simp (remove-reg nil r)) (simp (used-p nil r)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (simp (slots-distinct (cons (list 'slot iv q) rest)) :at hd)
             (have hnu (not (used-p rest q)) :by (grind))
             (have hr (slots-distinct rest) :by (grind))
             (by-cases he (= q r)
               (t
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (simp he :at hnu)
                (grind))
               (nil
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (have htail :from (ih hr))
                (simp (used-p (cons (list 'slot iv q) (remove-reg rest r)) r))
                (grind)))))))))

(tel-theorem remove-reg-below
    ((active (list slot)) (r nat) (k nat))
  :prop (implies (slots-below k active)
                 :then (slots-below k (remove-reg active r)))
  :by ((intro hb)
       (induction active
         (nil (simp (remove-reg nil r)) (simp (slots-below k nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (simp (slots-below k (cons (list 'slot iv q) rest)) :at hb)
             (have hr (slots-below k rest) :by (grind))
             (have hq (< q k) :by (grind))
             (by-cases he (= q r)
               (t
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (exact hr))
               (nil
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (have ht :from (ih hr))
                (have hs (= (slot-reg (list 'slot iv q)) q) :by (rfl))
                (have hcs :from (slots-below-cons k (list 'slot iv q) (remove-reg rest r)))
                (rw hs :at hcs)
                (grind)))))))))

(tel-theorem remove-reg-starts-before
    ((active (list slot)) (r nat) (limit nat))
  :prop (implies (active-starts-before limit active)
                 :then (active-starts-before limit (remove-reg active r)))
  :by ((intro hb)
       (induction active
         (nil (simp (remove-reg nil r)) (simp (active-starts-before limit nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (simp (active-starts-before limit (cons (list 'slot iv q) rest)) :at hb)
             (have hr (active-starts-before limit rest) :by (grind))
             (have hs0 (<= (iv-start iv) limit) :by (grind))
             (by-cases he (= q r)
               (t
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (exact hr))
               (nil
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (have ht :from (ih hr))
                (have hi (equal (slot-iv (list 'slot iv q)) iv) :by (rfl))
                (have hcs :from (active-starts-before-cons limit (list 'slot iv q)
                                                              (remove-reg rest r)))
                (rw hi :at hcs)
                (grind)))))))))

(tel-theorem remove-reg-done-before
    ((done (list placement)) (active (list slot)) (r nat))
  :prop (implies (done-before-active done active)
                 :then (done-before-active done (remove-reg active r)))
  :by ((intro hba)
       (induction active
         (nil (simp (remove-reg nil r)) (simp (done-before-active done nil)))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (simp (done-before-active done (cons (list 'slot iv q) rest)) :at hba)
             (have hr (done-before-active done rest) :by (grind))
             (have hreg (done-reg-before done q (iv-start iv)) :by (grind))
             (by-cases he (= q r)
               (t
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (exact hr))
               (nil
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (have ht :from (ih hr))
                (have hcs :from (done-before-active-cons done (list 'slot iv q)
                                                         (remove-reg rest r)))
                (have hs (= (slot-reg (list 'slot iv q)) q) :by (rfl))
                (have hi (equal (slot-iv (list 'slot iv q)) iv) :by (rfl))
                (rw hs :at hcs)
                (rw hi :at hcs)
                (grind)))))))))

(tel-theorem latest-slot-member ((active (list slot)))
  :prop (implies (consp active) :then (member (latest-slot active) active))
  :by ((intro hc)
       (induction active
         (nil (grind))
         ((cons s0 rest ih)
          (by-cases hnil (null rest)
            (t
             (simp (latest-slot (cons s0 rest)))
             (grind))
            (nil
             (simp (latest-slot (cons s0 rest)))
             (have hrest (consp rest) :by (grind))
             (have hm :from (ih hrest))
             (grind)))))))

(tel-theorem find-free-sound
    ((active (list slot)) (r nat) (k nat) (x nat))
  :prop (implies (<= r k)
                 (equal (find-free active r k) (list 'free-reg x))
                 :then (and (<= r x) (< x k) (not (used-p active x))))
  :by ((intro hle heq)
       (fun-induction (find-free active r k))
       (all-goals (grind))))

(tel-theorem find-free-none
    ((active (list slot)) (r nat) (k nat) (q nat))
  :prop (implies (<= r k)
                 (equal (find-free active r k) 'free-none)
                 (<= r q) (< q k)
                 :then (used-p active q))
  :by ((intro hle he hq1 hq2)
       (fun-induction (find-free active r k))
       (all-goals (grind))))

(tel-theorem find-free-none-zero
    ((active (list slot)) (k nat) (q nat))
  :prop (implies (equal (find-free active 0 k) 'free-none)
                 (< q k)
                 :then (used-p active q))
  :by ((intro he hq)
       (have hle (<= 0 k) :by (omega))
       (have h0 (<= 0 q) :by (omega))
       (exact (find-free-none active 0 k q hle he h0 hq))))

(tel-theorem starts-sorted-tail
    ((a interval) (rest (list interval)))
  :prop (implies (starts-sorted (cons a rest)) :then (starts-sorted rest))
  :by ((intro h)
       (cases rest
         (nil (simp (starts-sorted nil)))
         ((cons b rest2)
          (simp (starts-sorted (cons a (cons b rest2))) :at h)
          (grind)))))

(tel-theorem starts-sorted-head2
    ((a interval) (b interval) (rest (list interval)))
  :prop (implies (starts-sorted (cons a (cons b rest)))
                 :then (<= (iv-start a) (iv-start b)))
  :by ((intro h)
       (simp (starts-sorted (cons a (cons b rest))) :at h)
       (grind)))

(tel-theorem well-formed-tail
    ((a interval) (rest (list interval)))
  :prop (implies (well-formed (cons a rest)) :then (well-formed rest))
  :by ((intro h)
       (simp (well-formed (cons a rest)) :at h)
       (grind)))

(tel-theorem well-formed-head
    ((a interval) (rest (list interval)))
  :prop (implies (well-formed (cons a rest))
                 :then (<= (iv-start a) (iv-end a)))
  :by ((intro h)
       (simp (well-formed (cons a rest)) :at h)
       (grind)))

(tel-theorem pending-ready-cons
    ((iv interval) (pending (list interval))
     (active (list slot)) (done (list placement)))
  :prop (iff (pending-ready (cons iv pending) active done)
             (and (active-starts-before (iv-start iv) active)
                  (done-ends-before (iv-start iv) done)))
  :by ((simp (pending-ready (cons iv pending) active done))))

(tel-theorem conflicts-with-any-spilled
    ((iv interval) (ps (list placement)))
  :prop (not (conflicts-with-any (list 'spilled iv) ps))
  :by ((induction ps
         (nil (simp (conflicts-with-any (list 'spilled iv) nil)))
         ((cons p rest ih)
          (rw (conflicts-with-any (list 'spilled iv) (cons p rest)))
          (have h1 :from (conflicts-with-any-cons (list 'spilled iv) p rest))
          (cases p
            ((in-reg iv2 r2)
             (have hcp (not (conflicts-p (list 'spilled iv) (list 'in-reg iv2 r2)))
                   :by ((simp conflicts-p)))
             (grind))
            ((spilled iv2)
             (have hcp (not (conflicts-p (list 'spilled iv) (list 'spilled iv2)))
                   :by ((simp conflicts-p)))
             (grind)))))))

(tel-theorem conflict-free-spilled-cons
    ((iv interval) (ps (list placement)))
  :prop (iff (conflict-free (cons (list 'spilled iv) ps))
             (conflict-free ps))
  :by ((have hc :from (conflict-free-cons (list 'spilled iv) ps))
       (have hna :from (conflicts-with-any-spilled iv ps))
       (grind)))

(tel-theorem regs-below-spilled-cons
    ((k nat) (iv interval) (ps (list placement)))
  :prop (iff (regs-below k (cons (list 'spilled iv) ps))
             (regs-below k ps))
  :by ((simp (regs-below k (cons (list 'spilled iv) ps)))))

(tel-theorem done-ends-before-spilled-cons
    ((limit nat) (iv interval) (ps (list placement)))
  :prop (iff (done-ends-before limit (cons (list 'spilled iv) ps))
             (done-ends-before limit ps))
  :by ((simp (done-ends-before limit (cons (list 'spilled iv) ps)))))

(tel-theorem regs-below-append
    ((k nat) (xs (list placement)) (ys (list placement)))
  :prop (implies (regs-below k xs) (regs-below k ys)
                 :then (regs-below k (append xs ys)))
  :by ((intro hx hy)
       (induction xs
         (nil (simp) (exact hy))
         ((cons p rest ih)
          (cases p
            ((in-reg iv r)
             (simp (regs-below k (cons (list 'in-reg iv r) rest)) :at hx)
             (have hr (regs-below k rest) :by (grind))
             (have hrv (< r k) :by (grind))
             (have htail :from (ih hr))
             (have hcons :from (regs-below-in-reg-cons k iv r (append rest ys)))
             (simp (regs-below k (append (cons (list 'in-reg iv r) rest) ys)))
             (grind))
            ((spilled iv)
             (simp (regs-below k (cons (list 'spilled iv) rest)) :at hx)
             (have hr (regs-below k rest) :by (grind))
             (have htail :from (ih hr))
             (have hcons :from (regs-below-spilled-cons k iv (append rest ys)))
             (simp (regs-below k (append (cons (list 'spilled iv) rest) ys)))
             (grind)))))))

(tel-theorem pending-ready-tail
    ((iv interval) (rest (list interval))
     (active (list slot)) (done (list placement)))
  :prop (implies (starts-sorted (cons iv rest))
                 (active-starts-before (iv-start iv) active)
                 (done-ends-before (iv-start iv) done)
                 :then (pending-ready rest active done))
  :by ((intro hs ha hd)
       (cases rest
         (nil (simp (pending-ready nil active done)))
         ((cons iv2 rest2)
          (have hle :from (starts-sorted-head2 iv iv2 rest2 hs))
          (have ha2 :from (active-starts-before-monotone (iv-start iv) (iv-start iv2) active hle ha))
          (have hd2 :from (done-ends-before-monotone (iv-start iv) (iv-start iv2) done hle hd))
          (have hpr :from (pending-ready-cons iv2 rest2 active done))
          (grind)))))


(tel-theorem slots-below-member
    ((active (list slot)) (k nat) (s slot))
  :prop (implies (slots-below k active) (member s active)
                 :then (< (slot-reg s) k))
  :by ((intro hb hm)
       (induction active
         (nil (grind))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (simp (slots-below k (cons (list 'slot iv q) rest)) :at hb)
             (have hq (< q k) :by (grind))
             (have hr (slots-below k rest) :by (grind))
             (cases hm
               ((head)
                (have hs (= (slot-reg (list 'slot iv q)) q) :by (rfl))
                (grind))
               ((tail)
                (have hmrest (member s rest) :by (assumption))
                (have h2 :from (ih hr hmrest))
                (grind)))))))))

(tel-theorem scan-valid
    ((k nat) (pending (list interval))
     (active (list slot)) (done (list placement)))
  :prop (implies (starts-sorted pending)
                 (well-formed pending)
                 (slots-distinct active)
                 (slots-below k active)
                 (conflict-free done)
                 (regs-below k done)
                 (done-before-active done active)
                 (pending-ready pending active done)
                 :then (and (conflict-free (scan k pending active done))
                            (regs-below k (scan k pending active done))))
  :by (fun-induction (scan k pending active done)
        ((active done)
         (intro hsorted hwf hdist hbelow hcf hdbelow hba hready)
         (have hact :from (active-placements-conflict-free active hdist))
         (have hcross :from (done-active-no-cross done active hba))
         (have hcfapp :from (conflict-free-append done (active-placements active) hcf hact hcross))
         (have hregact :from (active-placements-regs-below active k hbelow))
         (have hregapp :from (regs-below-append k done (active-placements active) hdbelow hregact))
         (grind))
        ((pending active done hnot (iv interval) (now nat) _ (active1 (list slot)) (done1 (list placement)) (r nat) hx ih)
         (intro hsorted hwf hdist hbelow hcf hdbelow hba hready)
         (have hpcons (equal pending (cons iv (cdr pending))) :by (grind))
         (rw hpcons :at hsorted)
         (rw hpcons :at hwf)
         (rw hpcons :at hready)
         (have hcurr :from (pending-ready-cons iv (cdr pending) active done))
         (have hstart_old (active-starts-before now active) :by (grind))
         (have hdone_old (done-ends-before now done) :by (grind))
         (have hle (<= 0 k) :by (omega))
         (have hff :from (find-free-sound active1 0 k r hle hx))
         (have hrlt (< r k) :by (grind))
         (have hnused (not (used-p active1 r)) :by (grind))
         (have hs (= (slot-reg (list 'slot iv r)) r) :by (rfl))
         (have hi (equal (slot-iv (list 'slot iv r)) iv) :by (rfl))
         (have hdist1 :from (retire-kept-distinct active now done hdist))
         (have hconsd :from (slots-distinct-cons (list 'slot iv r) active1))
         (rw hs :at hconsd)
         (have hdist_new (slots-distinct (cons (list 'slot iv r) active1)) :by (grind))
         (have hbelow1 :from (retire-kept-below active now done k hbelow))
         (have hconsb :from (slots-below-cons k (list 'slot iv r) active1))
         (rw hs :at hconsb)
         (have hbelow_new (slots-below k (cons (list 'slot iv r) active1)) :by (grind))
         (have hcf1 :from (retire-done-conflict-free active now done hdist hcf hba))
         (have hreg1 :from (retire-done-regs-below active now done k hbelow hdbelow))
         (have hends1 :from (retire-done-ends-before active now done hdone_old))
         (have hba_tail :from (retire-done-before-active active now done hdist hba))
         (have hdr1 :from (done-ends-before-implies-done-reg-before now done1 r hends1))
         (have hbacons :from (done-before-active-cons done1 (list 'slot iv r) active1))
         (rw hs :at hbacons)
         (rw hi :at hbacons)
         (have hba_new (done-before-active done1 (cons (list 'slot iv r) active1)) :by (grind))
         (have hstart1 :from (retire-kept-starts-before active now now done hstart_old))
         (have hascons :from (active-starts-before-cons now (list 'slot iv r) active1))
         (rw hi :at hascons)
         (have hnewstartle (<= (iv-start iv) now) :by (omega))
         (have hstart_new (active-starts-before now (cons (list 'slot iv r) active1)) :by (grind))
         (have hready_tail :from (pending-ready-tail iv (cdr pending)
                                                   (cons (list 'slot iv r) active1) done1
                                                   hsorted hstart_new hends1))
         (have hsorted_tail :from (starts-sorted-tail iv (cdr pending) hsorted))
         (have hwf_tail :from (well-formed-tail iv (cdr pending) hwf))
         (exact (ih hsorted_tail hwf_tail hdist_new hbelow_new hcf1 hreg1 hba_new hready_tail)))
        ((pending active done hnot (iv interval) (now nat) _ (active1 (list slot)) (done1 (list placement)) x hnil ih)
         (intro hsorted hwf hdist hbelow hcf hdbelow hba hready)
         (have hpcons (equal pending (cons iv (cdr pending))) :by (grind))
         (rw hpcons :at hsorted)
         (rw hpcons :at hwf)
         (rw hpcons :at hready)
         (have hcurr :from (pending-ready-cons iv (cdr pending) active done))
         (have hstart_old (active-starts-before now active) :by (grind))
         (have hdone_old (done-ends-before now done) :by (grind))
         (have hcf1 :from (retire-done-conflict-free active now done hdist hcf hba))
         (have hreg1 :from (retire-done-regs-below active now done k hbelow hdbelow))
         (have hends1 :from (retire-done-ends-before active now done hdone_old))
         (have hcfs :from (conflict-free-spilled-cons iv done1))
         (have hcf_new (conflict-free (cons (list 'spilled iv) done1)) :by (grind))
         (have hregs :from (regs-below-spilled-cons k iv done1))
         (have hreg_new (regs-below k (cons (list 'spilled iv) done1)) :by (grind))
         (have hendss :from (done-ends-before-spilled-cons now iv done1))
         (have hends_new (done-ends-before now (cons (list 'spilled iv) done1)) :by (grind))
         (have hba_new (done-before-active (cons (list 'spilled iv) done1) nil)
               :by ((simp (done-before-active (cons (list 'spilled iv) done1) nil))))
         (have hdist_new (slots-distinct nil) :by ((simp (slots-distinct nil))))
         (have hbelow_new (slots-below k nil) :by ((simp (slots-below k nil))))
         (have hstart_new (active-starts-before now nil) :by ((simp (active-starts-before now nil))))
         (have hready_tail :from (pending-ready-tail iv (cdr pending) nil
                                                   (cons (list 'spilled iv) done1)
                                                   hsorted hstart_new hends_new))
         (have hsorted_tail :from (starts-sorted-tail iv (cdr pending) hsorted))
         (have hwf_tail :from (well-formed-tail iv (cdr pending) hwf))
         (exact (ih hsorted_tail hwf_tail hdist_new hbelow_new hcf_new hreg_new hba_new hready_tail)))
        ((pending active done hnot (iv interval) (now nat) _ (active1 (list slot)) (done1 (list placement)) x hnonnil victim (viv interval) (vr nat) hv hend ih)
         (intro hsorted hwf hdist hbelow hcf hdbelow hba hready)
         (have hpcons (equal pending (cons iv (cdr pending))) :by (grind))
         (rw hpcons :at hsorted)
         (rw hpcons :at hwf)
         (rw hpcons :at hready)
         (have hcurr :from (pending-ready-cons iv (cdr pending) active done))
         (have hstart_old (active-starts-before now active) :by (grind))
         (have hdone_old (done-ends-before now done) :by (grind))
         (have hdist1 :from (retire-kept-distinct active now done hdist))
         (have hbelow1 :from (retire-kept-below active now done k hbelow))
         (have hcf1 :from (retire-done-conflict-free active now done hdist hcf hba))
         (have hreg1 :from (retire-done-regs-below active now done k hbelow hdbelow))
         (have hends1 :from (retire-done-ends-before active now done hdone_old))
         (have hba_tail :from (retire-done-before-active active now done hdist hba))
         (have hstart1 :from (retire-kept-starts-before active now now done hstart_old))
         (have hconsp (consp active1) :by (grind))
         (have hmem0 :from (latest-slot-member active1 hconsp))
         (have hv2 (equal (latest-slot active1) (list 'slot viv vr)) :by (grind))
         (rw hv2 :at hmem0)
         (have hvreg (= (slot-reg (list 'slot viv vr)) vr) :by (rfl))
         (have hbd0 :from (slots-below-member active1 k (list 'slot viv vr) hbelow1 hmem0))
         (rw hvreg :at hbd0)
         (have hremd :from (remove-reg-distinct active1 vr hdist1))
         (have hremnu (not (used-p (remove-reg active1 vr) vr)) :by (exact (remove-reg-no-used active1 vr hdist1)))
         (have hsiv (= (slot-reg (list 'slot iv vr)) vr) :by (rfl))
         (have hsc :from (slots-distinct-cons (list 'slot iv vr) (remove-reg active1 vr)))
         (rw hsiv :at hsc)
         (have hdist_new (slots-distinct (cons (list 'slot iv vr) (remove-reg active1 vr))) :by (grind))
         (have hremb :from (remove-reg-below active1 vr k hbelow1))
         (have hsb :from (slots-below-cons k (list 'slot iv vr) (remove-reg active1 vr)))
         (rw hsiv :at hsb)
         (have hbelow_new (slots-below k (cons (list 'slot iv vr) (remove-reg active1 vr))) :by (grind))
         (have hcfs :from (conflict-free-spilled-cons viv done1))
         (have hcf_new (conflict-free (cons (list 'spilled viv) done1)) :by (grind))
         (have hregs :from (regs-below-spilled-cons k viv done1))
         (have hreg_new (regs-below k (cons (list 'spilled viv) done1)) :by (grind))
         (have htailreg :from (remove-reg-done-before done1 active1 vr hba_tail))
         (have hheadreg :from (done-ends-before-implies-done-reg-before now done1 vr hends1))
         (have hiiv (equal (slot-iv (list 'slot iv vr)) iv) :by (rfl))
         (have hbacons :from (done-before-active-cons done1 (list 'slot iv vr) (remove-reg active1 vr)))
         (rw hsiv :at hbacons)
         (rw hiiv :at hbacons)
         (have hba_rem (done-before-active done1 (cons (list 'slot iv vr) (remove-reg active1 vr))) :by (grind))
         (have hspiff :from (done-before-active-spilled-cons done1 viv (cons (list 'slot iv vr) (remove-reg active1 vr))))
         (have hba_new (done-before-active (cons (list 'spilled viv) done1) (cons (list 'slot iv vr) (remove-reg active1 vr))) :by (grind))
         (have hremstart :from (remove-reg-starts-before active1 vr now hstart1))
         (have hstartcons :from (active-starts-before-cons now (list 'slot iv vr) (remove-reg active1 vr)))
         (rw hiiv :at hstartcons)
         (have hleiv (<= (iv-start iv) now) :by (omega))
         (have hstart_new (active-starts-before now (cons (list 'slot iv vr) (remove-reg active1 vr))) :by (grind))
         (have hendss :from (done-ends-before-spilled-cons now viv done1))
         (have hends_new (done-ends-before now (cons (list 'spilled viv) done1)) :by (grind))
         (have hready_tail :from (pending-ready-tail iv (cdr pending)
                                                   (cons (list 'slot iv vr) (remove-reg active1 vr))
                                                   (cons (list 'spilled viv) done1)
                                                   hsorted hstart_new hends_new))
         (have hsorted_tail :from (starts-sorted-tail iv (cdr pending) hsorted))
         (have hwf_tail :from (well-formed-tail iv (cdr pending) hwf))
         (exact (ih hsorted_tail hwf_tail hdist_new hbelow_new hcf_new hreg_new hba_new hready_tail)))
        ((pending active done hnot (iv interval) (now nat) _ (active1 (list slot)) (done1 (list placement)) x hnonnil victim (viv interval) (vr nat) hv hlt ih)
         (intro hsorted hwf hdist hbelow hcf hdbelow hba hready)
         (have hpcons (equal pending (cons iv (cdr pending))) :by (grind))
         (rw hpcons :at hsorted)
         (rw hpcons :at hwf)
         (rw hpcons :at hready)
         (have hcurr :from (pending-ready-cons iv (cdr pending) active done))
         (have hstart_old (active-starts-before now active) :by (grind))
         (have hdone_old (done-ends-before now done) :by (grind))
         (have hdist1 :from (retire-kept-distinct active now done hdist))
         (have hbelow1 :from (retire-kept-below active now done k hbelow))
         (have hcf1 :from (retire-done-conflict-free active now done hdist hcf hba))
         (have hreg1 :from (retire-done-regs-below active now done k hbelow hdbelow))
         (have hends1 :from (retire-done-ends-before active now done hdone_old))
         (have hba_tail :from (retire-done-before-active active now done hdist hba))
         (have hstart1 :from (retire-kept-starts-before active now now done hstart_old))
         (have hcfs :from (conflict-free-spilled-cons iv done1))
         (have hcf_new (conflict-free (cons (list 'spilled iv) done1)) :by (grind))
         (have hregs :from (regs-below-spilled-cons k iv done1))
         (have hreg_new (regs-below k (cons (list 'spilled iv) done1)) :by (grind))
         (have hspiff :from (done-before-active-spilled-cons done1 iv active1))
         (have hba_new (done-before-active (cons (list 'spilled iv) done1) active1) :by (grind))
         (have hendss :from (done-ends-before-spilled-cons now iv done1))
         (have hends_new (done-ends-before now (cons (list 'spilled iv) done1)) :by (grind))
         (have hready_tail :from (pending-ready-tail iv (cdr pending) active1
                                                   (cons (list 'spilled iv) done1)
                                                   hsorted hstart1 hends_new))
         (have hsorted_tail :from (starts-sorted-tail iv (cdr pending) hsorted))
         (have hwf_tail :from (well-formed-tail iv (cdr pending) hwf))
         (exact (ih hsorted_tail hwf_tail hdist1 hbelow1 hcf_new hreg_new hba_new hready_tail)))))

(tel-theorem pending-ready-nil ((pending (list interval)))
  :prop (pending-ready pending nil nil)
  :by ((induction pending
         (nil (simp (pending-ready nil nil nil)))
         ((cons iv rest ih)
          (have hcons :from (pending-ready-cons iv rest nil nil))
          (have ha (active-starts-before (iv-start iv) nil)
                :by ((simp (active-starts-before (iv-start iv) nil))))
          (have hd (done-ends-before (iv-start iv) nil)
                :by ((simp (done-ends-before (iv-start iv) nil))))
          (grind)))))

(tel-theorem linear-scan-valid
    ((k nat) (intervals (list interval)))
  :prop (implies (starts-sorted intervals)
                 (well-formed intervals)
                 :then (and (conflict-free (linear-scan k intervals))
                            (regs-below k (linear-scan k intervals))))
  :by ((intro hsorted hwf)
       (unfold linear-scan)
       (have hsd (slots-distinct nil) :by ((simp (slots-distinct nil))))
       (have hsb (slots-below k nil) :by ((simp (slots-below k nil))))
       (have hcfn (conflict-free nil) :by ((simp (conflict-free nil))))
       (have hrbn (regs-below k nil) :by ((simp (regs-below k nil))))
       (have hban (done-before-active nil nil) :by ((simp (done-before-active nil nil))))
       (have hprn :from (pending-ready-nil intervals))
       (exact (scan-valid k intervals nil nil hsorted hwf hsd hsb hcfn hrbn hban hprn))))

(tel-theorem retire-length
    ((active (list slot)) (now nat) (done (list placement)))
  :prop (= (+ (length (retired-kept (retire active now done)))
              (length (retired-done (retire active now done))))
           (+ (length active) (length done)))
  :by ((induction active :generalizing (done)
         (nil (rw (retire nil now done)) (simp retired-kept retired-done))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv r)
             (by-cases he (< (iv-end iv) now)
               (t
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-kept retired-done)
                (have hrec :from (ih (cons (list 'in-reg iv r) done)))
                (simp retired-kept retired-done :at hrec)
                (grind))
               (nil
                (rw (retire (cons (list 'slot iv r) rest) now done))
                (simp he retired-kept retired-done)
                (have hrec :from (ih done))
                (simp retired-kept retired-done :at hrec)
                (grind)))))))))

(tel-theorem remove-reg-length
    ((active (list slot)) (r nat))
  :prop (implies (used-p active r)
                 :then (= (+ (length (remove-reg active r)) 1)
                          (length active)))
  :by ((intro hu)
       (induction active
         (nil (simp (used-p nil r) :at hu))
         ((cons s0 rest ih)
          (cases s0
            ((slot iv q)
             (by-cases he (= q r)
               (t
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he))
               (nil
                (rw (remove-reg (cons (list 'slot iv q) rest) r))
                (simp he)
                (simp (used-p (cons (list 'slot iv q) rest) r) :at hu)
                (have hu2 (used-p rest r) :by (grind))
                (have hrec :from (ih hu2))
                (grind)))))))))

(tel-theorem length-append-placement
    ((xs (list placement)) (ys (list placement)))
  :prop (= (length (append xs ys)) (+ (length xs) (length ys)))
  :by ((simp)))

(tel-theorem scan-length
    ((k nat) (pending (list interval))
     (active (list slot)) (done (list placement)))
  :prop (= (length (scan k pending active done))
           (+ (length pending) (length active) (length done)))
  :by (fun-induction (scan k pending active done)
        ((active done)
         (have hlen :from (length-append-placement done (active-placements active)))
         (have hactlen :from (active-placements-length active))
         (grind))
        ((pending active done hnot (iv interval) (now nat) _ (active1 (list slot)) (done1 (list placement)) (r nat) hx ih)
         (have hpcons (equal pending (cons iv (cdr pending))) :by (grind))
         (have hret :from (retire-length active now done))
         (have hret2 (= (+ (length active1) (length done1)) (+ (length active) (length done))) :by (grind))
         (rw hpcons)
         (grind))
        ((pending active done hnot (iv interval) (now nat) _ (active1 (list slot)) (done1 (list placement)) x hnil ih)
         (have hpcons (equal pending (cons iv (cdr pending))) :by (grind))
         (have hret :from (retire-length active now done))
         (have hret2 (= (+ (length active1) (length done1)) (+ (length active) (length done))) :by (grind))
         (rw hpcons)
         (grind))
        ((pending active done hnot (iv interval) (now nat) _ (active1 (list slot)) (done1 (list placement)) x hnonnil victim (viv interval) (vr nat) hv hend ih)
         (have hpcons (equal pending (cons iv (cdr pending))) :by (grind))
         (have hret :from (retire-length active now done))
         (have hret2 (= (+ (length active1) (length done1)) (+ (length active) (length done))) :by (grind))
         (rw hpcons)
         (have hconsp (consp active1) :by (grind))
         (have hmem0 :from (latest-slot-member active1 hconsp))
         (have hv2 (equal (latest-slot active1) (list 'slot viv vr)) :by (grind))
         (rw hv2 :at hmem0)
         (have hvreg (= (slot-reg (list 'slot viv vr)) vr) :by (rfl))
         (have hused :from (used-p-member active1 (list 'slot viv vr) vr hmem0 hvreg))
         (have hrm :from (remove-reg-length active1 vr hused))
         (grind))
        ((pending active done hnot (iv interval) (now nat) _ (active1 (list slot)) (done1 (list placement)) x hnonnil victim (viv interval) (vr nat) hv hlt ih)
         (have hpcons (equal pending (cons iv (cdr pending))) :by (grind))
         (have hret :from (retire-length active now done))
         (have hret2 (= (+ (length active1) (length done1)) (+ (length active) (length done))) :by (grind))
         (rw hpcons)
         (grind))))

(defun spill-count (ps)
  "Number of spilled placements in PS."
  (if (null ps)
      0
    (pcase (car ps)
      (`(in-reg ,_ ,_) (spill-count (cdr ps)))
      (`(spilled ,_) (+ 1 (spill-count (cdr ps)))))))
(tel-declare spill-count
  ((ps (list placement)))
  :returns nat
  :termination-by (length ps))

(tel-theorem spill-count-in-reg-cons
    ((iv interval) (r nat) (ps (list placement)))
  :prop (= (spill-count (cons (list 'in-reg iv r) ps))
           (spill-count ps))
  :by ((simp (spill-count (cons (list 'in-reg iv r) ps)))))

(tel-theorem spill-count-spilled-cons
    ((iv interval) (ps (list placement)))
  :prop (= (spill-count (cons (list 'spilled iv) ps))
           (+ 1 (spill-count ps)))
  :by ((simp (spill-count (cons (list 'spilled iv) ps)))))

(tel-theorem spill-count-le-length ((ps (list placement)))
  :prop (<= (spill-count ps) (length ps))
  :by ((induction ps
         (nil (simp (spill-count nil)))
         ((cons p rest ih)
          (cases p
            ((in-reg iv r)
             (rw (spill-count-in-reg-cons iv r rest))
             (grind))
            ((spilled iv)
             (rw (spill-count-spilled-cons iv rest))
             (grind)))))))

(tel-theorem linear-scan-spill-upper
    ((k nat) (intervals (list interval)))
  :prop (implies (starts-sorted intervals)
                 (well-formed intervals)
                 :then (<= (spill-count (linear-scan k intervals))
                           (length intervals)))
  :by ((intro hsorted hwf)
       (unfold linear-scan)
       (have hlen :from (scan-length k intervals nil nil))
       (have hbound :from (spill-count-le-length (scan k intervals nil nil)))
       (grind)))

(defun live-at-p (iv limit)
  "Whether interval IV is live at the program point LIMIT."
  (and (<= (iv-start iv) limit) (<= limit (iv-end iv))))
(tel-declare live-at-p ((iv interval) (limit nat)) :returns bool)

(defun live-on-reg-p (p r limit)
  "Whether placement P is an in-reg placement on register R live at LIMIT."
  (pcase p
    (`(in-reg ,iv ,q) (and (= q r) (live-at-p iv limit)))
    (`(spilled ,_) nil)))
(tel-declare live-on-reg-p
  ((p placement) (r nat) (limit nat))
  :returns bool)

(defun live-count (ps limit)
  "Number of placements in PS whose interval is live at LIMIT."
  (if (null ps)
      0
    (pcase (car ps)
      (`(in-reg ,iv ,_)
       (if (live-at-p iv limit)
           (+ 1 (live-count (cdr ps) limit))
         (live-count (cdr ps) limit)))
      (`(spilled ,iv)
       (if (live-at-p iv limit)
           (+ 1 (live-count (cdr ps) limit))
         (live-count (cdr ps) limit))))))
(tel-declare live-count
  ((ps (list placement)) (limit nat))
  :returns nat
  :termination-by (length ps))

(defun in-reg-live-count (ps limit)
  "Number of in-reg placements in PS whose interval is live at LIMIT."
  (if (null ps)
      0
    (pcase (car ps)
      (`(in-reg ,iv ,_)
       (if (live-at-p iv limit)
           (+ 1 (in-reg-live-count (cdr ps) limit))
         (in-reg-live-count (cdr ps) limit)))
      (`(spilled ,_)
       (in-reg-live-count (cdr ps) limit)))))
(tel-declare in-reg-live-count
  ((ps (list placement)) (limit nat))
  :returns nat
  :termination-by (length ps))

(defun spilled-live-count (ps limit)
  "Number of spilled placements in PS whose interval is live at LIMIT."
  (if (null ps)
      0
    (pcase (car ps)
      (`(in-reg ,_ ,_)
       (spilled-live-count (cdr ps) limit))
      (`(spilled ,iv)
       (if (live-at-p iv limit)
           (+ 1 (spilled-live-count (cdr ps) limit))
         (spilled-live-count (cdr ps) limit))))))
(tel-declare spilled-live-count
  ((ps (list placement)) (limit nat))
  :returns nat
  :termination-by (length ps))

(defun live-regs (ps limit)
  "Registers assigned to live in-reg placements in PS at LIMIT."
  (if (null ps)
      nil
    (pcase (car ps)
      (`(in-reg ,iv ,r)
       (if (live-at-p iv limit)
           (cons r (live-regs (cdr ps) limit))
         (live-regs (cdr ps) limit)))
      (`(spilled ,_)
       (live-regs (cdr ps) limit)))))
(tel-declare live-regs
  ((ps (list placement)) (limit nat))
  :returns (list nat)
  :termination-by (length ps))

(tel-theorem distinct-p-cons
    ((x nat) (xs (list nat)))
  :prop (iff (tel-nodup-p (cons x xs))
             (and (not (member x xs)) (tel-nodup-p xs)))
  :by ((grind tel-nodup-p)))

(defun remove-nat (x xs)
  "Remove the first occurrence of X from XS."
  (if (null xs)
      nil
    (if (= (car xs) x)
        (cdr xs)
      (cons (car xs) (remove-nat x (cdr xs))))))
(tel-declare remove-nat
  ((x nat) (xs (list nat)))
  :returns (list nat)
  :termination-by (length xs))

(tel-theorem remove-nat-member
    ((x nat) (xs (list nat)) (y nat))
  :prop (implies (member y (remove-nat x xs)) :then (member y xs))
  :by ((intro hm)
       (induction xs
         (nil (simp (remove-nat x nil) :at hm))
         ((cons a rest ih)
          (by-cases he (= a x)
            (t
             (rw (remove-nat x (cons a rest)) :at hm)
             (simp he :at hm)
             (grind))
            (nil
             (rw (remove-nat x (cons a rest)) :at hm)
             (simp he :at hm)
             (cases hm
               ((inl) (grind))
               ((inr)
                (have hm2 (member y (remove-nat x rest)) :by (assumption))
                (have h2 :from (ih hm2))
                (grind)))))))))

(tel-theorem remove-nat-distinct
    ((x nat) (xs (list nat)))
  :prop (implies (tel-nodup-p xs) :then (tel-nodup-p (remove-nat x xs)))
  :by ((intro hd)
       (induction xs
         (nil (simp (remove-nat x nil)))
         ((cons a rest ih)
          (have hrest (tel-nodup-p rest) :by ((simp tel-nodup-p :at hd) (grind)))
          (have hna (not (member a rest)) :by ((simp tel-nodup-p :at hd) (grind)))
          (by-cases he (= a x)
            (t
             (rw (remove-nat x (cons a rest)))
             (simp he)
             (exact hrest))
            (nil
             (rw (remove-nat x (cons a rest)))
             (simp he)
             (have htail :from (ih hrest))
             (have hnot (not (member a (remove-nat x rest)))
                   :by ((intro hm)
                        (have hmem (member a rest) :by (exact (remove-nat-member x rest a hm)))
                        (grind)))
             (have hcons :from (distinct-p-cons a (remove-nat x rest)))
             (grind)))))))

(tel-theorem remove-nat-length
    ((x nat) (xs (list nat)))
  :prop (implies (member x xs)
                 :then (= (+ (length (remove-nat x xs)) 1)
                          (length xs)))
  :by ((intro hm)
       (induction xs
         (nil (grind))
         ((cons a rest ih)
          (by-cases he (= a x)
            (t
             (rw (remove-nat x (cons a rest)))
             (simp he))
            (nil
             (rw (remove-nat x (cons a rest)))
             (simp he)
             (have hmrest (member x rest) :by (grind))
             (have hrec :from (ih hmrest))
             (grind)))))))

(tel-theorem remove-nat-not-member
    ((x nat) (xs (list nat)))
  :prop (implies (tel-nodup-p xs) (member x xs)
                 :then (not (member x (remove-nat x xs))))
  :by ((intro hd hm)
       (induction xs
         (nil (grind))
         ((cons a rest ih)
          (have hrest (tel-nodup-p rest) :by ((simp tel-nodup-p :at hd) (grind)))
          (have hna (not (member a rest)) :by ((simp tel-nodup-p :at hd) (grind)))
          (by-cases he (= a x)
            (t
             (rw (remove-nat x (cons a rest)))
             (simp he)
             (rw he :at hna)
             (grind))
            (nil
             (rw (remove-nat x (cons a rest)))
             (simp he)
             (have hmrest (member x rest) :by (grind))
             (have htail :from (ih hrest hmrest))
             (grind)))))))

(tel-theorem distinct-below-length
    ((xs (list nat)) (n nat))
  :prop (implies (tel-nodup-p xs)
                 (forall ((x nat)) (implies (member x xs) :then (< x n)))
                 :then (<= (length xs) n))
  :by ((intro hd hb)
       (induction n :generalizing (xs)
         (zero
          (cases xs
            (nil (simp))
            ((cons a rest)
             (have hmem (member a (cons a rest)) :by (grind))
             (have hlt (< a 0) :by (exact (hb a hmem)))
             (omega))))
         ((succ k ih)
          (by-cases hmem (member k xs)
            (t
             (have hremd :from (remove-nat-distinct k xs hd))
             (have hremlen :from (remove-nat-length k xs hmem))
             (have hb2 (forall ((y nat))
                           (implies (member y (remove-nat k xs)) :then (< y k)))
                   :by ((intro (y nat) hy)
                        (have hm (member y xs) :by (exact (remove-nat-member k xs y hy)))
                        (have hlt (< y (+ k 1)) :by (exact (hb y hm)))
                        (have hne (not (= y k))
                              :by ((intro heq)
                                   (have hleak (not (member k (remove-nat k xs)))
                                         :by (exact (remove-nat-not-member k xs hd hmem)))
                                   (rw heq :at hy)
                                   (grind)))
                        (omega)))
             (have hrec :from (ih (remove-nat k xs) hremd hb2))
             (grind))
            (nil
             (have hb2 (forall ((y nat))
                           (implies (member y xs) :then (< y k)))
                   :by ((intro (y nat) hy)
                        (have hlt (< y (+ k 1)) :by (exact (hb y hy)))
                        (have hne (not (= y k)) :by (grind))
                        (omega)))
             (have hrec :from (ih xs hd hb2))
             (omega)))))))

(tel-theorem live-count-split
    ((ps (list placement)) (limit nat))
  :prop (= (live-count ps limit)
           (+ (in-reg-live-count ps limit)
              (spilled-live-count ps limit)))
  :by ((induction ps
         (nil (simp (live-count nil limit)
                    (in-reg-live-count nil limit)
                    (spilled-live-count nil limit)))
         ((cons p rest ih)
          (cases p
            ((in-reg iv r)
             (by-cases hlive (live-at-p iv limit)
               (t
                (simp (live-count (cons (list 'in-reg iv r) rest) limit))
                (simp (in-reg-live-count (cons (list 'in-reg iv r) rest) limit))
                (simp (spilled-live-count (cons (list 'in-reg iv r) rest) limit))
                (grind))
               (nil
                (simp (live-count (cons (list 'in-reg iv r) rest) limit))
                (simp (in-reg-live-count (cons (list 'in-reg iv r) rest) limit))
                (simp (spilled-live-count (cons (list 'in-reg iv r) rest) limit))
                (grind))))
            ((spilled iv)
             (by-cases hlive (live-at-p iv limit)
               (t
                (simp (live-count (cons (list 'spilled iv) rest) limit))
                (simp (in-reg-live-count (cons (list 'spilled iv) rest) limit))
                (simp (spilled-live-count (cons (list 'spilled iv) rest) limit))
                (simp hlive)
                (grind))
               (nil
                (simp (live-count (cons (list 'spilled iv) rest) limit))
                (simp (in-reg-live-count (cons (list 'spilled iv) rest) limit))
                (simp (spilled-live-count (cons (list 'spilled iv) rest) limit))
                (simp hlive)
                (grind)))))))))

(tel-theorem live-regs-length
    ((ps (list placement)) (limit nat))
  :prop (= (length (live-regs ps limit))
           (in-reg-live-count ps limit))
  :by ((induction ps
         (nil (simp (live-regs nil limit) (in-reg-live-count nil limit)))
         ((cons p rest ih)
          (cases p
            ((in-reg iv r)
             (by-cases hlive (live-at-p iv limit)
               (t
                (simp (live-regs (cons (list 'in-reg iv r) rest) limit))
                (simp (in-reg-live-count (cons (list 'in-reg iv r) rest) limit))
                (simp hlive)
                (grind))
               (nil
                (simp (live-regs (cons (list 'in-reg iv r) rest) limit))
                (simp (in-reg-live-count (cons (list 'in-reg iv r) rest) limit))
                (simp hlive)
                (grind))))
            ((spilled iv)
             (simp (live-regs (cons (list 'spilled iv) rest) limit))
             (simp (in-reg-live-count (cons (list 'spilled iv) rest) limit))
             (grind)))))))

(tel-theorem live-at-overlaps
    ((a interval) (b interval) (limit nat))
  :prop (implies (live-at-p a limit) (live-at-p b limit)
                 :then (overlaps-p a b))
  :by ((intro ha hb)
       (simp live-at-p :at ha)
       (simp live-at-p :at hb)
       (simp overlaps-p)
       (grind)))

(tel-theorem live-regs-below
    ((ps (list placement)) (limit nat) (k nat) (r nat))
  :prop (implies (regs-below k ps) (member r (live-regs ps limit))
                 :then (< r k))
  :by ((intro hrb hm)
       (induction ps
         (nil (simp (live-regs nil limit) :at hm))
         ((cons p rest ih)
          (cases p
            ((in-reg iv q)
             (by-cases hlive (live-at-p iv limit)
               (t
                (simp (regs-below k (cons (list 'in-reg iv q) rest)) :at hrb)
                (have hrest (regs-below k rest) :by (grind))
                (have hq (< q k) :by (grind))
                (simp (live-regs (cons (list 'in-reg iv q) rest) limit))
                (simp (live-regs (cons (list 'in-reg iv q) rest) limit) :at hm)
                (simp hlive :at hm)
                (cases hm
                  ((inl)
                   (grind))
                  ((inr)
                   (have hmrest (member r (live-regs rest limit)) :by (grind))
                   (have h2 :from (ih hrest hmrest))
                   (grind))))
               (nil
                (simp (regs-below k (cons (list 'in-reg iv q) rest)) :at hrb)
                (have hrest (regs-below k rest) :by (grind))
                (simp (live-regs (cons (list 'in-reg iv q) rest) limit))
                (simp (live-regs (cons (list 'in-reg iv q) rest) limit) :at hm)
                (simp hlive :at hm)
                (have h2 :from (ih hrest hm))
                (grind))))
            ((spilled iv)
             (simp (regs-below k (cons (list 'spilled iv) rest)) :at hrb)
             (have hrest (regs-below k rest) :by (grind))
             (simp (live-regs (cons (list 'spilled iv) rest) limit))
             (simp (live-regs (cons (list 'spilled iv) rest) limit) :at hm)
             (have h2 :from (ih hrest hm))
             (grind)))))))

(tel-theorem live-regs-member-live
    ((ps (list placement)) (limit nat) (r nat))
  :prop (implies (member r (live-regs ps limit))
                 :then (exists ((p placement))
                         (and (member p ps)
                              (live-on-reg-p p r limit))))
  :by ((intro hm)
       (induction ps
         (nil (simp (live-regs nil limit) :at hm))
         ((cons p rest ih)
          (cases p
            ((in-reg iv q)
             (by-cases hlive (live-at-p iv limit)
               (t
                (simp (live-regs (cons (list 'in-reg iv q) rest) limit) :at hm)
                (simp hlive :at hm)
                (cases hm
                  ((inl heq)
                   (exists (list 'in-reg iv q))
                   (simp live-on-reg-p)
                   (grind))
                  ((inr)
                   (have hmrest (member r (live-regs rest limit)) :by (grind))
                   (obtain ((p0 placement) (hm0 hreg0)) (ih hmrest))
                   (exists p0)
                   (grind))))
               (nil
                (simp (live-regs (cons (list 'in-reg iv q) rest) limit) :at hm)
                (simp hlive :at hm)
                (obtain ((p0 placement) (hm0 hreg0)) (ih hm))
                (exists p0)
                (grind))))
            ((spilled iv)
             (simp (live-regs (cons (list 'spilled iv) rest) limit) :at hm)
             (obtain ((p0 placement) (hm0 hreg0)) (ih hm))
             (exists p0)
             (grind)))))))

(tel-theorem live-regs-distinct
    ((ps (list placement)) (limit nat))
  :prop (implies (conflict-free ps)
                 :then (tel-nodup-p (live-regs ps limit)))
  :by ((intro hcf)
       (induction ps
         (nil (simp (live-regs nil limit)))
         ((cons p rest ih)
          (cases p
            ((in-reg iv r)
             (by-cases hlive (live-at-p iv limit)
               (t
                (simp (conflict-free (cons (list 'in-reg iv r) rest)) :at hcf)
                (have hnot (not (conflicts-with-any (list 'in-reg iv r) rest)) :by (grind))
                (have hcfrest (conflict-free rest) :by (grind))
                (have hdist :from (ih hcfrest))
                (have hnotmem (not (member r (live-regs rest limit)))
                      :by ((intro hm)
                           (obtain ((p0 placement) (hm0 hlivep))
                                   (live-regs-member-live rest limit r hm))
                           (cases p0
                             ((in-reg iv2 r2)
                              (simp live-on-reg-p :at hlivep)
                              (have hlive2 (live-at-p iv2 limit) :by (grind))
                              (have hov :from (live-at-overlaps iv iv2 limit hlive hlive2))
                              (have hconfhead (conflicts-p (list 'in-reg iv r)
                                                           (list 'in-reg iv2 r2))
                                    :by ((simp conflicts-p) (grind)))
                              (have hcw :from (conflicts-with-any-member
                                               (list 'in-reg iv r)
                                               (list 'in-reg iv2 r2)
                                               rest hm0 hconfhead))
                              (grind))
                             ((spilled iv2)
                              (simp live-on-reg-p :at hlivep)
                              ))))
                (have hdc :from (distinct-p-cons r (live-regs rest limit)))
                (simp (live-regs (cons (list 'in-reg iv r) rest) limit))
                (simp hlive)
                (grind))
               (nil
                (simp (conflict-free (cons (list 'in-reg iv r) rest)) :at hcf)
                (have hcfrest (conflict-free rest) :by (grind))
                (have hdist :from (ih hcfrest))
                (simp (live-regs (cons (list 'in-reg iv r) rest) limit))
                (simp hlive)
                (grind))))
            ((spilled iv)
             (simp (conflict-free (cons (list 'spilled iv) rest)) :at hcf)
             (have hcfrest (conflict-free rest) :by (grind))
             (have hdist :from (ih hcfrest))
             (simp (live-regs (cons (list 'spilled iv) rest) limit))
             (grind)))))))

(tel-theorem in-reg-live-count-bound
    ((ps (list placement)) (limit nat) (k nat))
  :prop (implies (conflict-free ps) (regs-below k ps)
                 :then (<= (in-reg-live-count ps limit) k))
  :by ((intro hcf hrb)
       (have hlen :from (live-regs-length ps limit))
       (have hdist :from (live-regs-distinct ps limit hcf))
       (have hsub (forall ((r nat))
                     (implies (member r (live-regs ps limit)) :then (< r k)))
             :by ((intro (r nat) hr)
                  (exact (live-regs-below ps limit k r hrb hr))))
       (have hpige :from (distinct-below-length (live-regs ps limit) k hdist hsub))
       (grind)))

(tel-theorem live-spill-lower-bound
    ((ps (list placement)) (limit nat) (k nat))
  :prop (implies (conflict-free ps) (regs-below k ps)
                 :then (<= (live-count ps limit)
                           (+ k (spilled-live-count ps limit))))
  :by ((intro hcf hrb)
       (have hin :from (in-reg-live-count-bound ps limit k hcf hrb))
       (have hsplit :from (live-count-split ps limit))
       (grind)))

(tel-theorem linear-scan-live-lower-bound
    ((k nat) (intervals (list interval)) (limit nat))
  :prop (implies (starts-sorted intervals)
                 (well-formed intervals)
                 :then (<= (live-count (linear-scan k intervals) limit)
                           (+ k (spilled-live-count (linear-scan k intervals) limit))))
  :by ((intro hsorted hwf)
       (have hv :from (linear-scan-valid k intervals hsorted hwf))
       (have hcf (conflict-free (linear-scan k intervals)) :by (grind))
       (have hrb (regs-below k (linear-scan k intervals)) :by (grind))
       (exact (live-spill-lower-bound (linear-scan k intervals) limit k hcf hrb))))

(tel-theorem linear-scan-example-valid ()
  :prop (conflict-free
         (linear-scan 2 (list (list 'iv 0 0 2)
                              (list 'iv 1 1 3)
                              (list 'iv 2 2 4))))
  :by (decide))

(tel-theorem linear-scan-example-spills ()
  :prop (= (spill-count
            (linear-scan 2 (list (list 'iv 0 0 2)
                                 (list 'iv 1 1 3)
                                 (list 'iv 2 2 4))))
           1)
  :by (decide))

;;; compiler-linear-scan.el ends here
