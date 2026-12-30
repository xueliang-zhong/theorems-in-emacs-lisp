;;; triangle-sum.el --- The angles of a triangle sum to 180 degrees -*- lexical-binding: t; -*-

;; We model a convex triangle by walking around its three sides.  Each
;; side has a direction in degrees modulo 360.  At a vertex the direction
;; turns counterclockwise by the exterior angle t, with 0 < t < 180, so
;; the interior angle there is 180 - t.
;;
;; Going once around the three sides returns to the starting direction,
;; so the three exterior turns add to a multiple of 360.  Since each is
;; between 0 and 180, their sum is between 0 and 540; with such a small
;; sum, the only positive multiple of 360 is 360 itself.  Subtracting it
;; from 3 * 180 gives 180 for the three interior angles.
;;
;; Everything is proved in pure tel, with no Lean text.

(require 'tel)

(defun triangle-interior-angle (turn)
  "Return the interior angle in degrees for an exterior TURN."
  (declare (ftype (function (natnum) (integer 0 180))))
  (max 0 (- 180 turn)))

(tel-declare triangle-interior-angle ((turn nat)) nat)

;; This backs the range (integer 0 180) in the ftype above.
(tel-theorem triangle-interior-angle-range ((turn nat))
  :prop (implies (<= turn 180)
                 :then (and (<= 0 (triangle-interior-angle turn))
                            (<= (triangle-interior-angle turn) 180)))
  :by ((intro h)
       (unfold triangle-interior-angle)
       (constructor)
       (all-goals (omega))))

(defun triangle-turn-p (turn from to)
  "Say that TURN carries direction FROM to direction TO, modulo 360."
  (declare (ftype (function (natnum natnum natnum) boolean)))
  (and (< 0 turn) (< turn 180)
       (= (% (+ from turn) 360) (% to 360))))

(tel-declare triangle-turn-p ((turn nat) (from nat) (to nat)) bool)

(tel-theorem triangle-angle-sum
    ((a nat) (b nat) (c nat) (d1 nat) (d2 nat) (d3 nat))
  :prop (implies (triangle-turn-p a d1 d2)
                 (triangle-turn-p b d2 d3)
                 (triangle-turn-p c d3 d1)
                 :then (= (+ (triangle-interior-angle a)
                             (triangle-interior-angle b)
                             (triangle-interior-angle c))
                          180))
  :by ((intro ha hb hc)
       (simp triangle-turn-p :at (ha hb hc))
       (obtain (a0 (a180 ae)) ha)
       (obtain (b0 (b180 be)) hb)
       (obtain (c0 (c180 ce)) hc)
       ;; The three direction changes compose to zero modulo 360.
       (have cyclic (= (% (+ a b c) 360) 0) :by (omega))
       (unfold triangle-interior-angle)
       ;; With 0 < a, b, c < 180, the only possible positive multiple of
       ;; 360 below 540 is 360.
       (have total (= (+ a b c) 360) :by (omega))
       (omega)))

(tel-theorem equilateral-triangle ()
  :prop (implies (triangle-turn-p 120 0 120)
                 (triangle-turn-p 120 120 240)
                 (triangle-turn-p 120 240 0)
                 :then (= (+ (triangle-interior-angle 120)
                             (triangle-interior-angle 120)
                             (triangle-interior-angle 120))
                          180))
  :by ((apply (triangle-angle-sum 120 120 120 0 120 240))
       (all-goals (decide))))

;;; triangle-sum.el ends here
