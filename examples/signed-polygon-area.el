;;; signed-polygon-area.el --- The shoelace formula for polygon area -*- lexical-binding: t; -*-

;; A polygon is a list of points (pt x y) in order, with the last vertex
;; joined back to the first.  The shoelace formula gives twice its signed
;; area:
;;
;;     area2 = sum over edges (p_i -> p_{i+1}) of
;;             p_i.x * p_{i+1}.y - p_i.y * p_{i+1}.x.
;;
;; We prove the geometric properties that make the shoelace sum an area:
;;
;; - a polygon with one or two vertices has area zero;
;; - translating every vertex leaves the signed area unchanged (the
;;   boundary terms telescope around the closed polygon);
;; - scaling every vertex by k multiplies the signed area by k^2;
;; - reversing the order of a triangle negates its signed area.
;;
;; The proofs are by structural induction on the vertex list, with the
;; telescoping and scaling lemmas stated for the open `shoelace-from'
;; walk so that the induction goes through.

(require 'tel)

(tel-type pt (or (pt int int)))

(defun cross2 (p q)
  "Return the 2D cross product P x Q."
  (pcase p
    (`(pt ,px ,py)
     (pcase q
       (`(pt ,qx ,qy) (- (* px qy) (* py qx)))))))
(tel-declare cross2 ((p pt) (q pt)) :returns int)

(defun pt-shift (p dx dy)
  "Return the point P translated by (DX, DY)."
  (pcase p
    (`(pt ,x ,y) (list 'pt (+ x dx) (+ y dy)))))
(tel-declare pt-shift ((p pt) (dx int) (dy int)) :returns pt)

(defun pt-scale (k p)
  "Return the point P scaled from the origin by K."
  (pcase p
    (`(pt ,x ,y) (list 'pt (* k x) (* k y)))))
(tel-declare pt-scale ((k int) (p pt)) :returns pt)

(defun shift-poly (dx dy ps)
  "Return the polygon PS with every point translated by (DX, DY)."
  (if (null ps)
      nil
    (cons (pt-shift (car ps) dx dy)
          (shift-poly dx dy (cdr ps)))))
(tel-declare shift-poly
  ((dx int) (dy int) (ps (list pt)))
  :returns (list pt)
  :termination-by (length ps))

(defun scale-poly (k ps)
  "Return the polygon PS with every point scaled by K."
  (if (null ps)
      nil
    (cons (pt-scale k (car ps))
          (scale-poly k (cdr ps)))))
(tel-declare scale-poly
  ((k int) (ps (list pt)))
  :returns (list pt)
  :termination-by (length ps))

(defun shoelace-from (first current rest)
  "Return the shoelace sum walking from CURRENT through REST back to FIRST."
  (if (null rest)
      (cross2 current first)
    (+ (cross2 current (car rest))
       (shoelace-from first (car rest) (cdr rest)))))
(tel-declare shoelace-from
  ((first pt) (current pt) (rest (list pt)))
  :returns int
  :termination-by (length rest))

(defun shoelace (ps)
  "Return twice the signed area of the polygon PS."
  (if (null ps)
      0
    (shoelace-from (car ps) (car ps) (cdr ps))))
(tel-declare shoelace ((ps (list pt))) :returns int)

(tel-theorem shoelace-singleton ((p pt))
  :prop (= (shoelace (list p)) 0)
  :by ((cases p ((pt x y)
        (simp shoelace shoelace-from cross2)
        (grind)))))

(tel-theorem shoelace-two ((p pt) (q pt))
  :prop (= (shoelace (list p q)) 0)
  :by ((cases p ((pt px py)
        (cases q ((pt qx qy)
                  (simp shoelace shoelace-from cross2)
                  (grind)))))))

(tel-theorem shoelace-reverse-triangle ((a pt) (b pt) (c pt))
  :prop (= (shoelace (list a c b))
           (- (shoelace (list a b c))))
  :by ((cases a ((pt ax ay)
        (cases b ((pt bx by)
         (cases c ((pt cx cy)
                   (simp shoelace shoelace-from cross2)
                   (grind)))))))))

(tel-theorem shoelace-from-scale
    ((k int) (first pt) (current pt) (rest (list pt)))
  :prop (= (shoelace-from (pt-scale k first)
                          (pt-scale k current)
                          (scale-poly k rest))
           (* (* k k) (shoelace-from first current rest)))
  :by (induction rest :generalizing (current)
        (nil
         (cases first ((pt fx fy)
          (cases current ((pt cx cy)
                          (simp shoelace-from pt-scale cross2 scale-poly)
                          (grind))))))
        ((cons q qs ih)
         (cases first ((pt fx fy)
          (cases current ((pt cx cy)
           (have step :from (ih q))
           (cases q ((pt qx qy)
                     (simp (scale-poly k (cons (list 'pt qx qy) qs)))
                     (simp (shoelace-from (pt-scale k (list 'pt fx fy))
                                          (pt-scale k (list 'pt cx cy))
                                          (cons (pt-scale k (list 'pt qx qy))
                                                (scale-poly k qs))))
                     (simp (shoelace-from (list 'pt fx fy)
                                          (list 'pt cx cy)
                                          (cons (list 'pt qx qy) qs)))
                     (rw step)
                     (simp pt-scale cross2)
                     (grind))))))))))

(tel-theorem shoelace-scale ((k int) (ps (list pt)))
  :prop (= (shoelace (scale-poly k ps)) (* (* k k) (shoelace ps)))
  :by ((cases ps
         (nil (simp shoelace scale-poly))
         ((cons p rest)
          (rw scale-poly)
          (simp shoelace)
          (exact (shoelace-from-scale k p p rest))))))

(tel-theorem shoelace-from-shift
    ((dx int) (dy int) (first pt) (current pt) (rest (list pt)))
  :prop (= (shoelace-from (pt-shift first dx dy)
                          (pt-shift current dx dy)
                          (shift-poly dx dy rest))
           (+ (shoelace-from first current rest)
              (- (cross2 (list 'pt dx dy) first)
                 (cross2 (list 'pt dx dy) current))))
  :by (induction rest :generalizing (current)
        (nil
         (cases first ((pt fx fy)
          (cases current ((pt cx cy)
                          (simp shoelace-from pt-shift cross2 shift-poly)
                          (grind))))))
        ((cons q qs ih)
         (cases first ((pt fx fy)
          (cases current ((pt cx cy)
           (have step :from (ih q))
           (cases q ((pt qx qy)
                     (simp (shift-poly dx dy (cons (list 'pt qx qy) qs)))
                     (simp (shoelace-from (pt-shift (list 'pt fx fy) dx dy)
                                          (pt-shift (list 'pt cx cy) dx dy)
                                          (cons (pt-shift (list 'pt qx qy) dx dy)
                                                (shift-poly dx dy qs))))
                     (simp (shoelace-from (list 'pt fx fy)
                                          (list 'pt cx cy)
                                          (cons (list 'pt qx qy) qs)))
                     (rw step)
                     (simp pt-shift cross2)
                     (grind))))))))))

(tel-theorem shoelace-translation ((dx int) (dy int) (ps (list pt)))
  :prop (= (shoelace (shift-poly dx dy ps)) (shoelace ps))
  :by ((cases ps
         (nil (simp shoelace shift-poly))
         ((cons p rest)
          (rw shift-poly)
          (simp shoelace)
          (have h :from (shoelace-from-shift dx dy p p rest))
          (simp cross2 :at h)
          (grind)))))

(tel-theorem shoelace-unit-square ()
  :prop (and (= (shoelace (list (list 'pt 0 0) (list 'pt 1 0)
                                 (list 'pt 1 1) (list 'pt 0 1)))
                2)
             (= (shoelace (list (list 'pt 0 0) (list 'pt 4 0)
                                 (list 'pt 0 4)))
                16))
  :by (decide))

;;; signed-polygon-area.el ends here
