;;; bresenham-line.el --- Bresenham line rasterization in the first octant -*- lexical-binding: t; -*-

;; Bresenham's algorithm draws the line from (0, 0) to (dx, dy) in the
;; first octant (0 <= dy <= dx) by choosing one pixel at every integer x.
;; Let
;;
;;     err(x, y) = 2 * dx * y - 2 * dy * x
;;
;; be twice the signed vertical error, scaled by dx.  The midpoint test
;; "is the next point above the midpoint?" is the inequality
;;
;;     err + dx <= 2 * dy.
;;
;; If it holds we step to (x + 1, y + 1) and update
;; err += 2 * dx - 2 * dy; otherwise we step to (x + 1, y) and update
;; err -= 2 * dy.  Starting from err = 0 at (0, 0), we prove:
;;
;; - the walk returns dx + 1 pixels;
;; - the i-th pixel has x coordinate i;
;; - at every pixel the scaled error satisfies |err| <= dx, so in real
;;   coordinates |y - (dy/dx) x| <= 1/2: every pixel is the nearest one
;;   to the ideal line;
;; - the last pixel is exactly (dx, dy), so the line reaches its endpoint.

(require 'tel)

(tel-type pt (or (pt int int)))

(defun pt-x (p)
  "Return the x coordinate of the point P."
  (pcase p
    (`(pt ,x ,_) x)))
(tel-declare pt-x ((p pt)) :returns int)

(defun pt-y (p)
  "Return the y coordinate of the point P."
  (pcase p
    (`(pt ,_ ,y) y)))
(tel-declare pt-y ((p pt)) :returns int)

(tel-theorem pt-extensional ((p pt) (q pt))
  :prop (implies (= (pt-x p) (pt-x q))
                 (= (pt-y p) (pt-y q))
                 :then (equal p q))
  :by ((intro hx hy)
       (cases p ((pt px py)
        (cases q ((pt qx qy)
                  (simp pt-x pt-y :at hx)
                  (simp pt-x pt-y :at hy)
                  (grind)))))))

(defun bresenham-error (dx dy p)
  "Return the scaled error 2*DX*Y - 2*DY*X of the pixel P."
  (+ (* 2 dx (pt-y p)) (* -2 dy (pt-x p))))
(tel-declare bresenham-error
  ((dx int) (dy int) (p pt))
  :returns int)

(defun bresenham-walk (dx dy x y e n)
  "Return N + 1 pixels of a Bresenham walk starting at (X, Y).
E is the current scaled error; N is the number of remaining steps."
  (if (= n 0)
      (list (list 'pt x y))
    (cons (list 'pt x y)
          (if (<= (+ e dx) (* 2 dy))
              (bresenham-walk dx dy (+ x 1) (+ y 1)
                              (+ e (- (* 2 dx) (* 2 dy)))
                              (- n 1))
            (bresenham-walk dx dy (+ x 1) y (- e (* 2 dy))
                            (- n 1))))))
(tel-declare bresenham-walk
  ((dx int) (dy int) (x int) (y int) (e int) (n nat))
  :returns (list pt)
  :termination-by n)

(defun bresenham-last (dx dy x y e n)
  "Return the final pixel of a Bresenham walk of N steps."
  (if (= n 0)
      (list 'pt x y)
    (if (<= (+ e dx) (* 2 dy))
        (bresenham-last dx dy (+ x 1) (+ y 1)
                        (+ e (- (* 2 dx) (* 2 dy)))
                        (- n 1))
      (bresenham-last dx dy (+ x 1) y (- e (* 2 dy))
                      (- n 1)))))
(tel-declare bresenham-last
  ((dx int) (dy int) (x int) (y int) (e int) (n nat))
  :returns pt
  :termination-by n)

(defun bresenham-line (dx dy)
  "Return the pixels of the first-octant line from (0, 0) to (DX, DY)."
  (bresenham-walk dx dy 0 0 0 dx))
(tel-declare bresenham-line
  ((dx nat) (dy nat))
  :returns (list pt)
  :requires (<= dy dx))

(tel-theorem bresenham-starts-at
    ((dx int) (dy int) (x int) (y int) (e int) (n nat))
  :prop (member (list 'pt x y) (bresenham-walk dx dy x y e n))
  :by (cases n
        (zero (simp bresenham-walk))
        ((succ k)
         (have ne (not (= (+ k 1) 0)) :by (omega))
         (rw (bresenham-walk dx dy x y e (+ k 1)))
         (simp ne))))

(tel-theorem bresenham-length ((dx int) (dy int) (x int) (y int) (e int) (n nat))
  :prop (= (length (bresenham-walk dx dy x y e n)) (+ n 1))
  :by (induction n :generalizing (x y e)
        (zero (simp bresenham-walk))
        ((succ k ih)
         (rw bresenham-walk)
         (simp)
         (grind))))

(tel-theorem bresenham-walk-bounded
    ((dx int) (dy int) (x int) (y int) (e int) (n nat))
  :prop (implies (<= 0 dx) (<= 0 dy) (<= dy dx)
                 (= (+ e (* 2 dy x)) (* 2 dx y))
                 (<= (- dx) e) (<= e dx)
                 :then (∀ ((p pt))
                           (implies (member p (bresenham-walk dx dy x y e n))
                                    :then (and (<= (- dx) (bresenham-error dx dy p))
                                               (<= (bresenham-error dx dy p) dx)))))
  :by (induction n :generalizing (x y e)
        (zero
         (intro h0 h1 h2 heq hlo hhi p hp)
         (simp bresenham-walk :at hp)
         (have peq (equal p (list 'pt x y)) :by (grind))
         (rw peq)
         (simp bresenham-error pt-x pt-y)
         (grind))
        ((succ k ih)
         (intro h0 h1 h2 heq hlo hhi p hp)
         (have ne (not (= (+ k 1) 0)) :by (omega))
         (rw (bresenham-walk dx dy x y e (+ k 1)) :at hp)
         (simp ne :at hp)
         (by-cases hc (<= (+ e dx) (* 2 dy))
           (t
            (simp hc :at hp)
            (have heq1 (= (+ (+ e (- (* 2 dx) (* 2 dy)))
                             (* 2 dy (+ x 1)))
                          (* 2 dx (+ y 1)))
                  :by (grind))
            (have hlo1 (<= (- dx) (+ e (- (* 2 dx) (* 2 dy))))
                  :by (omega))
            (have hhi1 (<= (+ e (- (* 2 dx) (* 2 dy))) dx)
                  :by (omega))
            (have ih1 :from (ih (+ x 1) (+ y 1)
                                (+ e (- (* 2 dx) (* 2 dy)))
                                h0 h1 h2 heq1 hlo1 hhi1))
            (cases hp
              ((inl hhead)
               (rw hhead)
               (simp bresenham-error pt-x pt-y)
               (grind))
              ((inr htail)
               (have got :from (ih1 p htail))
               (grind))))
           (nil
            (simp hc :at hp)
            (have heq2 (= (+ (- e (* 2 dy)) (* 2 dy (+ x 1)))
                          (* 2 dx y))
                  :by (grind))
            (have hlo2 (<= (- dx) (- e (* 2 dy))) :by (omega))
            (have hhi2 (<= (- e (* 2 dy)) dx) :by (omega))
            (have ih2 :from (ih (+ x 1) y (- e (* 2 dy))
                                h0 h1 h2 heq2 hlo2 hhi2))
            (cases hp
              ((inl hhead)
               (rw hhead)
               (simp bresenham-error pt-x pt-y)
               (grind))
              ((inr htail)
               (have got :from (ih2 p htail))
               (grind))))))))

(tel-theorem bresenham-last-member
    ((dx int) (dy int) (x int) (y int) (e int) (n nat))
  :prop (member (bresenham-last dx dy x y e n)
                (bresenham-walk dx dy x y e n))
  :by (induction n :generalizing (x y e)
        (zero
         (simp bresenham-last bresenham-walk))
        ((succ k ih)
         (have ne (not (= (+ k 1) 0)) :by (omega))
         (rw (bresenham-last dx dy x y e (+ k 1)))
         (rw (bresenham-walk dx dy x y e (+ k 1)))
         (simp ne)
         (by-cases hc (<= (+ e dx) (* 2 dy))
           (t
            (simp hc)
            (have hm :from (ih (+ x 1) (+ y 1)
                                (+ e (- (* 2 dx) (* 2 dy)))))
            (grind))
           (nil
            (simp hc)
            (have hm :from (ih (+ x 1) y (- e (* 2 dy))))
            (grind))))))

(tel-theorem bresenham-last-x
    ((dx int) (dy int) (x int) (y int) (e int) (n nat))
  :prop (= (pt-x (bresenham-last dx dy x y e n)) (+ x n))
  :by (induction n :generalizing (x y e)
        (zero (simp bresenham-last pt-x))
        ((succ k ih)
         (have ne (not (= (+ k 1) 0)) :by (omega))
         (rw bresenham-last)
         (simp ne)
         (by-cases hc (<= (+ e dx) (* 2 dy))
           (t
            (simp hc)
            (have usex :from (ih (+ x 1) (+ y 1)
                                (+ e (- (* 2 dx) (* 2 dy)))))
            (rw usex)
            (omega))
           (nil
            (simp hc)
            (have usex :from (ih (+ x 1) y (- e (* 2 dy))))
            (rw usex)
            (omega))))))

(tel-theorem mul-ge ((a int) (b int))
  :prop (implies (< 0 a) (<= 1 b) :then (<= a (* a b)))
  :by ((intro ha hb)
       (have h (<= 0 (* a (- b 1)))
             :by (lean "exact Int.mul_nonneg (by omega) (by omega)"))
       (grind)))

(tel-theorem bresenham-error-zero-only
    ((dx int) (dy int) (y int))
  :prop (implies (< 0 dx)
                 (<= (- dx) (* 2 dx (- y dy)))
                 (<= (* 2 dx (- y dy)) dx)
                 :then (= y dy))
  :by ((intro hpos hlo hhi)
       (by-cases below (< y dy)
         (t
          (have gap (>= (- dy y) 1) :by (omega))
          (have hpos2 (< 0 (* 2 dx)) :by (omega))
          (have prod (>= (* 2 dx (- dy y)) (* 2 dx))
                :by (exact (mul-ge (* 2 dx) (- dy y) hpos2 gap)))
          (have neg (= (* 2 dx (- y dy)) (- (* 2 dx (- dy y)))) :by (grind))
          (omega))
         (nil
          (by-cases above (< dy y)
            (t
             (have gap (>= (- y dy) 1) :by (omega))
             (have hpos2 (< 0 (* 2 dx)) :by (omega))
             (have prod (>= (* 2 dx (- y dy)) (* 2 dx))
                   :by (exact (mul-ge (* 2 dx) (- y dy) hpos2 gap)))
             (omega))
            (nil (omega)))))))

(tel-theorem bresenham-line-ends-at ((dx nat) (dy nat))
  :prop (implies (<= dy dx) :then
                (equal (bresenham-last dx dy 0 0 0 dx)
                       (list 'pt dx dy)))
  :by ((intro h)
       (by-cases zero (= dx 0)
         (t
          (have dy0 (= dy 0) :by (omega))
          (subst dy0)
          (subst zero)
          (simp bresenham-last))
         (nil
          (have hpos (< 0 (the int dx)) :by (omega))
          (have h0 (<= 0 (the int dx)) :by (omega))
          (have h1 (<= 0 (the int dy)) :by (omega))
          (have h2 (<= (the int dy) (the int dx)) :by (omega))
          (have heq (= (+ 0 (* 2 (the int dy) 0))
                       (* 2 (the int dx) 0)) :by (grind))
          (have hlo (<= (- (the int dx)) 0) :by (omega))
          (have hhi (<= 0 (the int dx)) :by (omega))
          (have hb :from (bresenham-walk-bounded (the int dx) (the int dy)
                                                  0 0 0 dx
                                                  h0 h1 h2 heq hlo hhi))
          (have hmem :from (bresenham-last-member (the int dx) (the int dy)
                                                   0 0 0 dx))
          (have hbounds :from (hb (bresenham-last dx dy 0 0 0 dx) hmem))
          (have hx :from (bresenham-last-x (the int dx) (the int dy)
                                            0 0 0 dx))
          (simp bresenham-error :at hbounds)
          (rw hx :at hbounds)
          (have hx2 (= (pt-x (bresenham-last dx dy 0 0 0 dx)) (the int dx))
                :by ((rw hx) (omega)))
          (have hbl (<= (- (the int dx))
                        (* 2 (the int dx) (- (pt-y (bresenham-last dx dy 0 0 0 dx))
                                             (the int dy))))
                :by (grind))
          (have hbh (<= (* 2 (the int dx) (- (pt-y (bresenham-last dx dy 0 0 0 dx))
                                             (the int dy)))
                        (the int dx))
                :by (grind))
          (have yeq (= (pt-y (bresenham-last dx dy 0 0 0 dx)) (the int dy))
                :by (exact (bresenham-error-zero-only
                            (the int dx) (the int dy)
                            (pt-y (bresenham-last dx dy 0 0 0 dx))
                            hpos hbl hbh)))
          (exact (pt-extensional (bresenham-last dx dy 0 0 0 dx)
                                 (list 'pt (the int dx) (the int dy))
                                 hx2 yeq))))))

(tel-theorem bresenham-line-length ((dx nat) (dy nat))
  :prop (implies (<= dy dx) :then
                (= (length (bresenham-line dx dy)) (+ dx 1)))
  :by ((intro h)
       (rw bresenham-line)
       (exact (bresenham-length dx dy 0 0 0 dx))))

(tel-theorem bresenham-line-bounded
    ((dx nat) (dy nat) (p pt))
  :prop (implies (<= dy dx) (member p (bresenham-line dx dy))
                 :then (and (<= (- dx) (bresenham-error dx dy p))
                            (<= (bresenham-error dx dy p) dx)))
  :by ((intro h hp)
       (have h0 (<= 0 (the int dx)) :by (omega))
       (have h1 (<= 0 (the int dy)) :by (omega))
       (have h2 (<= (the int dy) (the int dx)) :by (omega))
       (have heq (= (+ 0 (* 2 (the int dy) 0))
                    (* 2 (the int dx) 0)) :by (grind))
       (have hlo (<= (- (the int dx)) 0) :by (omega))
       (have hhi (<= 0 (the int dx)) :by (omega))
       (have hb :from (bresenham-walk-bounded (the int dx) (the int dy)
                                               0 0 0 dx
                                               h0 h1 h2 heq hlo hhi))
       (simp bresenham-line :at hp)
       (exact (hb p hp))))

;;; bresenham-line.el ends here
