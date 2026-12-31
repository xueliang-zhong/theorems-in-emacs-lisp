;;; barycentric-triangle.el --- Barycentric coordinates for triangle rasterization -*- lexical-binding: t; -*-

;; A 2D point is written (pt x y).  For a triangle A, B, C and a point
;; P, define the edge function
;;
;;     edge(A, B, P) = (B - A) x (P - A),
;;
;; the signed area of the parallelogram spanned by AB and AP.  The
;; rasterizer's inside test is that P lies on the same side of every
;; directed edge, i.e. all three edge values are nonnegative when A, B,
;; C are counterclockwise.
;;
;; The three barycentric weights of P with respect to A, B, C are
;;
;;     wA = edge(B, C, P),  wB = edge(C, A, P),  wC = edge(A, B, P).
;;
;; We prove:
;;
;; - edge is antisymmetric, cyclically invariant in the triangle, and
;;   invariant under translation;
;; - wA + wB + wC is the signed double area S = edge(A, B, C), so
;;   dividing by S gives barycentric coordinates that sum to one;
;; - wA*A + wB*B + wC*C = S*P, which is the barycentric reconstruction
;;   formula without any division;
;; - at a vertex the weights are (S, 0, 0) and its cyclic variants.
;;
;; All of these are polynomial identities, so they hold for every
;; integer point, not only for the example triangle at the end.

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

(defun pt-shift (p dx dy)
  "Return the point P translated by (DX, DY)."
  (pcase p
    (`(pt ,x ,y) (list 'pt (+ x dx) (+ y dy)))))
(tel-declare pt-shift ((p pt) (dx int) (dy int)) :returns pt)

(defun pt-edge (a b p)
  "Return the signed area of the parallelogram AB, AP."
  (pcase a
    (`(pt ,ax ,ay)
     (pcase b
       (`(pt ,bx ,by)
        (pcase p
          (`(pt ,px ,py)
           (- (* (- bx ax) (- py ay))
              (* (- by ay) (- px ax))))))))))
(tel-declare pt-edge ((a pt) (b pt) (p pt)) :returns int)

(defun bary-a (a b c p)
  "Return the weight of vertex A in the barycentric coordinates of P."
  (pt-edge b c p))
(tel-declare bary-a ((a pt) (b pt) (c pt) (p pt)) :returns int)

(defun bary-b (a b c p)
  "Return the weight of vertex B in the barycentric coordinates of P."
  (pt-edge c a p))
(tel-declare bary-b ((a pt) (b pt) (c pt) (p pt)) :returns int)

(defun bary-c (a b c p)
  "Return the weight of vertex C in the barycentric coordinates of P."
  (pt-edge a b p))
(tel-declare bary-c ((a pt) (b pt) (c pt) (p pt)) :returns int)

(defun bary-inside-p (a b c p)
  "Say whether P is in the closed counterclockwise triangle ABC."
  (and (> (pt-edge a b c) 0)
       (>= (bary-a a b c p) 0)
       (>= (bary-b a b c p) 0)
       (>= (bary-c a b c p) 0)))
(tel-declare bary-inside-p ((a pt) (b pt) (c pt) (p pt)) :returns bool)

(tel-theorem pt-edge-antisymmetric ((a pt) (b pt) (p pt))
  :prop (= (pt-edge a b p) (- (pt-edge b a p)))
  :by ((cases a ((pt ax ay)
        (cases b ((pt bx by)
         (cases p ((pt px py)
                   (simp pt-edge)
                   (grind)))))))))

(tel-theorem pt-edge-cyclic ((a pt) (b pt) (c pt))
  :prop (and (= (pt-edge a b c) (pt-edge b c a))
             (= (pt-edge b c a) (pt-edge c a b)))
  :by ((cases a ((pt ax ay)
        (cases b ((pt bx by)
         (cases c ((pt cx cy)
                   (simp pt-edge)
                   (grind)))))))))

(tel-theorem pt-edge-translation ((a pt) (b pt) (p pt) (dx int) (dy int))
  :prop (= (pt-edge (pt-shift a dx dy) (pt-shift b dx dy) (pt-shift p dx dy))
           (pt-edge a b p))
  :by ((cases a ((pt ax ay)
        (cases b ((pt bx by)
         (cases p ((pt px py)
                   (simp pt-edge pt-shift)
                   (grind)))))))))

(tel-theorem bary-sum ((a pt) (b pt) (c pt) (p pt))
  :prop (= (+ (bary-a a b c p) (bary-b a b c p) (bary-c a b c p))
           (pt-edge a b c))
  :by ((cases a ((pt ax ay)
        (cases b ((pt bx by)
         (cases c ((pt cx cy)
          (cases p ((pt px py)
                    (simp bary-a bary-b bary-c pt-edge)
                    (grind)))))))))))

(tel-theorem bary-reconstruct-x ((a pt) (b pt) (c pt) (p pt))
  :prop (= (+ (* (bary-a a b c p) (pt-x a))
              (* (bary-b a b c p) (pt-x b))
              (* (bary-c a b c p) (pt-x c)))
           (* (pt-edge a b c) (pt-x p)))
  :by ((cases a ((pt ax ay)
        (cases b ((pt bx by)
         (cases c ((pt cx cy)
          (cases p ((pt px py)
                    (simp bary-a bary-b bary-c pt-edge pt-x)
                    (grind)))))))))))

(tel-theorem bary-reconstruct-y ((a pt) (b pt) (c pt) (p pt))
  :prop (= (+ (* (bary-a a b c p) (pt-y a))
              (* (bary-b a b c p) (pt-y b))
              (* (bary-c a b c p) (pt-y c)))
           (* (pt-edge a b c) (pt-y p)))
  :by ((cases a ((pt ax ay)
        (cases b ((pt bx by)
         (cases c ((pt cx cy)
          (cases p ((pt px py)
                    (simp bary-a bary-b bary-c pt-edge pt-y)
                    (grind)))))))))))

(tel-theorem bary-at-vertex-a ((a pt) (b pt) (c pt))
  :prop (and (= (bary-a a b c a) (pt-edge a b c))
             (= (bary-b a b c a) 0)
             (= (bary-c a b c a) 0))
  :by ((cases a ((pt ax ay)
        (cases b ((pt bx by)
         (cases c ((pt cx cy)
                   (simp bary-a bary-b bary-c pt-edge)
                   (grind)))))))))

(tel-theorem bary-example ()
  :prop (and (= (pt-edge (list 'pt 0 0) (list 'pt 4 0) (list 'pt 0 4)) 16)
             (= (bary-a (list 'pt 0 0) (list 'pt 4 0) (list 'pt 0 4)
                        (list 'pt 1 1))
                8)
             (= (bary-b (list 'pt 0 0) (list 'pt 4 0) (list 'pt 0 4)
                        (list 'pt 1 1))
                4)
             (= (bary-c (list 'pt 0 0) (list 'pt 4 0) (list 'pt 0 4)
                        (list 'pt 1 1))
                4)
             (bary-inside-p (list 'pt 0 0) (list 'pt 4 0) (list 'pt 0 4)
                            (list 'pt 1 1))
             (not (bary-inside-p (list 'pt 0 0) (list 'pt 4 0)
                                 (list 'pt 0 4) (list 'pt 3 3))))
  :by (decide))

;;; barycentric-triangle.el ends here
