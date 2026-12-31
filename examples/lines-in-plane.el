;;; lines-in-plane.el --- Maximum regions made by N lines -*- lexical-binding: t; -*-

;; Graham, Knuth and Patashnik, Concrete Mathematics, Section 1.2:
;; the maximum number L(n) of regions made by n lines in the plane has
;; recurrence L(0) = 1 and L(n) = L(n - 1) + n, hence
;;
;;              L(n) = n(n + 1)/2 + 1.
;;
;; We state the integer identity without division:
;;      2 * L(n) = n * (n + 1) + 2.

(require 'tel)

(defun line-regions (n)
  "Return the maximum number of regions made by N lines in the plane."
  (if (= n 0)
      1
    (+ n (line-regions (- n 1)))))
(tel-declare line-regions ((n nat)) :returns nat :termination-by n)

(tel-theorem line-regions-formula ((n nat))
  :prop (= (* 2 (line-regions n)) (+ (* n (+ n 1)) 2))
  :by (induction n
        (zero (simp line-regions))
        ((succ n ih)
         (rw line-regions)
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne)
         (grind *))))

;;; lines-in-plane.el ends here
