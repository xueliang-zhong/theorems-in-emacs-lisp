;;; radix-conversion.el --- TAOCP Vol. 2, 4.1/4.4: radix conversion -*- lexical-binding: t; -*-

;; D. E. Knuth, The Art of Computer Programming, Vol. 2, Chapters 4.1
;; (Positional Number Systems) and 4.4 (Radix Conversion):
;;
;; repeated division by the base b >= 2 extracts the digits from least
;; significant to most significant:
;;
;;   n = r_0 + b * (q_1),
;;   q_1 = r_1 + b * q_2, ...
;;
;; `radix-digits' returns those digits low-to-high, and `eval-digits'
;; reconstructs the number by Horner's positional formula.  The theorem
;; `radix-value' proves eval_digits(radix_digits(n, b), b) = n for every
;; n and every base b >= 2.  The concrete check writes 2026 in base 10.

(require 'tel)


(defun radix-digits (n b)
  (if (or (= n 0) (<= b 1))
      nil
    (cons (% n b) (radix-digits (/ n b) b))))
(tel-declare radix-digits ((n nat) (b nat)) :returns (list nat)
  :termination-by n)

(defun eval-digits (ds b)
  (if (null ds)
      0
    (+ (car ds) (* b (eval-digits (cdr ds) b)))))
(tel-declare eval-digits ((ds (list nat)) (b nat)) :returns nat
  :termination-by (length ds))

(tel-theorem divmod-identity ((n nat) (b nat))
  :prop (implies (not (= b 0)) :then (= n (+ (% n b) (* b (/ n b)))))
  :by ((intro hb)
       (rw (lean "Nat.mod_add_div n b"))))

(tel-theorem radix-value ((n nat) (b nat))
  :prop (implies (<= 2 b)
                 :then (= (eval-digits (radix-digits n b) b) n))
  :by ((intro hb)
       (fun-induction (radix-digits n b))
       (all-goals (grind radix-digits eval-digits divmod-identity % /))))

(tel-theorem radix-example ()
  :prop (equal (radix-digits 2026 10) (list 6 2 0 2))
  :by (decide))

;;; radix-conversion.el ends here
