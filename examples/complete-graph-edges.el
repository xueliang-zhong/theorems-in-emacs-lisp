;;; complete-graph-edges.el --- Edge count of the complete graph -*- lexical-binding: t; -*-

;; The complete graph K_n has n(n - 1)/2 edges: adding vertex n adds
;; n - 1 edges.  We state this without subtraction as
;; 2 * edges(K_n) + n = n^2.

(require 'tel)

(defun complete-graph-edges (n)
  "Return the number of edges in the complete graph on N vertices."
  (declare (ftype (function (natnum) natnum)))
  (if (= n 0)
      0
    (+ (- n 1) (complete-graph-edges (- n 1)))))
(tel-declare complete-graph-edges ((n nat)) nat :termination-by n)

(tel-theorem complete-graph-edge-formula ((n nat))
  :prop (= (+ (* 2 (complete-graph-edges n)) n) (* n n))
  :by (induction n
        (zero (simp complete-graph-edges))
        ((succ n ih)
         (rw complete-graph-edges)
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne)
         (grind *))))

;;; complete-graph-edges.el ends here
