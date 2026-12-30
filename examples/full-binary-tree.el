;;; full-binary-tree.el --- Leaves and internal nodes of a full binary tree -*- lexical-binding: t; -*-

;; A full binary tree is either a leaf, or an internal node with two
;; subtrees.  In every finite full binary tree, the number of leaves is
;; one more than the number of internal nodes.

(require 'tel)

(tel-type binary-tree (or leaf (node binary-tree binary-tree)))

(defun tree-leaves (tr)
  "Return the number of leaves in TR."
  (declare (ftype (function ((or (member leaf) cons)) natnum)))
  (pcase tr
    ('leaf 1)
    (`(node ,l ,r) (+ (tree-leaves l) (tree-leaves r)))))
(tel-declare tree-leaves ((tr binary-tree)) nat)

(defun tree-internal (tr)
  "Return the number of internal nodes in TR."
  (declare (ftype (function ((or (member leaf) cons)) natnum)))
  (pcase tr
    ('leaf 0)
    (`(node ,l ,r) (+ 1 (tree-internal l) (tree-internal r)))))
(tel-declare tree-internal ((tr binary-tree)) nat)

(tel-theorem full-binary-tree-leaves ((tr binary-tree))
  :prop (= (tree-leaves tr) (+ 1 (tree-internal tr)))
  :by (induction tr
        (leaf (simp tree-leaves tree-internal))
        ((node l r ihl ihr)
         (simp tree-leaves tree-internal)
         (omega))))

;;; full-binary-tree.el ends here
