;;; tel-ftype-test.el --- Emacs 30 function type declarations in examples -*- lexical-binding: t; -*-

(require 'ert)
(require 'cl-lib)
(require 'tel-test-util)

(defun tel-test-example-forms (file)
  "Return the top-level forms of FILE, without source positions."
  (with-temp-buffer
    (insert-file-contents file)
    (let (forms)
      (goto-char (point-min))
      (condition-case nil
          (while t
            (push (tel--bare (read (current-buffer))) forms))
        (end-of-file nil))
      (nreverse forms))))

(defun tel-test-ftype (file function)
  "Return the ftype of FUNCTION in FILE, or nil."
  (cl-loop for form in (tel-test-example-forms file)
           when (and (eq (car-safe form) 'defun) (eq (nth 1 form) function))
           return (cl-loop for body in (nthcdr 3 form)
                           when (and (eq (car-safe body) 'declare)
                                     (eq (car-safe (nth 1 body)) 'ftype))
                           return (nth 1 (nth 1 body)))))

(ert-deftest tel-examples-have-emacs-function-types ()
  "Every defun in examples/ has an Emacs 30 ftype declaration."
  (let ((files (cl-remove-if
                (lambda (file) (string-prefix-p ".#" (file-name-nondirectory file)))
                (directory-files (expand-file-name "examples" tel-root)
                                 t "\\.el\\'"))))
    (dolist (file files)
      (dolist (form (tel-test-example-forms file))
        (when (eq (car-safe form) 'defun)
          (let ((body (nthcdr 3 form)))
            (when (stringp (car body)) (pop body))
            (should (eq (car-safe (car body)) 'declare))
            (should (eq (car-safe (nth 1 (car body))) 'ftype))))))))

(ert-deftest tel-proof-has-emacs-function-types ()
  "Every function in lisp/tel-proof.el has an Emacs 30 ftype declaration."
  (dolist (form (tel-test-example-forms
                 (expand-file-name "lisp/tel-proof.el" tel-root)))
    (when (memq (car-safe form) '(defun cl-defun))
      (let ((body (nthcdr 3 form)))
        (when (stringp (car body)) (pop body))
        (should (eq (car-safe (car body)) 'declare))
        (should (eq (car-safe (nth 1 (car body))) 'ftype))))))

(ert-deftest tel-declared-functions-have-emacs-function-types ()
  "Every function with a tel-declare in lisp/ has an inline ftype."
  (let ((files (cl-remove-if
                (lambda (file) (string-prefix-p ".#" (file-name-nondirectory file)))
                (directory-files (expand-file-name "lisp" tel-root)
                                 t "\\.el\\'"))))
    (dolist (file files)
      (let* ((forms (tel-test-example-forms file))
             (declared (cl-loop for form in forms
                                when (and (eq (car-safe form) 'tel-declare)
                                          (symbolp (nth 1 form)))
                                collect (nth 1 form))))
        (dolist (name declared)
          (let ((form (cl-find-if
                       (lambda (f)
                         (and (memq (car-safe f) '(defun cl-defun))
                              (eq (nth 1 f) name)))
                       forms)))
            (should form)
            (let ((body (nthcdr 3 form)))
              (when (stringp (car body)) (pop body))
              (should (eq (car-safe (car body)) 'declare))
              (should (cl-some (lambda (spec) (eq (car-safe spec) 'ftype))
                               (cdr (car body)))))))))))

(ert-deftest tel-examples-use-strong-emacs-function-types ()
  "The examples show ranges, return sets and non-zero arguments."
  (should (equal (tel-test-ftype
                  (expand-file-name "examples/float-squaring.el" tel-root)
                  'float32-round)
                 '(function (natnum (integer 1 *)) natnum)))
  (should (equal (tel-test-ftype
                  (expand-file-name "examples/liouville.el" tel-root)
                  'liouville)
                 '(function (natnum) (member -1 1))))
  (should (equal (tel-test-ftype
                  (expand-file-name "examples/sum.el" tel-root)
                  'my-ratio)
                 '(function (integer (and integer (not (member 0)))) integer)))
  (should (equal (tel-test-ftype
                  (expand-file-name "examples/hanoi.el" tel-root)
                  'power-of-two)
                 '(function (natnum) (integer 1 *))))
  (should (equal (tel-test-ftype
                  (expand-file-name "examples/triangle-sum.el" tel-root)
                  'triangle-interior-angle)
                 '(function (natnum) (integer 0 180)))))

;;; tel-ftype-test.el ends here
