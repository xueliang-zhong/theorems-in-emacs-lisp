EMACS ?= emacs
TESTS := $(patsubst test/%-test.el,test-%,$(wildcard test/*-test.el))

.PHONY: test lint $(TESTS)

# tel's own sources that hold theorems about themselves.
SELF := $(patsubst lisp/%.el,self-%,$(shell grep -l '^.tel-theorem ' lisp/*.el))

.PHONY: self $(SELF)

# Each file runs in its own Emacs, so `make -j4 test' runs them in parallel.
test: $(TESTS) self

# tel checks the theorems in its own code.
self: $(SELF)

$(SELF): self-%:
	@bin/tel check lisp/$*.el

$(TESTS): test-%:
	@$(EMACS) -Q --batch -L lisp -L test -l test/$*-test.el -f ert-run-tests-batch-and-exit

# Byte-compile into build/, treating warnings as errors.
lint:
	@mkdir -p build
	@$(EMACS) -Q --batch -L lisp --eval '(setq byte-compile-error-on-warn t byte-compile-dest-file-function (lambda (f) (expand-file-name (concat "build/" (file-name-base f) ".elc") default-directory)))' -f batch-byte-compile lisp/*.el
