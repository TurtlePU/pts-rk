PYTHON ?= python3
.PHONY: verify test pdf

verify: test pdf

test:
	$(PYTHON) check_examples.py

pdf:
	bash tools/build-paper.sh "$(PYTHON)"
