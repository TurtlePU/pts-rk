PYTHON ?= python3
.PHONY: verify test pdf pdf-extended check-extended

verify: test pdf
	$(MAKE) check-extended

test:
	$(PYTHON) check_examples.py

pdf:
	bash tools/build-paper.sh "$(PYTHON)"

pdf-extended:
	bash tools/build-paper.sh "$(PYTHON)" Explicit-PTS-rk-extended

check-extended:
	texlua check_source.lua Explicit-PTS-rk-extended.tex
	texlua tools/check-rocq-links.lua Explicit-PTS-rk-extended.pdf Explicit-PTS-rk-extended.tex

.PHONY: kernels kernel-test kernel-pdfs benchmark

kernels:
	bash tools/build-kernels.sh

kernel-test: kernels
	cmp bin/checker.wasm _build/kernels/checker.wasm
	cmp bin/elaborator.wasm _build/kernels/elaborator.wasm
	node tests/kernels.mjs _build/kernels
	bash tests/pipes.sh
	$(PYTHON) tests/streaming.py _build/kernels/kernels.jar
	"$${KOTLINC:-kotlinc}" -classpath _build/kernels/kernels.jar -script tests/terms.kts

kernel-pdfs:
	$(PYTHON) tools/build-listings.py

benchmark:
	node tools/bench.mjs

.PHONY: rocq
rocq:
	bash tools/check-rocq.sh
