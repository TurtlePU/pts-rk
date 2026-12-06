ROCQ ?= rocq
LOADPATH = -Q rocq ''
GOALS = rocq/Hw/EAHReverseTranslation.vo rocq/Hw/HConsistencyNativeComplete.vo
SOURCES := $(shell find rocq -type f -name '*.v')

.PHONY: all check

all: $(GOALS)

check: all
	rocqchk -o $(LOADPATH) Hw.EAHReverseTranslation Hw.HConsistencyNativeComplete

.rocq-deps: Makefile $(SOURCES)
	$(ROCQ) dep -w +module-not-found $(LOADPATH) rocq > $@.tmp
	mv $@.tmp $@

include .rocq-deps

%.vo: %.v
	$(ROCQ) compile -q $(LOADPATH) $<
