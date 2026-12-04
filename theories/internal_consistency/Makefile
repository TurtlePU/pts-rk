ROCQ ?= rocq
LOADPATH = -Q rocq '' -R kernel PTSrk
GOALS = rocq/FiniteReflection/Use.vo
SOURCES := $(shell find kernel rocq -type f -name '*.v')

.PHONY: all check

all: $(GOALS)

check: all
	$(ROCQ) check -bytecode-compiler yes -o $(LOADPATH) FiniteReflection.Use

.rocq-deps: Makefile $(SOURCES)
	$(ROCQ) dep -w +module-not-found $(LOADPATH) kernel rocq > $@.tmp
	mv $@.tmp $@

include .rocq-deps

%.vo: %.v
	$(ROCQ) compile -q $(LOADPATH) $<
