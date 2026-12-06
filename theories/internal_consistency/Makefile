ROCQ ?= rocq
LOADPATH = -Q rocq '' -R kernel PTSrk
CONSTRUCTIVE = DirectConstructiveWindow.DirectStatement
ARCHIVED = FiniteReflection.Use
PAPER_OBJECTS := $(patsubst %.v,%.vo,$(shell awk '!/^\#/ {print $$2}' checks/paper-sources.tsv))
PAPER_MODULES := $(shell awk '!/^\#/ {print $$3}' checks/paper-sources.tsv)
SOURCES := $(shell find kernel rocq -type f -name '*.v')

.PHONY: all constructive archived paper check check-constructive check-archived check-paper

all: constructive archived
constructive: rocq/DirectConstructiveWindow/DirectStatement.vo
archived: rocq/FiniteReflection/Use.vo
paper: $(PAPER_OBJECTS)

check: all
	$(ROCQ) check -bytecode-compiler yes -o $(LOADPATH) $(CONSTRUCTIVE) $(ARCHIVED)

check-constructive: constructive
	$(ROCQ) check -bytecode-compiler yes -o $(LOADPATH) $(CONSTRUCTIVE)

check-archived: archived
	$(ROCQ) check -bytecode-compiler yes -o $(LOADPATH) $(ARCHIVED)

check-paper: paper
	$(ROCQ) check -bytecode-compiler yes -o $(LOADPATH) $(PAPER_MODULES)

.rocq-deps: Makefile $(SOURCES)
	$(ROCQ) dep -w +module-not-found $(LOADPATH) kernel rocq > $@.tmp
	mv $@.tmp $@

include .rocq-deps

%.vo: %.v
	$(ROCQ) compile -q $(LOADPATH) $<
