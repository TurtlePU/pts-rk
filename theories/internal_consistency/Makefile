ROCQ ?= rocq
LOADPATH = -Q rocq '' -R kernel PTSrk
CONSTRUCTIVE = DirectConstructiveWindow.DirectStatement
PAPER_OBJECTS := $(patsubst %.v,%.vo,$(shell awk '!/^\#/ {print $$2}' checks/paper-sources.tsv))
PAPER_MODULES := $(shell awk '!/^\#/ {print $$3}' checks/paper-sources.tsv)
SOURCES := $(shell find kernel rocq -type f -name '*.v')

.PHONY: all constructive paper check check-constructive check-paper

all: constructive paper
constructive: rocq/DirectConstructiveWindow/DirectStatement.vo
paper: $(PAPER_OBJECTS)

check: check-constructive check-paper

check-constructive: constructive
	$(ROCQ) check -bytecode-compiler yes -o $(LOADPATH) $(CONSTRUCTIVE)

check-paper: paper
	$(ROCQ) check -bytecode-compiler yes -o $(LOADPATH) $(PAPER_MODULES)

.rocq-deps: Makefile $(SOURCES)
	$(ROCQ) dep -w +module-not-found $(LOADPATH) kernel rocq > $@.tmp
	mv $@.tmp $@

include .rocq-deps

%.vo: %.v
	$(ROCQ) compile -q $(LOADPATH) $<
