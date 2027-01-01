.PHONY: build axioms selftest proofs lines checks

LAKE ?= lake

build:
	$(LAKE) build

axioms: build
	$(LAKE) exe bashlean-axioms

selftest: build
	$(LAKE) exe bashlean-selftest

proofs:
	python3 tests/checks/check_proofs.py

lines:
	python3 tests/checks/check_lines.py

checks: proofs lines
