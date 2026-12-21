.PHONY: all lean audit test replay fresh check-repo

all: check-repo audit test replay

lean:
	lake --wfail build

audit: lean
	lake env lean -DwarningAsError=true Audit.lean

test:
	python3 scripts/check.py

replay: lean
	lake env leanchecker --verbose Sleep

fresh: lean
	lake env leanchecker --fresh --verbose Sleep

check-repo:
	python3 scripts/check_repo.py
