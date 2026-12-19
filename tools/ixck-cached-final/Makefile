# Reproducible, fail-closed build and self-certification Makefile for `ixck-x86`
# (IxCC `--nat-cells` compiled `CachedFinal` + C11/pthread `mprotect(PROT_READ)` runner).
#
# Zero Python dependencies; zero untracked `.json` sidecars; all build outputs stay
# under `$(OUT_DIR)` (default `/tmp/ixck-cached-final-out`) so the git tree stays clean.
#
# Usage:
#   # Full certified compile -> check-cert -> link -> verify:
#   make ixck-x86 CLOSURE_IXE=/path/to/cached_final_7roots.ixe IXCC=/path/to/ixcc
#   make verify-x86
#
#   # Link a pre-compiled certified object (enforces check-cert before linking):
#   make link-certified OBJ=/path/to/ixck_cached_final.o \
#        CERT=/path/to/ixck_cached_final.cert \
#        CLOSURE_IXE=/path/to/cached_final_7roots.ixe IXCC=/path/to/ixcc
#
#   # Mock-ABI build & self-test (no IxCC object required):
#   make test-mock

.DELETE_ON_ERROR:

CC                 ?= cc
CFLAGS             := -O2 -std=c11 -Wall -Wextra -Werror -pthread -DIXCC_NAT_CELLS
OUT_DIR            ?= /tmp/ixck-cached-final-out
IXCC               ?= ../../IxCC/.lake/build/bin/ixcc
IXCC_FLAGS         ?=
IXCC_COMPILE_FLAGS ?=
CLOSURE_IXE        ?=
OBJ                ?= $(OUT_DIR)/ixck_cached_final.o
CERT               ?= $(OUT_DIR)/ixck_cached_final.cert
WORKERS            ?= 8

ROOT_FLAGS := \
	--root cached_final_env_empty \
	--root cached_final_env_add_batch \
	--root cached_final_check_batch \
	--root cached_final_selftest \
	--root cached_final_worker_cache_empty \
	--root cached_final_check_batch_cached \
	--root cached_final_env_task_count

SRCS := ixck_cached_final_harness.c ixe_loader.c
HDRS := ixe_loader.h

.PHONY: all ixck-x86 link-certified verify-x86 mock-driver test-mock clean

all: mock-driver

$(OUT_DIR):
	mkdir -p "$(OUT_DIR)"

# Step 1: Compile the 7-root CachedFinal closure with `--nat-cells --replay-only --emit-cert`.
$(OUT_DIR)/ixck_cached_final.o: $(OUT_DIR)
	@test -n "$(CLOSURE_IXE)" || { echo "error: set CLOSURE_IXE=/path/to/cached_final_7roots.ixe" >&2; exit 2; }
	@test -x "$(IXCC)" || { echo "error: ixcc binary not executable at $(IXCC)" >&2; exit 2; }
	"$(IXCC)" compile "$(CLOSURE_IXE)" $(ROOT_FLAGS) \
		--nat-cells --replay-only $(IXCC_FLAGS) $(IXCC_COMPILE_FLAGS) \
		--emit-cert "$(OUT_DIR)/ixck_cached_final.cert" \
		-o "$@"

# Step 2 (fail-closed): Independently verify the emitted `.cert` and confirm byte-equality
# between the compiled `.o` and the certificate-replayed object before linking.
$(OUT_DIR)/.cert-verified: $(OUT_DIR)/ixck_cached_final.o
	@test -n "$(CLOSURE_IXE)" || { echo "error: set CLOSURE_IXE=/path/to/cached_final_7roots.ixe" >&2; exit 2; }
	@test -x "$(IXCC)" || { echo "error: ixcc binary not executable at $(IXCC)" >&2; exit 2; }
	@test -f "$(OUT_DIR)/ixck_cached_final.cert" || { echo "error: missing cert $(OUT_DIR)/ixck_cached_final.cert" >&2; exit 2; }
	rm -f "$(OUT_DIR)/ixck_cached_final.verified.o"
	"$(IXCC)" check-cert "$(CLOSURE_IXE)" $(ROOT_FLAGS) \
		--nat-cells $(IXCC_FLAGS) \
		--cert "$(OUT_DIR)/ixck_cached_final.cert" \
		-o "$(OUT_DIR)/ixck_cached_final.verified.o"
	cmp -s "$(OUT_DIR)/ixck_cached_final.o" "$(OUT_DIR)/ixck_cached_final.verified.o" || { \
		rm -f "$(OUT_DIR)/ixck_cached_final.verified.o"; \
		echo "error: compiled .o does not match check-cert replayed object" >&2; \
		exit 1; \
	}
	rm -f "$(OUT_DIR)/ixck_cached_final.verified.o"
	touch "$@"

# Step 3: Link certified `ixck-x86` ONLY after `.cert-verified` succeeds.
$(OUT_DIR)/ixck-x86: $(OUT_DIR)/.cert-verified $(SRCS) $(HDRS)
	$(CC) $(CFLAGS) $(SRCS) "$(OUT_DIR)/ixck_cached_final.o" -o "$@"

ixck-x86: $(OUT_DIR)/ixck-x86

# Fail-closed link for an already-compiled `(OBJ, CERT, CLOSURE_IXE)` triple:
# replays `CERT` via `check-cert -o`, enforces byte-for-byte identity against `OBJ`,
# and refuses to link if either verification or `cmp` fails.
link-certified: $(OUT_DIR) $(SRCS) $(HDRS)
	@test -n "$(CLOSURE_IXE)" || { echo "error: set CLOSURE_IXE=/path/to/cached_final_7roots.ixe" >&2; exit 2; }
	@test -f "$(OBJ)" || { echo "error: object not found at $(OBJ)" >&2; exit 2; }
	@test -f "$(CERT)" || { echo "error: cert not found at $(CERT)" >&2; exit 2; }
	@test -x "$(IXCC)" || { echo "error: ixcc binary not executable at $(IXCC)" >&2; exit 2; }
	rm -f "$(OUT_DIR)/ixck_cached_final.verified.o" "$(OUT_DIR)/ixck-x86"
	"$(IXCC)" check-cert "$(CLOSURE_IXE)" $(ROOT_FLAGS) \
		--nat-cells $(IXCC_FLAGS) \
		--cert "$(CERT)" \
		-o "$(OUT_DIR)/ixck_cached_final.verified.o"
	cmp -s "$(OBJ)" "$(OUT_DIR)/ixck_cached_final.verified.o" || { \
		rm -f "$(OUT_DIR)/ixck_cached_final.verified.o"; \
		echo "error: $(OBJ) does not match check-cert replayed object" >&2; \
		exit 1; \
	}
	rm -f "$(OUT_DIR)/ixck_cached_final.verified.o"
	$(CC) $(CFLAGS) $(SRCS) "$(OBJ)" -o "$(OUT_DIR)/ixck-x86"

# Run self-tests (0, 1, 2) and hardware `mprotect(PROT_READ)` positive + negative controls.
verify-x86:
	@test -x "$(OUT_DIR)/ixck-x86" || { echo "error: build $(OUT_DIR)/ixck-x86 first" >&2; exit 2; }
	"$(OUT_DIR)/ixck-x86" --selftest 0
	"$(OUT_DIR)/ixck-x86" --selftest 1
	"$(OUT_DIR)/ixck-x86" --selftest 2
	"$(OUT_DIR)/ixck-x86" --verify-mprotect -t "$(WORKERS)" --reps 100

# Mock-ABI driver for fast local/CI harness, immortalizer, mprotect, and .ixe tests.
mock-driver: $(OUT_DIR) $(SRCS) $(HDRS) mock_cached_final_abi.c
	$(CC) $(CFLAGS) $(SRCS) mock_cached_final_abi.c -o "$(OUT_DIR)/ixck-x86-mock"

test-mock: mock-driver
	"$(OUT_DIR)/ixck-x86-mock" --selftest 0
	"$(OUT_DIR)/ixck-x86-mock" --selftest 1
	"$(OUT_DIR)/ixck-x86-mock" --selftest 2
	"$(OUT_DIR)/ixck-x86-mock" --verify-mprotect -t "$(WORKERS)" --reps 100
	"$(OUT_DIR)/ixck-x86-mock" --verify-mprotect -t "$(WORKERS)" --reps 100 --packed-w32
	"$(OUT_DIR)/ixck-x86-mock" --bench-selftest 1000 -t 4
	printf 'CFK1\001\000\000\000\001\000\000\000\001\000\000\000\000\000\000\000\007\000\000\000' > "$(OUT_DIR)/mock_ok.cfk1"
	printf '\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\006\000\000\000\001\000\000\000' >> "$(OUT_DIR)/mock_ok.cfk1"
	printf '\002\000\000\000\000\000\000\000\006\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000\005\000\000\000\001\000\000\000' >> "$(OUT_DIR)/mock_ok.cfk1"
	printf '\001\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\005\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_ok.cfk1"
	printf '\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_ok.cfk1"
	printf '\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\006\000\000\000\001\000\000\000' >> "$(OUT_DIR)/mock_ok.cfk1"
	printf 'CFK1\001\000\000\000\001\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000' > "$(OUT_DIR)/mock_bad.cfk1"
	printf '\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_bad.cfk1"
	printf '\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_bad.cfk1"
	printf '\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_bad.cfk1"
	printf 'CFK1\001\000\000\000\001\000\000\000\001\000\000\000' > "$(OUT_DIR)/mock_legacy16.cfk1"
	printf 'valid\t%s/mock_ok.cfk1\ninvalid\t%s/mock_bad.cfk1\nlegacy16\t%s/mock_legacy16.cfk1\n' "$(OUT_DIR)" "$(OUT_DIR)" "$(OUT_DIR)" > "$(OUT_DIR)/mock.manifest"
	"$(OUT_DIR)/ixck-x86-mock" --batch-manifest "$(OUT_DIR)/mock.manifest" -t 1 --quiet
	"$(OUT_DIR)/ixck-x86-mock" "$(OUT_DIR)/mock_ok.cfk1" -t 2 --stats
	"$(OUT_DIR)/ixck-x86-mock" "$(OUT_DIR)/mock_legacy16.cfk1" -t 1 --quiet; test $$? -eq 1
	"$(OUT_DIR)/ixck-x86-mock" "$(OUT_DIR)/mock_ok.cfk1" --max-chunks 1 -t 1 --quiet; test $$? -eq 4

clean:
	rm -rf "$(OUT_DIR)"
