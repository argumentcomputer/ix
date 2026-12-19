# Reproducible, fail-closed build and self-certification Makefile for `ixck-native`
# (IxCC `--nat-cells` compiled `Native` + C11/pthread `mprotect(PROT_READ)` runner).
#
# Zero Python dependencies; zero untracked `.json` sidecars; all build outputs stay
# under `$(OUT_DIR)` (default `/tmp/ixck-native-out`) so the git tree stays clean.
#
# Usage:
#   # Full certified compile -> check-cert -> link -> verify:
#   make ixck-native CLOSURE_IXE=/path/to/native_7roots.ixe IXCC=/path/to/ixcc
#   make verify-native
#
#   # Link a pre-compiled certified object (enforces check-cert before linking):
#   make link-certified OBJ=/path/to/ixck_native.o \
#        CERT=/path/to/ixck_native.cert \
#        CLOSURE_IXE=/path/to/native_7roots.ixe IXCC=/path/to/ixcc
#
#   # Mock-ABI build & self-test (no IxCC object required):
#   make test-mock

.DELETE_ON_ERROR:

CC                 ?= cc
CFLAGS             := -O2 -std=c11 -Wall -Wextra -Werror -pthread -DIXCC_NAT_CELLS
OUT_DIR            ?= /tmp/ixck-native-out
IXCC               ?= ../../IxCC/.lake/build/bin/ixcc
IXCC_FLAGS         ?=
IXCC_COMPILE_FLAGS ?=
CLOSURE_IXE        ?=
OBJ                ?= $(OUT_DIR)/ixck_native.o
CERT               ?= $(OUT_DIR)/ixck_native.cert
WORKERS            ?= 8

ROOT_FLAGS := \
	--root native_env_empty \
	--root native_env_add_batch \
	--root native_check_batch \
	--root native_self_test \
	--root native_worker_cache_empty \
	--root native_check_batch_cached \
	--root native_env_task_count

SRCS := ixck_native_harness.c ixe_loader.c
HDRS := ixe_loader.h

.PHONY: all ixck-native link-certified verify-native mock-driver test-mock clean

all: mock-driver

$(OUT_DIR):
	mkdir -p "$(OUT_DIR)"

# Step 1: Compile the 7-root Native closure with `--nat-cells --replay-only --emit-cert`.
$(OUT_DIR)/ixck_native.o: $(OUT_DIR)
	@test -n "$(CLOSURE_IXE)" || { echo "error: set CLOSURE_IXE=/path/to/native_7roots.ixe" >&2; exit 2; }
	@test -x "$(IXCC)" || { echo "error: ixcc binary not executable at $(IXCC)" >&2; exit 2; }
	"$(IXCC)" compile "$(CLOSURE_IXE)" $(ROOT_FLAGS) \
		--nat-cells --replay-only $(IXCC_FLAGS) $(IXCC_COMPILE_FLAGS) \
		--emit-cert "$(OUT_DIR)/ixck_native.cert" \
		-o "$@"

# Step 2 (fail-closed): Independently verify the emitted `.cert` and confirm byte-equality
# between the compiled `.o` and the certificate-replayed object before linking.
$(OUT_DIR)/.cert-verified: $(OUT_DIR)/ixck_native.o
	@test -n "$(CLOSURE_IXE)" || { echo "error: set CLOSURE_IXE=/path/to/native_7roots.ixe" >&2; exit 2; }
	@test -x "$(IXCC)" || { echo "error: ixcc binary not executable at $(IXCC)" >&2; exit 2; }
	@test -f "$(OUT_DIR)/ixck_native.cert" || { echo "error: missing cert $(OUT_DIR)/ixck_native.cert" >&2; exit 2; }
	rm -f "$(OUT_DIR)/ixck_native.verified.o"
	"$(IXCC)" check-cert "$(CLOSURE_IXE)" $(ROOT_FLAGS) \
		--nat-cells $(IXCC_FLAGS) \
		--cert "$(OUT_DIR)/ixck_native.cert" \
		-o "$(OUT_DIR)/ixck_native.verified.o"
	cmp -s "$(OUT_DIR)/ixck_native.o" "$(OUT_DIR)/ixck_native.verified.o" || { \
		rm -f "$(OUT_DIR)/ixck_native.verified.o"; \
		echo "error: compiled .o does not match check-cert replayed object" >&2; \
		exit 1; \
	}
	rm -f "$(OUT_DIR)/ixck_native.verified.o"
	touch "$@"

# Step 3: Link certified `ixck-native` ONLY after `.cert-verified` succeeds.
$(OUT_DIR)/ixck-native: $(OUT_DIR)/.cert-verified $(SRCS) $(HDRS)
	$(CC) $(CFLAGS) $(SRCS) "$(OUT_DIR)/ixck_native.o" -o "$@"

ixck-native: $(OUT_DIR)/ixck-native

# Fail-closed link for an already-compiled `(OBJ, CERT, CLOSURE_IXE)` triple:
# replays `CERT` via `check-cert -o`, enforces byte-for-byte identity against `OBJ`,
# and refuses to link if either verification or `cmp` fails.
link-certified: $(OUT_DIR) $(SRCS) $(HDRS)
	@test -n "$(CLOSURE_IXE)" || { echo "error: set CLOSURE_IXE=/path/to/native_7roots.ixe" >&2; exit 2; }
	@test -f "$(OBJ)" || { echo "error: object not found at $(OBJ)" >&2; exit 2; }
	@test -f "$(CERT)" || { echo "error: cert not found at $(CERT)" >&2; exit 2; }
	@test -x "$(IXCC)" || { echo "error: ixcc binary not executable at $(IXCC)" >&2; exit 2; }
	rm -f "$(OUT_DIR)/ixck_native.verified.o" "$(OUT_DIR)/ixck-native"
	"$(IXCC)" check-cert "$(CLOSURE_IXE)" $(ROOT_FLAGS) \
		--nat-cells $(IXCC_FLAGS) \
		--cert "$(CERT)" \
		-o "$(OUT_DIR)/ixck_native.verified.o"
	cmp -s "$(OBJ)" "$(OUT_DIR)/ixck_native.verified.o" || { \
		rm -f "$(OUT_DIR)/ixck_native.verified.o"; \
		echo "error: $(OBJ) does not match check-cert replayed object" >&2; \
		exit 1; \
	}
	rm -f "$(OUT_DIR)/ixck_native.verified.o"
	$(CC) $(CFLAGS) $(SRCS) "$(OBJ)" -o "$(OUT_DIR)/ixck-native"

# Run self-tests (0, 1, 2) and hardware `mprotect(PROT_READ)` positive + negative controls.
verify-native:
	@test -x "$(OUT_DIR)/ixck-native" || { echo "error: build $(OUT_DIR)/ixck-native first" >&2; exit 2; }
	"$(OUT_DIR)/ixck-native" --selftest 0
	"$(OUT_DIR)/ixck-native" --selftest 1
	"$(OUT_DIR)/ixck-native" --selftest 2
	"$(OUT_DIR)/ixck-native" --verify-mprotect -t "$(WORKERS)" --reps 100

# Mock-ABI driver for fast local/CI harness, immortalizer, mprotect, and .ixe tests.
mock-driver: $(OUT_DIR) $(SRCS) $(HDRS) mock_native_abi.c
	$(CC) $(CFLAGS) $(SRCS) mock_native_abi.c -o "$(OUT_DIR)/ixck-native-mock"

test-mock: mock-driver
	"$(OUT_DIR)/ixck-native-mock" --selftest 0
	"$(OUT_DIR)/ixck-native-mock" --selftest 1
	"$(OUT_DIR)/ixck-native-mock" --selftest 2
	"$(OUT_DIR)/ixck-native-mock" --verify-mprotect -t "$(WORKERS)" --reps 100
	"$(OUT_DIR)/ixck-native-mock" --verify-mprotect -t "$(WORKERS)" --reps 100 --packed-w32
	"$(OUT_DIR)/ixck-native-mock" --bench-selftest 1000 -t 4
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
	"$(OUT_DIR)/ixck-native-mock" --batch-manifest "$(OUT_DIR)/mock.manifest" -t 1 --quiet
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_ok.cfk1" -t 2 --stats
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_legacy16.cfk1" -t 1 --quiet; test $$? -eq 1
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_ok.cfk1" --max-chunks 1 -t 1 --quiet; test $$? -eq 4

clean:
	rm -rf "$(OUT_DIR)"
