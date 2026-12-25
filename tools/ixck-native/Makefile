# Reproducible, fail-closed replay-only staging build Makefile for `ixck-native`
# (IxCC `--nat-cells --replay-only` compiled `Native` + C11/pthread `mprotect(PROT_READ)` runner).
#
# Note: `--nat-cells --replay-only` produces an uncertified replay-only staging `.o` + `.cert`
# (unlike grounded Mode `0x03` executables emitted by `ixcc compile --nat-cells` without
# `--replay-only`). `check-cert --nat-cells` performs replay-only byte-reproduction checks
# (skips grounding, `checkSeedClosure`, `checkCanonicalRelevance`, and NatLib gates).
#
# Zero Python dependencies; zero untracked `.json` sidecars; all build outputs stay
# under `$(OUT_DIR)` (default `/tmp/ixck-native-out`) so the git tree stays clean.
#
# Usage:
#   # Replay-only staging compile -> check-cert byte-replay -> link -> verify:
#   make ixck-native CLOSURE_IXE=/path/to/native_7roots.ixe IXCC=/path/to/ixcc
#   # Override ISA profile if portable x86-64-base is required (default: modern):
#   make ixck-native IXCC_ISA=base CLOSURE_IXE=/path/to/native_7roots.ixe IXCC=/path/to/ixcc
#   make verify-native
#
#   # Link a pre-compiled replay-only staging object (enforces check-cert byte-replay first):
#   make link-replay OBJ=/path/to/ixck_native.o \
#        CERT=/path/to/ixck_native.cert \
#        CLOSURE_IXE=/path/to/native_7roots.ixe IXCC=/path/to/ixcc [IXCC_ISA=modern|base]
#   (alias `link-certified` retained for backwards compatibility)
#
#   # Mock-ABI build & self-test (no IxCC object required):
#   make test-mock

.DELETE_ON_ERROR:

CC                 ?= cc
CFLAGS             := -O2 -std=c11 -Wall -Wextra -Werror -pthread -DIXCC_NAT_CELLS
OUT_DIR            ?= /tmp/ixck-native-out
IXCC               ?= ../../IxCC/.lake/build/bin/ixcc
IXCC_ISA           ?= modern
IXCC_ISA_FLAG      := $(if $(strip $(IXCC_ISA)),--isa $(IXCC_ISA),)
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
INPUT_KEY := closure=$(CLOSURE_IXE)|ixcc=$(IXCC)|isa=$(IXCC_ISA)|flags=$(IXCC_FLAGS)|cflags=$(IXCC_COMPILE_FLAGS)
INPUT_STAMP := $(OUT_DIR)/.inputs-stamp
ifneq ($(strip $(CLOSURE_IXE)),)
ifneq ($(file <$(INPUT_STAMP)),$(INPUT_KEY))
$(shell mkdir -p "$(OUT_DIR)")
$(file >$(INPUT_STAMP),$(INPUT_KEY))
endif
endif

.PHONY: all ixck-native link-replay link-certified verify-native mock-driver test-mock clean

all: mock-driver

$(OUT_DIR):
	mkdir -p "$(OUT_DIR)"

$(INPUT_STAMP): | $(OUT_DIR)
	@printf '%s\n' '$(subst ','\'',$(INPUT_KEY))' > "$@"

# Step 1: Compile the 7-root Native closure with `--nat-cells --replay-only --emit-cert`
# (uncertified replay-only staging object, not a grounded Mode 0x03 certificate).
$(OUT_DIR)/ixck_native.o: $(INPUT_STAMP) $(if $(CLOSURE_IXE),$(CLOSURE_IXE)) $(if $(wildcard $(IXCC)),$(IXCC)) | $(OUT_DIR)
	@test -n "$(CLOSURE_IXE)" || { echo "error: set CLOSURE_IXE=/path/to/native_7roots.ixe" >&2; exit 2; }
	@test -x "$(IXCC)" || { echo "error: ixcc binary not executable at $(IXCC)" >&2; exit 2; }
	"$(IXCC)" compile "$(CLOSURE_IXE)" $(ROOT_FLAGS) \
		--nat-cells --replay-only $(IXCC_ISA_FLAG) $(IXCC_FLAGS) $(IXCC_COMPILE_FLAGS) \
		--emit-cert "$(OUT_DIR)/ixck_native.cert" \
		-o "$@"

# Step 2 (fail-closed): Replay the emitted `.cert` via `check-cert --nat-cells` (replay-only)
# and confirm byte-equality between the compiled `.o` and the replayed object before linking.
$(OUT_DIR)/.cert-verified: $(OUT_DIR)/ixck_native.o $(INPUT_STAMP) $(if $(CLOSURE_IXE),$(CLOSURE_IXE)) $(if $(wildcard $(IXCC)),$(IXCC))
	@test -n "$(CLOSURE_IXE)" || { echo "error: set CLOSURE_IXE=/path/to/native_7roots.ixe" >&2; exit 2; }
	@test -x "$(IXCC)" || { echo "error: ixcc binary not executable at $(IXCC)" >&2; exit 2; }
	@test -f "$(OUT_DIR)/ixck_native.cert" || { echo "error: missing cert $(OUT_DIR)/ixck_native.cert" >&2; exit 2; }
	rm -f "$(OUT_DIR)/ixck_native.verified.o"
	"$(IXCC)" check-cert "$(CLOSURE_IXE)" $(ROOT_FLAGS) \
		--nat-cells $(IXCC_ISA_FLAG) $(IXCC_FLAGS) \
		--cert "$(OUT_DIR)/ixck_native.cert" \
		-o "$(OUT_DIR)/ixck_native.verified.o"
	cmp -s "$(OUT_DIR)/ixck_native.o" "$(OUT_DIR)/ixck_native.verified.o" || { \
		rm -f "$(OUT_DIR)/ixck_native.verified.o"; \
		echo "error: compiled .o does not match check-cert replayed object" >&2; \
		exit 1; \
	}
	rm -f "$(OUT_DIR)/ixck_native.verified.o"
	touch "$@"

# Step 3: Link `ixck-native` ONLY after replay-only `.cert-verified` succeeds.
$(OUT_DIR)/ixck-native: $(OUT_DIR)/.cert-verified $(SRCS) $(HDRS)
	$(CC) $(CFLAGS) $(SRCS) "$(OUT_DIR)/ixck_native.o" -o "$@"

ixck-native: $(OUT_DIR)/ixck-native

# Fail-closed replay-only link for an already-compiled `(OBJ, CERT, CLOSURE_IXE)` triple:
# replays `CERT` via `check-cert --nat-cells -o` (replay-only), enforces byte-for-byte
# identity against `OBJ`, and refuses to link if either verification or `cmp` fails.
link-replay: $(OUT_DIR) $(SRCS) $(HDRS)
	@test -n "$(CLOSURE_IXE)" || { echo "error: set CLOSURE_IXE=/path/to/native_7roots.ixe" >&2; exit 2; }
	@test -f "$(OBJ)" || { echo "error: object not found at $(OBJ)" >&2; exit 2; }
	@test -f "$(CERT)" || { echo "error: cert not found at $(CERT)" >&2; exit 2; }
	@test -x "$(IXCC)" || { echo "error: ixcc binary not executable at $(IXCC)" >&2; exit 2; }
	rm -f "$(OUT_DIR)/ixck_native.verified.o" "$(OUT_DIR)/ixck-native"
	"$(IXCC)" check-cert "$(CLOSURE_IXE)" $(ROOT_FLAGS) \
		--nat-cells $(IXCC_ISA_FLAG) $(IXCC_FLAGS) \
		--cert "$(CERT)" \
		-o "$(OUT_DIR)/ixck_native.verified.o"
	cmp -s "$(OBJ)" "$(OUT_DIR)/ixck_native.verified.o" || { \
		rm -f "$(OUT_DIR)/ixck_native.verified.o"; \
		echo "error: $(OBJ) does not match check-cert replayed object" >&2; \
		exit 1; \
	}
	rm -f "$(OUT_DIR)/ixck_native.verified.o"
	$(CC) $(CFLAGS) $(SRCS) "$(OBJ)" -o "$(OUT_DIR)/ixck-native"

link-certified: link-replay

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
	printf '\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_ok.cfk1"
	printf '\000\000\000\000\000\000\000\000\000\000\000\000\004\000\000\000\006\000\000\000\001\000\000\000' >> "$(OUT_DIR)/mock_ok.cfk1"
	printf 'CFK1\001\000\000\000\001\000\000\000\001\000\000\000\000\000\000\000\001\000\000\000' > "$(OUT_DIR)/mock_bad.cfk1"
	printf '\002\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_bad.cfk1"
	printf '\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_bad.cfk1"
	printf '\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_bad.cfk1"
	printf '\000\000\000\000\000\000\000\000\001\000\000\000\000\000\000\000\000\000\000\000' >> "$(OUT_DIR)/mock_bad.cfk1"
	printf 'CFK1\001\000\000\000\001\000\000\000\001\000\000\000' > "$(OUT_DIR)/mock_legacy16.cfk1"
	printf 'valid\t%s/mock_ok.cfk1\ninvalid\t%s/mock_bad.cfk1\nlegacy16\t%s/mock_legacy16.cfk1\n' "$(OUT_DIR)" "$(OUT_DIR)" "$(OUT_DIR)" > "$(OUT_DIR)/mock.manifest"
	"$(OUT_DIR)/ixck-native-mock" --batch-manifest "$(OUT_DIR)/mock.manifest" -t 1 --quiet
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_ok.cfk1" -t 2 --stats
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_legacy16.cfk1" -t 1 --quiet; test $$? -eq 2
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_ok.cfk1" --max-chunks 1 -t 1 --quiet; test $$? -eq 4
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_ok.cfk1" --fuel abc -t 1 --quiet; test $$? -eq 2
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_ok.cfk1" --workers -1 --quiet; test $$? -eq 2
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_ok.cfk1" --env-region-gib 999999999999 --quiet; test $$? -eq 2
	"$(OUT_DIR)/ixck-native-mock" --selftest 99; test $$? -eq 2
	"$(OUT_DIR)/ixck-native-mock" --ixe-info "$(OUT_DIR)/does_not_exist.ixe"; test $$? -eq 2
	printf 'CFKC\001\000\000\000\320\000\000\000' > "$(OUT_DIR)/mock_trail.cfkc"
	cat "$(OUT_DIR)/mock_ok.cfk1" >> "$(OUT_DIR)/mock_trail.cfkc"
	printf '\000' >> "$(OUT_DIR)/mock_trail.cfkc"
	"$(OUT_DIR)/ixck-native-mock" "$(OUT_DIR)/mock_trail.cfkc" -t 1 --quiet; test $$? -eq 2
	awk 'BEGIN { for (i = 0; i < 9000; i++) printf "a"; print "" }' > "$(OUT_DIR)/mock_long.manifest"
	"$(OUT_DIR)/ixck-native-mock" --batch-manifest "$(OUT_DIR)/mock_long.manifest" -t 1 --quiet; test $$? -eq 2

clean:
	rm -rf "$(OUT_DIR)"
