CC      ?= cc
CFLAGS  := -O3 -std=c11 -Wall -Wextra -Werror -pthread -DIXCC_NAT_CELLS
OUT_DIR ?= /tmp/ixck-cached-final-out

SRCS := ixck_cached_final_harness.c ixe_loader.c

.PHONY: all mock-driver driver test-mock clean

all: mock-driver

$(OUT_DIR):
	mkdir -p $(OUT_DIR)

# Link against a real certified `ixcc compile --nat-cells` object (`OBJ=...`):
#   make driver OBJ=/path/to/ixck_cached_final.o
driver: $(OUT_DIR)
	@test -n "$(OBJ)" || { echo "usage: make driver OBJ=/path/to/ixck_cached_final.o" >&2; exit 2; }
	$(CC) $(CFLAGS) $(SRCS) "$(OBJ)" -o "$(OUT_DIR)/ixck_cached_final_driver"

# Build the mock-ABI driver for harness, immortalizer, mprotect, and .ixe loader tests.
mock-driver: $(OUT_DIR)
	$(CC) $(CFLAGS) $(SRCS) mock_cached_final_abi.c -o "$(OUT_DIR)/ixck_cached_final_mock"

test-mock: mock-driver
	"$(OUT_DIR)/ixck_cached_final_mock" --selftest 0
	"$(OUT_DIR)/ixck_cached_final_mock" --selftest 1
	"$(OUT_DIR)/ixck_cached_final_mock" --verify-mprotect -t 8 --reps 100
	"$(OUT_DIR)/ixck_cached_final_mock" --bench-selftest 1000 -t 4

clean:
	rm -rf "$(OUT_DIR)"
