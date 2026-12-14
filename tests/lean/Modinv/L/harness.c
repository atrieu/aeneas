/* The harness of an L program compiled to x86-64 by con-agua (`e2e-l asm PROG main OUT.s`): it
   maps the region the entry stub requires (2^36 bytes, reserved lazily), calls the entry
   `ca_start` once with no input, and prints its verdict: `ok R` when the program returns the
   word R (rdx = 0), `exhausted` (rdx = 1: fuel, stack or arena), `abort C` (rdx = 2). x86-64
   Linux only (the System V ABI of `ca_start`); see run.sh. */
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>

typedef struct { uint64_t rax, rdx; } ca_res;
extern ca_res ca_start(const uint8_t *in, uint64_t in_len, const uint8_t *pins, uint64_t pins_len,
                       void *base, uint64_t base_len);

int main(void) {
  const uint64_t len = UINT64_C(1) << 36;
  void *region = mmap(0, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (region == MAP_FAILED) { perror("mmap"); return 3; }
  static const uint8_t none[1] = {0};
  ca_res r = ca_start(none, 0, none, 0, region, len);
  if (r.rdx == 0) printf("ok %llu\n", (unsigned long long)r.rax);
  else if (r.rdx == 1) printf("exhausted\n");
  else printf("abort %llu\n", (unsigned long long)r.rax);
  return r.rdx == 0 ? 0 : 1;
}
