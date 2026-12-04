#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "macros.h"
#include "params.h"
#include "print.h"
#include "randombytes.h"
#include "xmss.h"

#ifndef IMPL
#error IMPL not defined
#endif

#ifndef TESTS
#define TESTS 100
#endif

#ifndef MSG_LEN
#define MSG_LEN 1024
#endif

extern int xmssmt_sign_open_jazz(uint8_t *m, size_t *mlen, const uint8_t *sm, size_t smlen,
                                 const uint8_t *pk);

////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////

static int starts_with(const char *str, const char *prefix) {
    if (!str || !prefix) {
        return -1;
    }

    return strncmp(str, prefix, strlen(prefix)) == 0;
}

////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////

void test_xmssmt_sign_open(void) {
    bool verbose = true;

    xmss_params p;
    uint32_t oid;

    if (xmssmt_str_to_oid(&oid, xstr(IMPL)) == -1) {
        fprintf(stderr, "Failed to generate oid from impl name\n");
        exit(-1);
    }

    if (xmssmt_parse_oid(&p, oid) == -1) {
        fprintf(stderr, "Failed to generate params from oid\n");
        exit(-1);
    }

    uint8_t m[MSG_LEN];

    // sign_open uses its output buffer as scratch space: it copies the message to
    // mout + sig_bytes and prepends the hash prefix to it, so the buffer needs to hold
    // sig_bytes + MSG_LEN bytes and not just MSG_LEN
    uint8_t mout_ref[p.sig_bytes + MSG_LEN];
    uint8_t mout_jasmin[p.sig_bytes + MSG_LEN];

    uint8_t pk[XMSS_OID_LEN + p.pk_bytes];
    uint8_t sk[XMSS_OID_LEN + p.sk_bytes];
    uint8_t sm[p.sig_bytes + MSG_LEN];
    size_t smlen;
    size_t _mlen_ref, _mlen_jasmin;
    int res_ref, res_jasmin;

    for (int i = 0; i < TESTS; i++) {
        if (verbose) {
            printf("[xmssmt sign open] Test %d/%d (msg len = %d)\n", i + 1, TESTS, MSG_LEN);
        }

        randombytes(m, MSG_LEN);  // Generate a random message

        // First we need to generate a keypair and a valid signature
        xmssmt_keypair(pk, sk, oid);
        xmssmt_sign(sk, sm, (unsigned long long *)&smlen, m, MSG_LEN);

        res_ref = xmssmt_sign_open(mout_ref, (unsigned long long *)&_mlen_ref, sm, smlen, pk);
        res_jasmin = xmssmt_sign_open_jazz(mout_jasmin, &_mlen_jasmin, sm, smlen, pk);

        assert(_mlen_ref == MSG_LEN);
        assert(_mlen_jasmin == MSG_LEN);
        assert(_mlen_jasmin == _mlen_ref);
        assert(res_ref == 0);
        assert(res_jasmin == 0);
        assert(res_jasmin == res_ref);
        assert(memcmp(mout_ref, m, MSG_LEN) == 0);
        assert(memcmp(mout_jasmin, m, MSG_LEN) == 0);
    }
}

////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////

int main(void) {
    bool verbose = true;

    if (starts_with(xstr(IMPL), "XMSSMT")) {
        test_xmssmt_sign_open();
    } else {
        fprintf(stderr, "Not implemented for single tree version");
        return EXIT_FAILURE;
    }

    return EXIT_SUCCESS;
}
