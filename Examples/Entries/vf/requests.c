// requests.c: a program with the entry functions init, request and service.
//
// A person wrote this file: the code, a copy of the contract of each entry
// function, the definition of the invariant, and the ghost commands. VeriFast compares each
// contract with gen_requests.h.
#include "gen_requests.h"

// A request that the program has not served.
static bool pending;

// The variable has the value of the ghost field `requested`.
//@ predicate inv(bool requested;) = pending |-> requested;

void init(void)
    //@ requires st(false) &*& module(requests, true);
    //@ ensures st(?requested) &*& inv(requested);
{
    //@ open_module();
    pending = false;
    //@ close inv(false);
}

void request(void)
    //@ requires inv(?requested0) &*& st(true);
    //@ ensures st(?requested) &*& inv(requested);
{
    //@ open inv(_);
    pending = true;
    //@ close inv(true);
}

void service(void)
    //@ requires inv(?requested0) &*& st(requested0);
    //@ ensures st(?requested) &*& inv(requested) &*& !requested;
{
    //@ open inv(_);
    if (pending) {
        actuate();
        pending = false;
    }
    //@ close inv(false);
}
