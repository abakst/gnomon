// requests_wrong_lost.c: request does not record the request. VeriFast
// rejects it: at the return of request, the invariant is false.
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
