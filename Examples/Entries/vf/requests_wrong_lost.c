// requests_wrong_lost.c: request does not record the request. VeriFast
// rejects it: at the return of request, the invariant is false.
#include "gen_requests.h"

// The number of the requests that the program has not served.
static int pending;

// The variable has the value of the ghost field `count`.
//@ predicate inv(int count, bool due;) = pending |-> count &*& 0 <= count &*& count <= 3;

void init(void)
    //@ requires st(0, false) &*& module(requests, true);
    //@ ensures st(?count, ?due) &*& inv(count, due);
{
    //@ open_module();
    pending = 0;
    //@ close inv(0, false);
}

void request(void)
    //@ requires inv(?count0, ?due0) &*& st(((count0 < 3) ? (count0 + 1) : count0), due0);
    //@ ensures st(?count, ?due) &*& inv(count, due);
{
    //@ open inv(_, _);

    //@ assert st(?c, ?d);
    //@ close inv(c, d);
}

void service(void)
    //@ requires inv(?count0, ?due0) &*& st(count0, (0 < count0));
    //@ ensures st(?count, ?due) &*& inv(count, due) &*& !due;
{
    //@ open inv(_, _);
    if (pending > 0) {
        actuate();
        pending--;
    }
    //@ assert st(?c, ?d);
    //@ close inv(c, d);
}
