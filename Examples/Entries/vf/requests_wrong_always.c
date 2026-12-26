// requests_wrong_always.c: service acts in each call. VeriFast rejects it:
// actuate needs an open request.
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
    if (pending < 3) {
        pending++;
    }
    //@ assert st(?c, ?d);
    //@ close inv(c, d);
}

void service(void)
    //@ requires inv(?count0, ?due0) &*& st(count0, (0 < count0));
    //@ ensures st(?count, ?due) &*& inv(count, due) &*& !due;
{
    //@ open inv(_, _);
    actuate();
    if (pending > 0) {
        pending--;
    }
    //@ assert st(?c, ?d);
    //@ close inv(c, d);
}
