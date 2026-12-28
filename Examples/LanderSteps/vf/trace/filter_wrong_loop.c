// filter_wrong_loop.c: a step that calls engine_cutoff with no reading and
// then does not return. No postcondition is checked for it. VeriFast rejects
// it: step must terminate.
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv(state g;) = true;

void init(void)
    //@ requires trace(nil) &*& module(filter, true);
    //@ ensures trace(?es) &*& calls_ok(first(), es) == true &*& complete_init(run(first(), es)) == true &*& inv(run(first(), es));
    //@ terminates;
{
    //@ open_module();
}

void step(void)
    //@ requires inv(?g0) &*& trace(nil);
    //@ ensures trace(?es) &*& calls_ok(enter_step(g0), es) == true &*& complete_step(run(enter_step(g0), es)) == true &*& inv(run(enter_step(g0), es));
    //@ terminates;
{
    engine_cutoff();
    while (true)
        //@ invariant true;
    {
    }
}
