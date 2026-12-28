// filter_wrong_skip.c: the filtering design with a step that reads nothing.
// VeriFast rejects it: at the return of step, the pass is not complete
// (Function.filter_pass_complete).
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
}
