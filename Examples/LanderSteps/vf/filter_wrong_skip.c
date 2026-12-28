// filter_wrong_skip.c: the filtering design with a step that reads nothing.
// VeriFast rejects it: at the return of step, the pass is not complete
// (Function.filter_pass_complete).
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv() = true;

void init(void)
    //@ requires trace(nil) &*& module(filter, true);
    //@ ensures trace(?es) &*& calls_ok(false, false, es) == true &*& (readSensor(true, es) && (readRadar(true, es) && (!(sawContact(false, es) && sawLow(false, es)) || cutThisPass(false, es)))) &*& inv();
    //@ terminates;
{
    //@ open_module();
    //@ close inv();
}

void step(void)
    //@ requires inv() &*& trace(nil);
    //@ ensures trace(?es) &*& calls_ok(false, false, es) == true &*& (readSensor(false, es) && (readRadar(false, es) && (!(sawContact(false, es) && sawLow(false, es)) || cutThisPass(false, es)))) &*& inv();
    //@ terminates;
{
}
