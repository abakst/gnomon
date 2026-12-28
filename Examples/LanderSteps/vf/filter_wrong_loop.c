// filter_wrong_loop.c: a step that calls engine_cutoff with no reading and
// then does not return. No postcondition is checked for it. VeriFast rejects
// it: step must terminate.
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
    engine_cutoff();
    while (true)
        //@ invariant true;
    {
    }
}
