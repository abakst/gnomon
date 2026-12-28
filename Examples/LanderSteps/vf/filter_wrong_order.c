// filter_wrong_order.c: a step that calls engine_cutoff before the two
// reads. VeriFast rejects it at the return of step: the call has no guard,
// for the events before it.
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
    bool touchdown = read_sensor();
    bool enabled = below_40m();
    if (false) {
        engine_cutoff();
    }
}
