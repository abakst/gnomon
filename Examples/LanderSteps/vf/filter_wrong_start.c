// filter_wrong_start.c: the filtering design with a call of engine_cutoff in
// init. VeriFast rejects it at the return of init: the pass of init has no
// reading, so the call has no guard.
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv() = true;

void init(void)
    //@ requires trace(nil) &*& module(filter, true);
    //@ ensures trace(?es) &*& calls_ok(false, false, es) == true &*& (readSensor(true, es) && (readRadar(true, es) && (!(sawContact(false, es) && sawLow(false, es)) || cutThisPass(false, es)))) &*& inv();
    //@ terminates;
{
    //@ open_module();
    engine_cutoff();
    //@ close inv();
}

void step(void)
    //@ requires inv() &*& trace(nil);
    //@ ensures trace(?es) &*& calls_ok(false, false, es) == true &*& (readSensor(false, es) && (readRadar(false, es) && (!(sawContact(false, es) && sawLow(false, es)) || cutThisPass(false, es)))) &*& inv();
    //@ terminates;
{
    bool touchdown = read_sensor();
    bool enabled = below_40m();
    if (touchdown && enabled) {
        engine_cutoff();
    }
}
