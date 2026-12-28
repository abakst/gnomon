// filter_twice.c: the filtering design with a second read of the sensor in
// a pass. No statement counts the calls of a pass, so VeriFast accepts it.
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
    bool touchdown = read_sensor();
    if (!touchdown) {
        touchdown = read_sensor();
    }
    bool enabled = below_40m();
    if (touchdown && enabled) {
        engine_cutoff();
    }
}
