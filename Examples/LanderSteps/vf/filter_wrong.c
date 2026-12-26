// filter_wrong.c: the filtering design without the altitude check. VeriFast
// rejects it: the precondition of engine_cutoff needs `low`.
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv(bool seen, bool low, bool readSensor, bool readRadar, bool cut;) = true;

void init(void)
    //@ requires st(false, false, true, true, false) &*& pass(false, false, false) &*& module(filter, true);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut) &*& pass(_, _, _) &*& inv(seen, low, readSensor, readRadar, cut) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
{
    //@ open_module();
}

void step(void)
    //@ requires inv(?seen0, ?low0, ?readSensor0, ?readRadar0, ?cut0) &*& st(false, false, false, false, false) &*& pass(false, false, false);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut) &*& pass(_, _, _) &*& inv(seen, low, readSensor, readRadar, cut) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
{
    bool touchdown = read_sensor();
    bool enabled = below_40m();
    if (touchdown) {
        engine_cutoff();
    }
}
