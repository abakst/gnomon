// filter_wrong_start.c: the filtering design with a wrong first ghost. The
// contract of init says that the two readings are true at the start.
// VeriFast rejects it: the contract is not the contract of init in
// gen_filter.h, which has the first ghost of the statements.
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv(bool seen, bool low, bool readSensor, bool readRadar, bool cut;) = true;

void init(void)
    //@ requires st(true, true, true, true, false) &*& pass(false, false, false) &*& module(filter, true);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut) &*& pass(_, _, _) &*& inv(seen, low, readSensor, readRadar, cut) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
{
    //@ open_module();
    engine_cutoff();
}

void step(void)
    //@ requires inv(?seen0, ?low0, ?readSensor0, ?readRadar0, ?cut0) &*& st(false, false, false, false, false) &*& pass(false, false, false);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut) &*& pass(_, _, _) &*& inv(seen, low, readSensor, readRadar, cut) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
{
    bool touchdown = read_sensor();
    bool enabled = below_40m();
    if (touchdown && enabled) {
        engine_cutoff();
    }
}
