// filter_wrong_twice.c: the filtering design with two reads of the sensor in
// one pass. VeriFast rejects it: the precondition of read_sensor needs that
// this pass has no call of it before (Function.pass_short).
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv(bool seen, bool low, bool readSensor, bool readRadar, bool cut, bool calledSensor, bool calledRadar, bool calledCutoff;) = true;

void init(void)
    //@ requires st(false, false, true, true, false, false, false, false) &*& module(filter, true);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut, ?calledSensor, ?calledRadar, ?calledCutoff) &*& inv(seen, low, readSensor, readRadar, cut, calledSensor, calledRadar, calledCutoff) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
{
    //@ open_module();
}

void step(void)
    //@ requires inv(?seen0, ?low0, ?readSensor0, ?readRadar0, ?cut0, ?calledSensor0, ?calledRadar0, ?calledCutoff0) &*& st(false, false, false, false, false, false, false, false);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut, ?calledSensor, ?calledRadar, ?calledCutoff) &*& inv(seen, low, readSensor, readRadar, cut, calledSensor, calledRadar, calledCutoff) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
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
