// filter_wrong_twice.c: the filtering design with two reads of the sensor in
// one pass. VeriFast rejects it: the precondition of read_sensor needs that
// this pass has no call of it before (Function.pass_short).
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv(bool sawContact, bool sawLow, bool readSensor, bool readRadar, bool cutThisPass, bool calledSensor, bool calledRadar;) = true;

void init(void)
    //@ requires st(false, false, true, true, false, false, false) &*& module(filter, true);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass, ?calledSensor, ?calledRadar) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass, calledSensor, calledRadar) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
{
    //@ open_module();
}

void step(void)
    //@ requires inv(?sawContact0, ?sawLow0, ?readSensor0, ?readRadar0, ?cutThisPass0, ?calledSensor0, ?calledRadar0) &*& st(false, false, false, false, false, false, false);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass, ?calledSensor, ?calledRadar) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass, calledSensor, calledRadar) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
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
