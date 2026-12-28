// filter_wrong_start.c: the filtering design with a wrong first ghost. The
// contract of init says that the two readings are true at the start.
// VeriFast rejects it: the contract is not the contract of init in
// gen_filter.h, which has the first ghost of the statements.
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv(bool sawContact, bool sawLow, bool readSensor, bool readRadar, bool cutThisPass, bool calledSensor, bool calledRadar;) = true;

void init(void)
    //@ requires st(true, true, true, true, false, false, false) &*& module(filter, true);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass, ?calledSensor, ?calledRadar) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass, calledSensor, calledRadar) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
{
    //@ open_module();
    engine_cutoff();
}

void step(void)
    //@ requires inv(?sawContact0, ?sawLow0, ?readSensor0, ?readRadar0, ?cutThisPass0, ?calledSensor0, ?calledRadar0) &*& st(false, false, false, false, false, false, false);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass, ?calledSensor, ?calledRadar) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass, calledSensor, calledRadar) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
{
    bool touchdown = read_sensor();
    bool enabled = below_40m();
    if (touchdown && enabled) {
        engine_cutoff();
    }
}
