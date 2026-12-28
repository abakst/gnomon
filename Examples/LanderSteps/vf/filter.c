// filter.c: the filtering design. The software reads the sensor and the
// radar in each pass, and it uses the readings of this pass only.
//
// A person wrote this file: the code, a copy of the contract of each entry
// function, the definition of the invariant, and the ghost commands.
// VeriFast compares each contract with gen_filter.h.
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
    bool enabled = below_40m();
    if (touchdown && enabled) {
        engine_cutoff();
    }
}
