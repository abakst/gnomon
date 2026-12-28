// latch_wrong.c: the latching design without the altitude check. VeriFast
// rejects it: the precondition of engine_cutoff needs `sawLow`.
#include "gen_latch.h"

// The report of the sensor, from one pass to the next.
static bool indicator;

// The variable has the value of the ghost field `sawContact`.
//@ predicate inv(bool sawContact, bool sawLow, bool readSensor, bool readRadar, bool cutThisPass, bool calledSensor, bool calledRadar;) = indicator |-> sawContact;

void init(void)
    //@ requires st(false, false, true, true, false, false, false) &*& module(latch, true);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass, ?calledSensor, ?calledRadar) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass, calledSensor, calledRadar) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
{
    //@ open_module();
    indicator = false;
    //@ close inv(false, false, true, true, false, false, false);
}

void step(void)
    //@ requires inv(?sawContact0, ?sawLow0, ?readSensor0, ?readRadar0, ?cutThisPass0, ?calledSensor0, ?calledRadar0) &*& st(sawContact0, sawLow0, false, false, false, false, false);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass, ?calledSensor, ?calledRadar) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass, calledSensor, calledRadar) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
{
    //@ open inv(_, _, _, _, _, _, _);
    if (read_sensor()) {
        indicator = true;
    }
    bool enabled = below_40m();
    if (indicator) {
        engine_cutoff();
    }
    //@ assert st(?s, ?l, ?rs, ?rr, ?c, ?cs, ?cr);
    //@ close inv(s, l, rs, rr, c, cs, cr);
}
