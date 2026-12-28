// latch.c: the latching design, as it flew. The software keeps a report of
// the sensor from one pass to the next.
//
// A person wrote this file: the code, a copy of the contract of each entry
// function, the definition of the invariant, and the ghost commands.
// VeriFast compares each contract with gen_latch.h.
#include "gen_latch.h"

// The report of the sensor, from one pass to the next.
static bool indicator;

// The variable has the value of the ghost field `sawContact`.
//@ predicate inv(bool sawContact, bool sawLow, bool readSensor, bool readRadar, bool cutThisPass;) = indicator |-> sawContact;

void init(void)
    //@ requires st(false, false, true, true, false) &*& module(latch, true);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
{
    //@ open_module();
    indicator = false;
    //@ close inv(false, false, true, true, false);
}

void step(void)
    //@ requires inv(?sawContact0, ?sawLow0, ?readSensor0, ?readRadar0, ?cutThisPass0) &*& st(sawContact0, sawLow0, false, false, false);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
{
    //@ open inv(_, _, _, _, _);
    if (read_sensor()) {
        indicator = true;
    }
    bool enabled = below_40m();
    if (indicator && enabled) {
        engine_cutoff();
    }
    //@ assert st(?s, ?l, ?rs, ?rr, ?c);
    //@ close inv(s, l, rs, rr, c);
}
