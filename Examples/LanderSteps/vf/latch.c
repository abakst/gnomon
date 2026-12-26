// latch.c: the latching design, as it flew. The software keeps a report of
// the sensor from one pass to the next.
//
// A person wrote this file: the code, a copy of the contract of each entry
// function, the definition of the invariant, and the ghost commands.
// VeriFast compares each contract with gen_latch.h.
#include "gen_latch.h"

// The report of the sensor, from one pass to the next.
static bool indicator;

// The variable has the value of the ghost field `seen`.
//@ predicate inv(bool seen, bool low, bool readSensor, bool readRadar, bool cut;) = indicator |-> seen;

void init(void)
    //@ requires st(false, false, true, true, false) &*& pass(false, false, false) &*& module(latch, true);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut) &*& pass(_, _, _) &*& inv(seen, low, readSensor, readRadar, cut) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
{
    //@ open_module();
    indicator = false;
    //@ close inv(false, false, true, true, false);
}

void step(void)
    //@ requires inv(?seen0, ?low0, ?readSensor0, ?readRadar0, ?cut0) &*& st(seen0, low0, false, false, false) &*& pass(false, false, false);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut) &*& pass(_, _, _) &*& inv(seen, low, readSensor, readRadar, cut) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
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
