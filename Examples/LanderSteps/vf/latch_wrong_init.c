// latch_wrong_init.c: the latching design with a wrong first value of the
// variable. VeriFast rejects it: after init, the invariant is false.
#include "gen_latch.h"

// The report of the sensor, from one pass to the next.
static bool indicator;

// The variable has the value of the ghost field `seen`.
//@ predicate inv(bool seen, bool low, bool readSensor, bool readRadar, bool cut, bool calledSensor, bool calledRadar, bool calledCutoff;) = indicator |-> seen;

void init(void)
    //@ requires st(false, false, true, true, false, false, false, false) &*& module(latch, true);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut, ?calledSensor, ?calledRadar, ?calledCutoff) &*& inv(seen, low, readSensor, readRadar, cut, calledSensor, calledRadar, calledCutoff) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
{
    //@ open_module();
    indicator = true;
    //@ close inv(false, false, true, true, false, false, false, false);
}

void step(void)
    //@ requires inv(?seen0, ?low0, ?readSensor0, ?readRadar0, ?cut0, ?calledSensor0, ?calledRadar0, ?calledCutoff0) &*& st(seen0, low0, false, false, false, false, false, false);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut, ?calledSensor, ?calledRadar, ?calledCutoff) &*& inv(seen, low, readSensor, readRadar, cut, calledSensor, calledRadar, calledCutoff) &*& (readSensor && (readRadar && (!(seen && low) || cut)));
{
    //@ open inv(_, _, _, _, _, _, _, _);
    if (read_sensor()) {
        indicator = true;
    }
    bool enabled = below_40m();
    if (indicator && enabled) {
        engine_cutoff();
    }
    //@ assert st(?s, ?l, ?rs, ?rr, ?c, ?cs, ?cr, ?cc);
    //@ close inv(s, l, rs, rr, c, cs, cr, cc);
}
