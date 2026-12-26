// filter_wrong_skip.c: the filtering design with a step that reads nothing.
// VeriFast rejects it: at the return of step, the pass is not complete
// (Function.filter_pass_complete).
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
}
