// filter_wrong.c: the filtering design without the altitude check. VeriFast
// rejects it: the precondition of engine_cutoff needs `sawLow`.
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv(bool sawContact, bool sawLow, bool readSensor, bool readRadar, bool cutThisPass;) = true;

void init(void)
    //@ requires st(false, false, true, true, false) &*& module(filter, true);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
{
    //@ open_module();
}

void step(void)
    //@ requires inv(?sawContact0, ?sawLow0, ?readSensor0, ?readRadar0, ?cutThisPass0) &*& st(false, false, false, false, false);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));
{
    bool touchdown = read_sensor();
    bool enabled = below_40m();
    if (touchdown) {
        engine_cutoff();
    }
}
