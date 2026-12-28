// latch.c: the latching design, as it flew. The software keeps a report of
// the sensor from one pass to the next.
//
// A person wrote this file: the code, a copy of the contract of each entry
// function, the definition of the invariant, and the ghost commands.
// VeriFast compares each contract with gen_latch.h.
#include "gen_latch.h"

// The report of the sensor, from one pass to the next.
static bool indicator;

// The variable has the value of the property `sawContact`.
//@ predicate inv(bool sawContact, bool sawLow;) = indicator |-> sawContact;

void init(void)
    //@ requires trace(nil) &*& module(latch, true);
    //@ ensures trace(?es) &*& calls_ok(false, false, es) == true &*& (readSensor(true, es) && (readRadar(true, es) && (!(sawContact(false, es) && sawLow(false, es)) || cutThisPass(false, es)))) &*& inv(sawContact(false, es), sawLow(false, es));
    //@ terminates;
{
    //@ open_module();
    indicator = false;
    //@ close inv(false, false);
}

void step(void)
    //@ requires inv(?sawContact0, ?sawLow0) &*& trace(nil);
    //@ ensures trace(?es) &*& calls_ok(sawContact0, sawLow0, es) == true &*& (readSensor(false, es) && (readRadar(false, es) && (!(sawContact(sawContact0, es) && sawLow(sawLow0, es)) || cutThisPass(false, es)))) &*& inv(sawContact(sawContact0, es), sawLow(sawLow0, es));
    //@ terminates;
{
    //@ open inv(sawContact0, sawLow0);
    if (read_sensor()) {
        indicator = true;
    }
    bool enabled = below_40m();
    if (indicator && enabled) {
        engine_cutoff();
    }
    //@ assert trace(?events);
    //@ close inv(sawContact(sawContact0, events), sawLow(sawLow0, events));
}
