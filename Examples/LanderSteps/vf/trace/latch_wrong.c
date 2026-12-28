// latch_wrong.c: the latching design without the altitude check. VeriFast
// rejects it at the return of step: the call of engine_cutoff has no guard.
#include "gen_latch.h"

// The report of the sensor, from one pass to the next.
static bool indicator;

// The variable has the value of the ghost field `sawContact`.
//@ predicate inv(state g;) = indicator |-> sawContact(g);

void init(void)
    //@ requires trace(nil) &*& module(latch, true);
    //@ ensures trace(?es) &*& calls_ok(first(), es) == true &*& complete_init(run(first(), es)) == true &*& inv(run(first(), es));
    //@ terminates;
{
    //@ open_module();
    indicator = false;
    //@ close inv(first());
}

void step(void)
    //@ requires inv(?g0) &*& trace(nil);
    //@ ensures trace(?es) &*& calls_ok(enter_step(g0), es) == true &*& complete_step(run(enter_step(g0), es)) == true &*& inv(run(enter_step(g0), es));
    //@ terminates;
{
    //@ open inv(g0);
    if (read_sensor()) {
        indicator = true;
    }
    bool enabled = below_40m();
    if (indicator) {
        engine_cutoff();
    }
    //@ assert trace(?events);
    //@ close inv(run(enter_step(g0), events));
}
