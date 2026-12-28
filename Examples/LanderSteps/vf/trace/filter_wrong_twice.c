// filter_wrong_twice.c: the filtering design with two reads of the sensor in
// one pass. VeriFast rejects it at the return of step: the second call of
// read_sensor has no guard (Function.pass_short).
#include "gen_filter.h"

// The program has no variable from one pass to the next.
//@ predicate inv(state g;) = true;

void init(void)
    //@ requires trace(nil) &*& module(filter, true);
    //@ ensures trace(?es) &*& calls_ok(first(), es) == true &*& complete_init(run(first(), es)) == true &*& inv(run(first(), es));
    //@ terminates;
{
    //@ open_module();
}

void step(void)
    //@ requires inv(?g0) &*& trace(nil);
    //@ ensures trace(?es) &*& calls_ok(enter_step(g0), es) == true &*& complete_step(run(enter_step(g0), es)) == true &*& inv(run(enter_step(g0), es));
    //@ terminates;
{
    bool touchdown = read_sensor();
    if (!touchdown) {
        touchdown = read_sensor();
    }
    bool enabled = below_40m();
    if (touchdown && enabled) {
        engine_cutoff();
    }
}
