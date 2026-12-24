// latch_wrong.c: the latching design without the altitude check. VeriFast
// rejects it: the precondition of engine_cutoff needs `low`.
//
// A person wrote the contract of flight_software and the loop invariant.
// VeriFast checks the contract against the type `entry` of gen_latch.h.
#include "gen_latch.h"

void flight_software(void) //@ : entry
    //@ requires st(false, false, true, true, false) &*& pass(false, false, false);
    //@ ensures false;
{
    bool indicator = false;
    for (;;)
        //@ invariant st(indicator, ?l, true, true, ?c) &*& pass(_, _, _) &*& (!(indicator && l) || c);
    {
        wait_period();
        if (read_sensor()) {
            indicator = true;
        }
        bool enabled = below_40m();
        if (indicator) {
            engine_cutoff();
        }
    }
}
