// latch.c: the latching design, as it flew. The software keeps a report of
// the sensor from one pass to the next.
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
        if (indicator && enabled) {
            engine_cutoff();
        }
    }
}
