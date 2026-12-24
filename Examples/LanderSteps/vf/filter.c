// filter.c: the filtering design. The software reads the sensor and the
// radar in each pass, and it uses the readings of this pass only.
//
// A person wrote the contract of flight_software and the loop invariant.
// VeriFast checks the contract against the type `entry` of gen_filter.h.
#include "gen_filter.h"

void flight_software(void) //@ : entry
    //@ requires st(false, false, true, true, false) &*& pass(false, false, false);
    //@ ensures false;
{
    for (;;)
        //@ invariant st(?s, ?l, true, true, ?c) &*& pass(_, _, _) &*& (!(s && l) || c);
    {
        wait_period();
        bool touchdown = read_sensor();
        bool enabled = below_40m();
        if (touchdown && enabled) {
            engine_cutoff();
        }
    }
}
