// filter_wrong_twice.c: the filtering design with two reads of the sensor
// in one pass. VeriFast rejects it: the precondition of read_sensor needs
// that this pass has no call of read_sensor before (Function.pass_short).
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
        if (!touchdown) {
            touchdown = read_sensor();
        }
        bool enabled = below_40m();
        if (touchdown && enabled) {
            engine_cutoff();
        }
    }
}
