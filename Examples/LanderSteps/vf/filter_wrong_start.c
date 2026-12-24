// filter_wrong_start.c: the filtering design with a wrong first ghost. The
// contract says that the two readings are true at the start. VeriFast
// rejects it: the contract is not the contract of the type `entry` of
// gen_filter.h, which has the first ghost of the statements.
#include "gen_filter.h"

void flight_software(void) //@ : entry
    //@ requires st(true, true, true, true, false) &*& pass(false, false, false);
    //@ ensures false;
{
    engine_cutoff();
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
