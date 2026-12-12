// filter.c: the filtering design. Only the report of this cycle counts, and
// only below 40 m.
#include "harness.h"

void step(void)
    //@ requires cycle(?n, false);
    //@ ensures cycle(n, filter_cmd(n));
{
    bool touched = read_sensor();
    bool low = below_40m();
    if (touched && low) {
        engine_cutoff();
    }
}
