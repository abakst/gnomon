// latch.c: the latching design, as on Mars Polar Lander. A touchdown
// indication is kept from the cycle in which the sensor reports it; below
// 40 m, a kept indication shuts the engines down.
#include "harness.h"

// Set when the sensor has reported contact. (Tool.latch_init: false at the
// first call of step, and only step writes it.)
bool indicated;

void step(void)
    //@ requires cycle(?n, false) &*& indicated |-> seen_before(n);
    //@ ensures cycle(n, latch_cmd(n)) &*& indicated |-> seen_upto(n);
{
    //@ switch (n) { case zero: case succ(m): }
    if (read_sensor()) {
        indicated = true;
    }
    if (below_40m() && indicated) {
        engine_cutoff();
    }
}
