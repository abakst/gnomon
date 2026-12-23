// harness.h: the platform, as VeriFast sees it. Written by a person, one time
// for this signature and platform. Its contracts are the readings of
// Tool.harness and Tool.drivers in Examples/Lander/Architecture.lean.
#ifndef HARNESS_H
#define HARNESS_H

#include <stdbool.h>
//@ #include "spec.gh"

// Control cycle n, in which the value of cmd is c so far. (Tool.harness)
//@ predicate cycle(nat n, bool c);

// The touchdown sensor in this cycle. (Tool.drivers)
bool read_sensor(void);
    //@ requires cycle(?n, ?c);
    //@ ensures cycle(n, c) &*& result == sensor_at(n);

// The radar altimeter reports below 40 m in this cycle. (Tool.drivers)
bool below_40m(void);
    //@ requires cycle(?n, ?c);
    //@ ensures cycle(n, c) &*& result == low_at(n);

// Command the shutdown of the descent engines in this cycle.
void engine_cutoff(void);
    //@ requires cycle(?n, _);
    //@ ensures cycle(n, true);

#endif
