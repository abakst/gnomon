// gen_filter.h: the contracts of the entry functions and of the driver
// functions, for the filter design, from Architecture.presentation
// (Examples/LanderSteps/Gen.lean).
// Generated. Do not edit.
#ifndef GEN_FILTER_H
#define GEN_FILTER_H

#include <stdbool.h>

// The ghost: the state of the machine.
//@ predicate st(bool seen, bool low, bool readSensor, bool readRadar, bool cut, bool calledSensor, bool calledRadar, bool calledCutoff);

// The invariant of the variables of the program, for a value of the ghost.
// The C file has its definition.
//@ predicate inv(bool seen, bool low, bool readSensor, bool readRadar, bool cut, bool calledSensor, bool calledRadar, bool calledCutoff;);

// A driver function. At the call: this pass has no call of read_sensor before.
bool read_sensor(void);
    //@ requires st(?seen, ?low, ?readSensor, ?readRadar, ?cut, ?calledSensor, ?calledRadar, ?calledCutoff) &*& !calledSensor;
    //@ ensures st((seen || result), low, true, readRadar, cut, true, calledRadar, calledCutoff);

// A driver function. At the call: this pass has no call of below_40m before.
bool below_40m(void);
    //@ requires st(?seen, ?low, ?readSensor, ?readRadar, ?cut, ?calledSensor, ?calledRadar, ?calledCutoff) &*& !calledRadar;
    //@ ensures st(seen, result, readSensor, true, cut, calledSensor, true, calledCutoff);

// A driver function. At the call: seen and low, and this pass has no call of engine_cutoff before.
void engine_cutoff(void);
    //@ requires st(?seen, ?low, ?readSensor, ?readRadar, ?cut, ?calledSensor, ?calledRadar, ?calledCutoff) &*& ((seen && low) && !calledCutoff);
    //@ ensures st(seen, low, readSensor, readRadar, true, calledSensor, calledRadar, true);

// The platform calls init one time, with the first ghost and the global
// variables of the program. At the return: the pass is complete.
void init(void);
    //@ requires st(false, false, true, true, false, false, false, false) &*& module(filter, true);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut, ?calledSensor, ?calledRadar, ?calledCutoff) &*& inv(seen, low, readSensor, readRadar, cut, calledSensor, calledRadar, calledCutoff) &*& (readSensor && (readRadar && (!(seen && low) || cut)));

// An entry function. The platform calls it after the return of the entry
// function before: the caller establishes the precondition. At the return: the pass is complete.
void step(void);
    //@ requires inv(?seen0, ?low0, ?readSensor0, ?readRadar0, ?cut0, ?calledSensor0, ?calledRadar0, ?calledCutoff0) &*& st(false, false, false, false, false, false, false, false);
    //@ ensures st(?seen, ?low, ?readSensor, ?readRadar, ?cut, ?calledSensor, ?calledRadar, ?calledCutoff) &*& inv(seen, low, readSensor, readRadar, cut, calledSensor, calledRadar, calledCutoff) &*& (readSensor && (readRadar && (!(seen && low) || cut)));

#endif
