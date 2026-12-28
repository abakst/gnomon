// gen_latch.h: the contracts of the entry functions and of the driver
// functions, for the latch design, from Architecture.presentation
// (Examples/LanderSteps/Gen.lean).
// Generated. Do not edit.
#ifndef GEN_LATCH_H
#define GEN_LATCH_H

#include <stdbool.h>

// The ghost: the state of the machine.
//@ predicate st(bool sawContact, bool sawLow, bool readSensor, bool readRadar, bool cutThisPass);

// The invariant of the variables of the program, for a value of the ghost.
// The C file has its definition.
//@ predicate inv(bool sawContact, bool sawLow, bool readSensor, bool readRadar, bool cutThisPass;);

// A driver function.
bool read_sensor(void);
    //@ requires st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass);
    //@ ensures st((sawContact || result), sawLow, true, readRadar, cutThisPass);

// A driver function.
bool below_40m(void);
    //@ requires st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass);
    //@ ensures st(sawContact, result, readSensor, true, cutThisPass);

// A driver function. At the call: sawContact and sawLow.
void engine_cutoff(void);
    //@ requires st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass) &*& (sawContact && sawLow);
    //@ ensures st(sawContact, sawLow, readSensor, readRadar, true);

// The platform calls init one time, with the first ghost and the global
// variables of the program. At the return: the pass is complete.
void init(void);
    //@ requires st(false, false, true, true, false) &*& module(latch, true);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));

// An entry function. The platform calls it after the return of the entry
// function before: the caller establishes the precondition. At the return: the pass is complete.
void step(void);
    //@ requires inv(?sawContact0, ?sawLow0, ?readSensor0, ?readRadar0, ?cutThisPass0) &*& st(sawContact0, sawLow0, false, false, false);
    //@ ensures st(?sawContact, ?sawLow, ?readSensor, ?readRadar, ?cutThisPass) &*& inv(sawContact, sawLow, readSensor, readRadar, cutThisPass) &*& (readSensor && (readRadar && (!(sawContact && sawLow) || cutThisPass)));

#endif
