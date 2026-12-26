// gen_requests.h: the contracts of the entry functions and of the driver
// functions, for the example with two entry functions
// (Examples/Entries.lean).
// Generated. Do not edit.
#ifndef GEN_REQUESTS_H
#define GEN_REQUESTS_H

#include <stdbool.h>

// The ghost: the state of the automaton.
//@ predicate st(bool requested);

// The invariant of the variables of the program, for a value of the ghost.
// The C file has its definition.
//@ predicate inv(bool requested;);

// A driver function. At the call: a request is open.
void actuate(void);
    //@ requires st(?requested) &*& requested;
    //@ ensures st(false);

// The platform calls init one time, with the first ghost and the global
// variables of the program.
void init(void);
    //@ requires st(false) &*& module(requests, true);
    //@ ensures st(?requested) &*& inv(requested);

// An entry function. The platform calls it after the return of the entry
// function before: the caller establishes the precondition.
void request(void);
    //@ requires inv(?requested0) &*& st(true);
    //@ ensures st(?requested) &*& inv(requested);

// An entry function. The platform calls it after the return of the entry
// function before: the caller establishes the precondition. At the return: no request is open.
void service(void);
    //@ requires inv(?requested0) &*& st(requested0);
    //@ ensures st(?requested) &*& inv(requested) &*& !requested;

#endif
