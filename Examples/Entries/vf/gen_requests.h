// gen_requests.h: the contracts of the entry functions and of the driver
// functions, for the example with two entry functions
// (Examples/Entries.lean).
// Generated. Do not edit.
#ifndef GEN_REQUESTS_H
#define GEN_REQUESTS_H

#include <stdbool.h>

// The ghost: the state of the machine.
//@ predicate st(int count, bool due);

// The invariant of the variables of the program, for a value of the ghost.
// The C file has its definition.
//@ predicate inv(int count, bool due;);

// A driver function. At the call: a request is open.
void actuate(void);
    //@ requires st(?count, ?due) &*& (0 < count);
    //@ ensures st((count - 1), false);

// The platform calls init one time, with the first ghost and the global
// variables of the program.
void init(void);
    //@ requires st(0, false) &*& module(requests, true);
    //@ ensures st(?count, ?due) &*& inv(count, due);

// An entry function. The platform calls it after the return of the entry
// function before: the caller establishes the precondition.
void request(void);
    //@ requires inv(?count0, ?due0) &*& st(((count0 < 3) ? (count0 + 1) : count0), due0);
    //@ ensures st(?count, ?due) &*& inv(count, due);

// An entry function. The platform calls it after the return of the entry
// function before: the caller establishes the precondition. At the return: the call did an action, if a request was open.
void service(void);
    //@ requires inv(?count0, ?due0) &*& st(count0, (0 < count0));
    //@ ensures st(?count, ?due) &*& inv(count, due) &*& !due;

#endif
