// gen_latch.h: the contracts of the entry functions and of the driver
// functions in the trace style, for the latch design, from Architecture.presentation
// (Examples/LanderSteps/Gen.lean).
// Generated. Do not edit.
#ifndef GEN_LATCH_H
#define GEN_LATCH_H

#include <stdbool.h>

/*@
// An event of a pass: the call of a driver function, with its result.
inductive event = read_sensor(bool) | below_40m(bool) | engine_cutoff;

// The events of the pass that is open. The last event is the first of the list.
predicate trace(list<event> es);

// The ghost of the machine, and a function for each field.
inductive state = state(bool sawContact, bool sawLow, bool readSensor, bool readRadar, bool cutThisPass, bool calledSensor, bool calledRadar);
fixpoint bool sawContact(state g) { switch (g) { case state(sawContact0, sawLow0, readSensor0, readRadar0, cutThisPass0, calledSensor0, calledRadar0): return sawContact0; } }
fixpoint bool sawLow(state g) { switch (g) { case state(sawContact0, sawLow0, readSensor0, readRadar0, cutThisPass0, calledSensor0, calledRadar0): return sawLow0; } }
fixpoint bool readSensor(state g) { switch (g) { case state(sawContact0, sawLow0, readSensor0, readRadar0, cutThisPass0, calledSensor0, calledRadar0): return readSensor0; } }
fixpoint bool readRadar(state g) { switch (g) { case state(sawContact0, sawLow0, readSensor0, readRadar0, cutThisPass0, calledSensor0, calledRadar0): return readRadar0; } }
fixpoint bool cutThisPass(state g) { switch (g) { case state(sawContact0, sawLow0, readSensor0, readRadar0, cutThisPass0, calledSensor0, calledRadar0): return cutThisPass0; } }
fixpoint bool calledSensor(state g) { switch (g) { case state(sawContact0, sawLow0, readSensor0, readRadar0, cutThisPass0, calledSensor0, calledRadar0): return calledSensor0; } }
fixpoint bool calledRadar(state g) { switch (g) { case state(sawContact0, sawLow0, readSensor0, readRadar0, cutThisPass0, calledSensor0, calledRadar0): return calledRadar0; } }

// The guard of a call, in the ghost before the call.
fixpoint bool allowed(state g, event e) {
  switch (e) {
    case read_sensor(result): return !calledSensor(g);
    case below_40m(result): return !calledRadar(g);
    case engine_cutoff: return ((sawContact(g) && sawLow(g)) && !cutThisPass(g));
  }
}

// The ghost after a call and its return.
fixpoint state after(state g, event e) {
  switch (e) {
    case read_sensor(result): return state((sawContact(g) || result), sawLow(g), true, readRadar(g), cutThisPass(g), true, calledRadar(g));
    case below_40m(result): return state(sawContact(g), result, readSensor(g), true, cutThisPass(g), calledSensor(g), true);
    case engine_cutoff: return state(sawContact(g), sawLow(g), readSensor(g), readRadar(g), true, calledSensor(g), calledRadar(g));
  }
}

// The ghost after the events of a list, from the ghost g.
fixpoint state run(state g, list<event> es) {
  switch (es) { case nil: return g; case cons(e, t): return after(run(g, t), e); }
}

// Each call of the list has its guard.
fixpoint bool calls_ok(state g, list<event> es) {
  switch (es) { case nil: return true; case cons(e, t): return calls_ok(g, t) && allowed(run(g, t), e); }
}

// The ghost at the call of init.
fixpoint state first() { return state(false, false, true, true, false, false, false); }

// What the return of init needs.
fixpoint bool complete_init(state g) { return (readSensor(g) && (readRadar(g) && (!(sawContact(g) && sawLow(g)) || cutThisPass(g)))); }

// The ghost at the call of step, from the ghost at the return before.
fixpoint state enter_step(state g) { return state(sawContact(g), sawLow(g), false, false, false, false, false); }

// What the return of step needs.
fixpoint bool complete_step(state g) { return (readSensor(g) && (readRadar(g) && (!(sawContact(g) && sawLow(g)) || cutThisPass(g)))); }

// The invariant of the variables of the program, for a value of the ghost.
// The C file has its definition.
predicate inv(state g;);
@*/

// A driver function. The call adds one event to the list.
bool read_sensor(void);
    //@ requires trace(?es);
    //@ ensures trace(cons(read_sensor(result), es));
    //@ terminates;

// A driver function. The call adds one event to the list.
bool below_40m(void);
    //@ requires trace(?es);
    //@ ensures trace(cons(below_40m(result), es));
    //@ terminates;

// A driver function. The call adds one event to the list.
void engine_cutoff(void);
    //@ requires trace(?es);
    //@ ensures trace(cons(engine_cutoff, es));
    //@ terminates;

// The platform calls init one time, with no event and the global
// variables of the program. At the return: each call of the pass has its
// guard, and the pass is complete.
void init(void);
    //@ requires trace(nil) &*& module(latch, true);
    //@ ensures trace(?es) &*& calls_ok(first(), es) == true &*& complete_init(run(first(), es)) == true &*& inv(run(first(), es));
    //@ terminates;

// An entry function. The platform calls it after the return of the entry
// function before, with no event. At the return: each call of the pass has
// its guard, and the pass is complete.
void step(void);
    //@ requires inv(?g0) &*& trace(nil);
    //@ ensures trace(?es) &*& calls_ok(enter_step(g0), es) == true &*& complete_step(run(enter_step(g0), es)) == true &*& inv(run(enter_step(g0), es));
    //@ terminates;

#endif
