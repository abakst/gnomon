// gen_latch.h: the contracts of the entry functions and of the driver
// functions, for the latch design, from Architecture.Latching.presentation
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

// The properties of a pass. Each one is a function of the events of the pass
// and of its value at the start of the pass.

fixpoint bool sawContact_after(event e, bool sawContact) {
  switch (e) {
    case read_sensor(result): return (sawContact || result);
    case below_40m(result): return sawContact;
    case engine_cutoff: return sawContact;
  }
}
// A call of read_sensor returned true.
fixpoint bool sawContact(bool start, list<event> es) {
  switch (es) { case nil: return start; case cons(e, t): return sawContact_after(e, sawContact(start, t)); }
}

fixpoint bool sawLow_after(event e, bool sawLow) {
  switch (e) {
    case read_sensor(result): return sawLow;
    case below_40m(result): return result;
    case engine_cutoff: return sawLow;
  }
}
// The last call of below_40m returned true.
fixpoint bool sawLow(bool start, list<event> es) {
  switch (es) { case nil: return start; case cons(e, t): return sawLow_after(e, sawLow(start, t)); }
}

fixpoint bool readSensor_after(event e, bool readSensor) {
  switch (e) {
    case read_sensor(result): return true;
    case below_40m(result): return readSensor;
    case engine_cutoff: return readSensor;
  }
}
// The pass has a return of read_sensor.
fixpoint bool readSensor(bool start, list<event> es) {
  switch (es) { case nil: return start; case cons(e, t): return readSensor_after(e, readSensor(start, t)); }
}

fixpoint bool readRadar_after(event e, bool readRadar) {
  switch (e) {
    case read_sensor(result): return readRadar;
    case below_40m(result): return true;
    case engine_cutoff: return readRadar;
  }
}
// The pass has a return of below_40m.
fixpoint bool readRadar(bool start, list<event> es) {
  switch (es) { case nil: return start; case cons(e, t): return readRadar_after(e, readRadar(start, t)); }
}

fixpoint bool cutThisPass_after(event e, bool cutThisPass) {
  switch (e) {
    case read_sensor(result): return cutThisPass;
    case below_40m(result): return cutThisPass;
    case engine_cutoff: return true;
  }
}
// The pass has a call of engine_cutoff.
fixpoint bool cutThisPass(bool start, list<event> es) {
  switch (es) { case nil: return start; case cons(e, t): return cutThisPass_after(e, cutThisPass(start, t)); }
}

// The guard of a call, for the properties of the events before it.
fixpoint bool allowed(event e, bool sawContact, bool sawLow) {
  switch (e) {
    case read_sensor(result): return true;
    case below_40m(result): return true;
    case engine_cutoff: return (sawContact && sawLow);
  }
}

// Each call of the pass has its guard.
fixpoint bool calls_ok(bool sawContact0, bool sawLow0, list<event> es) {
  switch (es) { case nil: return true; case cons(e, t): return calls_ok(sawContact0, sawLow0, t) && allowed(e, sawContact(sawContact0, t), sawLow(sawLow0, t)); }
}

// The invariant of the variables of the program, for the properties that the
// next pass reads. The C file has its definition.
predicate inv(bool sawContact, bool sawLow;);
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
// guard, and the pass has the two reads, and it has a call of engine_cutoff if sawContact and sawLow.
void init(void);
    //@ requires trace(nil) &*& module(latch, true);
    //@ ensures trace(?es) &*& calls_ok(false, false, es) == true &*& (readSensor(true, es) && (readRadar(true, es) && (!(sawContact(false, es) && sawLow(false, es)) || cutThisPass(false, es)))) &*& inv(sawContact(false, es), sawLow(false, es));
    //@ terminates;

// An entry function. The platform calls it after the return of the entry
// function before, with no event. At the return: each call of the pass has
// its guard, and the pass has the two reads, and it has a call of engine_cutoff if sawContact and sawLow.
void step(void);
    //@ requires inv(?sawContact0, ?sawLow0) &*& trace(nil);
    //@ ensures trace(?es) &*& calls_ok(sawContact0, sawLow0, es) == true &*& (readSensor(false, es) && (readRadar(false, es) && (!(sawContact(sawContact0, es) && sawLow(sawLow0, es)) || cutThisPass(false, es)))) &*& inv(sawContact(sawContact0, es), sawLow(sawLow0, es));
    //@ terminates;

#endif
