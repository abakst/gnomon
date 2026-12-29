# Gnomon: A library for structuring software engineering problems and analysis results

Gnomon is experimental software for managing software engineering problems (in
the sense of Jackson). 

The motivation is the expected proliferation of synthesized code and verification results: how do we interpret the claim that a system has been "verified?" Verification of a program against some specification must be understood in the context of (1) the _goals_ of the system (2) the _assumptions_ about the environment in which it will execute.

The _goals_ are important because they help to distinguish the "why?" from the
"how?" in a specification. Likewise the _assumptions_ are what connect the
system to the environment: software is built for some effect it has on the
world, and the assumptions are what connect its behavior the the world behaviors
that we desire.

Problems are modeled in Gnomon, and further developed into specifications - and possibly connected to verifications of programs against those specifications. From these developments we can derive and report the models,
assumptions, and trusted elements connecting the top level problem statement to the verification results.

## Problems

A Problem is a pair of assumptions about the environment in which a software
system will execute (W) and requirements (R) that the system is expected to
fulfil. A Solution to a problem is a specification (S) such that

```
W, S |- R (adequacy)
```

Statements W, R, and S are given over a vocabulary of user-specified phenomena,
i.e. observable states, events, and so on. Problems are stated in a context of
different Domains, each of which owns and controls a set of such phenomena, and can 
expose a subset to other connected Domains. A specification S constrains the behavior of a 
machine domain; W and R describes the behavior of the world (or environment) domains.

The library imposes several well-formedness conditions on Problems and Solutions, in addition to adequacy:
- S may only name phenomena that it can "see" (i.e. exposed world phenomena and its own), similarly for W and R.
- Problems must not be vacuous (R does not follow from W alone)
- Assumptions (W) must be consistent
- A solution S must be _realizable_ in W 

Problems may be _developed_, i.e. _transformed_, by applying transformation
rules: these allow refining the statement of the top-level problem, or
decomposing it into several parallel problems (each with its own separate
requirement, for instance).

## External Tools

### Exploring assumptions and model finding

Bundled with Gnomon is support for exporting queries to Alloy. This allows the
engineer to test hypotheses, explore the consequences of assumptions, and even
import witnesses of behaviors into the Lean development (which will then be
verified)

Examples:
- [Examples/HelloWorld/Alloy.lean](Examples/HelloWorld/Alloy.lean)
- [Examples/LanderSteps/Alloy.lean](Examples/LanderSteps/Alloy.lean): the
  queries of the lander example (adequacy checks, comparison of two sets of
  assumptions, which statements a design needs), and what to look for in each
  result. The queries themselves are defined in
  [Examples/LanderSteps/Alloy/Modules.lean](Examples/LanderSteps/Alloy/Modules.lean).
- [Examples/LanderSteps/Findings/AlloyWitnesses.lean](Examples/LanderSteps/Findings/AlloyWitnesses.lean):
  behaviors that Alloy found, imported as Lean theorems.
- [scripts/alloy-check.sh](scripts/alloy-check.sh) runs every query and compares
  the results with [Examples/alloy-results.txt](Examples/alloy-results.txt).

To write the Alloy modules of the lander example to `alloy/lander_steps` and
run one of them:

```
lake env lean --run Examples/LanderSteps/Alloy.lean
java -jar alloy.jar exec -f -o alloy/lander_steps/out alloy/lander_steps/latch_reviewed.als
```

### Verification results and certificates

Beyond proof by Lean, adequacy claims may be supported by user-defined notions
of evidence, including plain text or certificates from external tools.

There is limited support for generating specifications for consumption by
external checkers - at present this is limited to VeriFast. 

Examples:
- [Examples/LanderSteps/Gen.lean](Examples/LanderSteps/Gen.lean): the
  generator. It prints the VeriFast header of a design from a state machine
  written in Lean, and makes the certificate from the output of VeriFast.
- [Examples/LanderSteps/vf/gen_filter.h](Examples/LanderSteps/vf/gen_filter.h)
  and [gen_latch.h](Examples/LanderSteps/vf/gen_latch.h): the generated
  headers, next to the C programs that VeriFast checks against them
  ([filter.c](Examples/LanderSteps/vf/filter.c),
  [latch.c](Examples/LanderSteps/vf/latch.c)).
- [Examples/LanderSteps/Generated.lean](Examples/LanderSteps/Generated.lean):
  the generated certificates.
- [Examples/LanderSteps/vf/verify.sh](Examples/LanderSteps/vf/verify.sh) runs
  all of it: the headers, VeriFast on each program, and the certificates.

To print the header of one design:

```
lake env lean --run Examples/LanderSteps/Gen.lean header filter
```

## Computed trust and reports

From a completed development (i.e. a "derivation" of a specification), we may
compute all of the assumptions and trusted items guaranteeing its claims
(adequacy, realizability, and so on). The information in a development (results,
assumptions, intermediate steps) can be rendered in an html or text report.

The generated reports of the examples are in [reports/](reports/), each as
text and as html: for instance
[reports/hello_world.txt](reports/hello_world.txt) and
[reports/lander_steps.txt](reports/lander_steps.txt).

Each example has a `Report.lean` with a `main` that prints its report:
[HelloWorld](Examples/HelloWorld/Report.lean),
[Join](Examples/Join/Report.lean),
[Lander](Examples/Lander/Report.lean) and
[LanderSteps](Examples/LanderSteps/Report.lean). Run it from the root of the
project. With no file name it prints the report as text; the extension of the
file name selects the form (`.txt`, `.json` or `.html`):

```
lake env lean --run Examples/LanderSteps/Report.lean
lake env lean --run Examples/LanderSteps/Report.lean reports/lander_steps.html
lake env lean --run Examples/LanderSteps/Report.lean naive reports/lander_steps_naive.html
```

The `.html` file is self-contained and opens in a browser. The `.json` file is
the data for the viewer in [viewer/index.html](viewer/index.html). The first
argument of the LanderSteps report selects the development (`naive`, `informal`,
`naive_informal`, or none for the reviewed one).

## Related work

Gnomon builds on the following work on requirements, specifications and
assurance.

Problem frames and the reference model:
- P. Zave, M. Jackson. "Four Dark Corners of Requirements Engineering."
- C. A. Gunter, E. L. Gunter, M. Jackson, P. Zave. "A Reference Model for Requirements and Specifications."
- M. Jackson. *Problem Frames: Analysing and Structuring Software Development Problems.*
- J. G. Hall, L. Rapanotti, M. Jackson. "Problem Oriented Software Engineering: Solving the Package Router Control Problem."

Intent specifications and assurance:
- N. G. Leveson. "Intent Specifications: An Approach to Building Human-Centered Specifications."
- R. Bloomfield, K. Netkachova, J. Rushby. "Defeaters and Eliminative Argumentation in Assurance 2.0."

Gnomon is related to other tools for requirements and specifications, among
them:
- KAOS: A. van Lamsweerde. *Requirements Engineering: From System Goals to UML Models to Software Specifications.*
- FRET: D. Giannakopoulou, T. Pressburger, A. Mavridou, J. Schumann. "Automated Formalization of Structured Natural Language Requirements."
- AGREE: D. Cofer, A. Gacek, S. Miller, M. W. Whalen, B. LaValley, L. Sha. "Compositional Verification of Architectural Models."
- SpeAR: A. W. Fifarek, L. G. Wagner, J. A. Hoffman, B. D. Rodes, M. A. Aiello, J. A. Davis. "SpeAR v2.0: Formalized Past LTL Specification and Analysis of Requirements."

The external tools that Gnomon uses:
- Alloy: D. Jackson. *Software Abstractions: Logic, Language, and Analysis.*
- VeriFast: B. Jacobs, J. Smans, P. Philippaerts, F. Vogels, W. Penninckx, F. Piessens. "VeriFast: A Powerful, Sound, Predictable, Fast Verifier for C and Java."
