# Gnomon: A library for structuring software engineering problems and analysis results

Gnomon is experimental software for managing software engineering problems (in
the sense of Jackson). The work is inspired and draws from decades of research
in requriements engineering, software engineering, and verification. 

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
expose a subset to other connected Domains. A specification S constraints the behavior of a 
machine domain; W and R describes the behavior of the world (or environment) domains.

The library imposes several well-formedness conditions on Problems and Solutions, in addition to adequacy:
- S may only name phenomena that it can "see" (i.e. exposed world phenomena and its own), similarly for W and R.
- Problems must not be vacuous (R does not follow from R)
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
of evidence, including plain text or certificates from extenral tools.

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
compute all of the assumptions and trusted items guaranteering its claims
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
