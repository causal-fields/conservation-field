**English** | [简体中文](docs/zh-CN/AGENTS.md)

# Repository Engineering and Documentation Guidelines

This file governs all code, formal specifications, measurement records, and technical documentation in this repository.

## 1. Documentation Honesty and Scope of Claims

- Do not write generalized comparisons, replacement claims, or promotional statements asserting that this repository "replaces" any specific commercial or open-source middleware, message queue, scheduling system, or database. State only, and accurately, this repository's data structures, protocol mechanisms, preconditions, measured scope, and known limitations.
- Use rigorous distributed-systems engineering terminology. Do not substitute one concept for another, extrapolate global conclusions from local metrics, or describe unimplemented design ideas as existing capabilities.
- Every known regression, boundary limitation, uncovered failure mode, and trade-off cost must be disclosed in one place, truthfully, in the applicability-boundary section.

## 2. Domain-Agnostic Constraints

- Theoretical exposition, axiom definitions, formal specifications, and core documentation must remain domain-agnostic and consistently use general distributed-systems and engineering terminology (for example: resource quota/credit, request ID, entity ID, idempotency key, reserved-credit attribution, single-release proof, state transition, delayed task/withdrawn state).
- Do not bind to any specific application domain (such as orders, payments, order cancellation, flash sales, or e-commerce). Scenario names in existing historical benchmark scripts may be cited only as code identifiers; do not introduce or perpetuate domain-bound semantics in new documentation, theoretical positioning, or interface specifications.

## 3. Evidence Tiers and Verify-Before-Write

- Strictly distinguish the following four verification tiers; never mix them or claim a higher tier than was achieved:
  1. Mathematical derivation and algebraic property analysis;
  2. Bounded exhaustive formal verification (e.g., bounded model checking with the official `TLC2`);
  3. Bounded-depth sampling simulation (e.g., `TLC2 -simulate`);
  4. Prototype runtime measurement (Python/Go simulation and single-machine loopback tests).
- Every state count, trace count, exit code, benchmark metric, and digest hash must come from measurement records actually written to disk. Do not report results before verifying them, and do not fill in data by speculation.
- When two checkers agree on state-space statistics (total states, distinct states, and maximum depth all match), this must be stated truthfully as agreement of statistics. It **must not be claimed as strict state-graph isomorphism or edge-by-edge equivalence** (unless a state-by-state/edge-by-edge graph isomorphism proof has actually been completed).

## 4. Model–Implementation Consistency

- Every boundary precondition of a formal model (node count, resource dimensionality, in-flight bound, fault/release budget, synchrony and clock assumptions, fairness conditions, linearizable external dependencies, etc.) must be explicitly disclosed in the documentation.
- When adding or modifying protocol actions, safety invariants, or liveness assumptions, maintain both the positive exhaustive configurations and the single-switch negative controls in step (so that every critical protection mechanism has a reproducible counterexample check).
- Implementation differences between the formal models and the prototype code (for example, the boundary between scalar/vector counters and a keyed join-semilattice, the separate implementation scopes of the single-key and multi-key engines, or the absence of a formal refinement proof) must be explicitly called out in the documentation and never glossed over.

## 5. Privacy and Publication Safety Redlines

- Before committing code, documentation, specifications, or measurement logs, scan to confirm that none of the following are present: personal absolute local paths, private email addresses or real names, internal company/project/host names, private-network IP addresses, or any keys, tokens, or credentials.
- Guidelines, script descriptions, and documentation in this repository must remain tool-agnostic and must not include private development-environment details or the names of specific private tools/platforms.
