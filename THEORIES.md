# Theories and assumptions

`T-` is a theory, hypothesis or theorem. `A-` is an assumption taken as given. IDs are never reused. `proved-under-premises` means shown only under the stated definitions and premises, not shown about the world.

### T-01: Equivalence of universality of a two-input Boolean operation, under input-only finite composition, with the conjunction of negation on equal inputs and invariance under exchange of input positions
- **Claim:** For g: {0,1}² → {0,1}, every f: {0,1}ⁿ → {0,1} with n ≥ 1 is a finite term over g and the n input variables if and only if g(x,x) = ¬x for each x and g(a,b) = g(b,a) for all a, b; exactly NAND and NOR satisfy this.
- **Scope:** Two values, positive finite arity, no constant leaves. It says nothing about larger alphabets or about n = 0.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A third universal binary table, or a table with both laws that cannot express some function.
- **Depends on:** A-01
- **Source:** `Presence/Boundary.lean` (`universal_iff_two_laws`), `Presence/Gates.lean` (`classification`, `marked_universal`). The underlying fact about NAND and NOR goes back to Sheffer (1913).
- **Origin:** established science.

### T-02: Non-derivability of equal-input reversal or input-order invariance from a record of quality occurrences, even when every output is required to be an observed quality
- **Claim:** One fixed record on which two qualities co-occur and repeat admits output-constrained operations with all four truth combinations of the two laws, so the record implies neither law.
- **Scope:** Traces e ⊆ Index × Quality with a two-valued quality, with the output constraint `Observed e g`. It does not cover a theory of experience that supplies an output rule of its own.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** An entailment, from these definitions alone, of either law by the record.
- **Depends on:** A-01, A-02, A-03, A-04
- **Source:** `Presence/FromExperience.lean` (`all_four`, `trace_only`, `projection_counterexample`), `Presence/Comparison.lean` (`same_evidence_different_power`)
- **Origin:** unknown.

### T-03: Impossibility of a label-exchange-equivariant universal Boolean operation on an observation record that is unchanged by exchanging the two quality labels
- **Claim:** If a reader of records satisfies read(swap e)(¬a,¬b) = ¬read(e)(a,b) and swap e = e, then read(e) is not input-order invariant and therefore not universal.
- **Scope:** Two-valued records fixed by the exchange, including the record where both qualities occur at every index. Without the equivariance requirement a universal gate can be picked arbitrarily.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A reader meeting the equivariance condition that returns NAND or NOR on an exchange-fixed record.
- **Depends on:** T-01, A-01, A-06
- **Source:** `Presence/Selection.lean` (`fixed_record_obstruction`, `no_neutral_rule_on_rich_traces`), `Presence/Combination.lean` (`observed_neutral_impossible`)
- **Origin:** unknown.

### T-04: Equivalence of the selectability of a universal operation, invariant to occasion order and equivariant to label exchange, with unequal multiplicities of the two single-quality occasions in a finite record
- **Claim:** For a finite record xs, such a reader with universal output at xs exists if and only if the number of first-quality-only occasions differs from the number of second-quality-only occasions.
- **Scope:** Finite lists of presence-bit pairs. When list order is kept and may be used, the corresponding criterion is the existence of a first single-quality occasion (`finite_selection_iff`).
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A balanced record admitting such a reader, or an unbalanced record admitting none.
- **Depends on:** T-01, A-01, A-06
- **Source:** `Presence/Intrinsic.lean` (`selection_iff`), `Presence/Selection.lean` (`finite_selection_iff`)
- **Origin:** unknown.

### T-05: Attainability of all sixteen binary Boolean tables at a fixed unbalanced record by readers that ignore occasion order and respect label exchange on every unbalanced record
- **Claim:** For each unbalanced xs and each table g there is a reader with these two symmetries and read(xs) = g, so a property of read(xs) is forced only if every binary table has it.
- **Scope:** The reader may differ for different g. It does not say one rule returns all sixteen tables.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** An unbalanced record and a table that no symmetric reader can return there.
- **Depends on:** A-01, A-06
- **Source:** `Presence/Orientation.lean` (`any_table`, `forced_iff_all`, `neither_forced`)
- **Origin:** unknown.

### T-06: Equivalence of universality of a two-input Boolean operation with negation on equal inputs together with dependence of the output on each input
- **Claim:** g is universal if and only if g(x,x) = ¬x for each x and each input changes the output for some fixed value of the other.
- **Scope:** Two values, same composition language as T-01.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A universal table ignoring one input, or a non-universal table meeting both conditions.
- **Depends on:** T-01, A-01
- **Source:** `Presence/Combination.lean` (`universal_iff_flips_and_uses_both`)
- **Origin:** unknown.

### T-07: Equivalence of negation on equal inputs with the conjunction of two-step restoration of every value and change of at least one value under Boolean self-combination
- **Claim:** With d(x) = g(x,x), (for all x, d(x) = ¬x) holds if and only if d(d(x)) = x for all x and d(x) ≠ x for some x; neither condition suffices alone.
- **Scope:** Two values. With three or more values the equivalence is not claimed.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A two-valued g satisfying one side and not the other.
- **Depends on:** A-01, A-04
- **Source:** `Presence/Diagonal.lean` (`flips_iff_restores_and_changes`, `independent_tests`)
- **Origin:** unknown.

### T-08: Non-necessity of a change of quality when a structurally new pair event is formed from observed events
- **Claim:** The pair tree pair(l,r) differs from both l and r, yet AND and NAND readings agree on every original leaf and disagree on the new pair of equal-quality leaves.
- **Scope:** Formal binary pairing trees over any nonempty Boolean record. No claim that a further experience occurs.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A proof that structural novelty of the pair determines its quality under these definitions.
- **Depends on:** A-01, A-04
- **Source:** `Presence/Occurrence.lean` (`pair_is_new`, `same_pair_two_readings`, `trace_counterexample`)
- **Origin:** unknown.

### T-09: Incompatibility of associativity with self-combination that equals a fixed-point-free involution on a nonempty set
- **Claim:** If opp(opp x) = x, opp x ≠ x and op(x,x) = opp x for all x, then op is not associative.
- **Scope:** Any inhabited set of values, no finiteness or commutativity needed. Dropping associativity does not by itself force reversal.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** An associative operation with such a diagonal on a nonempty set.
- **Depends on:** A-01
- **Source:** `Presence/Grouping.lean` (`opposite_precludes_regrouping`, `nonassociative_without_flip`)
- **Origin:** unknown.

### T-10: Necessity of observing all four input rows for recorded outputs of one deterministic two-input Boolean gate to force its universality
- **Claim:** A partial output table forces universality of every completion if and only if (0,0)→1, (1,1)→0 and both mixed rows are recorded with equal outputs; any missing row prevents forcing.
- **Scope:** One stable deterministic gate, error-free readings and no assumed relation between unobserved rows.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A table with a missing row whose every completion is universal.
- **Depends on:** T-01, A-01, A-05
- **Source:** `Presence/Evidence.lean` (`forces_universal_iff`, `missing_row`)
- **Origin:** unknown.

### T-11: Underdetermination of a future return by any present observation or finite observed prefix when no law restricts continuations
- **Claim:** Any finite Boolean history has two continuations that agree on the next change and disagree on whether the following step restores the earlier value.
- **Scope:** Streams s: ℕ → Q with no restriction on the future. It leaves already observed changes and returns intact and does not deny that one experience may contain succession.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A finite prefix that, without a continuation law, admits only one of the two futures.
- **Depends on:** A-01, A-03
- **Source:** `Presence/History.lean` (`same_present`, `present_only`, `same_prefix_opposite_futures`)
- **Origin:** unknown.

### T-12: Equivalence of any later return with strict alternation for two-valued streams in which equal values always have equal successors
- **Claim:** Under that condition a departure followed by any later return holds if and only if s(n+1) = ¬s(n) for all n; when also s(n+1) = g(s n, s n), it holds if and only if g passes both tests of T-07.
- **Scope:** Two values and the equal-successor premise over all times. A three-value cycle is a counterexample beyond two values. Mixed inputs of g are never tested.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A two-valued equal-successor stream that returns without alternating.
- **Depends on:** T-07, A-01, A-05
- **Source:** `Presence/Dynamics.lean` (`return_iff_alternates`, `return_iff_tests`)
- **Origin:** unknown.

### T-13: Equivalence of recovery of every state return from every visible departure and return with injectivity of the fixed observation map
- **Claim:** Given at least one visible contrast and decidable equality of readings, (for all states a, b, c: see a ≠ see b and see c = see a imply c = a) holds if and only if see c = see a implies c = a.
- **Scope:** Quantifies over all state triples. A particular process may visit only some of them.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A non-injective observation map with a contrast that still recovers the state in every such triple.
- **Depends on:** A-01
- **Source:** `Presence/Observation.lean` (`reflects_return_iff`, `visible_return_without_visible_rule`)
- **Origin:** unknown.

### T-14: Inexpressibility of conjunction by finite compositions of exclusive-or, negation and both Boolean constants
- **Claim:** No expression of any finite depth over two inputs built from these operations equals a ∧ b.
- **Scope:** The stated expression language only. Comparing a whole input pair in one step is a stronger primitive and is universal (`pair_readout_universal`).
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** An expression in this language computing conjunction.
- **Depends on:** A-01
- **Source:** `Presence/Comparison.lean` (`no_and`). A case of the closure of affine Boolean functions (Post 1941).
- **Origin:** established science.

### T-15: Derivability of natural-number structure, induction, addition and multiplication from a start value and a step with a unique recursion principle for every label type
- **Claim:** Such a chain has an injective step whose values never equal the start, satisfies induction and carries addition and multiplication that agree with ℕ under its index map; a two-state loop admits no such recursor.
- **Scope:** The recursion principle is a premise, not derived from repetition or experience.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A chain with the recursor in which some step returns to the start or two values share a successor.
- **Depends on:** A-01
- **Source:** `Presence/Counting.lean` (`step_injective`, `induction_rule`, `index_times`, `repeat_without_counting`). Compare Lawvere's natural numbers object (1964).
- **Origin:** established science.

### T-16: Correctness of list-recursive binary addition built from NAND bit cells for little-endian words of any two finite lengths
- **Claim:** value(add(xs, ys, 0)) = value(xs) + value(ys), where value reads a bit list as a little-endian natural number.
- **Scope:** List recursion, wiring, the initial carry and evaluation in ℕ are supplied from outside the gates.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** Two bit lists whose computed sum has a different value.
- **Depends on:** A-01
- **Source:** `Presence/Arithmetic.lean` (`cell`, `sum_correct`)
- **Origin:** established science.

### T-17: Underdetermination of knowledge by shared occurrence, appearance and factivity, and of positive introspection by factivity of a manifestation operator
- **Claim:** Two accounts agree that a thing occurs and appears and that knowledge implies occurrence, yet only one has knowledge; of two factive operators on one domain only one is self-revealing.
- **Scope:** The propositional models in the file. It does not settle whether actual appearing amounts to knowing.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A derivation of knowledge, or of self-revelation, from these premises alone.
- **Depends on:** A-01
- **Source:** `Presence/Knowledge.lean` (`knowledge_underdetermined`, `reflection_independent`)
- **Origin:** unknown.

### T-18: Existence of a yes-or-no question outside an indexed catalogue of questions when the domain holds one reference case and one further case per index
- **Claim:** The question built by comparing each listed question's answers at the reference case and at its own case partitions the domain differently from every listed question.
- **Scope:** Domain Option I with the new question expressible. It divides the cases only under the added condition of `escape_splits`.
- **Evidence:** proved-under-premises · a Lean 4 theorem; the project was built with Lean 4.19.0 on 2 January 2027 and its checks and axiom audit ran without error.
- **Refuted by:** A listed question with the same partition as the constructed one.
- **Depends on:** A-01
- **Source:** `Presence/Inquiry.lean` (`outside_catalogue`, `escape_splits`). A diagonal argument (Cantor).
- **Origin:** established science.

### A-01: Soundness of the Lean 4.19.0 kernel, with propositional extensionality and quotient soundness, for every formal statement in Presence
- **Claim:** A theorem accepted by this checker holds under its stated premises.
- **Scope:** All theorems in this repository. No public theorem uses classical choice and the source declares no new axiom.
- **Evidence:** untested · trusted and not established inside this repository.
- **Refuted by:** A false statement accepted by this kernel under these axioms.
- **Depends on:** none
- **Source:** `lean-toolchain`, `Audit.lean`, README section Check it locally
- **Origin:** established science.

### A-02: Adequacy of a relation between indices and qualities as a representation of what an experienced record contains
- **Claim:** Everything the observational arguments need from experience is which quality appears at which index.
- **Scope:** The trace models only. Order, attention or felt transition within a field are left out.
- **Evidence:** untested · the repository states that real experience may supply additional structure.
- **Refuted by:** A feature of experience, not expressible as such a relation, that fixes a combination rule.
- **Depends on:** none
- **Source:** `Presence/Experience.lean`, README section Limits and contributions
- **Origin:** unknown.

### A-03: Identifiability of one and the same quality across distinct indices and occasions
- **Claim:** Two occurrences can be compared and judged to have the same quality.
- **Scope:** Every use of repetition, contrast and return.
- **Evidence:** untested · granted by the representation.
- **Refuted by:** A case where sameness across occasions is not determinate yet the record is claimed to apply.
- **Depends on:** A-02
- **Source:** `Presence/Experience.lean`, `Presence/History.lean`
- **Origin:** unknown.

### A-04: Restriction of qualities and outputs to exactly two values
- **Claim:** Each quality and each output is one of two values.
- **Scope:** The Boolean results. T-09, T-15 and parts of T-11 and T-13 are more general.
- **Evidence:** untested · a modelling choice; `Checks.lean` shows a three-value case where a two-value conclusion fails.
- **Refuted by:** An application with three or more relevant qualities.
- **Depends on:** none
- **Source:** `Presence/Gates.lean`, `CHANGE.md`
- **Origin:** unknown.

### A-05: Description of each observed combination or transition by one stable deterministic operation
- **Claim:** The same inputs always yield the same output, and in the temporal results each step applies that operation to the current value with itself.
- **Scope:** T-10 and T-12 only.
- **Evidence:** untested · an added premise of those theorems.
- **Refuted by:** The same inputs giving different outputs, or a step that depends on hidden state.
- **Depends on:** none
- **Source:** `Presence/Evidence.lean`, `Presence/Dynamics.lean` (`Driven`)
- **Origin:** unknown.

### A-06: Interchangeability of the two quality names, so that a rule must rename its output when its record and inputs are renamed
- **Claim:** Names carry no information, so a selection rule commutes with exchanging them.
- **Scope:** T-03, T-04 and T-05. An optional symmetry that the repository does not derive from experience.
- **Evidence:** untested · an added premise.
- **Refuted by:** A justified asymmetry carried by the names themselves.
- **Depends on:** none
- **Source:** `Presence/Selection.lean` (`NeutralOn`), `ASYMMETRY.md`
- **Origin:** unknown.
