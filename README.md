# Presence

What can we derive from the claim that something appears? This Lean 4 project follows that question from conscious doubt through Boolean logic to binary addition and counting.

**The short answer** is that a record can contain a contrast, a repetition and a pair of qualities without selecting a rule for combining inputs. Once we ask for a particular kind of Boolean rule, two simple laws characterise exactly which rules are universal.

[Read the step-by-step derivation](DERIVATION.md) or [inspect the Lean proofs](Presence/FromExperience.lean).

## Are change and restoration intrinsic to experience?

[Follow the argument from a present observation to a repeatable rule](CHANGE.md). A–A–A, B–A–A and A–B–A end with the same observation. Only the last shows a departure and return. Even that return leaves open what happens next.

- [History](Presence/History.lean) holds the present fixed while varying the past or future. Any finite Boolean history has continuations that agree on the next change and disagree on the following return.
- [Dynamics](Presence/Dynamics.lean) proves that on two values, one departure and eventual return forces alternation if equal values always have equal successors. If each step is self-combination under a fixed gate, the return is equivalent to the two tests below.
- [Observation](Presence/Observation.lean) separates a return of the visible quality from a return of the underlying state. Even a deterministic process can show A–B–A–A.

## Must combining a value with itself reverse it?

**No.** A pair is a new event in the [pairing model](Presence/Occurrence.lean). AND and NAND can agree on every original observation, use the exact same pairs and disagree about the quality of every repeated pair. [Work through the argument](FLIP.md).

- [Diagonal](Presence/Diagonal.lean) proves an exact test on two values. Write `d(x) = g(x,x)`. The rule flips both values exactly when it changes at least one and `d(d(x)) = x` for each starting value. AND passes only the restoration test. XOR passes only the change test.
- [Grouping](Presence/Grouping.lean) shows that if parentheses never affect the result, self-combination cannot always give a different value that reverses back on the next round. This holds for any nonempty set of values.

## Does experience have an intrinsic preference?

[Follow the asymmetry argument step by step](ASYMMETRY.md). Suppose the record says A alone, B alone, then both. Exchanging A and B only reorders the first two occasions. If order is incidental, the first-solo convention has no basis for preferring either one.

- [Intrinsic](Presence/Intrinsic.lean) proves a precise boundary for finite records with multiplicities. A universal gate can be selected independently of occasion order and compatibly with exchanging the two labels exactly when the two solo counts differ.
- [Orientation](Presence/Orientation.lean) proves that even on an unbalanced record, **all 16 tables** remain attainable as the rule varies. The ability to select a gate leaves its behaviour open.
- [Combination](Presence/Combination.lean) grants a preferred quality outright. Two rules can favour it on mixed inputs, use both inputs and still disagree on every repeated pair. Once each input genuinely affects the result, the flip law alone would suffice for universality.

These conclusions depend on the representation. They leave open how an actual conscious experience is structured.

## Can experience force either law?

**Neither law follows from the observations alone.** Even when an output has to be present alongside its inputs, one fixed record supports all four possible combinations of obeying or violating the two laws. Lean checks this counterexample in `all_four`.

There is a second obstruction. When both qualities occur at every index, exchanging their labels leaves the record unchanged. A rule that respects this exchange must reverse its answer on a mixed pair. A rule that ignores input order must keep that answer. No bit does both.

- [FromExperience](Presence/FromExperience.lean) separates the observations from two extra rules, one about ignoring positions and one about choosing absent values.
- [Selection](Presence/Selection.lean) proves when a finite ordered record lets us choose a universal gate without preferring a label. It includes a constructive selection algorithm.
- [Evidence](Presence/Evidence.lean) proves exactly which input-output observations force each law for a fixed deterministic gate. If even one row is missing, universality is underdetermined or ruled out.

## Start with the two laws

Take two values, written 0 and 1. Build finite expressions by feeding inputs into one binary operation, reusing an input or an earlier expression wherever needed. No constant leaves are supplied. Universal means that every Boolean function of any positive finite number of inputs has an expression.

[Theorem `universal_iff_two_laws`](Presence/Boundary.lean) proves that an operation is universal exactly when these laws hold.

1. Feeding in the same value twice returns the opposite value.
2. Exchanging the input positions leaves the result unchanged.

The first law fixes the first and last rows of this table. The second forces the two middle rows to agree. There are just two choices left.

| First input | Second input | NAND | NOR |
|---:|---:|---:|---:|
| 0 | 0 | 1 | 1 |
| 0 | 1 | 1 | 0 |
| 1 | 0 | 1 | 0 |
| 1 | 1 | 0 | 0 |

[The compiler](Presence/Gates.lean) constructs an expression for an arbitrary truth table. It splits on one input at a time and constructs the two constant outputs from a seed variable. The proof works for every finite positive input count. With no input and no constant leaf there is no expression at all.

Two counterexamples show why both laws matter. AND treats the input positions equally but leaves repeated bits unchanged. The operation that negates its first input always flips a repeated bit but ignores the second input. Neither is universal. Even observing three of the four rows can leave the answer open.

## What experience contributes

An observation in [Experience](Presence/Experience.lean) records that a quality appears at an index. An index can label an occasion without imposing a time order. The model already grants a way to identify the same quality across indices.

| Feature | Meaning in the model |
|---|---|
| Presence | Some quality appears at some index. |
| Distinction | Two different qualities appear, possibly at different indices. |
| Repetition | The same quality appears at two different indices. |
| Co-occurrence | Two different qualities appear at one index. |
| Operational combination | A rule assigns an output to each ordered pair of inputs. |

The theorem `Trace.profiles` classifies every possible combination of the three observational features in a nonempty trace. Six of the eight patterns can occur. The only restriction is that co-occurrence entails distinction. A trace with just one occurrence has none of the three.

The theorem `same_evidence_different_power` uses **the very same trace** with all three features, once with a universal operation and once with a nonuniversal one. The record supplies no constraint linking it to a readout rule. This is a precise limit of the representation. It leaves open whether a real conscious episode could be completely uniform.

## What turns comparison into a universal operation?

For a single marked value `m`, compare the entire input pair with `(m,m)`. Return the other value on a match and `m` otherwise. Marking 1 gives NAND. Marking 0 gives NOR. Lean checks both constructions.

This construction requires two choices. We choose a reference value and compare **whole pairs** in one step. Equality of pairs requires both coordinates to match. Treating that as a primitive already gives us more power than comparing individual bits.

[Comparison](Presence/Comparison.lean) proves that even with both constants, negation, arbitrary reuse and unlimited finite nesting, bitwise "different?" tests cannot express AND. The proof tracks what happens when the second bit changes. Every such expression either flips on both rows or stays fixed on both. AND changes on only one row.

[Symmetry](Presence/Symmetry.lean) proves a second obstruction. A rule that respects renaming the two values carries that symmetry into every expression. It cannot produce a constant function. Swapping **input positions** is one of the two laws above. Swapping **the names of both values**, including the output, is a different requirement.

## Follow the earlier questions

| Question | Lean result and boundary |
|---|---|
| Does doubting exhibit experience? | [Knowledge](Presence/Knowledge.lean) projects the conscious component from an act specified as conscious doubt. No general reliability of doubt is inferred. |
| Does appearing amount to knowing? | [Knowledge](Presence/Knowledge.lean) gives two accounts agreeing on occurrence, appearance and the requirement that knowledge be true. They disagree on whether knowledge occurs. A separate example tests whether manifestation reveals itself. |
| Can observations supply their own inference rule? | [Reason](Presence/Reason.lean) proves that a calculus with no moves returns exactly its observations. Adding projection expands what can be derived. A separate soundness theorem states what makes permitted moves truth preserving. |
| What follows from one premise? | [Knowledge](Presence/Knowledge.lean) classifies all one-variable Boolean truth functions true on the positive input. A conditional diagonal argument states explicitly the soundness and self-reference it requires. It does not formalise Gödel's construction of an arithmetic sentence. |
| What can a question settle? | [Inquiry](Presence/Inquiry.lean) separates asking from answering, proves an information order by partitions, and constructs a test outside a catalogue when a reference case and one case per entry are available. An additional condition ensures the test actually divides the cases. |
| Does repeating a step give counting? | [Counting](Presence/Counting.lean) exhibits a two-state loop. With an explicit unique recursion principle for arbitrary label types, it derives injectivity, exclusion of the starting point, induction, addition and multiplication. It checks a concrete natural-number instance. |
| What does a NAND adder establish? | [Arithmetic](Presence/Arithmetic.lean) proves the value of the output for any two finite little-endian lists, with unequal lengths, empty words and a final carry. The proof uses Lean's natural numbers and induction. |

## Theories and assumptions

Full entries with claim, scope, evidence and what would refute each are in [THEORIES.md](THEORIES.md).

- T-01: Equivalence of universality of a two-input Boolean operation, under input-only finite composition, with the conjunction of negation on equal inputs and invariance under exchange of input positions (proved-under-premises)
- T-02: Non-derivability of equal-input reversal or input-order invariance from a record of quality occurrences, even when every output is required to be an observed quality (proved-under-premises)
- T-03: Impossibility of a label-exchange-equivariant universal Boolean operation on an observation record that is unchanged by exchanging the two quality labels (proved-under-premises)
- T-04: Equivalence of the selectability of a universal operation, invariant to occasion order and equivariant to label exchange, with unequal multiplicities of the two single-quality occasions in a finite record (proved-under-premises)
- T-05: Attainability of all sixteen binary Boolean tables at a fixed unbalanced record by readers that ignore occasion order and respect label exchange on every unbalanced record (proved-under-premises)
- T-06: Equivalence of universality of a two-input Boolean operation with negation on equal inputs together with dependence of the output on each input (proved-under-premises)
- T-07: Equivalence of negation on equal inputs with the conjunction of two-step restoration of every value and change of at least one value under Boolean self-combination (proved-under-premises)
- T-08: Non-necessity of a change of quality when a structurally new pair event is formed from observed events (proved-under-premises)
- T-09: Incompatibility of associativity with self-combination that equals a fixed-point-free involution on a nonempty set (proved-under-premises)
- T-10: Necessity of observing all four input rows for recorded outputs of one deterministic two-input Boolean gate to force its universality (proved-under-premises)
- T-11: Underdetermination of a future return by any present observation or finite observed prefix when no law restricts continuations (proved-under-premises)
- T-12: Equivalence of any later return with strict alternation for two-valued streams in which equal values always have equal successors (proved-under-premises)
- T-13: Equivalence of recovery of every state return from every visible departure and return with injectivity of the fixed observation map (proved-under-premises)
- T-14: Inexpressibility of conjunction by finite compositions of exclusive-or, negation and both Boolean constants (proved-under-premises)
- T-15: Derivability of natural-number structure, induction, addition and multiplication from a start value and a step with a unique recursion principle for every label type (proved-under-premises)
- T-16: Correctness of list-recursive binary addition built from NAND bit cells for little-endian words of any two finite lengths (proved-under-premises)
- T-17: Underdetermination of knowledge by shared occurrence, appearance and factivity, and of positive introspection by factivity of a manifestation operator (proved-under-premises)
- T-18: Existence of a yes-or-no question outside an indexed catalogue of questions when the domain holds one reference case and one further case per index (proved-under-premises)
- A-01: Soundness of the Lean 4.19.0 kernel, with propositional extensionality and quotient soundness, for every formal statement in Presence (untested)
- A-02: Adequacy of a relation between indices and qualities as a representation of what an experienced record contains (untested)
- A-03: Identifiability of one and the same quality across distinct indices and occasions (untested)
- A-04: Restriction of qualities and outputs to exactly two values (untested)
- A-05: Description of each observed combination or transition by one stable deterministic operation (untested)
- A-06: Interchangeability of the two quality names, so that a rule must rename its output when its record and inputs are renamed (untested)

## Check it locally

The repository pins Lean 4.19.0 and uses the bundled core library. It has no external Lake packages. With that toolchain available, run these commands from the repository root.

```sh
lake build
lake env lean Checks.lean
lake env lean Audit.lean
```

[Checks.lean](Checks.lean) includes positive and negative cases, a compiled majority circuit using each universal gate, and arithmetic checks. It prints the Lean axiom dependencies of selected results. An empty list of axioms does not erase a theorem's hypotheses or the use of Lean's rules.

[Audit.lean](Audit.lean) lists all 168 public theorems in this version. Lean 4.19 reported 104 with no axiom dependencies, 19 using only propositional extensionality (`propext`), 4 using only quotient soundness (`Quot.sound`), and 41 using both. The two-law characterisation uses both. No public theorem depends on classical choice. The source declares no new axioms and contains no unfinished proofs. The trace models and the recursion principle are visible in the theorem statements and definitions.

## Limits and contributions

These proofs concern specified models. They leave open whether actual experience supplies additional structure, whether particular logical rules have independent justification, and what a minimum foundation for mathematics would require.

A useful extension would ask which features of a present experience could justify treating the current quality as sufficient to determine the next one. The [three-state example](CHANGE.md#3-test-what-one-actual-return-establishes) gives a case to test against. Contributions should identify any new premises, include a checked example in `Checks.lean`, and list new public theorems in `Audit.lean`.

## Licence

[MIT](LICENSE)
