# Does combining something with itself produce its opposite?

**A pair can be new while its quality stays the same.** Even if we grant two possible qualities, an act of pairing and a rule that uses both inputs, the rule can keep a repeated quality or reverse it. We can hold the entire original record fixed while changing the answer.

## 1. Start with what appears

Suppose a tone is present. Calling it A gives us a name for what appears. Nothing in that description specifies a second tone, what would count as its opposite, or a way to combine tones.

Grant all three pieces of structure for the sake of the test. Let A and B be the only possible values. Define each to be the other's opposite. Let a rule assign one of these values to each pair. We want to know whether the following answers are necessary.

| Pair | Required answer |
|---|---|
| A, A | B |
| B, B | A |

We are testing **both** rows. Experiencing a change in one case could at most settle that case for the particular rule used. A [single occurrence](Presence/Experience.lean) need not even exhibit two values in this model.

## 2. Give the argument from novelty its strongest chance

Suppose combining two inputs always produces something distinct from either input. Does that settle the question?

There are two ways to read “distinct.” Two strikes of the same bell can be distinct events with the same pitch. A pair made from those strikes can also be distinguished from each strike. We still need a rule to say which quality to assign to the pair.

In [Occurrence.lean](Presence/Occurrence.lean), each original observation is a leaf. Pairing two events adds a new node with those events as children. Lean proves that the resulting tree differs from each child, even if we used one child twice. This construction deliberately grants novelty.

Now assign a quality to each leaf. **Every binary operation on qualities extends that assignment** to the same trees. To read a pair, first read each child and then apply the operation. This works recursively for every finite tree.

Label A as 0 and B as 1. Compare two readings of exactly the same construction.

| Input qualities | AND gives | NAND gives |
|---|---|---|
| 0, 0 | 0 | 1 |
| 1, 1 | 1 | 0 |

Both readings agree on every original observation. Each input can affect the answer under either rule. Exchanging the input positions keeps the answer unchanged. They disagree on every equal pair. The proof works for two distinct observations of the same quality and for one observation used twice. The earlier [asymmetry test](ASYMMETRY.md#4-grant-the-asymmetry-outright) even gives alternatives that agree on the mixed pairs.

Lean proves this in `pair_is_new`, `every_operation_extends`, `same_pair_two_readings` and `trace_counterexample`. The last theorem starts from **any nonempty Boolean record**. A constructed pair is an extension of the record. The proof makes no claim that a further experience actually occurs.

## 3. Locate the extra premise

Write `d(x) = g(x,x)`. If we insist that the **quality** must change every time, there is only one other value available. So the following are equivalent on two values.

- For every x, d(x) differs from x.
- For every x, d(x) is the opposite of x.

The first statement needs just as much justification as the second. With three possible values, merely ruling out the original would leave two candidates.

What if the answer must already be present with the inputs? AND meets that condition on **every** Boolean record. If a fixed rule must satisfy it on all possible records, consider an occasion containing only A. Applying the rule to A twice has to give A. The same argument works for B. Conversely, for unequal inputs both possible answers are already present. So this stronger requirement forces the repeated value to stay the same.

[Diagonal.lean](Presence/Diagonal.lean) proves these claims in `flips_iff_always_changes`, `every_trace_admits_and` and `observed_everywhere_iff`. The last result ranges over all records. A single record where both values always appear permits either reading.

## 4. Separate two tests that would suffice

We can ask two more specific questions about a proposed operation.

1. **Change.** Does at least one value change when combined with itself?
2. **Restoration.** For each starting value, does combining the result with itself bring back the starting value?

Suppose A changes. It must go to B. Combining B with B must now return A, by restoration. The argument is the same if B changes first. Conversely, exchanging A and B clearly passes both tests.

| Rule | d(0) | d(1) | Any change? | Always restores? |
|---|---|---|---|---|
| AND | 0 | 1 | No | Yes |
| XOR, asking whether the inputs differ | 0 | 0 | Yes | No |
| NAND | 1 | 0 | Yes | Yes |

These examples show why either test alone falls short. Another equivalent test for restoration on two values is whether the answers to the two repeated cases are distinguishable. If they differ, the rule either preserves both values or exchanges them.

Theorems `flips_iff_restores_and_changes`, `restores_iff_separates`, `flips_iff_separates_and_changes` and `independent_tests` check the argument. By the [earlier result on using both inputs](Presence/Combination.lean), change and restoration together with dependence on both inputs also characterise universality in this project's Boolean expression language.

Restoration here concerns **quality**. In the tree model, pairing a pair with itself still gives a different event from the original. Even a perfect reversal can bring back the starting quality only on another tree. See `restored_quality_new_event`.

## 5. Test an alternative meaning of combination

Suppose the value depends only on the sequence of inputs and parentheses never matter. This condition is called associativity. It is optional, and it has a surprising consequence.

Imagine a rule where self-combination always produces an opposite and taking the opposite twice always restores the value. Write x² for two copies of x combined, and similarly for larger counts. Associativity lets us regroup these copies.

1. Four copies give x again, since x⁴ combines x² with itself.
2. Six copies give the same result as three. Regroup the first four and replace them by x.
3. Let t be the result of three copies. Combining t with itself gives six copies, hence t again.
4. That contradicts the requirement that every value move to a different one.

[Grouping.lean](Presence/Grouping.lean) proves this for **any nonempty type** with an opposite that always changes the value and undoes itself. Only the operation on values is required to be associative. The proof says nothing about the order or timing of experience. Dropping associativity alone also fails to force reversal.

## What follows from immediate presence?

The record alone leaves the rule open. If we observe an actual transformation, we can ask whether it changes a value and whether it restores each starting value on the second application. That would be evidence about the transformation. Simply presenting the same input twice supplies neither result.

Lean checks implications and counterexamples in the stated models using its own logic. It cannot certify that these models exhaust conscious experience or derive the rules of proof from the occurrence of experience.

The [next argument](CHANGE.md) asks whether change and restoration themselves are given in experience, and when an observed return would settle both tests.

See the [build instructions](README.md#check-it-locally), [worked examples](Checks.lean) and [axiom audit](Audit.lean).
