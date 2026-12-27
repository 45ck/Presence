# Can experience alone force the two laws?

**No, in the observation model used here.** The model records which qualities occur together and which repeat. It leaves open how an operation should act on them. Even a rule that must return an observed quality can obey either law, both or neither on the very same record.

The case for an additional rule depends on how much information a record contains. The six steps below specify exactly what is available in each test.

## 1. Give the proposal its strongest simple example

At each of two occasions, both qualities appear. Write their names as 0 and 1.

| Occasion | 0 appears | 1 appears |
|---|---|---|
| First | Yes | Yes |
| Second | Yes | Yes |

There is a distinction, each quality repeats, and the two are present together. Calling one quality 1 gives it no priority. This is a mathematical example. Whether such a record captures everything relevant about a real experience remains open.

In [FromExperience.lean](Presence/FromExperience.lean), `full_profile` proves all three features occur. The theorem `trace_only` explains why a condition on a record by itself says nothing about a freely chosen operation. The remaining steps try stronger links.

## 2. Hold the experience fixed and vary the response

Let a gate receive two values. Require the output to be present at any occasion at which the inputs are present. All four rules below meet that requirement on the record above.

| Response to inputs x and y | Flip repeated inputs? | Ignore input order? |
|---|---|---|
| Return x | No | No |
| Return AND of x and y | No | Yes |
| Return the opposite of x | Yes | No |
| Return NAND of x and y | Yes | Yes |

[`all_four`](Presence/FromExperience.lean) proves the four cases. A single accepted record supporting conflicting outcomes rules out a necessary implication in this model.

There is also a test for sparse records. When only 0 appears, feeding in 0 twice would have to give 1 under the flip law. The output would then be absent. The theorem `observed_flip_iff` proves the exact condition under which a flipping gate meets the observed-output requirement. At every occupied index both qualities must be available.

## 3. Identify what would justify each law separately

**Order.** Suppose the output can depend only on which values are represented in the input pair. Then (0,1) and (1,0) give the same information. The converse holds for pairs too. The theorem `support_iff_orderFree` proves this equivalence. Ignoring position is a choice about what the readout may use.

**Repetition.** Suppose the operation must choose a value absent from the input pair whenever one is available. For (0,0), only 1 is absent. For (1,1), only 0 is absent. Neither is absent for a mixed pair. The theorem `absent_iff_flips` shows that this requirement is exactly as strong as the flip law. The demand to seek an absent value is extra.

Together these requirements characterise universality by [`universal_iff_choices`](Presence/FromExperience.lean). This explains the two laws in observational terms without deriving them from observation.

## 4. Let the gate depend on the entire record

Suppose names are interchangeable. Exchanging 0 and 1 across the record and input must then exchange the output. This is an optional symmetry requirement. The record in step 1 is unchanged by the exchange.

Let k be the output on (0,1).

- Ignoring input order makes the output on (1,0) equal to k.
- Renaming both values makes the output on (1,0) the opposite of k.

Neither Boolean value equals its opposite. That rules out even the order law under these conditions. [`fixed_record_obstruction`](Presence/Selection.lean) checks this for any record fixed by exchange. It does not use the flip law.

More generally, [`neutral_universal_iff`](Presence/Selection.lean) proves that selecting a universal gate in a way that respects renaming is equivalent to selecting one side in a way that respects renaming. From a gate, read off its mixed output. From a chosen side, construct the gate in [Gates.lean](Presence/Gates.lean).

## 5. Show what would break the tie

Now give the record an order and a readable pair of presence bits at every index. Scan for the first index where exactly one value appears.

- If only 0 appears there, use 0 for both mixed inputs. Flipping the two repeated inputs then gives NOR.
- If only 1 appears there, the same recipe gives NAND.
- If no such index exists, exchanging the labels leaves every entry unchanged. Step 4 applies.

[`finite_selection_iff`](Presence/Selection.lean) proves that this test is exact for choosing a universal gate compatibly with relabelling a finite ordered record. The same algorithm works for all passing records. Its fallback on a tied record has no neutrality guarantee.

The scan chooses between gates once the construction is specified. It does not show why experience should perform that construction. This step also drops the observed-output requirement from step 2. Otherwise a singleton observation would rule out flipping.

## 6. Test a gate by observing its outputs

A different experiment is possible if observations include the results of applying one stable deterministic gate. Allow each ordered input pair to have either one recorded output or no recorded output. Assume no relation between the unobserved rows.

| Claim forced on every completion | Exact evidence needed |
|---|---|
| Flip repeated inputs | Observe (0,0) giving 1 and (1,1) giving 0. |
| Ignore input order | Observe (0,1) and (1,0) giving the same result. |
| Universal | Meet both tests. |

[Evidence.lean](Presence/Evidence.lean) proves each equivalence. The theorem `missing_row` shows that any one missing row prevents the data from forcing universality. The model permits a consistent completion of every partial table, so these results never depend on conflicting observations.

## Scope

All claims above use Lean's logic and the definitions in this repository. The negative result concerns what those premises entail. A theory of experience that independently supplied an output rule would need its own argument. The conditional constructions specify exactly which parts of that argument to examine.

[Continue with the test that removes the privilege of the first occasion](ASYMMETRY.md).
