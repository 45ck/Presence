# Could an asymmetry in experience justify both laws?

**An asymmetry can help us choose a gate. It does not force the gate to follow either law.** The difference is visible even when we agree on which quality has priority and insist that both inputs matter.

The [earlier construction](DERIVATION.md) chose the first occasion on which just one quality appeared. This investigation removes the privilege of going first. It also tests the stronger suggestion that the experience already singles out a quality, however it does so.

## 1. Say what would count as intrinsic

We use two qualities, A and B. An occasion records whether each is present. An occasion could be a position in a field rather than a moment in time. We can ask three distinct questions about symmetry.

| Change | Requirement under test |
|---|---|
| Rearrange the record of occasions | The selected operation stays the same if list order is incidental. |
| Exchange the names A and B everywhere | The output follows the renaming when the record and both inputs do. |
| Exchange the two inputs to the operation | The output stays the same. This is the proposed order law. |

We call a record **unbalanced** when exchanging A and B changes it in a way no reordering can undo. This tests for a preference carried by the contents and their multiplicities. It does not test every possible meaning of intrinsic asymmetry.

An actual experience could have an essential time order, a centre of attention, or other structure. If so, ignoring that structure loses information. The claim here is about what follows from presence and the recorded features alone.

## 2. Try to prove that presence requires a preferred side

Consider a single appearance of A and B together. Exchanging their names leaves the record unchanged. It is present and contains a distinction.

We can go further. Consider three occasions.

| Occasion | Original | After exchanging A and B |
|---|---|---|
| 1 | A alone | B alone |
| 2 | B alone | A alone |
| 3 | Both | Both |

Each quality appears alone, appears twice, and appears alongside the other. Exchanging the names only interchanges the first two rows. The first-solo rule gives different answers depending on which row comes first.

[Intrinsic.lean](Presence/Intrinsic.lean) verifies the single-occasion example, the three recorded features and the failure of the ordered choice to survive a permutation. These examples disprove necessity in this model. They do not establish whether perfectly balanced conscious experiences occur in nature.

## 3. Find the exact boundary for selection

Joint appearances and empty rows stay fixed when the names change. Only the counts of the two kinds of solo appearance can change.

- Equal solo counts let us match every exchanged row with an original row.
- Unequal counts prevent such a matching. We can select the more frequent solo quality. Choosing the less frequent one would also respect both symmetries.

Why does a tie matter? If the record stays the same up to reordering, consider the response to inputs A and B. Exchanging the input positions must keep the answer by the order law. Exchanging the names must switch the answer. Those operations give the same input pair on an equivalent record. No Boolean result can do both.

Conversely, with unequal counts, use the more frequent side on mixed inputs and flip repeated inputs. That constructs a universal gate.

The theorem `selection_iff` proves the exact equivalence for a finite record, its relabelling and permutations. The algorithm `byCount` works uniformly across all unbalanced records. It makes no neutrality promise on ties. Counting and the two symmetry requirements are explicit tools of the test.

## 4. Grant the asymmetry outright

Suppose A has priority. It might be the more frequent quality, the subject of attention, or a directly given feature. Set aside its origin. Here are two rules with the **same** treatment of A and the **same** responses to mixed inputs.

| Input | Flip repeats, prefer A on a tie | Keep repeats, prefer A on a tie |
|---|---|---|
| A, A | B | A |
| A, B | A | A |
| B, A | A | A |
| B, B | A | B |

Both rules ignore input order. Each input can change the output while the other is held fixed. Both rules follow a renamed preference. Yet only the first flips repeats. This pair works for either preferred value, independently of how we chose it.

A third rule returns A only when the first input is A and the second is B. Otherwise it returns B. Both inputs matter and reversing a mixed pair changes the answer. A preferred side therefore does not require the order law either.

[Combination.lean](Presence/Combination.lean) checks these examples in `same_anchor_opposite_diagonals` and `directed_counterexample`. It also establishes a positive result. **Once repeated inputs flip, genuine dependence on both inputs forces input-order symmetry.** If the two mixed outputs differed, the gate would simply negate one input and ignore the other.

## 5. Test whether using the entire record changes the result

Fix any unbalanced record and any desired binary Boolean table. Use the relative frequency of the solo qualities to orient the table. If that orientation reverses, exchange both input labels and the output label together. This gives a rule unchanged by reordering and compatible with renaming on every unbalanced record.

[Orientation.lean](Presence/Orientation.lean) proves in `any_table` that **all 16 tables** can occur at that fixed record as we vary the rule. Each rule is defined across records. A single rule is not claimed to give all 16 answers on the same record. The theorem `no_record_forces_both` separates the ability to construct a universal gate from the claim that every admissible readout is universal.

An asymmetry between a subject and an object, or between occurring and not occurring, could be important. If that feature is unchanged by interchanging A and B, it cannot break their tie. The theorem `unchanged_background` allows any such fixed background. A relation that specifically singles out A belongs instead to the stronger test in step 4.

## 6. Require an answer already present in experience

A different proposal is to require that whenever the inputs appear together, the output must already be present at that occasion. Apply this to a repeated input A. The flip law would require B to be present wherever A is. Applying it to B gives the converse.

Every occupied occasion must now contain both values. Exchanging labels fixes the record exactly. A label-neutral readout then fails the order law by step 3. The theorem `observed_neutral_impossible` proves this for arbitrary index types, without counting, finiteness or a reordering requirement.

This last obstruction is conditional. A gate that produces a new result need not be confined to what was already present.

## What is still missing?

Even a genuinely preferred side does not explain **why two matching inputs should produce their opposite**. For a Boolean operation that really uses both inputs, proving that one further principle would suffice. The examples above prevent us from silently importing it through the word “asymmetry.”

The [next argument](FLIP.md) tests whether creating a new pair requires a change of quality and isolates two conditions that would imply reversal.

To reproduce the checks, follow the [build instructions](README.md#check-it-locally). The [test cases](Checks.lean) include a tied record, exchanged labels, reordered occasions, empty rows and distinct responses with the same preference.
