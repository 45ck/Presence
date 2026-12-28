# Are change and restoration intrinsic to immediate experience?

**The bare fact that something appears leaves both questions open.** A present experience may itself include a felt transition. Even granting a genuine departure and return, we need a reason to identify what happened with repeated applications of the same operation.

## 1. Distinguish the experience from the rule

A light can appear steady, grow brighter or brighten and then fade back to its earlier level. Consider four claims about such a case.

| Claim | What it takes |
|---|---|
| A quality appears | A present observation |
| A change appears | Two ordered phases with different qualities |
| A return appears | A departure followed by the original quality again |
| An operation restores its input | Applying the same operation twice recovers **every** starting value |

The last claim is the one used in the [previous proof](FLIP.md#4-separate-two-tests-that-would-suffice). For a binary operation g, write `D(x) = g(x,x)`. Its two conditions are that some x changes under D, and that `D(D(x)) = x` for every x.

Notice a subtlety. The identity operation satisfies the restoration equation even though nothing moves. An actual return, as we use the word here, requires a departure. Lean proves that every Boolean gate passes at least one of the two operational tests. If it never changes an input on the diagonal then it already restores every input.

## 2. Hold the present fixed

Take the rightmost column to be the present. Grant ordered observations and a stable way of recognising A across them.

| Possible history | Earlier | Then | Now |
|---|---|---|---|
| Steady | A | A | A |
| Changed once | B | A | A |
| Left and returned | A | B | A |

All three agree now. They can also agree at every later observation. Conversely, starting at A, the histories A–B–B and A–B–A agree even about the first change and differ about the return.

[History.lean](Presence/History.lean) proves these examples for any two distinct values. In `present_only`, the present can be an **entire field of observations**. Any property of that field alone is compatible, in this model, with holding the field fixed across further occasions.

This leaves room for an experience that already presents succession within it, such as hearing a rising tone. If different ordered phases are given directly, that is evidence of a change within the episode. The constant continuation argument concerns change **between** recorded fields. It cannot remove structure within a field or settle how long an immediate experience lasts.

## 3. Test what one actual return establishes

Suppose we really observe A–B–A. Can we predict B next?

Consider three underlying states. The first looks like A, the second looks like B, and the third looks like A. A fixed rule advances through those states and then stays at the third.

| Observation | First | Second | Third | Fourth |
|---|---|---|---|---|
| State | Start | Middle | Finish | Finish |
| Appearance | A | B | A | A |

The first A is followed by B. The next A is followed by A. The appearance has returned, yet its successor depends on information the appearance leaves out. The theorem `visible_return_without_visible_rule` checks this example.

The problem persists for arbitrarily long records. Given any finite Boolean history ending at A, we can keep all its entries and append either B–A or B–B. The next change is the same in both continuations. Only one restores A on the following step. This is `same_prefix_opposite_futures`. It applies when no law restricts the continuations. It leaves every already observed return intact.

## 4. Find a sufficient condition without assuming reversal

Suppose exactly two values are possible and **equal observed values always have equal successors**. This permits steady behaviour and one-way change, so it does not presuppose reversal.

Now grant a change from A to B followed by a return to A at *any* later point.

1. If B were followed by B, every later value would be B. The same successor must keep recurring.
2. That would prevent the observed return.
3. Only A remains as the successor of B.
4. Both successors are now fixed. A goes to B and B goes to A.

Thus the first return must occur on the very next step after reaching B, and the whole sequence alternates. The converse holds as well. [Dynamics.lean](Presence/Dynamics.lean) proves this equivalence in `return_iff_alternates`.

The two-value restriction matters. A fixed three-value cycle A–B–C–A returns after three steps and fails to restore A after two. [Checks.lean](Checks.lean) verifies this boundary.

## 5. Connect the sequence to self-combination

An alternating sequence alone does not identify what produced it. Add the specific premise that every observed step is one application of the same D to the current value. In Lean, `Driven s g` means `s (n+1) = g (s n) (s n)` at every index.

Under this premise, Lean proves the exact equivalence

```lean
theorem return_iff_tests (h : Driven s g) :
    Returns s ↔ Restores g ∧ ChangesSome g
```

The observed departure and return exercise both possible inputs. If all we see is 0 forever, even infinite observation can leave **both** tests unsettled. AND and XOR produce this same constant run from 0. AND keeps 1 and XOR sends 1 to 0. AND restores without changing anything. XOR changes an input and fails restoration.

Even a perfect alternating run never tests the mixed inputs of g. A rule that ignores its second input can match the entire run. The [earlier result on universality](Presence/Combination.lean) still needs evidence that both inputs matter.

## 6. Ask exactly what came back

Suppose a fixed observation map gives each underlying state its visible quality. Different readings guarantee different states, since one state cannot have two readings under that map. Equal readings can come from distinct states.

[Observation.lean](Presence/Observation.lean) proves a precise limit. With decidable equality of qualities and at least one visible contrast, a visible departure and return guarantees the same underlying endpoints for **every possible triple** exactly when the observation map distinguishes every pair of states. A particular process may restrict which triples can occur.

For example, a counter can advance by one forever while a lamp alternates with each increment. Its visible quality returns every two steps. The counter never returns. This distinction matters whenever the word “restoration” shifts from an experienced quality to the whole state that produced it.

## Scope

These are implications and counterexamples in explicitly defined models. The reasoning uses Lean's logic. The ordered histories use natural numbers to index observations. Neither that order nor a particular operation is derived from the bare occurrence of experience. The outstanding question is whether a given experience itself supplies ordered phases and a reason to expect the same visible successor each time.

See the [build instructions](README.md#check-it-locally) and [axiom audit](Audit.lean).
