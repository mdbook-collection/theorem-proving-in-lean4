# Exercises {#Theorem-Proving-in-Lean-4--Tactics--Exercises}

1. Go back to the exercises in [Propositions and Proofs](../propositions-and-proofs/index.md#propositions-and-proofs) and [Quantifiers and Equality](../quantifiers-and-equality/index.md#quantifiers-and-equality) and redo as many as you can now with tactic proofs, using also `rw` and `simp` as appropriate.
2. Use tactic combinators to obtain a one-line proof of the following:

```lean
example (p q r : Prop) (hp : p)
        : (p ∨ q ∨ r) ∧ (q ∨ p ∨ r) ∧ (q ∨ r ∨ p) := by
  sorry
```
