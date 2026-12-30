# Tactics {#Theorem-Proving-in-Lean-4--Tactics}

In this chapter, we describe an alternative approach to constructing proofs, using *tactics*.  A proof term is a representation of a mathematical proof; tactics are commands, or instructions, that describe how to build such a proof. Informally, you might begin a mathematical proof by saying “to prove the forward direction, unfold the definition, apply the previous lemma, and simplify.” Just as these are instructions that tell the reader how to find the relevant proof, tactics are instructions that tell Lean how to construct a proof term. They naturally support an incremental style of writing proofs, in which you decompose a proof and work on goals one step at a time.

We will describe proofs that consist of sequences of tactics as “tactic-style” proofs, to contrast with the ways of writing proof terms we have seen so far, which we will call “term-style” proofs. Each style has its own advantages and disadvantages. For example, tactic-style proofs can be harder to read, because they require the reader to predict or guess the results of each instruction. But they can also be shorter and easier to write. Moreover, tactics offer a gateway to using Lean's automation, since automated procedures are themselves tactics.

{{#include tactics/_entering-tactic-mode.md}}

{{#include tactics/_basic-tactics.md}}

{{#include tactics/_more-tactics.md}}

{{#include tactics/_structuring-tactic-proofs.md}}

{{#include tactics/_tactic-combinators.md}}

{{#include tactics/_rewriting.md}}

{{#include tactics/_using-the-simplifier.md}}

{{#include tactics/_split-tactic.md}}

{{#include tactics/_extensible-tactics.md}}

{{#include tactics/_exercises.md}}
