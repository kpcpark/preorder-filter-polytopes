module

public import PreorderFilter.Statement
public import PreorderFilter.TreeFlow
public import PreorderFilter.Postnikov
public import PreorderFilter.MagicDisproof
public import PreorderFilter.MagicShadows
public import PreorderFilter.MagicSharp
public import PreorderFilter.Rank2Bridge
public import PreorderFilter.LaguerreDisproof
public import PreorderFilter.InfiniteFamily
public import PreorderFilter.Boundaries
public import PreorderFilter.Problem64
public import PreorderFilter.CubeAug
public import PreorderFilter.Master

/-!
# PreorderFilter

Thin zero-declaration root barrel importing all 13 acyclic Lean 4.36.0 modules for
*Disproving Magic Positivity and Polymatroid Real-Rootedness Conjectures on
Preorder-Filter Polytopes* (resolving `Conjecture 6.1`, `Conjecture 6.3`, and the
cycle-colored permutation integrality model of `Problem 6.4` of Warut Thawinrak,
`arXiv:2612.13314v1`). All proof-free definitions and top-level `: Prop`
specifications live in `PreorderFilter/Statement.lean`, and all top-level proofs are
assembled in `PreorderFilter/Master.lean` (`preorderFilterMaster`).
-/
