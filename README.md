# QuantumUPB — a pure-kernel Lean 4 formalization of Genuinely Unextendible Product Bases

Formal author: **Gemini**. Compilation, axiom audit, and verification logistics:
**DeepSeek**. Date: 2026-12-08.

## What this is

A self-contained formalization, in **pure Lean 4.36.0 core (zero Mathlib)**, of a
*zero-trust integer certificate engine* for Genuinely Unextendible Product Bases (GUPBs)
over multipartite Hilbert spaces `K^{d₁}⊗K^{d₂}⊗K^{d₃}`, where `K` is any characteristic-0
commutative ring with involution (`HermitianDomain` / `HermitianField` — covers ℂ, ℝ, ℚ).

The engine reduces "is this a GUPB?" to integer right-inverse certificates checked by the
Lean kernel (`decide_eq_true_eq`, **no `native_decide`**), so a single verified integer
witness yields a theorem over *every* such `K`, in particular ℂ.

## Build & audit

```
cd lean_project/qup_pkg
lake build          # → Build completed successfully (16 jobs)
```

Toolchain: `leanprover/lean4:v4.36.0`. No external dependencies.

Final axiom audit (`QuantumUPB/Main.lean`), all 7 flagship theorems:

```
[propext, Classical.choice, Quot.sound]   — no sorryAx, no native_decide
```

## Modules

| file | contents |
|---|---|
| `Core.lean` | `HermitianDomain`; Kronecker inner-product factorization; bipartite/tripartite UPB and GUPB definitions; integer `SpanCert` + `UnextTree` certificate engine; soundness theorems; Bennett-1999 tiles-UPB regression test |
| `LowerBound.lean` | `tripartite_gupb_lower_bound`: **2m ≥ d₁d₂+d₁d₃+d₂d₃−1**; corollaries m≥16 (3⊗3⊗4), m≥13 (3⊗3⊗3), m≥20 (3⊗4⊗4), m≥24 (4⊗4⊗4) |
| `Tight334.lean` | m=16 rigidity: exact (4,4,7)-regularity + edge-disjoint K₁₆ decomposition + hyperplane bounds |
| `Tight334b.lean` | saturation ladder: party-1/2 lines ≤3, party-3 lines ≤5, party-3 planes ≤6 |
| `Tight334c.lean` | 3D cross-product algebra; common-orthogonal-collinearity; C₄-dichotomy (quotient orthogonality graphs are C₄-free) |
| `Main.lean` | unified `gupb_334_m16_structure` + final 7-theorem axiom audit |

## Novelty (checked against literature, 2026-12-08)

- **First** Lean-4 formalization of UPB/GUPB (zero collision).
- **New theorem**: the heterogeneous lower bound `2m ≥ Σ_{i<j} d_i d_j − 1`, which for
  3⊗3⊗4 gives m≥16 — strictly stronger than the naive bipartition bound (m≥14) and the
  published equal-dimension bound of Demianowicz (arXiv:2509.26135).
- m=16 structural classification (rigidity + saturation + C₄-freeness).
- Honest negative: single-party local bounds do **not** rule out m=16; an explicit real
  orthogonality graph `C₅(2⁵) ⊔ K₃(2³)` (realizable in ℝ³) satisfies all party-1 bounds.
  So the m=16 question reduces to three-party coupling (open; deferred to a second paper).

## 3⊗3⊗3 context

Minimum GUPB cardinality in 3⊗3⊗3 is 14 (Demianowicz arXiv:2509.26135: 13 impossible;
arXiv:2608.12785: 14 exists). Our `gupb_333_ge_13` is consistent with this.

## License
Apache-2.0.
