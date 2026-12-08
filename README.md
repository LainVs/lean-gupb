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
lake build          # → Build completed successfully (20 jobs)
```

Toolchain: `leanprover/lean4:v4.36.0`. No external dependencies.

Final axiom audit (`QuantumUPB/Main.lean`), all 13 flagship theorems:

```
[propext, Classical.choice, Quot.sound]   — no sorryAx, no native_decide

### Complete axiom partition (all 96 theorems, live-kernel scan)

Measured via `lake env lean` with `#print axioms` for every declaration (not a sample,
not the build cache); 96/96 classified.

| trust base | count | choice-free |
|---|---|---|
| no axioms at all | 25 | yes |
| `[propext]` only | 7 | yes |
| `[propext, Quot.sound]` | 23 | yes |
| `[propext, Classical.choice, Quot.sound]` | 41 | no |

**55 / 96 (57.3%) declarations are choice-free**; zero `sorryAx`, zero `native_decide`.
The 25 zero-axiom results include the algebraic core (`hd_add_*`, `hd_mul_*`,
`ofIntK_*`, `conj_*`) and `inner_self_ne_zero`, the anisotropy step the parity bound uses.

```

## Modules

| file | contents |
|---|---|
| `Core.lean` | `HermitianDomain`; Kronecker inner-product factorization; bipartite/tripartite UPB and GUPB definitions; integer `SpanCert` + `UnextTree` certificate engine; soundness theorems; Bennett-1999 tiles-UPB regression test |
| `LowerBound.lean` | `tripartite_gupb_lower_bound`: **2m ≥ d₁d₂+d₁d₃+d₂d₃−1**; corollaries m≥16 (3⊗3⊗4), m≥13 (3⊗3⊗3), m≥20 (3⊗4⊗4), m≥24 (4⊗4⊗4) |
| `Tight334.lean` | m=16 rigidity: exact (4,4,7)-regularity + edge-disjoint K₁₆ decomposition + hyperplane bounds |
| `Tight334b.lean` | saturation ladder: party-1/2 lines ≤3, party-3 lines ≤5, party-3 planes ≤6 |
| `Tight334c.lean` | 3D cross-product algebra; common-orthogonal-collinearity; C₄-dichotomy (quotient orthogonality graphs are C₄-free) |
| `ParityBound.lean` | `AnisotropicHermitianField`; handshaking-parity strengthening = the N=3 specialization of Shi et al. Eq. (29) (`2m ≥ Σ d_i d_j + 1`), restated in decidable mod-4 form; corollaries m≥24 (3⊗4⊗5), m≥32 (3⊗5⊗6), m≥54 (5⊗6⊗7) |
| `Coupling334.lean` | **genuinely tripartite coupling at m=16**: party-1 collinear twins have identical 4-vertex `G₁`-neighbourhoods; are orthogonal on **exactly one** of party 2/3; and have ≥2 (resp. ≥4 under party-2 orthogonality) common party-3 orthogonal neighbours |
| `Main.lean` | unified `gupb_334_m16_structure` + final 13-theorem axiom audit |

## Novelty & attribution (checked against literature, 2026-12-08)

**Honest positioning: this is a formalization result, not new mathematics.** The heterogeneous
tripartite GUPB lower bound `2m ≥ Σ_{i<j} d_i d_j − 1`, its handshaking-parity strengthening,
and the tight-boundary regularity are due to **Shi, Bai, Zhang, Zhao, Chiribella, Phys. Rev.
Research 5, 033144 (2023), arXiv:2303.02553** — confirmed by reading that paper's abstract
("we derive a lower bound on the size of any GUPB, significantly improving over the state of
the art"; "every minimal GUPB saturating our bound must be associated to regular graphs").
We do **not** claim these as our theorems.

What is genuinely contributed here:

- **First** Lean-4 formalization of UPB/GUPB (zero collision confirmed by web check).
- **Exact axiom separation** along a three-tier hierarchy: `HermitianDomain` (certificate
  checking), `HermitianField` (degree bound, regularity, saturation, C₄-dichotomy), and
  `AnisotropicHermitianField` (the parity strengthening needs precisely ⟨v,v⟩=0 ⟹ v=0, and
  nothing more — no positive-definiteness).
- A **zero-trust integer certificate engine** (`checkTripartiteGUPB_sound`) that turns the
  subset-rank unextendibility criterion (Bennett 1999; Shi et al. Lemma 1) into
  kernel-checkable constructive proofs; regression-checked on the Bennett Tiles UPB.
- Machine-checked **m=16 rigidity + C₄-free quotient classification** for 3⊗3⊗4, using
  Prop-level counting (`countProp`) to bypass undecidable equality over abstract fields.
- An explicit **single-party obstruction** `C₅(2⁵) ⊔ K₃(2³)` realized in ℝ³, proving that
  single-party local bounds cannot exclude m=16 — a formally checked limit on the method.

## Bracket for 3⊗3⊗4

Lower bound m≥16 (Shi et al. 2023, formalized here); padding upper bound
`d₁d₂d₃ − 13 = 36 − 13 = 23` (Shi et al. 2026, arXiv:2608.12785, Eq. (4)). The true minimum
lies in **[16, 23]** — still open; narrowing it from below requires genuine tripartite
coupling.

## 3⊗3⊗3 context

Minimum GUPB cardinality in 3⊗3⊗3 is 14 (Demianowicz arXiv:2509.26135: 13 impossible;
arXiv:2608.12785: 14 exists). Our `gupb_333_ge_13` is consistent with this.

## License
Apache-2.0.
