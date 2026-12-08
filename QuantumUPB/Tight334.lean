import QuantumUPB.Core
import QuantumUPB.LowerBound

namespace QuantumUPB

open HermitianDomain

section Tight334

variable {K : Type u} [HermitianField K]

/-! ## 1. Classical Prop-Level Finite Counting & General Hyperplane Saturation Bound -/

noncomputable def propToBool (P : Prop) : Bool :=
  @ite Bool P (Classical.propDecidable P) true false

theorem propToBool_eq_true (P : Prop) : propToBool P = true ↔ P := by
  unfold propToBool
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun hc => by contradiction, fun hp => absurd hp h⟩

def filterFinGo {m : Nat} (p : Fin m → Bool) : (k : Nat) → k ≤ m → List (Fin m)
  | 0, _ => []
  | k + 1, hk =>
    let rest := filterFinGo p k (by omega)
    if p ⟨k, by omega⟩ then ⟨k, by omega⟩ :: rest else rest

def filterFin {m : Nat} (p : Fin m → Bool) : List (Fin m) :=
  filterFinGo p m (Nat.le_refl m)

def countFinB {m : Nat} (p : Fin m → Bool) : Nat :=
  (filterFin p).length

noncomputable def countProp {m : Nat} (P : Fin m → Prop) : Nat :=
  countFinB (fun i => propToBool (P i))

private theorem filterFinGo_mem {m : Nat} (p : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (i : Fin m),
      i ∈ filterFinGo p k hk ↔ (i.val < k ∧ p i = true)
  | 0, _, i => by simp [filterFinGo]
  | k + 1, hk, i => by
    simp only [filterFinGo]
    cases hp : p ⟨k, by omega⟩
    · simp only [Bool.false_eq_true, ite_false, filterFinGo_mem p k (by omega)]
      constructor
      · intro ⟨hlt, hpi⟩; exact ⟨by omega, hpi⟩
      · intro ⟨hlt, hpi⟩
        have hne : i.val ≠ k := by
          intro heq
          have hfeq : i = ⟨k, by omega⟩ := Fin.ext heq
          rw [hfeq, hp] at hpi
          contradiction
        exact ⟨by omega, hpi⟩
    · simp only [ite_true, List.mem_cons, filterFinGo_mem p k (by omega)]
      constructor
      · intro h
        rcases h with heq | ⟨hlt, hpi⟩
        · rw [heq]; exact ⟨Nat.lt_succ_self k, hp⟩
        · exact ⟨by omega, hpi⟩
      · intro ⟨hlt, hpi⟩
        by_cases heq : i.val = k
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨by omega, hpi⟩

private theorem filterFin_mem {m : Nat} (p : Fin m → Bool) (i : Fin m) :
    i ∈ filterFin p ↔ p i = true := by
  have h := filterFinGo_mem p m (Nat.le_refl m) i
  simp [filterFin, i.isLt] at h
  exact h

private theorem filterFinGo_len_succ {m : Nat} (p : Fin m → Bool) (k : Nat) (hk : k + 1 ≤ m) :
    (filterFinGo p (k + 1) hk).length =
      (filterFinGo p k (by omega)).length + (if p ⟨k, by omega⟩ then 1 else 0) := by
  simp only [filterFinGo]
  cases p ⟨k, by omega⟩ <;> simp

private theorem countFinB_add_not {m : Nat} (p : Fin m → Bool) :
    countFinB p + countFinB (fun i => !p i) = m := by
  have hgo : ∀ (k : Nat) (hk : k ≤ m),
      (filterFinGo p k hk).length + (filterFinGo (fun i => !p i) k hk).length = k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [filterFinGo_len_succ p k hk, filterFinGo_len_succ (fun i => !p i) k hk]
      have hih := ih (by omega)
      have hstep : (if p ⟨k, by omega⟩ then 1 else 0) +
                   (if !p ⟨k, by omega⟩ then 1 else 0) = 1 := by
        cases p ⟨k, by omega⟩ <;> rfl
      omega
  exact hgo m (Nat.le_refl m)

private theorem list_mem_get {α : Type} :
    ∀ (l : List α) (x : α), x ∈ l → ∃ r : Fin l.length, l[r] = x
  | [], _, h => by simp at h
  | a :: rest, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · rcases list_mem_get rest x hmem with ⟨r, hr⟩
      exact ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, hr⟩

/-- **General Hyperplane Saturation Bound:**
In any bipartite UPB `B` of size `m` in `K^{dA} ⊗ K^{dB}`, ANY nonzero vector `x : Vec K dA`
is orthogonal to at most `m - dB` states of `B` on party `A`. -/
theorem bipartite_orth_count_le_any {dA dB m : Nat} {B : Fin m → ProdState2 K dA dB}
    (hunext : IsUnextendible2 B) {x : Vec K dA} (hnz : NonzeroVec x)
    (pA : Fin m → Bool)
    (hpA : ∀ j : Fin m, pA j = true ↔ inner (B j).a x = zero) :
    countFinB pA ≤ m - dB := by
  let notA := filterFin (fun j => !pA j)
  have hsum : countFinB pA + notA.length = m := countFinB_add_not pA
  by_cases hge : dB ≤ notA.length
  · omega
  · exfalso
    have hlt : notA.length < dB := by omega
    let vecsB : Fin notA.length → Vec K dB := fun r => (B notA[r]).b
    have ⟨y, hny, horthY⟩ := exists_nonzero_orth_of_lt notA.length dB hlt vecsB
    have hfull : ∀ j : Fin m, inner (B j).a x = zero ∨ inner (B j).b y = zero := by
      intro j
      cases hj : pA j
      · right
        have hmem : j ∈ notA := (filterFin_mem (fun t => !pA t) j).2 (by simp [hj])
        rcases list_mem_get notA j hmem with ⟨r, hr⟩
        have h0 := horthY r
        dsimp only [vecsB] at h0
        rw [hr] at h0
        exact h0
      · exact Or.inl ((hpA j).1 hj)
    rcases hunext x y hfull with hA0 | hB0
    · rcases hnz with ⟨c, hc⟩; exact hc (hA0 c)
    · rcases hny with ⟨c, hc⟩; exact hc (hB0 c)

private theorem filterFinGo_sum_ge_cover {m : Nat} (p1 p2 p3 : Fin m → Bool)
    (i0 : Fin m)
    (hcov : ∀ j : Fin m, j ≠ i0 → p1 j = true ∨ p2 j = true ∨ p3 j = true) :
    ∀ (k : Nat) (hk : k ≤ m),
      (if i0.val < k then k - 1 else k) ≤
        (filterFinGo p1 k hk).length +
        (filterFinGo p2 k hk).length +
        (filterFinGo p3 k hk).length := by
  intro k hk
  induction k with
  | zero => simp [filterFinGo]
  | succ k ih =>
    have hih := ih (by omega)
    rw [filterFinGo_len_succ p1 k hk, filterFinGo_len_succ p2 k hk, filterFinGo_len_succ p3 k hk]
    by_cases heq : i0.val = k
    · have hlt1 : i0.val < k + 1 := by omega
      have hnot : ¬ (i0.val < k) := by omega
      simp only [hnot, ite_false] at hih
      simp only [hlt1, ite_true]
      omega
    · have hne : (⟨k, by omega⟩ : Fin m) ≠ i0 := fun h => heq (congrArg Fin.val h).symm
      have hinc : 1 ≤ (if p1 ⟨k, by omega⟩ then 1 else 0) +
                      (if p2 ⟨k, by omega⟩ then 1 else 0) +
                      (if p3 ⟨k, by omega⟩ then 1 else 0) := by
        rcases hcov ⟨k, by omega⟩ hne with h1 | h2 | h3
        · rw [h1]; simp only [ite_true]; omega
        · rw [h2]; simp only [ite_true]; omega
        · rw [h3]; simp only [ite_true]; omega
      by_cases hlt : i0.val < k
      · have hlt1 : i0.val < k + 1 := by omega
        simp only [hlt, ite_true] at hih
        simp only [hlt1, ite_true]
        omega
      · have hnot1 : ¬ (i0.val < k + 1) := by omega
        simp only [hlt, ite_false] at hih
        simp only [hnot1, ite_false]
        omega

private theorem filterFinGo_sum_ge_of_overlap {m : Nat} (p1 p2 p3 : Fin m → Bool)
    (i0 j0 : Fin m) (hj0 : j0 ≠ i0)
    (hcov : ∀ j : Fin m, j ≠ i0 → p1 j = true ∨ p2 j = true ∨ p3 j = true)
    (hov : 2 ≤ (if p1 j0 then 1 else 0) + (if p2 j0 then 1 else 0) + (if p3 j0 then 1 else 0)) :
    ∀ (k : Nat) (hk : k ≤ m), j0.val < k →
      (if i0.val < k then k - 1 else k) + 1 ≤
        (filterFinGo p1 k hk).length +
        (filterFinGo p2 k hk).length +
        (filterFinGo p3 k hk).length := by
  intro k hk hjk
  induction k with
  | zero => omega
  | succ k ih =>
    rw [filterFinGo_len_succ p1 k hk, filterFinGo_len_succ p2 k hk, filterFinGo_len_succ p3 k hk]
    by_cases hjk_eq : j0.val = k
    · have hbase := filterFinGo_sum_ge_cover p1 p2 p3 i0 hcov k (by omega)
      have hjfeq : (⟨k, by omega⟩ : Fin m) = j0 := Fin.ext hjk_eq.symm
      rw [hjfeq]
      have hne_ik : i0.val ≠ k := fun h => hj0 (Fin.ext (hjk_eq.trans h.symm))
      by_cases hlt : i0.val < k
      · have hlt1 : i0.val < k + 1 := by omega
        simp only [hlt, ite_true] at hbase
        simp only [hlt1, ite_true]
        omega
      · have hnot1 : ¬ (i0.val < k + 1) := by omega
        simp only [hlt, ite_false] at hbase
        simp only [hnot1, ite_false]
        omega
    · have hih := ih (by omega) (by omega)
      by_cases heq : i0.val = k
      · have hlt1 : i0.val < k + 1 := by omega
        have hnot : ¬ (i0.val < k) := by omega
        simp only [hnot, ite_false] at hih
        simp only [hlt1, ite_true]
        omega
      · have hne : (⟨k, by omega⟩ : Fin m) ≠ i0 := fun h => heq (congrArg Fin.val h).symm
        have hinc : 1 ≤ (if p1 ⟨k, by omega⟩ then 1 else 0) +
                        (if p2 ⟨k, by omega⟩ then 1 else 0) +
                        (if p3 ⟨k, by omega⟩ then 1 else 0) := by
          rcases hcov ⟨k, by omega⟩ hne with h1 | h2 | h3
          · rw [h1]; simp only [ite_true]; omega
          · rw [h2]; simp only [ite_true]; omega
          · rw [h3]; simp only [ite_true]; omega
        by_cases hlt : i0.val < k
        · have hlt1 : i0.val < k + 1 := by omega
          simp only [hlt, ite_true] at hih
          simp only [hlt1, ite_true]
          omega
        · have hnot1 : ¬ (i0.val < k + 1) := by omega
          simp only [hlt, ite_false] at hih
          simp only [hnot1, ite_false]
          omega

/-! ## 2. Exact Rigidity Theorems for `3 ⊗ 3 ⊗ 4` at the Tight Boundary `m = 16` -/

noncomputable def orthDeg1 {m : Nat} (B : Fin m → ProdState3 K 3 3 4) (i : Fin m) : Nat :=
  countProp (fun j => inner (B j).v1 (B i).v1 = zero)

noncomputable def orthDeg2 {m : Nat} (B : Fin m → ProdState3 K 3 3 4) (i : Fin m) : Nat :=
  countProp (fun j => inner (B j).v2 (B i).v2 = zero)

noncomputable def orthDeg3 {m : Nat} (B : Fin m → ProdState3 K 3 3 4) (i : Fin m) : Nat :=
  countProp (fun j => inner (B j).v3 (B i).v3 = zero)

/-- **Theorem 1 (Exact `(4, 4, 7)`-Regularity):**
In any size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴` (in particular `ℂ³ ⊗ ℂ³ ⊗ ℂ⁴`),
every state has orthogonality degrees strictly equal to `4` on party 1, `4` on party 2,
and `7` on party 3. -/
theorem gupb_334_m16_regular {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) (i : Fin 16) :
    orthDeg1 B i = 4 ∧ orthDeg2 B i = 4 ∧ orthDeg3 B i = 7 := by
  let p1 : Fin 16 → Bool := fun j => propToBool (inner (B j).v1 (B i).v1 = zero)
  let p2 : Fin 16 → Bool := fun j => propToBool (inner (B j).v2 (B i).v2 = zero)
  let p3 : Fin 16 → Bool := fun j => propToBool (inner (B j).v3 (B i).v3 = zero)
  have hb1 : countFinB p1 ≤ 4 :=
    bipartite_orth_count_le_any hg.2.2.2.1 (hg.2.1 i).1 p1
      (fun j => propToBool_eq_true (inner (B j).v1 (B i).v1 = zero))
  have hb2 : countFinB p2 ≤ 4 :=
    bipartite_orth_count_le_any hg.2.2.2.2.1 (hg.2.1 i).2.1 p2
      (fun j => propToBool_eq_true (inner (B j).v2 (B i).v2 = zero))
  have hb3 : countFinB p3 ≤ 7 :=
    bipartite_orth_count_le_any hg.2.2.2.2.2 (hg.2.1 i).2.2 p3
      (fun j => propToBool_eq_true (inner (B j).v3 (B i).v3 = zero))
  have hcov : ∀ j : Fin 16, j ≠ i → p1 j = true ∨ p2 j = true ∨ p3 j = true := by
    intro j hj
    rcases hg.2.2.1 j i hj with h1 | h2 | h3
    · exact Or.inl ((propToBool_eq_true _).2 h1)
    · exact Or.inr (Or.inl ((propToBool_eq_true _).2 h2))
    · exact Or.inr (Or.inr ((propToBool_eq_true _).2 h3))
  have hsum := filterFinGo_sum_ge_cover p1 p2 p3 i hcov 16 (Nat.le_refl 16)
  simp only [i.isLt, ite_true] at hsum
  change 15 ≤ countFinB p1 + countFinB p2 + countFinB p3 at hsum
  have h1 : countFinB p1 = 4 := by omega
  have h2 : countFinB p2 = 4 := by omega
  have h3 : countFinB p3 = 7 := by omega
  exact ⟨h1, h2, h3⟩

/-- **Theorem 2 (Strict Pairwise Edge-Disjoint Decomposition of `K₁₆`):**
In any size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴`, no two distinct states can be orthogonal on more
than one party; hence the three orthogonality graphs partition `E(K₁₆)` into edge-disjoint
`4`-regular, `4`-regular, and `7`-regular spanning subgraphs. -/
theorem gupb_334_m16_edge_disjoint {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) {i j : Fin 16} (hij : j ≠ i) :
    ¬ (inner (B j).v1 (B i).v1 = zero ∧ inner (B j).v2 (B i).v2 = zero) ∧
    ¬ (inner (B j).v1 (B i).v1 = zero ∧ inner (B j).v3 (B i).v3 = zero) ∧
    ¬ (inner (B j).v2 (B i).v2 = zero ∧ inner (B j).v3 (B i).v3 = zero) := by
  let p1 : Fin 16 → Bool := fun r => propToBool (inner (B r).v1 (B i).v1 = zero)
  let p2 : Fin 16 → Bool := fun r => propToBool (inner (B r).v2 (B i).v2 = zero)
  let p3 : Fin 16 → Bool := fun r => propToBool (inner (B r).v3 (B i).v3 = zero)
  have hb1 : countFinB p1 ≤ 4 :=
    bipartite_orth_count_le_any hg.2.2.2.1 (hg.2.1 i).1 p1
      (fun r => propToBool_eq_true (inner (B r).v1 (B i).v1 = zero))
  have hb2 : countFinB p2 ≤ 4 :=
    bipartite_orth_count_le_any hg.2.2.2.2.1 (hg.2.1 i).2.1 p2
      (fun r => propToBool_eq_true (inner (B r).v2 (B i).v2 = zero))
  have hb3 : countFinB p3 ≤ 7 :=
    bipartite_orth_count_le_any hg.2.2.2.2.2 (hg.2.1 i).2.2 p3
      (fun r => propToBool_eq_true (inner (B r).v3 (B i).v3 = zero))
  have hcov : ∀ r : Fin 16, r ≠ i → p1 r = true ∨ p2 r = true ∨ p3 r = true := by
    intro r hr
    rcases hg.2.2.1 r i hr with h1 | h2 | h3
    · exact Or.inl ((propToBool_eq_true _).2 h1)
    · exact Or.inr (Or.inl ((propToBool_eq_true _).2 h2))
    · exact Or.inr (Or.inr ((propToBool_eq_true _).2 h3))
  have hno_overlap :
      2 ≤ (if p1 j then 1 else 0) + (if p2 j then 1 else 0) + (if p3 j then 1 else 0) → False := by
    intro hov
    have hsum := filterFinGo_sum_ge_of_overlap p1 p2 p3 i j hij hcov hov 16 (Nat.le_refl 16) j.isLt
    simp only [i.isLt, ite_true] at hsum
    change 16 ≤ countFinB p1 + countFinB p2 + countFinB p3 at hsum
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    apply hno_overlap
    have hp1 : p1 j = true := (propToBool_eq_true _).2 h1
    have hp2 : p2 j = true := (propToBool_eq_true _).2 h2
    rw [hp1, hp2]; simp only [ite_true]; omega
  · intro ⟨h1, h3⟩
    apply hno_overlap
    have hp1 : p1 j = true := (propToBool_eq_true _).2 h1
    have hp3 : p3 j = true := (propToBool_eq_true _).2 h3
    rw [hp1, hp3]; simp only [ite_true]; omega
  · intro ⟨h2, h3⟩
    apply hno_overlap
    have hp2 : p2 j = true := (propToBool_eq_true _).2 h2
    have hp3 : p3 j = true := (propToBool_eq_true _).2 h3
    rw [hp2, hp3]; simp only [ite_true]; omega

/-- **Theorem 3 (Global Hyperplane Saturation Bounds for `m = 16`):**
Every 2D plane in `K³` contains at most 4 vectors of party 1 (and at most 4 of party 2),
and every 3D hyperplane in `K⁴` contains at most 7 vectors of party 3. -/
theorem gupb_334_m16_hyperplane_bounds {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) :
    (∀ x1 : Vec K 3, NonzeroVec x1 →
      countProp (fun j => inner (B j).v1 x1 = zero) ≤ 4) ∧
    (∀ x2 : Vec K 3, NonzeroVec x2 →
      countProp (fun j => inner (B j).v2 x2 = zero) ≤ 4) ∧
    (∀ x3 : Vec K 4, NonzeroVec x3 →
      countProp (fun j => inner (B j).v3 x3 = zero) ≤ 7) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x1 hx1
    exact bipartite_orth_count_le_any hg.2.2.2.1 hx1
      (fun j => propToBool (inner (B j).v1 x1 = zero))
      (fun j => propToBool_eq_true (inner (B j).v1 x1 = zero))
  · intro x2 hx2
    exact bipartite_orth_count_le_any hg.2.2.2.2.1 hx2
      (fun j => propToBool (inner (B j).v2 x2 = zero))
      (fun j => propToBool_eq_true (inner (B j).v2 x2 = zero))
  · intro x3 hx3
    exact bipartite_orth_count_le_any hg.2.2.2.2.2 hx3
      (fun j => propToBool (inner (B j).v3 x3 = zero))
      (fun j => propToBool_eq_true (inner (B j).v3 x3 = zero))

end Tight334

end QuantumUPB

#print axioms QuantumUPB.bipartite_orth_count_le_any
#print axioms QuantumUPB.gupb_334_m16_regular
#print axioms QuantumUPB.gupb_334_m16_edge_disjoint
#print axioms QuantumUPB.gupb_334_m16_hyperplane_bounds
