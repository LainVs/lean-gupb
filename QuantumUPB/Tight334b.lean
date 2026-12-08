import QuantumUPB.Core
import QuantumUPB.LowerBound
import QuantumUPB.Tight334

namespace QuantumUPB

open HermitianDomain

section SubspaceSaturation

variable {K : Type u} [HermitianField K]

/-! ## 1. Vector Space Operations & Inner Product Linearity -/

def smulVec {d : Nat} (c : K) (u : Vec K d) : Vec K d :=
  fun j => mul c (u j)

def addVec {d : Nat} (u v : Vec K d) : Vec K d :=
  fun j => add (u j) (v j)

theorem inner_smul_left {d : Nat} (c : K) (u x : Vec K d) :
    inner (smulVec c u) x = mul (conj c) (inner u x) := by
  unfold inner smulVec
  rw [sumFinK_mul_left]
  unfold sumFinK
  apply sumBelowK_congr
  intro k hk
  simp only [hk, dite_true, conj_mul, mul_assoc]

theorem inner_add_left {d : Nat} (u v x : Vec K d) :
    inner (addVec u v) x = add (inner u x) (inner v x) := by
  unfold inner addVec
  rw [← sumFinK_add]
  unfold sumFinK
  apply sumBelowK_congr
  intro k hk
  simp only [hk, dite_true, conj_add, hd_right_distrib]

theorem inner_smul_eq_zero {d : Nat} {u x : Vec K d} (c : K) (h : inner u x = zero) :
    inner (smulVec c u) x = zero := by
  rw [inner_smul_left, h, hd_mul_zero]

theorem inner_lincomb2_eq_zero {d : Nat} {u v x : Vec K d} (a b : K)
    (hu : inner u x = zero) (hv : inner v x = zero) :
    inner (addVec (smulVec a u) (smulVec b v)) x = zero := by
  rw [inner_add_left, inner_smul_eq_zero a hu, inner_smul_eq_zero b hv, zero_add]

/-! ## 2. Strict-Subset Monotonicity for `countProp` -/

private theorem filterFinGo_len_succ' {m : Nat} (p : Fin m → Bool) (k : Nat) (hk : k + 1 ≤ m) :
    (filterFinGo p (k + 1) hk).length =
      (filterFinGo p k (by omega)).length + (if p ⟨k, by omega⟩ then 1 else 0) := by
  simp only [filterFinGo]
  cases p ⟨k, by omega⟩ <;> simp

private theorem filterFinGo_len_all_true {m : Nat} (p : Fin m → Bool)
    (hall : ∀ i : Fin m, p i = true) :
    ∀ (k : Nat) (hk : k ≤ m), (filterFinGo p k hk).length = k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [filterFinGo_len_succ' p k hk, ih (by omega), hall ⟨k, by omega⟩]
    simp

theorem countProp_eq_of_all {m : Nat} {P : Fin m → Prop} (hall : ∀ i : Fin m, P i) :
    countProp P = m := by
  apply filterFinGo_len_all_true
  intro i
  exact (propToBool_eq_true (P i)).2 (hall i)

private theorem filterFinGo_len_le {m : Nat} (p q : Fin m → Bool)
    (hsub : ∀ i : Fin m, p i = true → q i = true) :
    ∀ (k : Nat) (hk : k ≤ m),
      (filterFinGo p k hk).length ≤ (filterFinGo q k hk).length := by
  intro k hk
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [filterFinGo_len_succ' p k hk, filterFinGo_len_succ' q k hk]
    have hih := ih (by omega)
    cases hp : p ⟨k, by omega⟩
    · simp only [Bool.false_eq_true, ite_false]; omega
    · have hq := hsub ⟨k, by omega⟩ hp
      rw [hq]; simp only [ite_true]; omega

private theorem filterFinGo_len_lt {m : Nat} (p q : Fin m → Bool)
    (hsub : ∀ i : Fin m, p i = true → q i = true)
    (j0 : Fin m) (hp0 : p j0 = false) (hq0 : q j0 = true) :
    ∀ (k : Nat) (hk : k ≤ m), j0.val < k →
      (filterFinGo p k hk).length + 1 ≤ (filterFinGo q k hk).length := by
  intro k hk hjk
  induction k with
  | zero => omega
  | succ k ih =>
    rw [filterFinGo_len_succ' p k hk, filterFinGo_len_succ' q k hk]
    by_cases heq : j0.val = k
    · have hbase := filterFinGo_len_le p q hsub k (by omega)
      have hjfeq : (⟨k, by omega⟩ : Fin m) = j0 := Fin.ext heq.symm
      rw [hjfeq, hp0, hq0]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      omega
    · have hih := ih (by omega) (by omega)
      cases hp : p ⟨k, by omega⟩
      · simp only [Bool.false_eq_true, ite_false]; omega
      · have hq := hsub ⟨k, by omega⟩ hp
        rw [hq]; simp only [ite_true]; omega

theorem countProp_lt_of_strict_subset {m : Nat} {P Q : Fin m → Prop}
    (hsub : ∀ i : Fin m, P i → Q i)
    (j0 : Fin m) (hnP : ¬ P j0) (hQ : Q j0) :
    countProp P + 1 ≤ countProp Q := by
  let p : Fin m → Bool := fun i => propToBool (P i)
  let q : Fin m → Bool := fun i => propToBool (Q i)
  have hsubB : ∀ i : Fin m, p i = true → q i = true := fun i hi =>
    (propToBool_eq_true (Q i)).2 (hsub i ((propToBool_eq_true (P i)).1 hi))
  have hp0 : p j0 = false := by
    cases h : p j0
    · rfl
    · exfalso; exact hnP ((propToBool_eq_true (P j0)).1 h)
  have hq0 : q j0 = true := (propToBool_eq_true (Q j0)).2 hQ
  exact filterFinGo_len_lt p q hsubB j0 hp0 hq0 m (Nat.le_refl m) j0.isLt

/-! ## 3. Complete Subspace-Saturation Hierarchy for `3 ⊗ 3 ⊗ 4` at `m = 16` -/

/-- **Theorem 4 (Party 1 Line Bound):**
In any size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴`, any 1D line in `K³` contains at most 3 vectors of party 1. -/
theorem gupb_334_m16_line1_le_3 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) (u : Vec K 3) :
    countProp (fun i => ∃ c : K, (B i).v1 = smulVec c u) ≤ 3 := by
  let P : Fin 16 → Prop := fun i => ∃ c : K, (B i).v1 = smulVec c u
  by_cases hall : ∀ i : Fin 16, P i
  · exfalso
    have ⟨x, hnz, hx⟩ := exists_nonzero_orth_of_lt 1 3 (by omega) (fun _ : Fin 1 => u)
    have hu : inner u x = zero := hx ⟨0, by omega⟩
    have hle4 := (gupb_334_m16_hyperplane_bounds hg).1 x hnz
    have heq16 : countProp (fun i => inner (B i).v1 x = zero) = 16 := by
      apply countProp_eq_of_all
      intro i
      rcases hall i with ⟨c, hc⟩
      rw [hc]
      exact inner_smul_eq_zero c hu
    omega
  · have ⟨j0, hj0⟩ : ∃ j0 : Fin 16, ¬ P j0 :=
      Classical.byContradiction fun hno =>
        hall fun i => Classical.byContradiction fun hi => hno ⟨i, hi⟩
    let vecs : Fin 2 → Vec K 3 := fun r => if r.val = 0 then u else (B j0).v1
    have ⟨x, hnz, hx⟩ := exists_nonzero_orth_of_lt 2 3 (by omega) vecs
    have hu : inner u x = zero := by simpa [vecs] using hx ⟨0, by omega⟩
    have hj : inner (B j0).v1 x = zero := by simpa [vecs] using hx ⟨1, by omega⟩
    have hstrict : countProp P + 1 ≤ countProp (fun i => inner (B i).v1 x = zero) := by
      refine countProp_lt_of_strict_subset ?_ j0 hj0 hj
      intro i ⟨c, hc⟩
      rw [hc]
      exact inner_smul_eq_zero c hu
    have hle4 := (gupb_334_m16_hyperplane_bounds hg).1 x hnz
    exact Nat.le_of_succ_le_succ (Nat.le_trans hstrict hle4)

/-- **Theorem 5 (Party 2 Line Bound):**
In any size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴`, any 1D line in `K³` contains at most 3 vectors of party 2. -/
theorem gupb_334_m16_line2_le_3 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) (u : Vec K 3) :
    countProp (fun i => ∃ c : K, (B i).v2 = smulVec c u) ≤ 3 := by
  let P : Fin 16 → Prop := fun i => ∃ c : K, (B i).v2 = smulVec c u
  by_cases hall : ∀ i : Fin 16, P i
  · exfalso
    have ⟨x, hnz, hx⟩ := exists_nonzero_orth_of_lt 1 3 (by omega) (fun _ : Fin 1 => u)
    have hu : inner u x = zero := hx ⟨0, by omega⟩
    have hle4 := (gupb_334_m16_hyperplane_bounds hg).2.1 x hnz
    have heq16 : countProp (fun i => inner (B i).v2 x = zero) = 16 := by
      apply countProp_eq_of_all
      intro i
      rcases hall i with ⟨c, hc⟩
      rw [hc]
      exact inner_smul_eq_zero c hu
    omega
  · have ⟨j0, hj0⟩ : ∃ j0 : Fin 16, ¬ P j0 :=
      Classical.byContradiction fun hno =>
        hall fun i => Classical.byContradiction fun hi => hno ⟨i, hi⟩
    let vecs : Fin 2 → Vec K 3 := fun r => if r.val = 0 then u else (B j0).v2
    have ⟨x, hnz, hx⟩ := exists_nonzero_orth_of_lt 2 3 (by omega) vecs
    have hu : inner u x = zero := by simpa [vecs] using hx ⟨0, by omega⟩
    have hj : inner (B j0).v2 x = zero := by simpa [vecs] using hx ⟨1, by omega⟩
    have hstrict : countProp P + 1 ≤ countProp (fun i => inner (B i).v2 x = zero) := by
      refine countProp_lt_of_strict_subset ?_ j0 hj0 hj
      intro i ⟨c, hc⟩
      rw [hc]
      exact inner_smul_eq_zero c hu
    have hle4 := (gupb_334_m16_hyperplane_bounds hg).2.1 x hnz
    exact Nat.le_of_succ_le_succ (Nat.le_trans hstrict hle4)

/-- **Theorem 6 (Party 3 2D-Plane Bound):**
In any size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴`, any 2D plane `span(u, w)` in `K⁴` contains at most 6 vectors of party 3. -/
theorem gupb_334_m16_plane3_le_6 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) (u w : Vec K 4) :
    countProp (fun i => ∃ a b : K, (B i).v3 = addVec (smulVec a u) (smulVec b w)) ≤ 6 := by
  let P : Fin 16 → Prop := fun i => ∃ a b : K, (B i).v3 = addVec (smulVec a u) (smulVec b w)
  by_cases hall : ∀ i : Fin 16, P i
  · exfalso
    let vecs2 : Fin 2 → Vec K 4 := fun r => if r.val = 0 then u else w
    have ⟨x, hnz, hx⟩ := exists_nonzero_orth_of_lt 2 4 (by omega) vecs2
    have hu : inner u x = zero := by simpa [vecs2] using hx ⟨0, by omega⟩
    have hw : inner w x = zero := by simpa [vecs2] using hx ⟨1, by omega⟩
    have hle7 := (gupb_334_m16_hyperplane_bounds hg).2.2 x hnz
    have heq16 : countProp (fun i => inner (B i).v3 x = zero) = 16 := by
      apply countProp_eq_of_all
      intro i
      rcases hall i with ⟨a, b, hab⟩
      rw [hab]
      exact inner_lincomb2_eq_zero a b hu hw
    omega
  · have ⟨j0, hj0⟩ : ∃ j0 : Fin 16, ¬ P j0 :=
      Classical.byContradiction fun hno =>
        hall fun i => Classical.byContradiction fun hi => hno ⟨i, hi⟩
    let vecs3 : Fin 3 → Vec K 4 := fun r =>
      if r.val = 0 then u else if r.val = 1 then w else (B j0).v3
    have ⟨x, hnz, hx⟩ := exists_nonzero_orth_of_lt 3 4 (by omega) vecs3
    have hu : inner u x = zero := by simpa [vecs3] using hx ⟨0, by omega⟩
    have hw : inner w x = zero := by simpa [vecs3] using hx ⟨1, by omega⟩
    have hj : inner (B j0).v3 x = zero := by simpa [vecs3] using hx ⟨2, by omega⟩
    have hstrict : countProp P + 1 ≤ countProp (fun i => inner (B i).v3 x = zero) := by
      refine countProp_lt_of_strict_subset ?_ j0 hj0 hj
      intro i ⟨a, b, hab⟩
      rw [hab]
      exact inner_lincomb2_eq_zero a b hu hw
    have hle7 := (gupb_334_m16_hyperplane_bounds hg).2.2 x hnz
    exact Nat.le_of_succ_le_succ (Nat.le_trans hstrict hle7)

/-- **Theorem 7 (Party 3 Line Bound):**
In any size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴`, any 1D line in `K⁴` contains at most 5 vectors of party 3. -/
theorem gupb_334_m16_line3_le_5 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) (u : Vec K 4) :
    countProp (fun i => ∃ c : K, (B i).v3 = smulVec c u) ≤ 5 := by
  let P : Fin 16 → Prop := fun i => ∃ c : K, (B i).v3 = smulVec c u
  by_cases hall : ∀ i : Fin 16, P i
  · exfalso
    have ⟨x, hnz, hx⟩ := exists_nonzero_orth_of_lt 1 4 (by omega) (fun _ : Fin 1 => u)
    have hu : inner u x = zero := hx ⟨0, by omega⟩
    have hle7 := (gupb_334_m16_hyperplane_bounds hg).2.2 x hnz
    have heq16 : countProp (fun i => inner (B i).v3 x = zero) = 16 := by
      apply countProp_eq_of_all
      intro i
      rcases hall i with ⟨c, hc⟩
      rw [hc]
      exact inner_smul_eq_zero c hu
    omega
  · have ⟨j0, hj0⟩ : ∃ j0 : Fin 16, ¬ P j0 :=
      Classical.byContradiction fun hno =>
        hall fun i => Classical.byContradiction fun hi => hno ⟨i, hi⟩
    let Q : Fin 16 → Prop := fun i => ∃ a b : K, (B i).v3 = addVec (smulVec a u) (smulVec b (B j0).v3)
    have hQ0 : Q j0 := by
      refine ⟨zero, one, ?_⟩
      funext t
      simp only [addVec, smulVec, hd_zero_mul, one_mul, zero_add]
    have hstrict : countProp P + 1 ≤ countProp Q := by
      refine countProp_lt_of_strict_subset ?_ j0 hj0 hQ0
      intro i ⟨c, hc⟩
      refine ⟨c, zero, ?_⟩
      rw [hc]
      funext t
      simp only [addVec, smulVec, hd_zero_mul, hd_add_zero]
    have hle6 := gupb_334_m16_plane3_le_6 hg u (B j0).v3
    exact Nat.le_of_succ_le_succ (Nat.le_trans hstrict hle6)

end SubspaceSaturation

end QuantumUPB

#print axioms QuantumUPB.gupb_334_m16_line1_le_3
#print axioms QuantumUPB.gupb_334_m16_line2_le_3
#print axioms QuantumUPB.gupb_334_m16_plane3_le_6
#print axioms QuantumUPB.gupb_334_m16_line3_le_5
