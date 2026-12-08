import QuantumUPB.Core
import QuantumUPB.LowerBound
import QuantumUPB.Tight334
import QuantumUPB.Tight334b
import QuantumUPB.Tight334c
import QuantumUPB.ParityBound

namespace QuantumUPB

open HermitianDomain

section TripartiteCoupling334

variable {K : Type u} [AnisotropicHermitianField K]

/-! ## 1. Collinearity vs. Orthogonality in Anisotropic Hermitian Fields -/

theorem collinear_coeff_ne_zero {d : Nat} {u v : Vec K d}
    (hv : NonzeroVec v) {c : K} (hc : v = smulVec c u) : c ≠ zero := by
  intro h0
  rcases hv with ⟨j, hj⟩
  have h := congrFun hc j
  dsimp only [smulVec] at h
  rw [h0, hd_zero_mul] at h
  exact hj h

theorem collinear_not_orth {d : Nat} {u v : Vec K d}
    (hu : NonzeroVec u) (hv : NonzeroVec v) (hcol : Collinear u v) :
    inner v u ≠ zero := by
  rcases hcol with ⟨c, hc⟩
  have hc0 : c ≠ zero := collinear_coeff_ne_zero hv hc
  rw [hc, inner_smul_left]
  intro h0
  have hconj : conj c ≠ zero := conj_ne_zero hc0
  have h1 := congrArg (mul (HermitianField.inv (conj c))) h0
  rw [← mul_assoc, mul_comm (HermitianField.inv (conj c)) (conj c),
      HermitianField.mul_inv_cancel (conj c) hconj, one_mul, hd_mul_zero] at h1
  exact inner_self_ne_zero hu h1

theorem collinear_same_orth {d : Nat} {u v : Vec K d}
    (hv : NonzeroVec v) (hcol : Collinear u v) (w : Vec K d) :
    inner w u = zero ↔ inner w v = zero := by
  rcases hcol with ⟨c, hc⟩
  have hc0 : c ≠ zero := collinear_coeff_ne_zero hv hc
  constructor
  · intro hwu
    have huw : inner u w = zero := inner_symm_zero hwu
    have hvw : inner v w = zero := by
      rw [hc]
      exact inner_smul_eq_zero c huw
    exact inner_symm_zero hvw
  · intro hwv
    have hvw : inner v w = zero := inner_symm_zero hwv
    rw [hc, inner_smul_left] at hvw
    have hconj : conj c ≠ zero := conj_ne_zero hc0
    have h1 := congrArg (mul (HermitianField.inv (conj c))) hvw
    rw [← mul_assoc, mul_comm (HermitianField.inv (conj c)) (conj c),
        HermitianField.mul_inv_cancel (conj c) hconj, one_mul, hd_mul_zero] at h1
    exact inner_symm_zero h1

/-! ## 2. Inclusion-Exclusion & Disjoint Counting for `countFinB` / `countProp` -/

private theorem propToBool_eq_false (P : Prop) : propToBool P = false ↔ ¬ P := by
  constructor
  · intro hf hp
    have ht := (propToBool_eq_true P).2 hp
    rw [hf] at ht
    contradiction
  · intro hnp
    cases h : propToBool P
    · rfl
    · exfalso; exact hnp ((propToBool_eq_true P).1 h)

private theorem propToBool_congr {P Q : Prop} (h : P ↔ Q) :
    propToBool P = propToBool Q := by
  cases hP : propToBool P <;> cases hQ : propToBool Q
  · rfl
  · exfalso; exact (propToBool_eq_false P).1 hP (h.2 ((propToBool_eq_true Q).1 hQ))
  · exfalso; exact (propToBool_eq_false Q).1 hQ (h.1 ((propToBool_eq_true P).1 hP))
  · rfl

private theorem propToBool_and (P Q : Prop) :
    propToBool (P ∧ Q) = (propToBool P && propToBool Q) := by
  cases hP : propToBool P <;> cases hQ : propToBool Q <;> cases hPQ : propToBool (P ∧ Q)
  · rfl
  · exfalso
    exact (propToBool_eq_false P).1 hP ((propToBool_eq_true _).1 hPQ).1
  · rfl
  · exfalso
    exact (propToBool_eq_false P).1 hP ((propToBool_eq_true _).1 hPQ).1
  · rfl
  · exfalso
    exact (propToBool_eq_false Q).1 hQ ((propToBool_eq_true _).1 hPQ).2
  · exfalso
    exact (propToBool_eq_false _).1 hPQ
      ⟨(propToBool_eq_true P).1 hP, (propToBool_eq_true Q).1 hQ⟩
  · rfl

private theorem filterFinGo_len_succ_cp {m : Nat} (p : Fin m → Bool) (k : Nat) (hk : k + 1 ≤ m) :
    (filterFinGo p (k + 1) hk).length =
      (filterFinGo p k (by omega)).length + (if p ⟨k, by omega⟩ then 1 else 0) := by
  simp only [filterFinGo]
  cases p ⟨k, by omega⟩ <;> simp

private theorem filterFinGo_inter_union {m : Nat} (p q : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      (filterFinGo p k hk).length + (filterFinGo q k hk).length =
        (filterFinGo (fun i => p i && q i) k hk).length +
        (filterFinGo (fun i => p i || q i) k hk).length
  | 0, _ => rfl
  | k + 1, hk => by
    rw [filterFinGo_len_succ_cp p k hk,
        filterFinGo_len_succ_cp q k hk,
        filterFinGo_len_succ_cp (fun i => p i && q i) k hk,
        filterFinGo_len_succ_cp (fun i => p i || q i) k hk]
    have ih := filterFinGo_inter_union p q k (by omega)
    cases p ⟨k, by omega⟩ <;> cases q ⟨k, by omega⟩ <;> simp <;> omega

private theorem countFinB_disjoint_le {m : Nat} (u v : Fin m → Bool)
    (hdisj : ∀ k : Fin m, ¬ (u k = true ∧ v k = true)) :
    countFinB u + countFinB v ≤ m := by
  have hgo : ∀ (k : Nat) (hk : k ≤ m),
      (filterFinGo u k hk).length + (filterFinGo v k hk).length ≤ k := by
    intro k hk
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      rw [filterFinGo_len_succ_cp u k hk, filterFinGo_len_succ_cp v k hk]
      have hih := ih (by omega)
      cases hu : u ⟨k, by omega⟩ <;> cases hv : v ⟨k, by omega⟩
      · simp; omega
      · simp; omega
      · simp; omega
      · exfalso; exact hdisj ⟨k, by omega⟩ ⟨hu, hv⟩
  exact hgo m (Nat.le_refl m)

private theorem countFinB_disjoint_excl2_le {m : Nat} (u v : Fin m → Bool)
    (hdisj : ∀ k : Fin m, ¬ (u k = true ∧ v k = true))
    (i j : Fin m) (hij : i ≠ j)
    (hui : u i = false) (hvi : v i = false)
    (huj : u j = false) (hvj : v j = false) :
    countFinB u + countFinB v + 2 ≤ m := by
  have hgo : ∀ (k : Nat) (hk : k ≤ m),
      (filterFinGo u k hk).length + (filterFinGo v k hk).length +
        (if i.val < k then 1 else 0) + (if j.val < k then 1 else 0) ≤ k := by
    intro k hk
    induction k with
    | zero => simp [filterFinGo]
    | succ k ih =>
      rw [filterFinGo_len_succ_cp u k hk, filterFinGo_len_succ_cp v k hk]
      have hih := ih (by omega)
      by_cases hik : i.val = k
      · have hjk : j.val ≠ k := fun h => hij (Fin.ext (hik.trans h.symm))
        have hfeq : (⟨k, by omega⟩ : Fin m) = i := Fin.ext hik.symm
        rw [hfeq, hui, hvi]
        have hlt1 : i.val < k + 1 := by omega
        have hnot : ¬ (i.val < k) := by omega
        simp only [Bool.false_eq_true, ite_false, hlt1, ite_true]
        simp only [hnot, ite_false] at hih
        by_cases hjlt : j.val < k
        · have hjlt1 : j.val < k + 1 := by omega
          simp only [hjlt, ite_true] at hih
          simp only [hjlt1, ite_true]
          omega
        · have hjnot1 : ¬ (j.val < k + 1) := by omega
          simp only [hjlt, ite_false] at hih
          simp only [hjnot1, ite_false]
          omega
      · by_cases hjk : j.val = k
        · have hfeq : (⟨k, by omega⟩ : Fin m) = j := Fin.ext hjk.symm
          rw [hfeq, huj, hvj]
          have hjlt1 : j.val < k + 1 := by omega
          have hjnot : ¬ (j.val < k) := by omega
          simp only [Bool.false_eq_true, ite_false, hjlt1, ite_true]
          simp only [hjnot, ite_false] at hih
          by_cases hilt : i.val < k
          · have hilt1 : i.val < k + 1 := by omega
            simp only [hilt, ite_true] at hih
            simp only [hilt1, ite_true]
            omega
          · have hinot1 : ¬ (i.val < k + 1) := by omega
            simp only [hilt, ite_false] at hih
            simp only [hinot1, ite_false]
            omega
        · have hstep : (if u ⟨k, by omega⟩ then 1 else 0) +
                       (if v ⟨k, by omega⟩ then 1 else 0) ≤ 1 := by
            cases hu : u ⟨k, by omega⟩ <;> cases hv : v ⟨k, by omega⟩
            · simp
            · simp
            · simp
            · exfalso; exact hdisj ⟨k, by omega⟩ ⟨hu, hv⟩
          have hi_eq : (if i.val < k + 1 then 1 else 0) = (if i.val < k then 1 else 0) := by
            by_cases h : i.val < k
            · have h1 : i.val < k + 1 := by omega
              simp only [h, h1, ite_true]
            · have h1 : ¬ (i.val < k + 1) := by omega
              simp only [h, h1, ite_false]
          have hj_eq : (if j.val < k + 1 then 1 else 0) = (if j.val < k then 1 else 0) := by
            by_cases h : j.val < k
            · have h1 : j.val < k + 1 := by omega
              simp only [h, h1, ite_true]
            · have h1 : ¬ (j.val < k + 1) := by omega
              simp only [h, h1, ite_false]
          rw [hi_eq, hj_eq]
          omega
  have h := hgo m (Nat.le_refl m)
  simp only [i.isLt, j.isLt, ite_true] at h
  exact h

/-! ## 3. Tripartite Twin-Coupling Theorems for `3 ⊗ 3 ⊗ 4` at `m = 16` -/

/-- **Twin-Class Party-1 Shared Neighborhood:**
Any two states `i, j` collinear on party 1 share the exact same `G₁`-neighborhood,
consisting of precisely `4` common orthogonal neighbors. -/
theorem gupb_334_m16_twin1_same_g1_neighbors {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) {i j : Fin 16}
    (hcol : Collinear (B i).v1 (B j).v1) :
    (∀ k : Fin 16, inner (B k).v1 (B i).v1 = zero ↔ inner (B k).v1 (B j).v1 = zero) ∧
    countProp (fun k => inner (B k).v1 (B i).v1 = zero ∧ inner (B k).v1 (B j).v1 = zero) = 4 := by
  have hsame : ∀ k : Fin 16, inner (B k).v1 (B i).v1 = zero ↔ inner (B k).v1 (B j).v1 = zero :=
    fun k => collinear_same_orth (hg.2.1 j).1 hcol (B k).v1
  refine ⟨hsame, ?_⟩
  have hcnt : countProp (fun k => inner (B k).v1 (B i).v1 = zero ∧ inner (B k).v1 (B j).v1 = zero) =
      orthDeg1 B i := by
    unfold orthDeg1 countProp
    apply congrArg countFinB
    funext k
    apply propToBool_congr
    constructor
    · intro h; exact h.1
    · intro hi; exact ⟨hi, (hsame k).1 hi⟩
  rw [hcnt]
  exact (gupb_334_m16_regular hg i).1

/-- **Twin-Class Tripartite Disjunction:**
Any two distinct states `i ≠ j` collinear on party 1 are never orthogonal on party 1,
and must be orthogonal on party 2 or party 3. -/
theorem gupb_334_m16_twin1_orth_2_or_3 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) {i j : Fin 16} (hij : j ≠ i)
    (hcol : Collinear (B i).v1 (B j).v1) :
    inner (B j).v2 (B i).v2 = zero ∨ inner (B j).v3 (B i).v3 = zero := by
  rcases hg.2.2.1 j i hij with h1 | h2 | h3
  · exfalso
    exact collinear_not_orth (hg.2.1 i).1 (hg.2.1 j).1 hcol h1
  · exact Or.inl h2
  · exact Or.inr h3

/-- **Twin-Class Tripartite Exclusivity (Exact XOR):**
Any two distinct states `i ≠ j` collinear on party 1 are orthogonal on **exactly one**
of party 2 or party 3. -/
theorem gupb_334_m16_twin1_orth_xor_2_3 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) {i j : Fin 16} (hij : j ≠ i)
    (hcol : Collinear (B i).v1 (B j).v1) :
    (inner (B j).v2 (B i).v2 = zero ∧ inner (B j).v3 (B i).v3 ≠ zero) ∨
    (inner (B j).v2 (B i).v2 ≠ zero ∧ inner (B j).v3 (B i).v3 = zero) := by
  have hdisj := (gupb_334_m16_edge_disjoint hg hij).2.2
  rcases gupb_334_m16_twin1_orth_2_or_3 hg hij hcol with h2 | h3
  · exact Or.inl ⟨h2, fun h3 => hdisj ⟨h2, h3⟩⟩
  · exact Or.inr ⟨fun h2 => hdisj ⟨h2, h3⟩, h3⟩

/-- **Tripartite Coupling — Party-2 Edge Forces ≥ 4 Common Party-3 Neighbors:**
In any size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴`, if `i ≠ j` are collinear on party 1 AND orthogonal
on party 2, then `i` and `j` share at least `4` common orthogonal neighbors on party 3. -/
theorem gupb_334_m16_twin1_common_g3_ge_4 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) {i j : Fin 16} (hij : j ≠ i)
    (hcol : Collinear (B i).v1 (B j).v1)
    (h2 : inner (B j).v2 (B i).v2 = zero) :
    4 ≤ countProp (fun k => inner (B k).v3 (B i).v3 = zero ∧ inner (B k).v3 (B j).v3 = zero) := by
  let pA : Fin 16 → Bool := fun k => propToBool (inner (B k).v3 (B i).v3 = zero)
  let pB : Fin 16 → Bool := fun k => propToBool (inner (B k).v3 (B j).v3 = zero)
  let pC : Fin 16 → Bool := fun k => propToBool (inner (B k).v1 (B i).v1 = zero)
  have hA : countFinB pA = 7 := (gupb_334_m16_regular hg i).2.2
  have hB : countFinB pB = 7 := (gupb_334_m16_regular hg j).2.2
  have hC : countFinB pC = 4 := (gupb_334_m16_regular hg i).1
  have hiu := filterFinGo_inter_union pA pB 16 (Nat.le_refl 16)
  change countFinB pA + countFinB pB =
         countFinB (fun k => pA k && pB k) + countFinB (fun k => pA k || pB k) at hiu
  have hdisj : ∀ k : Fin 16, ¬ ((pA k || pB k) = true ∧ pC k = true) := by
    intro k ⟨hAB, hCk⟩
    have hk1i : inner (B k).v1 (B i).v1 = zero := (propToBool_eq_true _).1 hCk
    have hki : k ≠ i := fun h => by
      subst h; exact inner_self_ne_zero (hg.2.1 k).1 hk1i
    have hk1j : inner (B k).v1 (B j).v1 = zero :=
      (collinear_same_orth (hg.2.1 j).1 hcol (B k).v1).1 hk1i
    have hkj : k ≠ j := fun h => by
      subst h; exact inner_self_ne_zero (hg.2.1 k).1 hk1j
    cases hpA : pA k
    · rw [hpA] at hAB
      have hk3j : inner (B k).v3 (B j).v3 = zero := (propToBool_eq_true _).1 hAB
      exact (gupb_334_m16_edge_disjoint hg hkj).2.1 ⟨hk1j, hk3j⟩
    · have hk3i : inner (B k).v3 (B i).v3 = zero := (propToBool_eq_true _).1 hpA
      exact (gupb_334_m16_edge_disjoint hg hki).2.1 ⟨hk1i, hk3i⟩
  have hno3ji : inner (B j).v3 (B i).v3 ≠ zero := fun h3 =>
    (gupb_334_m16_edge_disjoint hg hij).2.2 ⟨h2, h3⟩
  have hno3ij : inner (B i).v3 (B j).v3 ≠ zero := fun h3 =>
    hno3ji (inner_symm_zero h3)
  have hu_i : (pA i || pB i) = false := by
    have h1 : pA i = false := (propToBool_eq_false _).2 (inner_self_ne_zero (hg.2.1 i).2.2)
    have h2' : pB i = false := (propToBool_eq_false _).2 hno3ij
    rw [h1, h2']; rfl
  have hv_i : pC i = false := (propToBool_eq_false _).2 (inner_self_ne_zero (hg.2.1 i).1)
  have hu_j : (pA j || pB j) = false := by
    have h1 : pA j = false := (propToBool_eq_false _).2 hno3ji
    have h2' : pB j = false := (propToBool_eq_false _).2 (inner_self_ne_zero (hg.2.1 j).2.2)
    rw [h1, h2']; rfl
  have hv_j : pC j = false :=
    (propToBool_eq_false _).2 (collinear_not_orth (hg.2.1 i).1 (hg.2.1 j).1 hcol)
  have hbound := countFinB_disjoint_excl2_le (fun k => pA k || pB k) pC hdisj
    i j (fun h => hij h.symm) hu_i hv_i hu_j hv_j
  have hEq : countFinB (fun k => pA k && pB k) =
      countProp (fun k => inner (B k).v3 (B i).v3 = zero ∧ inner (B k).v3 (B j).v3 = zero) := by
    unfold countProp
    apply congrArg countFinB
    funext k
    exact (propToBool_and _ _).symm
  omega

/-- **Tripartite Coupling — Unconditional ≥ 2 Common Party-3 Neighbors:**
In any size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴`, any two states `i, j` collinear on party 1
unconditionally share at least `2` common orthogonal neighbors on party 3. -/
theorem gupb_334_m16_twin1_common_g3_ge_2 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) {i j : Fin 16} (hij : j ≠ i)
    (hcol : Collinear (B i).v1 (B j).v1) :
    2 ≤ countProp (fun k => inner (B k).v3 (B i).v3 = zero ∧ inner (B k).v3 (B j).v3 = zero) := by
  let pA : Fin 16 → Bool := fun k => propToBool (inner (B k).v3 (B i).v3 = zero)
  let pB : Fin 16 → Bool := fun k => propToBool (inner (B k).v3 (B j).v3 = zero)
  let pC : Fin 16 → Bool := fun k => propToBool (inner (B k).v1 (B i).v1 = zero)
  have hA : countFinB pA = 7 := (gupb_334_m16_regular hg i).2.2
  have hB : countFinB pB = 7 := (gupb_334_m16_regular hg j).2.2
  have hC : countFinB pC = 4 := (gupb_334_m16_regular hg i).1
  have hiu := filterFinGo_inter_union pA pB 16 (Nat.le_refl 16)
  change countFinB pA + countFinB pB =
         countFinB (fun k => pA k && pB k) + countFinB (fun k => pA k || pB k) at hiu
  have hdisj : ∀ k : Fin 16, ¬ ((pA k || pB k) = true ∧ pC k = true) := by
    intro k ⟨hAB, hCk⟩
    have hk1i : inner (B k).v1 (B i).v1 = zero := (propToBool_eq_true _).1 hCk
    have hki : k ≠ i := fun h => by
      subst h; exact inner_self_ne_zero (hg.2.1 k).1 hk1i
    have hk1j : inner (B k).v1 (B j).v1 = zero :=
      (collinear_same_orth (hg.2.1 j).1 hcol (B k).v1).1 hk1i
    have hkj : k ≠ j := fun h => by
      subst h; exact inner_self_ne_zero (hg.2.1 k).1 hk1j
    cases hpA : pA k
    · rw [hpA] at hAB
      have hk3j : inner (B k).v3 (B j).v3 = zero := (propToBool_eq_true _).1 hAB
      exact (gupb_334_m16_edge_disjoint hg hkj).2.1 ⟨hk1j, hk3j⟩
    · have hk3i : inner (B k).v3 (B i).v3 = zero := (propToBool_eq_true _).1 hpA
      exact (gupb_334_m16_edge_disjoint hg hki).2.1 ⟨hk1i, hk3i⟩
  have hbound := countFinB_disjoint_le (fun k => pA k || pB k) pC hdisj
  have hEq : countFinB (fun k => pA k && pB k) =
      countProp (fun k => inner (B k).v3 (B i).v3 = zero ∧ inner (B k).v3 (B j).v3 = zero) := by
    unfold countProp
    apply congrArg countFinB
    funext k
    exact (propToBool_and _ _).symm
  omega

end TripartiteCoupling334

end QuantumUPB

#print axioms QuantumUPB.gupb_334_m16_twin1_same_g1_neighbors
#print axioms QuantumUPB.gupb_334_m16_twin1_orth_xor_2_3
#print axioms QuantumUPB.gupb_334_m16_twin1_common_g3_ge_4
#print axioms QuantumUPB.gupb_334_m16_twin1_common_g3_ge_2
