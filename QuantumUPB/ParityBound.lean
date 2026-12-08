import QuantumUPB.Core
import QuantumUPB.LowerBound
import QuantumUPB.Tight334

namespace QuantumUPB

open HermitianDomain

/-! ## 1. Anisotropic Hermitian Field (Encompassing `ℂ`, `ℝ`, `ℚ`) -/

class AnisotropicHermitianField (K : Type u) extends HermitianField K where
  inner_self_eq_zero : ∀ {d : Nat} (v : Vec K d), inner v v = zero → ∀ j : Fin d, v j = zero

section ParityBound

variable {K : Type u} [AnisotropicHermitianField K]

private theorem conj_sumBelowK (f : Nat → K) (m : Nat) :
    conj (sumBelowK f m) = sumBelowK (fun k => conj (f k)) m := by
  induction m with
  | zero => exact conj_zero
  | succ m ih =>
    simp only [sumBelowK, conj_add, ih]

theorem conj_inner {d : Nat} (u v : Vec K d) : conj (inner u v) = inner v u := by
  unfold inner sumFinK
  rw [conj_sumBelowK]
  apply sumBelowK_congr
  intro k hk
  simp only [hk, dite_true, conj_mul, conj_conj]
  exact mul_comm (u ⟨k, hk⟩) (conj (v ⟨k, hk⟩))

theorem inner_symm_zero {d : Nat} {u v : Vec K d} (h : inner u v = zero) :
    inner v u = zero := by
  rw [← conj_inner u v, h, conj_zero]

theorem inner_self_ne_zero {d : Nat} {v : Vec K d} (hv : NonzeroVec v) :
    inner v v ≠ zero := by
  intro h0
  rcases hv with ⟨j, hj⟩
  exact hj (AnisotropicHermitianField.inner_self_eq_zero v h0 j)

/-! ## 2. Pure-Kernel Handshaking Lemma for Symmetric Irreflexive Graphs -/

private def sumNatBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumNatBelow f k + f k

private def countBoolBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countBoolBelow p k + (if p k then 1 else 0)

private theorem sumNatBelow_add (f g : Nat → Nat) (n : Nat) :
    sumNatBelow (fun i => f i + g i) n = sumNatBelow f n + sumNatBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNatBelow, ih]; omega

private theorem sumNatBelow_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumNatBelow f n = sumNatBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatBelow]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumNatBelow_const (c n : Nat) :
    sumNatBelow (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumNatBelow]
  | succ n ih =>
    simp only [sumNatBelow, ih, Nat.succ_mul]

private theorem countBoolBelow_eq_sumNatBelow (p : Nat → Bool) (n : Nat) :
    countBoolBelow p n = sumNatBelow (fun j => if p j then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countBoolBelow, sumNatBelow, ih]

private theorem filterFinGo_len_eq_countBoolBelow {m : Nat} (p : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      (filterFinGo p k hk).length =
        countBoolBelow (fun j => if hj : j < m then p ⟨j, hj⟩ else false) k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < m := by omega
    have ih := filterFinGo_len_eq_countBoolBelow p k (by omega)
    simp only [filterFinGo, countBoolBelow, hlt, dite_true]
    cases p ⟨k, hlt⟩ <;> simp [ih]

private theorem handshaking_even (R : Nat → Nat → Bool)
    (hsym : ∀ i j, R i j = R j i) (hirr : ∀ i, R i i = false) :
    ∀ n : Nat, ∃ e : Nat,
      sumNatBelow (fun i => countBoolBelow (fun j => R i j) n) n = 2 * e
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    rcases handshaking_even R hsym hirr n with ⟨e, he⟩
    let row := countBoolBelow (fun j => R n j) n
    have hstep : sumNatBelow (fun i => countBoolBelow (fun j => R i j) (n + 1)) (n + 1) =
        sumNatBelow (fun i => countBoolBelow (fun j => R i j) n) n + 2 * row := by
      simp only [sumNatBelow, countBoolBelow, hirr, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [sumNatBelow_add]
      have hcol : sumNatBelow (fun i => if R i n then 1 else 0) n = row := by
        dsimp only [row]
        rw [countBoolBelow_eq_sumNatBelow]
        apply sumNatBelow_congr
        intro i _
        simp only [hsym i n]
      rw [hcol]
      omega
    refine ⟨e + row, ?_⟩
    rw [hstep, he]
    omega

/-! ## 3. General Tight-Boundary Regularity & Parity Obstruction -/

private theorem filterFinGo_len_succ_pb {m : Nat} (p : Fin m → Bool) (k : Nat) (hk : k + 1 ≤ m) :
    (filterFinGo p (k + 1) hk).length =
      (filterFinGo p k (by omega)).length + (if p ⟨k, by omega⟩ then 1 else 0) := by
  simp only [filterFinGo]
  cases p ⟨k, by omega⟩ <;> simp

private theorem filterFinGo_sum_ge_cover_pb {m : Nat} (p1 p2 p3 : Fin m → Bool)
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
    rw [filterFinGo_len_succ_pb p1 k hk,
        filterFinGo_len_succ_pb p2 k hk,
        filterFinGo_len_succ_pb p3 k hk]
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

private theorem bipartite_dimB_le_m {dA dB m : Nat} (hm : 0 < m)
    {B : Fin m → ProdState2 K dA dB}
    (hunext : IsUnextendible2 B) (hnz : NonzeroVec (B ⟨0, hm⟩).a) :
    dB ≤ m := by
  by_cases h : dB ≤ m
  · exact h
  · exfalso
    have hlt : m < dB := by omega
    have ⟨y, hny, hy⟩ := exists_nonzero_orth_of_lt m dB hlt (fun j => (B j).b)
    rcases hunext (B ⟨0, hm⟩).a y (fun j => Or.inr (hy j)) with hA0 | hB0
    · rcases hnz with ⟨c, hc⟩; exact hc (hA0 c)
    · rcases hny with ⟨c, hc⟩; exact hc (hB0 c)

private theorem orth_regular_even {d m deg : Nat} (vecs : Fin m → Vec K d)
    (hnz : ∀ i : Fin m, NonzeroVec (vecs i))
    (hreg : ∀ i : Fin m, countProp (fun j => inner (vecs j) (vecs i) = zero) = deg) :
    ∃ e : Nat, m * deg = 2 * e := by
  let R : Nat → Nat → Bool := fun i j =>
    if hi : i < m then
      if hj : j < m then propToBool (inner (vecs ⟨j, hj⟩) (vecs ⟨i, hi⟩) = zero)
      else false
    else false
  have hsym : ∀ i j, R i j = R j i := by
    intro i j
    by_cases hi : i < m
    · by_cases hj : j < m
      · simp only [R, hi, hj, dite_true]
        cases h1 : propToBool (inner (vecs ⟨j, hj⟩) (vecs ⟨i, hi⟩) = zero)
        · cases h2 : propToBool (inner (vecs ⟨i, hi⟩) (vecs ⟨j, hj⟩) = zero)
          · rfl
          · exfalso
            have h0 := (propToBool_eq_true _).1 h2
            have h0' := inner_symm_zero h0
            have h1' := (propToBool_eq_true _).2 h0'
            rw [h1] at h1'; contradiction
        · have h0 := (propToBool_eq_true _).1 h1
          have h0' := inner_symm_zero h0
          exact ((propToBool_eq_true _).2 h0').symm
      · simp only [R, hi, hj, dite_true, dite_false]
    · by_cases hj : j < m
      · simp only [R, hi, hj, dite_true, dite_false]
      · simp only [R, hi, hj, dite_false]
  have hirr : ∀ i, R i i = false := by
    intro i
    by_cases hi : i < m
    · simp only [R, hi, dite_true]
      cases h : propToBool (inner (vecs ⟨i, hi⟩) (vecs ⟨i, hi⟩) = zero)
      · rfl
      · exfalso
        exact inner_self_ne_zero (hnz ⟨i, hi⟩) ((propToBool_eq_true _).1 h)
    · simp only [R, hi, dite_false]
  rcases handshaking_even R hsym hirr m with ⟨e, he⟩
  refine ⟨e, ?_⟩
  rw [← sumNatBelow_const deg m, ← he]
  apply sumNatBelow_congr
  intro i hi
  rw [← hreg ⟨i, hi⟩]
  unfold countProp countFinB filterFin
  rw [filterFinGo_len_eq_countBoolBelow]
  apply congrArg (fun p => countBoolBelow p m)
  funext j
  by_cases hj : j < m
  · simp only [R, hi, hj, dite_true]
  · simp only [R, hi, hj, dite_true, dite_false]

private theorem not_odd_mul_odd_eq_two_mul {a b e : Nat}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (h : a * b = 2 * e) : False := by
  have h1 : (a * b) % 2 = 1 := by
    rw [Nat.mul_mod, ha, hb]
  omega

/-- **Parity Strengthening of the Heterogeneous Tripartite GUPB Lower Bound:**
Over any `AnisotropicHermitianField K` (including `ℂ`, `ℝ`, `ℚ`), whenever
`d₁ * d₂ + d₁ * d₃ + d₂ * d₃ ≡ 3 (mod 4)` and at least one of `d₂ * d₃`, `d₁ * d₃`, `d₁ * d₂`
is even, the tight boundary `2 * m = d₁ * d₂ + d₁ * d₃ + d₂ * d₃ - 1` is ruled out by the
Handshaking Lemma, strictly improving the lower bound to
`2 * m ≥ d₁ * d₂ + d₁ * d₃ + d₂ * d₃ + 1`. -/
theorem tripartite_gupb_parity_bound {d1 d2 d3 m : Nat} (hm : 0 < m)
    (hmod4 : (d1 * d2 + d1 * d3 + d2 * d3) % 4 = 3)
    (heven : (d2 * d3) % 2 = 0 ∨ (d1 * d3) % 2 = 0 ∨ (d1 * d2) % 2 = 0)
    {B : Fin m → ProdState3 K d1 d2 d3} (hg : IsTripartiteGUPB B) :
    d1 * d2 + d1 * d3 + d2 * d3 + 1 ≤ 2 * m := by
  have hlb := tripartite_gupb_lower_bound hm hg
  by_cases hge : d1 * d2 + d1 * d3 + d2 * d3 + 1 ≤ 2 * m
  · exact hge
  · exfalso
    have htight : 2 * m = d1 * d2 + d1 * d3 + d2 * d3 - 1 := by omega
    have hm_odd : m % 2 = 1 := by omega
    have hd23 : d2 * d3 ≤ m := bipartite_dimB_le_m hm hg.2.2.2.1 (hg.2.1 ⟨0, hm⟩).1
    have hd13 : d1 * d3 ≤ m := bipartite_dimB_le_m hm hg.2.2.2.2.1 (hg.2.1 ⟨0, hm⟩).2.1
    have hd12 : d1 * d2 ≤ m := bipartite_dimB_le_m hm hg.2.2.2.2.2 (hg.2.1 ⟨0, hm⟩).2.2
    have hreg : ∀ i : Fin m,
        countProp (fun j => inner (B j).v1 (B i).v1 = zero) = m - d2 * d3 ∧
        countProp (fun j => inner (B j).v2 (B i).v2 = zero) = m - d1 * d3 ∧
        countProp (fun j => inner (B j).v3 (B i).v3 = zero) = m - d1 * d2 := by
      intro i
      let p1 : Fin m → Bool := fun j => propToBool (inner (B j).v1 (B i).v1 = zero)
      let p2 : Fin m → Bool := fun j => propToBool (inner (B j).v2 (B i).v2 = zero)
      let p3 : Fin m → Bool := fun j => propToBool (inner (B j).v3 (B i).v3 = zero)
      have hb1 : countFinB p1 ≤ m - d2 * d3 :=
        bipartite_orth_count_le_any hg.2.2.2.1 (hg.2.1 i).1 p1
          (fun j => propToBool_eq_true (inner (B j).v1 (B i).v1 = zero))
      have hb2 : countFinB p2 ≤ m - d1 * d3 :=
        bipartite_orth_count_le_any hg.2.2.2.2.1 (hg.2.1 i).2.1 p2
          (fun j => propToBool_eq_true (inner (B j).v2 (B i).v2 = zero))
      have hb3 : countFinB p3 ≤ m - d1 * d2 :=
        bipartite_orth_count_le_any hg.2.2.2.2.2 (hg.2.1 i).2.2 p3
          (fun j => propToBool_eq_true (inner (B j).v3 (B i).v3 = zero))
      have hcov : ∀ j : Fin m, j ≠ i → p1 j = true ∨ p2 j = true ∨ p3 j = true := by
        intro j hj
        rcases hg.2.2.1 j i hj with h1 | h2 | h3
        · exact Or.inl ((propToBool_eq_true _).2 h1)
        · exact Or.inr (Or.inl ((propToBool_eq_true _).2 h2))
        · exact Or.inr (Or.inr ((propToBool_eq_true _).2 h3))
      have hsum := filterFinGo_sum_ge_cover_pb p1 p2 p3 i hcov m (Nat.le_refl m)
      simp only [i.isLt, ite_true] at hsum
      change m - 1 ≤ countFinB p1 + countFinB p2 + countFinB p3 at hsum
      have h1 : countFinB p1 = m - d2 * d3 := by omega
      have h2 : countFinB p2 = m - d1 * d3 := by omega
      have h3 : countFinB p3 = m - d1 * d2 := by omega
      exact ⟨h1, h2, h3⟩
    rcases heven with h23 | h13 | h12
    · rcases orth_regular_even (fun i => (B i).v1) (fun i => (hg.2.1 i).1)
        (fun i => (hreg i).1) with ⟨e, he⟩
      exact not_odd_mul_odd_eq_two_mul hm_odd (by omega) he
    · rcases orth_regular_even (fun i => (B i).v2) (fun i => (hg.2.1 i).2.1)
        (fun i => (hreg i).2.1) with ⟨e, he⟩
      exact not_odd_mul_odd_eq_two_mul hm_odd (by omega) he
    · rcases orth_regular_even (fun i => (B i).v3) (fun i => (hg.2.1 i).2.2)
        (fun i => (hreg i).2.2) with ⟨e, he⟩
      exact not_odd_mul_odd_eq_two_mul hm_odd (by omega) he

/-! ## 4. Concrete Corollaries for New Heterogeneous Lattices -/

/-- **Corollary (`3 ⊗ 4 ⊗ 5`):** Rules out `m = 23` via parity, establishing `m ≥ 24`. -/
theorem gupb_345_ge_24 {m : Nat} (hm : 0 < m) {B : Fin m → ProdState3 K 3 4 5}
    (hg : IsTripartiteGUPB B) : 24 ≤ m := by
  have h := tripartite_gupb_parity_bound hm (by decide) (Or.inl (by decide)) hg
  omega

/-- **Corollary (`3 ⊗ 5 ⊗ 6`):** Rules out `m = 31` via parity, establishing `m ≥ 32`. -/
theorem gupb_356_ge_32 {m : Nat} (hm : 0 < m) {B : Fin m → ProdState3 K 3 5 6}
    (hg : IsTripartiteGUPB B) : 32 ≤ m := by
  have h := tripartite_gupb_parity_bound hm (by decide) (Or.inl (by decide)) hg
  omega

/-- **Corollary (`5 ⊗ 6 ⊗ 7`):** Rules out `m = 53` via parity, establishing `m ≥ 54`. -/
theorem gupb_567_ge_54 {m : Nat} (hm : 0 < m) {B : Fin m → ProdState3 K 5 6 7}
    (hg : IsTripartiteGUPB B) : 54 ≤ m := by
  have h := tripartite_gupb_parity_bound hm (by decide) (Or.inl (by decide)) hg
  omega

end ParityBound

end QuantumUPB

#print axioms QuantumUPB.tripartite_gupb_parity_bound
#print axioms QuantumUPB.gupb_345_ge_24
#print axioms QuantumUPB.gupb_356_ge_32
#print axioms QuantumUPB.gupb_567_ge_54
