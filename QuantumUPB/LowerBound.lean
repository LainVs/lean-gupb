import QuantumUPB.Core

namespace QuantumUPB

open HermitianDomain

/-! ## 1. Characteristic-Zero Hermitian Field & One-Step Gaussian Elimination -/

class HermitianField (K : Type u) extends HermitianDomain K where
  inv : K → K
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

section FieldLinearAlgebra

variable {K : Type u} [HermitianField K]

theorem one_ne_zero : (one : K) ≠ zero := by
  have h1 := nat_pos_ne_zero (K := K) 1 (by omega)
  change add zero one ≠ zero at h1
  rw [zero_add] at h1
  exact h1

theorem conj_ne_zero {a : K} (ha : a ≠ zero) : conj a ≠ zero := by
  intro h0
  have h1 := congrArg conj h0
  rw [conj_conj, conj_zero] at h1
  exact ha h1

theorem hd_neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, hd_mul_neg, mul_comm]

theorem sumBelowK_swap_last {d : Nat} (f : Fin (d + 1) → K) (p : Fin (d + 1)) :
    sumFinK (fun j : Fin (d + 1) =>
      f (if j = p then ⟨d, by omega⟩ else if j = ⟨d, by omega⟩ then p else j)) = sumFinK f := by
  by_cases hpl : p = ⟨d, by omega⟩
  · unfold sumFinK
    apply sumBelowK_congr
    intro k hk
    simp only [hk, dite_true]
    by_cases h : (⟨k, hk⟩ : Fin (d + 1)) = p
    · rw [if_pos h, h, hpl]
    · have hne_last : (⟨k, hk⟩ : Fin (d + 1)) ≠ ⟨d, by omega⟩ := by rw [← hpl]; exact h
      rw [if_neg h, if_neg hne_last]
  · let g (j : Fin (d + 1)) : K :=
      if j = p then zero else if j = ⟨d, by omega⟩ then zero else f j
    have hlp : (⟨d, by omega⟩ : Fin (d + 1)) ≠ p := fun heq => hpl heq.symm
    have hsplit : ∀ (h : Fin (d + 1) → K),
        (∀ j, j ≠ p → j ≠ ⟨d, by omega⟩ → h j = g j) →
        sumFinK h = add (sumFinK g) (add (h p) (h ⟨d, by omega⟩)) := by
      intro h hagree
      have hfun : h = fun j =>
          add (g j) (add (if j = p then h p else zero)
                         (if j = ⟨d, by omega⟩ then h ⟨d, by omega⟩ else zero)) := by
        funext j
        by_cases hjp : j = p
        · subst hjp
          simp only [g, ite_true, hpl, ite_false, hd_add_zero, zero_add]
        · by_cases hjl : j = ⟨d, by omega⟩
          · rw [hjl]
            simp only [g, hlp, ite_false, ite_true, zero_add]
          · simp only [hjp, hjl, ite_false, hd_add_zero]
            exact hagree j hjp hjl
      have hsum : sumFinK h = sumFinK (fun j =>
          add (g j) (add (if j = p then h p else zero)
                         (if j = ⟨d, by omega⟩ then h ⟨d, by omega⟩ else zero))) :=
        congrArg sumFinK hfun
      rw [hsum, sumFinK_add, sumFinK_add, sumFinK_delta p (h p),
          sumFinK_delta ⟨d, by omega⟩ (h ⟨d, by omega⟩)]
    have h1 := hsplit (fun j => f (if j = p then ⟨d, by omega⟩ else if j = ⟨d, by omega⟩ then p else j)) (by
      intro j hjp hjl
      simp only [g, hjp, hjl, ite_false])
    have h2 := hsplit f (by
      intro j hjp hjl
      simp only [g, hjp, hjl, ite_false])
    simp only [ite_true, hlp, ite_false] at h1
    rw [h1, h2, add_comm (f ⟨d, by omega⟩) (f p)]

/-- **Rank-Nullity / Homogeneous Linear System Lemma:**
Any `k < d` vectors in `K^d` admit a nonzero vector orthogonal to all of them. -/
theorem exists_nonzero_orth_of_lt :
    ∀ (k d : Nat), k < d → ∀ (v : Fin k → Vec K d),
      ∃ x : Vec K d, NonzeroVec x ∧ ∀ i : Fin k, inner (v i) x = zero
  | 0, d, hd, _ => by
    let e0 : Vec K d := fun j => if j.val = 0 then one else zero
    refine ⟨e0, ⟨⟨0, hd⟩, ?_⟩, fun i => Fin.elim0 i⟩
    simp [e0, one_ne_zero]
  | k + 1, d, hkd, v => by
    let w : Vec K d := v ⟨k, by omega⟩
    by_cases hw0 : ∀ j : Fin d, w j = zero
    · have ⟨x, hnz, horth⟩ := exists_nonzero_orth_of_lt k d (by omega)
        (fun i => v ⟨i.val, by omega⟩)
      refine ⟨x, hnz, ?_⟩
      intro i
      by_cases hik : i.val = k
      · have heq : i = ⟨k, by omega⟩ := Fin.ext hik
        rw [heq]
        unfold inner
        have hzero : (fun j : Fin d => mul (conj (v ⟨k, by omega⟩ j)) (x j)) = (fun _ => zero) := by
          funext j
          change mul (conj (w j)) (x j) = zero
          rw [hw0 j, conj_zero, hd_zero_mul]
        rw [hzero, sumFinK_zero]
      · exact horth ⟨i.val, by omega⟩
    · have ⟨p, hp⟩ : ∃ p : Fin d, w p ≠ zero :=
        Classical.byContradiction fun hno =>
          hw0 fun j => Classical.byContradiction fun hj => hno ⟨j, hj⟩
      cases d with
      | zero => omega
      | succ d' =>
        let last : Fin (d' + 1) := ⟨d', by omega⟩
        let sw (j : Fin (d' + 1)) : Fin (d' + 1) :=
          if j = p then last else if j = last then p else j
        have hsw_inv : ∀ j, sw (sw j) = j := by
          intro j
          dsimp only [sw]
          by_cases h1 : j = p
          · rw [h1, if_pos rfl]
            by_cases h2 : last = p
            · rw [if_pos h2, h2]
            · rw [if_neg h2, if_pos rfl]
          · by_cases h2 : j = last
            · have hlp : last ≠ p := fun heq => h1 (h2.trans heq)
              rw [h2, if_neg hlp, if_pos rfl, if_pos rfl]
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        let w' : Vec K (d' + 1) := fun j => w (sw j)
        have hw'last : w' last ≠ zero := by
          have hswl : sw last = p := by
            dsimp only [sw]
            by_cases h : last = p
            · rw [if_pos h, h]
            · rw [if_neg h, if_pos rfl]
          simpa [w', hswl] using hp
        let c : K := conj (w' last)
        have hc : c ≠ zero := conj_ne_zero hw'last
        let invc : K := HermitianField.inv c
        have hcinv : mul c invc = one := HermitianField.mul_inv_cancel c hc
        let vRed (i : Fin k) : Vec K d' := fun j =>
          let u := fun t => v ⟨i.val, by omega⟩ (sw t)
          let coeff := mul (u last) (conj invc)
          add (u ⟨j.val, by omega⟩) (neg (mul coeff (w' ⟨j.val, by omega⟩)))
        have ⟨x', hnz', horth'⟩ := exists_nonzero_orth_of_lt k d' (by omega) vRed
        let S : K := sumFinK (fun j : Fin d' => mul (conj (w' ⟨j.val, by omega⟩)) (x' j))
        let yLast : K := neg (mul invc S)
        let y : Vec K (d' + 1) := fun j =>
          if hj : j.val < d' then x' ⟨j.val, hj⟩ else yLast
        have hinner_split : ∀ u : Vec K (d' + 1),
            inner u y = add (sumFinK (fun j : Fin d' => mul (conj (u ⟨j.val, by omega⟩)) (x' j)))
                            (mul (conj (u last)) yLast) := by
          intro u
          unfold inner sumFinK
          simp only [sumBelowK]
          have hpref : sumBelowK (fun t => if ht : t < d' + 1 then
                mul (conj (u ⟨t, ht⟩)) (y ⟨t, ht⟩) else zero) d' =
              sumBelowK (fun t => if ht : t < d' then
                mul (conj (u ⟨t, by omega⟩)) (x' ⟨t, ht⟩) else zero) d' := by
            apply sumBelowK_congr
            intro t ht
            have ht' : t < d' + 1 := by omega
            simp only [ht, ht', dite_true, y]
          have htop : (if ht : d' < d' + 1 then
                mul (conj (u ⟨d', ht⟩)) (y ⟨d', ht⟩) else zero) = mul (conj (u last)) yLast := by
            have hlt : d' < d' + 1 := by omega
            have hnot : ¬ (d' < d') := by omega
            simp only [hlt, dite_true, y, hnot, dite_false]
            rfl
          rw [hpref, htop]
        have hwy : inner w' y = zero := by
          rw [hinner_split w']
          change add S (mul c (neg (mul invc S))) = zero
          rw [hd_mul_neg, ← mul_assoc, hcinv, one_mul, hd_add_neg_cancel]
        have huy : ∀ i : Fin k, inner (fun t => v ⟨i.val, by omega⟩ (sw t)) y = zero := by
          intro i
          let u : Vec K (d' + 1) := fun t => v ⟨i.val, by omega⟩ (sw t)
          have hred_eq : inner (vRed i) x' = inner u y := by
            rw [hinner_split u]
            unfold inner
            have hfun : (fun j : Fin d' => mul (conj (vRed i j)) (x' j)) =
                (fun j : Fin d' =>
                  add (mul (conj (u ⟨j.val, by omega⟩)) (x' j))
                      (mul (mul (conj (u last)) (neg invc))
                           (mul (conj (w' ⟨j.val, by omega⟩)) (x' j)))) := by
              funext j
              dsimp only [vRed, u]
              rw [conj_add, conj_neg, conj_mul, conj_mul, conj_conj, hd_right_distrib]
              congr 1
              calc
                mul (neg (mul (mul (conj (u last)) invc) (conj (w' ⟨j.val, by omega⟩)))) (x' j)
                    = neg (mul (mul (mul (conj (u last)) invc) (conj (w' ⟨j.val, by omega⟩))) (x' j)) :=
                      hd_neg_mul _ _
                _ = neg (mul (mul (conj (u last)) invc) (mul (conj (w' ⟨j.val, by omega⟩)) (x' j))) := by
                      rw [mul_assoc]
                _ = mul (neg (mul (conj (u last)) invc)) (mul (conj (w' ⟨j.val, by omega⟩)) (x' j)) :=
                      (hd_neg_mul _ _).symm
                _ = mul (mul (conj (u last)) (neg invc)) (mul (conj (w' ⟨j.val, by omega⟩)) (x' j)) := by
                      rw [hd_mul_neg]
            rw [hfun, sumFinK_add, ← sumFinK_mul_left]
            congr 1
            change mul (mul (conj (u last)) (neg invc)) S = mul (conj (u last)) (neg (mul invc S))
            rw [mul_assoc, hd_neg_mul]
          rw [← hred_eq]
          exact horth' i
        let x : Vec K (d' + 1) := fun j => y (sw j)
        have hinner_sw : ∀ u : Vec K (d' + 1), inner u x = inner (fun t => u (sw t)) y := by
          intro u
          unfold inner
          have hfun : (fun t : Fin (d' + 1) => mul (conj (u (sw t))) (y t)) =
              (fun t : Fin (d' + 1) => mul (conj (u (sw t))) (x (sw t))) := by
            funext t
            simp only [x, hsw_inv]
          rw [hfun]
          exact (sumBelowK_swap_last (fun j => mul (conj (u j)) (x j)) p).symm
        refine ⟨x, ?_, ?_⟩
        · rcases hnz' with ⟨j0, hj0⟩
          refine ⟨sw ⟨j0.val, by omega⟩, ?_⟩
          simp only [x, hsw_inv, y, j0.isLt, dite_true]
          exact hj0
        · intro i
          rw [hinner_sw]
          by_cases hik : i.val = k
          · have heq : i = ⟨k, by omega⟩ := Fin.ext hik
            rw [heq]
            exact hwy
          · exact huy ⟨i.val, by omega⟩

end FieldLinearAlgebra

/-! ## 2. Degree Bound & General Heterogeneous Tripartite GUPB Lower Bound -/

section GUPBLowerBound

variable {K : Type u} [HermitianField K]

private def listOfPredGo {m : Nat} (p : Fin m → Bool) : (k : Nat) → k ≤ m → List (Fin m)
  | 0, _ => []
  | k + 1, hk =>
    let rest := listOfPredGo p k (by omega)
    if p ⟨k, by omega⟩ then ⟨k, by omega⟩ :: rest else rest

private def listOfPred {m : Nat} (p : Fin m → Bool) : List (Fin m) :=
  listOfPredGo p m (Nat.le_refl m)

private theorem listOfPredGo_mem {m : Nat} (p : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (i : Fin m),
      i ∈ listOfPredGo p k hk ↔ (i.val < k ∧ p i = true)
  | 0, _, i => by simp [listOfPredGo]
  | k + 1, hk, i => by
    simp only [listOfPredGo]
    cases hp : p ⟨k, by omega⟩
    · simp only [Bool.false_eq_true, ite_false, listOfPredGo_mem p k (by omega)]
      constructor
      · intro ⟨hlt, hpi⟩; exact ⟨by omega, hpi⟩
      · intro ⟨hlt, hpi⟩
        have hne : i.val ≠ k := by
          intro heq
          have hfeq : i = ⟨k, by omega⟩ := Fin.ext heq
          rw [hfeq, hp] at hpi
          contradiction
        exact ⟨by omega, hpi⟩
    · simp only [ite_true, List.mem_cons, listOfPredGo_mem p k (by omega)]
      constructor
      · intro h
        rcases h with heq | ⟨hlt, hpi⟩
        · rw [heq]; exact ⟨Nat.lt_succ_self k, hp⟩
        · exact ⟨by omega, hpi⟩
      · intro ⟨hlt, hpi⟩
        by_cases heq : i.val = k
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨by omega, hpi⟩

private theorem listOfPred_mem {m : Nat} (p : Fin m → Bool) (i : Fin m) :
    i ∈ listOfPred p ↔ p i = true := by
  have h := listOfPredGo_mem p m (Nat.le_refl m) i
  simp [listOfPred, i.isLt] at h
  exact h

private theorem listOfPredGo_len_succ {m : Nat} (p : Fin m → Bool) (k : Nat) (hk : k + 1 ≤ m) :
    (listOfPredGo p (k + 1) hk).length =
      (listOfPredGo p k (by omega)).length + (if p ⟨k, by omega⟩ then 1 else 0) := by
  simp only [listOfPredGo]
  cases p ⟨k, by omega⟩ <;> simp

private theorem listOfPred_length_add_not {m : Nat} (p : Fin m → Bool) :
    (listOfPred p).length + (listOfPred (fun i => !p i)).length = m := by
  have hgo : ∀ (k : Nat) (hk : k ≤ m),
      (listOfPredGo p k hk).length + (listOfPredGo (fun i => !p i) k hk).length = k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [listOfPredGo_len_succ p k hk, listOfPredGo_len_succ (fun i => !p i) k hk]
      have hih := ih (by omega)
      have hstep : (if p ⟨k, by omega⟩ then 1 else 0) +
                   (if !p ⟨k, by omega⟩ then 1 else 0) = 1 := by
        cases p ⟨k, by omega⟩ <;> rfl
      omega
  exact hgo m (Nat.le_refl m)

private theorem listOfPred_length_le_of_or {m : Nat} (p1 p2 p3 : Fin m → Bool)
    (i0 : Fin m)
    (hcov : ∀ j : Fin m, j ≠ i0 → p1 j = true ∨ p2 j = true ∨ p3 j = true) :
    m - 1 ≤ (listOfPred p1).length + (listOfPred p2).length + (listOfPred p3).length := by
  have hgo : ∀ (k : Nat) (hk : k ≤ m),
      (if i0.val < k then k - 1 else k) ≤
        (listOfPredGo p1 k hk).length +
        (listOfPredGo p2 k hk).length +
        (listOfPredGo p3 k hk).length := by
    intro k hk
    induction k with
    | zero => simp [listOfPredGo]
    | succ k ih =>
      have hih := ih (by omega)
      rw [listOfPredGo_len_succ p1 k hk, listOfPredGo_len_succ p2 k hk, listOfPredGo_len_succ p3 k hk]
      by_cases heq : i0.val = k
      · have hlt1 : i0.val < k + 1 := by omega
        have hnot : ¬ (i0.val < k) := by omega
        rw [if_neg hnot] at hih
        rw [if_pos hlt1]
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
          rw [if_pos hlt] at hih
          rw [if_pos hlt1]
          omega
        · have hnot1 : ¬ (i0.val < k + 1) := by omega
          rw [if_neg hlt] at hih
          rw [if_neg hnot1]
          omega
  have h := hgo m (Nat.le_refl m)
  rw [if_pos i0.isLt] at h
  exact h

private theorem list_mem_exists_get {α : Type} :
    ∀ (l : List α) (x : α), x ∈ l → ∃ r : Fin l.length, l[r] = x
  | [], _, h => by simp at h
  | a :: rest, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · rcases list_mem_exists_get rest x hmem with ⟨r, hr⟩
      exact ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, hr⟩

/-- **Bipartite Degree Bound:**
In any bipartite UPB `B` of size `m` in `K^{dA} ⊗ K^{dB}`, for any state `i0`,
at most `m - dB` states are orthogonal to `B i0` on party `A`. -/
theorem bipartite_orth_count_le {dA dB m : Nat} {B : Fin m → ProdState2 K dA dB}
    (i0 : Fin m) (hunext : IsUnextendible2 B) (hnz : NonzeroVec (B i0).a)
    (pA : Fin m → Bool)
    (hpA : ∀ j : Fin m, pA j = true ↔ inner (B j).a (B i0).a = zero) :
    (listOfPred pA).length ≤ m - dB := by
  let notA := listOfPred (fun j => !pA j)
  have hsum : (listOfPred pA).length + notA.length = m := listOfPred_length_add_not pA
  by_cases hge : dB ≤ notA.length
  · omega
  · exfalso
    have hlt : notA.length < dB := by omega
    let vecsB : Fin notA.length → Vec K dB := fun r => (B notA[r]).b
    have ⟨y, hny, horthY⟩ := exists_nonzero_orth_of_lt notA.length dB hlt vecsB
    have hfull : ∀ j : Fin m, inner (B j).a (B i0).a = zero ∨ inner (B j).b y = zero := by
      intro j
      cases hj : pA j
      · right
        have hmem : j ∈ notA := (listOfPred_mem (fun t => !pA t) j).2 (by simp [hj])
        rcases list_mem_exists_get notA j hmem with ⟨r, hr⟩
        have h0 := horthY r
        dsimp only [vecsB] at h0
        rw [hr] at h0
        exact h0
      · exact Or.inl ((hpA j).1 hj)
    rcases hunext (B i0).a y hfull with hA0 | hB0
    · rcases hnz with ⟨c, hc⟩; exact hc (hA0 c)
    · rcases hny with ⟨c, hc⟩; exact hc (hB0 c)

/-- **Heterogeneous Tripartite GUPB Lower Bound (All Hermitian Fields, including `ℂ`):**
Any tripartite GUPB of size `m` in `K^{d₁} ⊗ K^{d₂} ⊗ K^{d₃}` satisfies
`2 * m ≥ d₁ * d₂ + d₁ * d₃ + d₂ * d₃ - 1` (assuming `m > 0`). -/
theorem tripartite_gupb_lower_bound {d1 d2 d3 m : Nat} (hm : 0 < m)
    {B : Fin m → ProdState3 K d1 d2 d3} (hg : IsTripartiteGUPB B) :
    d1 * d2 + d1 * d3 + d2 * d3 - 1 ≤ 2 * m := by
  classical
  let i0 : Fin m := ⟨0, hm⟩
  let p1 : Fin m → Bool := fun j => decide (inner (B j).v1 (B i0).v1 = zero)
  let p2 : Fin m → Bool := fun j => decide (inner (B j).v2 (B i0).v2 = zero)
  let p3 : Fin m → Bool := fun j => decide (inner (B j).v3 (B i0).v3 = zero)
  have hb1 : (listOfPred p1).length ≤ m - d2 * d3 :=
    bipartite_orth_count_le i0 hg.2.2.2.1 (hg.2.1 i0).1 p1 (fun j => by simp [p1, cut1_23])
  have hb2 : (listOfPred p2).length ≤ m - d1 * d3 :=
    bipartite_orth_count_le i0 hg.2.2.2.2.1 (hg.2.1 i0).2.1 p2 (fun j => by simp [p2, cut2_13])
  have hb3 : (listOfPred p3).length ≤ m - d1 * d2 :=
    bipartite_orth_count_le i0 hg.2.2.2.2.2 (hg.2.1 i0).2.2 p3 (fun j => by simp [p3, cut3_12])
  have hcov : ∀ j : Fin m, j ≠ i0 → p1 j = true ∨ p2 j = true ∨ p3 j = true := by
    intro j hj
    rcases hg.2.2.1 j i0 hj with h1 | h2 | h3
    · exact Or.inl (by simp [p1, h1])
    · exact Or.inr (Or.inl (by simp [p2, h2]))
    · exact Or.inr (Or.inr (by simp [p3, h3]))
  have hsum := listOfPred_length_le_of_or p1 p2 p3 i0 hcov
  have hd23 : d2 * d3 ≤ m := by
    by_cases h : d2 * d3 ≤ m
    · exact h
    · exfalso
      have hlt : m < d2 * d3 := by omega
      let vecsB : Fin m → Vec K (d2 * d3) := fun j => (cut1_23 (B j)).b
      have ⟨y, hny, hy⟩ := exists_nonzero_orth_of_lt m (d2 * d3) hlt vecsB
      rcases hg.2.2.2.1 (B i0).v1 y (fun j => Or.inr (hy j)) with hA0 | hB0
      · rcases (hg.2.1 i0).1 with ⟨c, hc⟩; exact hc (hA0 c)
      · rcases hny with ⟨c, hc⟩; exact hc (hB0 c)
  have hd13 : d1 * d3 ≤ m := by
    by_cases h : d1 * d3 ≤ m
    · exact h
    · exfalso
      have hlt : m < d1 * d3 := by omega
      let vecsB : Fin m → Vec K (d1 * d3) := fun j => (cut2_13 (B j)).b
      have ⟨y, hny, hy⟩ := exists_nonzero_orth_of_lt m (d1 * d3) hlt vecsB
      rcases hg.2.2.2.2.1 (B i0).v2 y (fun j => Or.inr (hy j)) with hA0 | hB0
      · rcases (hg.2.1 i0).2.1 with ⟨c, hc⟩; exact hc (hA0 c)
      · rcases hny with ⟨c, hc⟩; exact hc (hB0 c)
  have hd12 : d1 * d2 ≤ m := by
    by_cases h : d1 * d2 ≤ m
    · exact h
    · exfalso
      have hlt : m < d1 * d2 := by omega
      let vecsB : Fin m → Vec K (d1 * d2) := fun j => (cut3_12 (B j)).b
      have ⟨y, hny, hy⟩ := exists_nonzero_orth_of_lt m (d1 * d2) hlt vecsB
      rcases hg.2.2.2.2.2 (B i0).v3 y (fun j => Or.inr (hy j)) with hA0 | hB0
      · rcases (hg.2.1 i0).2.2 with ⟨c, hc⟩; exact hc (hA0 c)
      · rcases hny with ⟨c, hc⟩; exact hc (hB0 c)
  omega

/-- **Corollary (`3 ⊗ 3 ⊗ 4`):** No GUPB of size `m ≤ 15` exists in `K³ ⊗ K³ ⊗ K⁴` (in particular `ℂ³ ⊗ ℂ³ ⊗ ℂ⁴`). -/
theorem gupb_334_ge_16 {m : Nat} (hm : 0 < m) {B : Fin m → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) : 16 ≤ m := by
  have h := tripartite_gupb_lower_bound hm hg
  omega

/-- **Corollary (`3 ⊗ 3 ⊗ 3`):** `m ≥ 13`. -/
theorem gupb_333_ge_13 {m : Nat} (hm : 0 < m) {B : Fin m → ProdState3 K 3 3 3}
    (hg : IsTripartiteGUPB B) : 13 ≤ m := by
  have h := tripartite_gupb_lower_bound hm hg
  omega

/-- **Corollary (`3 ⊗ 4 ⊗ 4`):** `m ≥ 20`. -/
theorem gupb_344_ge_20 {m : Nat} (hm : 0 < m) {B : Fin m → ProdState3 K 3 4 4}
    (hg : IsTripartiteGUPB B) : 20 ≤ m := by
  have h := tripartite_gupb_lower_bound hm hg
  omega

/-- **Corollary (`4 ⊗ 4 ⊗ 4`):** `m ≥ 24`. -/
theorem gupb_444_ge_24 {m : Nat} (hm : 0 < m) {B : Fin m → ProdState3 K 4 4 4}
    (hg : IsTripartiteGUPB B) : 24 ≤ m := by
  have h := tripartite_gupb_lower_bound hm hg
  omega

end GUPBLowerBound

end QuantumUPB

#print axioms QuantumUPB.exists_nonzero_orth_of_lt
#print axioms QuantumUPB.bipartite_orth_count_le
#print axioms QuantumUPB.tripartite_gupb_lower_bound
#print axioms QuantumUPB.gupb_334_ge_16
