import QuantumUPB.Core
import QuantumUPB.LowerBound
import QuantumUPB.Tight334
import QuantumUPB.Tight334b

namespace QuantumUPB

open HermitianDomain

section C4Dichotomy

variable {K : Type u} [HermitianField K]

/-! ## 1. Elementary 3D Cross-Product Algebra over `HermitianField K` -/

def Collinear {d : Nat} (u v : Vec K d) : Prop :=
  ∃ c : K, v = smulVec c u

private theorem inner3_eq (u x : Vec K 3) :
    inner u x = add (add (mul (conj (u ⟨0, by omega⟩)) (x ⟨0, by omega⟩))
                         (mul (conj (u ⟨1, by omega⟩)) (x ⟨1, by omega⟩)))
                    (mul (conj (u ⟨2, by omega⟩)) (x ⟨2, by omega⟩)) := by
  unfold inner sumFinK
  change add (add (add zero (mul (conj (u ⟨0, by omega⟩)) (x ⟨0, by omega⟩)))
                  (mul (conj (u ⟨1, by omega⟩)) (x ⟨1, by omega⟩)))
             (mul (conj (u ⟨2, by omega⟩)) (x ⟨2, by omega⟩)) = _
  rw [zero_add]

private theorem sub_eq_sub_of_add_eq {A B C D : K} (h : add D A = add C B) :
    add A (neg B) = add C (neg D) := by
  apply hd_add_right_cancel (a := add B D)
  calc
    add (add A (neg B)) (add B D)
        = add (add (add A (neg B)) B) D := (add_assoc _ _ _).symm
    _ = add A D := by rw [hd_add_add_cancel_right]
    _ = add D A := add_comm _ _
    _ = add C B := h
    _ = add (add C (add (neg D) D)) B := by rw [neg_add_cancel, hd_add_zero]
    _ = add (add (add C (neg D)) D) B := by rw [← add_assoc C (neg D) D]
    _ = add (add C (neg D)) (add D B) := add_assoc _ _ _
    _ = add (add C (neg D)) (add B D) := by rw [add_comm D B]

private theorem det2_elim (a0 a1 a2 b0 b1 b2 x0 x1 x2 : K)
    (ha : add (add (mul a0 x0) (mul a1 x1)) (mul a2 x2) = zero)
    (hb : add (add (mul b0 x0) (mul b1 x1)) (mul b2 x2) = zero) :
    mul (add (mul a1 b2) (neg (mul a2 b1))) x1 =
    mul (add (mul a2 b0) (neg (mul a0 b2))) x0 := by
  have ha' : add (mul a0 x0) (mul a1 x1) = neg (mul a2 x2) := by
    apply hd_add_right_cancel (a := mul a2 x2)
    rw [ha, neg_add_cancel]
  have hb' : add (mul b0 x0) (mul b1 x1) = neg (mul b2 x2) := by
    apply hd_add_right_cancel (a := mul b2 x2)
    rw [hb, neg_add_cancel]
  have hba : add (mul b2 (mul a0 x0)) (mul b2 (mul a1 x1)) =
             add (mul a2 (mul b0 x0)) (mul a2 (mul b1 x1)) := by
    rw [← left_distrib, ha', ← left_distrib, hb', hd_mul_neg, hd_mul_neg]
    congr 1
    rw [← mul_assoc, mul_comm b2 a2, mul_assoc]
  have hnorm : add (mul (mul a0 b2) x0) (mul (mul a1 b2) x1) =
               add (mul (mul a2 b0) x0) (mul (mul a2 b1) x1) := by
    have h1 : mul b2 (mul a0 x0) = mul (mul a0 b2) x0 := by
      rw [← mul_assoc, mul_comm b2 a0]
    have h2 : mul b2 (mul a1 x1) = mul (mul a1 b2) x1 := by
      rw [← mul_assoc, mul_comm b2 a1]
    have h3 : mul a2 (mul b0 x0) = mul (mul a2 b0) x0 := (mul_assoc _ _ _).symm
    have h4 : mul a2 (mul b1 x1) = mul (mul a2 b1) x1 := (mul_assoc _ _ _).symm
    rw [h1, h2, h3, h4] at hba
    exact hba
  rw [hd_right_distrib, hd_neg_mul, hd_right_distrib, hd_neg_mul]
  exact sub_eq_sub_of_add_eq hnorm

def cross3 (a b : Vec K 3) : Vec K 3
  | ⟨0, _⟩ => add (mul (a ⟨1, by omega⟩) (b ⟨2, by omega⟩))
                  (neg (mul (a ⟨2, by omega⟩) (b ⟨1, by omega⟩)))
  | ⟨1, _⟩ => add (mul (a ⟨2, by omega⟩) (b ⟨0, by omega⟩))
                  (neg (mul (a ⟨0, by omega⟩) (b ⟨2, by omega⟩)))
  | ⟨2, _⟩ => add (mul (a ⟨0, by omega⟩) (b ⟨1, by omega⟩))
                  (neg (mul (a ⟨1, by omega⟩) (b ⟨0, by omega⟩)))

private theorem cross3_zero_implies_collinear {a b : Vec K 3}
    (ha : NonzeroVec a) (hzero : ∀ j : Fin 3, cross3 a b j = zero) :
    Collinear a b := by
  have h01 : mul (a ⟨1, by omega⟩) (b ⟨2, by omega⟩) = mul (a ⟨2, by omega⟩) (b ⟨1, by omega⟩) := by
    have h := hzero ⟨0, by omega⟩
    simp only [cross3] at h
    apply hd_add_right_cancel (a := neg (mul (a ⟨2, by omega⟩) (b ⟨1, by omega⟩)))
    rw [h, hd_add_neg_cancel]
  have h12 : mul (a ⟨2, by omega⟩) (b ⟨0, by omega⟩) = mul (a ⟨0, by omega⟩) (b ⟨2, by omega⟩) := by
    have h := hzero ⟨1, by omega⟩
    simp only [cross3] at h
    apply hd_add_right_cancel (a := neg (mul (a ⟨0, by omega⟩) (b ⟨2, by omega⟩)))
    rw [h, hd_add_neg_cancel]
  have h20 : mul (a ⟨0, by omega⟩) (b ⟨1, by omega⟩) = mul (a ⟨1, by omega⟩) (b ⟨0, by omega⟩) := by
    have h := hzero ⟨2, by omega⟩
    simp only [cross3] at h
    apply hd_add_right_cancel (a := neg (mul (a ⟨1, by omega⟩) (b ⟨0, by omega⟩)))
    rw [h, hd_add_neg_cancel]
  have hpair : ∀ i j : Fin 3, mul (a i) (b j) = mul (a j) (b i) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact h20
    | 0, 2 => exact h12.symm
    | 1, 0 => exact h20.symm
    | 1, 1 => rfl
    | 1, 2 => exact h01
    | 2, 0 => exact h12
    | 2, 1 => exact h01.symm
    | 2, 2 => rfl
  rcases ha with ⟨j0, hj0⟩
  refine ⟨mul (b j0) (HermitianField.inv (a j0)), ?_⟩
  funext j
  dsimp only [smulVec]
  calc
    b j = mul one (b j) := (one_mul _).symm
    _ = mul (mul (a j0) (HermitianField.inv (a j0))) (b j) := by
          rw [HermitianField.mul_inv_cancel (a j0) hj0]
    _ = mul (HermitianField.inv (a j0)) (mul (a j0) (b j)) := by
          rw [mul_comm (a j0) (HermitianField.inv (a j0)), mul_assoc]
    _ = mul (HermitianField.inv (a j0)) (mul (a j) (b j0)) := by rw [hpair j0 j]
    _ = mul (mul (b j0) (HermitianField.inv (a j0))) (a j) := by
          rw [mul_comm (a j) (b j0), ← mul_assoc, mul_comm (HermitianField.inv (a j0)) (b j0)]

private theorem cross3_orth_proportional {u v x : Vec K 3}
    (hu : inner u x = zero) (hv : inner v x = zero) :
    let p := cross3 (fun j => conj (u j)) (fun j => conj (v j))
    ∀ k l : Fin 3, mul (p k) (x l) = mul (p l) (x k) := by
  intro p
  let a : Vec K 3 := fun j => conj (u j)
  let b : Vec K 3 := fun j => conj (v j)
  have ha : add (add (mul (a ⟨0, by omega⟩) (x ⟨0, by omega⟩))
                     (mul (a ⟨1, by omega⟩) (x ⟨1, by omega⟩)))
                (mul (a ⟨2, by omega⟩) (x ⟨2, by omega⟩)) = zero := by
    rw [← inner3_eq u x]; exact hu
  have hb : add (add (mul (b ⟨0, by omega⟩) (x ⟨0, by omega⟩))
                     (mul (b ⟨1, by omega⟩) (x ⟨1, by omega⟩)))
                (mul (b ⟨2, by omega⟩) (x ⟨2, by omega⟩)) = zero := by
    rw [← inner3_eq v x]; exact hv
  have h01 : mul (p ⟨0, by omega⟩) (x ⟨1, by omega⟩) = mul (p ⟨1, by omega⟩) (x ⟨0, by omega⟩) :=
    det2_elim (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) (a ⟨2, by omega⟩)
              (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) (b ⟨2, by omega⟩)
              (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) ha hb
  have ha1 : add (add (mul (a ⟨1, by omega⟩) (x ⟨1, by omega⟩))
                      (mul (a ⟨2, by omega⟩) (x ⟨2, by omega⟩)))
                 (mul (a ⟨0, by omega⟩) (x ⟨0, by omega⟩)) = zero := by
    rw [add_assoc, add_comm (mul (a ⟨0, by omega⟩) (x ⟨0, by omega⟩))] at ha
    exact ha
  have hb1 : add (add (mul (b ⟨1, by omega⟩) (x ⟨1, by omega⟩))
                      (mul (b ⟨2, by omega⟩) (x ⟨2, by omega⟩)))
                 (mul (b ⟨0, by omega⟩) (x ⟨0, by omega⟩)) = zero := by
    rw [add_assoc, add_comm (mul (b ⟨0, by omega⟩) (x ⟨0, by omega⟩))] at hb
    exact hb
  have h12 : mul (p ⟨1, by omega⟩) (x ⟨2, by omega⟩) = mul (p ⟨2, by omega⟩) (x ⟨1, by omega⟩) :=
    det2_elim (a ⟨1, by omega⟩) (a ⟨2, by omega⟩) (a ⟨0, by omega⟩)
              (b ⟨1, by omega⟩) (b ⟨2, by omega⟩) (b ⟨0, by omega⟩)
              (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨0, by omega⟩) ha1 hb1
  have ha2 : add (add (mul (a ⟨2, by omega⟩) (x ⟨2, by omega⟩))
                      (mul (a ⟨0, by omega⟩) (x ⟨0, by omega⟩)))
                 (mul (a ⟨1, by omega⟩) (x ⟨1, by omega⟩)) = zero := by
    rw [add_assoc, add_comm (mul (a ⟨1, by omega⟩) (x ⟨1, by omega⟩))] at ha1
    exact ha1
  have hb2 : add (add (mul (b ⟨2, by omega⟩) (x ⟨2, by omega⟩))
                      (mul (b ⟨0, by omega⟩) (x ⟨0, by omega⟩)))
                 (mul (b ⟨1, by omega⟩) (x ⟨1, by omega⟩)) = zero := by
    rw [add_assoc, add_comm (mul (b ⟨1, by omega⟩) (x ⟨1, by omega⟩))] at hb1
    exact hb1
  have h20 : mul (p ⟨2, by omega⟩) (x ⟨0, by omega⟩) = mul (p ⟨0, by omega⟩) (x ⟨2, by omega⟩) :=
    det2_elim (a ⟨2, by omega⟩) (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)
              (b ⟨2, by omega⟩) (b ⟨0, by omega⟩) (b ⟨1, by omega⟩)
              (x ⟨2, by omega⟩) (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) ha2 hb2
  intro ⟨k, hk⟩ ⟨l, hl⟩
  match k, l with
  | 0, 0 => rfl
  | 0, 1 => exact h01
  | 0, 2 => exact h20.symm
  | 1, 0 => exact h01.symm
  | 1, 1 => rfl
  | 1, 2 => exact h12
  | 2, 0 => exact h20
  | 2, 1 => exact h12.symm
  | 2, 2 => rfl

/-- **3D Common-Orthogonal Collinearity Theorem:**
In `K³`, if `u, v` are non-collinear (with `u ≠ 0`) and `w, z` are both orthogonal to `u` and `v`
(with `w ≠ 0`), then `w` and `z` must be collinear. -/
theorem orth_common_collinear_3 {u v w z : Vec K 3}
    (hu0 : NonzeroVec u) (hw0 : NonzeroVec w)
    (hnc : ¬ Collinear u v)
    (huw : inner u w = zero) (hvw : inner v w = zero)
    (huz : inner u z = zero) (hvz : inner v z = zero) :
    Collinear w z := by
  let a : Vec K 3 := fun j => conj (u j)
  let b : Vec K 3 := fun j => conj (v j)
  let p : Vec K 3 := cross3 a b
  have ha0 : NonzeroVec a := by
    rcases hu0 with ⟨j, hj⟩
    exact ⟨j, conj_ne_zero hj⟩
  have hp0 : NonzeroVec p := by
    apply Classical.byContradiction
    intro hno
    have hzero : ∀ j : Fin 3, p j = zero := fun j =>
      Classical.byContradiction fun hj => hno ⟨j, hj⟩
    rcases cross3_zero_implies_collinear ha0 hzero with ⟨c, hc⟩
    apply hnc
    refine ⟨conj c, ?_⟩
    funext j
    have hcj := congrFun hc j
    dsimp only [a, b, smulVec] at hcj
    have hcj' := congrArg conj hcj
    rw [conj_conj, conj_mul, conj_conj] at hcj'
    exact hcj'
  rcases hp0 with ⟨k0, hk0⟩
  have hpw := cross3_orth_proportional huw hvw
  have hpz := cross3_orth_proportional huz hvz
  have hscale : ∀ (x : Vec K 3),
      (∀ k l : Fin 3, mul (p k) (x l) = mul (p l) (x k)) →
      x = smulVec (mul (x k0) (HermitianField.inv (p k0))) p := by
    intro x hpx
    funext l
    dsimp only [smulVec]
    calc
      x l = mul one (x l) := (one_mul _).symm
      _ = mul (mul (p k0) (HermitianField.inv (p k0))) (x l) := by
            rw [HermitianField.mul_inv_cancel (p k0) hk0]
      _ = mul (HermitianField.inv (p k0)) (mul (p k0) (x l)) := by
            rw [mul_comm (p k0) (HermitianField.inv (p k0)), mul_assoc]
      _ = mul (HermitianField.inv (p k0)) (mul (p l) (x k0)) := by rw [hpx k0 l]
      _ = mul (mul (x k0) (HermitianField.inv (p k0))) (p l) := by
            rw [mul_comm (p l) (x k0), ← mul_assoc, mul_comm (HermitianField.inv (p k0)) (x k0)]
  have hw_eq := hscale w hpw
  have hz_eq := hscale z hpz
  let lw := mul (w k0) (HermitianField.inv (p k0))
  let lz := mul (z k0) (HermitianField.inv (p k0))
  have hlw : lw ≠ zero := by
    intro h0
    rcases hw0 with ⟨j, hj⟩
    have hjw : w j = mul lw (p j) := congrFun hw_eq j
    rw [h0, hd_zero_mul] at hjw
    exact hj hjw
  refine ⟨mul lz (HermitianField.inv lw), ?_⟩
  funext j
  dsimp only [smulVec]
  have hjw : w j = mul lw (p j) := congrFun hw_eq j
  have hjz : z j = mul lz (p j) := congrFun hz_eq j
  rw [hjz, hjw]
  calc
    mul lz (p j) = mul (mul lz one) (p j) := by rw [hd_mul_one]
    _ = mul (mul lz (mul lw (HermitianField.inv lw))) (p j) := by
          rw [HermitianField.mul_inv_cancel lw hlw]
    _ = mul (mul (mul lz (HermitianField.inv lw)) lw) (p j) := by
          rw [mul_comm lw (HermitianField.inv lw), ← mul_assoc lz (HermitianField.inv lw) lw]
    _ = mul (mul lz (HermitianField.inv lw)) (mul lw (p j)) := mul_assoc _ _ _

/-! ## 2. `C₄`-Dichotomy for Party 1 and Party 2 Orthogonality Graphs -/

/-- **Theorem 8 (`C₄`-Dichotomy on Party 1):**
In any size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴`, any 4-cycle `a - b - c - d - a` in the party-1
orthogonality graph satisfies either `a ∥ c` or `b ∥ d`; hence the quotient graph modulo
collinearity is strictly `C₄`-free. -/
theorem gupb_334_m16_c4_dichotomy_1 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) {a b c d : Fin 16}
    (hab : inner (B a).v1 (B b).v1 = zero)
    (hcb : inner (B c).v1 (B b).v1 = zero)
    (had : inner (B a).v1 (B d).v1 = zero)
    (hcd : inner (B c).v1 (B d).v1 = zero) :
    Collinear (B a).v1 (B c).v1 ∨ Collinear (B b).v1 (B d).v1 := by
  by_cases hac : Collinear (B a).v1 (B c).v1
  · exact Or.inl hac
  · exact Or.inr (orth_common_collinear_3 (hg.2.1 a).1 (hg.2.1 b).1 hac hab hcb had hcd)

/-- **Theorem 9 (`C₄`-Dichotomy on Party 2):**
Analogous `C₄`-freeness of the quotient orthogonality graph on party 2. -/
theorem gupb_334_m16_c4_dichotomy_2 {B : Fin 16 → ProdState3 K 3 3 4}
    (hg : IsTripartiteGUPB B) {a b c d : Fin 16}
    (hab : inner (B a).v2 (B b).v2 = zero)
    (hcb : inner (B c).v2 (B b).v2 = zero)
    (had : inner (B a).v2 (B d).v2 = zero)
    (hcd : inner (B c).v2 (B d).v2 = zero) :
    Collinear (B a).v2 (B c).v2 ∨ Collinear (B b).v2 (B d).v2 := by
  by_cases hac : Collinear (B a).v2 (B c).v2
  · exact Or.inl hac
  · exact Or.inr (orth_common_collinear_3 (hg.2.1 a).2.1 (hg.2.1 b).2.1 hac hab hcb had hcd)

end C4Dichotomy

end QuantumUPB

#print axioms QuantumUPB.orth_common_collinear_3
#print axioms QuantumUPB.gupb_334_m16_c4_dichotomy_1
#print axioms QuantumUPB.gupb_334_m16_c4_dichotomy_2
