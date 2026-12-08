namespace QuantumUPB

/-! ## 1. Abstract Characteristic-Zero Integral Domain with Involution (`HermitianDomain`) -/

class HermitianDomain (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  conj : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  neg_add_cancel : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  conj_zero : conj zero = zero
  conj_one : conj one = one
  conj_add : ∀ a b : K, conj (add a b) = add (conj a) (conj b)
  conj_neg : ∀ a : K, conj (neg a) = neg (conj a)
  conj_mul : ∀ a b : K, conj (mul a b) = mul (conj a) (conj b)
  conj_conj : ∀ a : K, conj (conj a) = a
  mul_eq_zero : ∀ a b : K, mul a b = zero → a = zero ∨ b = zero
  nat_pos_ne_zero : ∀ n : Nat, n ≠ 0 →
    Nat.rec zero (fun _ acc => add acc one) n ≠ zero

instance : HermitianDomain Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  conj := id
  add_assoc := fun a b c => by omega
  add_comm := fun a b => by omega
  zero_add := fun a => by omega
  neg_add_cancel := fun a => by omega
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  conj_zero := rfl
  conj_one := rfl
  conj_add := fun _ _ => rfl
  conj_neg := fun _ => rfl
  conj_mul := fun _ _ => rfl
  conj_conj := fun _ => rfl
  mul_eq_zero := fun _ _ h => Int.mul_eq_zero.mp h
  nat_pos_ne_zero := fun n hn => by
    have hrec : ∀ k : Nat, Nat.rec (0 : Int) (fun _ acc => acc + 1) k = Int.ofNat k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change (Nat.rec (0 : Int) (fun _ acc => acc + 1) k) + 1 = Int.ofNat (k + 1)
        rw [ih]; rfl
    rw [hrec n]
    intro h0
    exact hn (Int.ofNat.inj h0)

open HermitianDomain

section DomainLemmas

variable {K : Type u} [HermitianDomain K]

theorem hd_add_zero (a : K) : add a zero = a := by rw [add_comm, zero_add]

theorem hd_add_neg_cancel (a : K) : add a (neg a) = zero := by rw [add_comm, neg_add_cancel]

theorem hd_add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem hd_add_right_cancel {a b c : K} (h : add b a = add c a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact hd_add_left_cancel h

theorem hd_neg_zero : neg (zero : K) = zero := by
  apply hd_add_right_cancel (a := zero); rw [neg_add_cancel, zero_add]

theorem hd_neg_neg (a : K) : neg (neg a) = a := by
  apply hd_add_left_cancel (a := neg a); rw [hd_add_neg_cancel, neg_add_cancel]

theorem hd_neg_add (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  apply hd_add_right_cancel (a := add a b)
  rw [neg_add_cancel]
  symm
  calc
    add (add (neg a) (neg b)) (add a b)
        = add (neg a) (add (neg b) (add a b)) := add_assoc _ _ _
    _ = add (neg a) (add (neg b) (add b a)) := by rw [add_comm a b]
    _ = add (neg a) (add (add (neg b) b) a) := by rw [← add_assoc (neg b) b a]
    _ = add (neg a) (add zero a) := by rw [neg_add_cancel]
    _ = add (neg a) a := by rw [zero_add]
    _ = zero := neg_add_cancel a

theorem hd_mul_one (a : K) : mul a one = a := by rw [mul_comm, one_mul]

theorem hd_right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem hd_mul_zero (a : K) : mul a zero = zero := by
  apply hd_add_left_cancel (a := mul a zero)
  rw [← left_distrib, hd_add_zero, hd_add_zero]

theorem hd_zero_mul (a : K) : mul zero a = zero := by rw [mul_comm, hd_mul_zero]

theorem hd_mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  apply hd_add_right_cancel (a := mul a b)
  rw [← left_distrib, neg_add_cancel, hd_mul_zero, neg_add_cancel]

theorem hd_add_neg_cancel_right (a b : K) : add (add a b) (neg b) = a := by
  rw [add_assoc, hd_add_neg_cancel, hd_add_zero]

theorem hd_add_add_cancel_right (a b : K) : add (add a (neg b)) b = a := by
  rw [add_assoc, neg_add_cancel, hd_add_zero]

def ofNatK (K : Type u) [HermitianDomain K] : Nat → K
  | 0 => zero
  | n + 1 => add (ofNatK K n) one

def ofIntK (K : Type u) [HermitianDomain K] : Int → K
  | Int.ofNat n => ofNatK K n
  | Int.negSucc n => neg (ofNatK K (n + 1))

theorem ofNatK_eq_rec (n : Nat) :
    ofNatK K n = Nat.rec (zero : K) (fun _ acc => add acc one) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change add (ofNatK K n) one = add (Nat.rec zero (fun _ acc => add acc one) n) one
    rw [ih]

theorem ofIntK_ne_zero {z : Int} (hz : z ≠ 0) : ofIntK K z ≠ zero := by
  cases z with
  | ofNat n =>
    have hn : n ≠ 0 := fun h => hz (by rw [h]; rfl)
    intro h0
    have hrec := ofNatK_eq_rec (K := K) n
    change ofNatK K n = zero at h0
    rw [h0] at hrec
    exact nat_pos_ne_zero (K := K) n hn hrec.symm
  | negSucc n =>
    intro hneg
    change neg (ofNatK K (n + 1)) = zero at hneg
    have hpos : ofNatK K (n + 1) = zero := by
      have h1 := congrArg neg hneg
      rw [hd_neg_neg, hd_neg_zero] at h1
      exact h1
    have hrec := ofNatK_eq_rec (K := K) (n + 1)
    rw [hpos] at hrec
    exact nat_pos_ne_zero (K := K) (n + 1) (Nat.succ_ne_zero n) hrec.symm

theorem conj_ofNatK (n : Nat) : conj (ofNatK K n) = ofNatK K n := by
  induction n with
  | zero => exact conj_zero
  | succ n ih =>
    change conj (add (ofNatK K n) one) = add (ofNatK K n) one
    rw [conj_add, ih, conj_one]

theorem conj_ofIntK (z : Int) : conj (ofIntK K z) = ofIntK K z := by
  cases z with
  | ofNat n => exact conj_ofNatK n
  | negSucc n =>
    change conj (neg (ofNatK K (n + 1))) = neg (ofNatK K (n + 1))
    rw [conj_neg, conj_ofNatK]

theorem ofIntK_zero : ofIntK K 0 = zero := rfl

theorem ofIntK_one : ofIntK K 1 = one := zero_add one

theorem ofIntK_neg (z : Int) : ofIntK K (-z) = neg (ofIntK K z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact hd_neg_zero.symm
    | succ _ => rfl
  | negSucc _ => exact (hd_neg_neg _).symm

theorem ofIntK_add_one (z : Int) : ofIntK K (z + 1) = add (ofIntK K z) one := by
  cases z with
  | ofNat _ => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change zero = add (neg (add zero one)) one
      rw [zero_add, neg_add_cancel]
    | succ k =>
      change neg (ofNatK K (k + 1)) = add (neg (add (ofNatK K (k + 1)) one)) one
      rw [hd_neg_add, hd_add_add_cancel_right]

theorem ofIntK_sub_one (z : Int) : ofIntK K (z - 1) = add (ofIntK K z) (neg one) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change neg (add zero one) = add zero (neg one)
      rw [zero_add, zero_add]
    | succ k =>
      have h : Int.ofNat (k + 1) - 1 = Int.ofNat k := Int.add_sub_cancel (Int.ofNat k) 1
      rw [h]
      change ofNatK K k = add (add (ofNatK K k) one) (neg one)
      rw [hd_add_neg_cancel_right]
  | negSucc n =>
    change neg (add (ofNatK K (n + 1)) one) = add (neg (ofNatK K (n + 1))) (neg one)
    rw [hd_neg_add]

theorem ofIntK_add (x y : Int) : ofIntK K (x + y) = add (ofIntK K x) (ofIntK K y) := by
  cases y with
  | ofNat n =>
    induction n with
    | zero =>
      have h0 : x + Int.ofNat 0 = x := Int.add_zero x
      rw [h0]
      exact (hd_add_zero _).symm
    | succ k ih =>
      have h : x + Int.ofNat (k + 1) = (x + Int.ofNat k) + 1 :=
        (Int.add_assoc x (Int.ofNat k) 1).symm
      rw [h, ofIntK_add_one, ih]
      exact add_assoc _ _ _
  | negSucc n =>
    induction n with
    | zero =>
      have h : x + Int.negSucc 0 = x - 1 := by rw [Int.sub_eq_add_neg]; rfl
      rw [h, ofIntK_sub_one]
      change add (ofIntK K x) (neg one) = add (ofIntK K x) (neg (add zero one))
      rw [zero_add]
    | succ k ih =>
      have h : x + Int.negSucc (k + 1) = (x + Int.negSucc k) - 1 := by
        rw [Int.sub_eq_add_neg]
        exact (Int.add_assoc x (Int.negSucc k) (-1)).symm
      rw [h, ofIntK_sub_one, ih]
      change add (add (ofIntK K x) (neg (ofNatK K (k + 1)))) (neg one) =
        add (ofIntK K x) (neg (add (ofNatK K (k + 1)) one))
      rw [hd_neg_add, add_assoc]

private theorem ofIntK_mul_ofNat (x : Int) (n : Nat) :
    ofIntK K (x * Int.ofNat n) = mul (ofIntK K x) (ofIntK K (Int.ofNat n)) := by
  induction n with
  | zero =>
    have h0 : Int.ofNat 0 = (0 : Int) := rfl
    rw [h0, Int.mul_zero]
    exact (hd_mul_zero _).symm
  | succ k ih =>
    have h1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [h1, Int.mul_add, Int.mul_one, ofIntK_add, ih, ofIntK_add, ofIntK_one,
        left_distrib, hd_mul_one]

theorem ofIntK_mul (x y : Int) : ofIntK K (x * y) = mul (ofIntK K x) (ofIntK K y) := by
  cases y with
  | ofNat n => exact ofIntK_mul_ofNat x n
  | negSucc n =>
    have h1 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [h1, Int.mul_neg, ofIntK_neg, ofIntK_neg, hd_mul_neg, ofIntK_mul_ofNat]

end DomainLemmas

/-! ## 2. Finite Sums, Inner Products, and Kronecker Tensor Products over `K` -/

section LinearAlgebra

variable {K : Type u} [HermitianDomain K]

def sumBelowK (f : Nat → K) : Nat → K
  | 0 => zero
  | m + 1 => add (sumBelowK f m) (f m)

def sumFinK {N : Nat} (f : Fin N → K) : K :=
  sumBelowK (fun k => if h : k < N then f ⟨k, h⟩ else zero) N

theorem sumBelowK_congr {f g : Nat → K} {m : Nat}
    (h : ∀ k, k < m → f k = g k) : sumBelowK f m = sumBelowK g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumBelowK]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem sumBelowK_zero (m : Nat) : sumBelowK (fun _ => (zero : K)) m = zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumBelowK, ih, hd_add_zero]

theorem sumBelowK_add (f g : Nat → K) (m : Nat) :
    sumBelowK (fun k => add (f k) (g k)) m = add (sumBelowK f m) (sumBelowK g m) := by
  induction m with
  | zero => simp only [sumBelowK, hd_add_zero]
  | succ m ih =>
    simp only [sumBelowK, ih]
    calc
      add (add (sumBelowK f m) (sumBelowK g m)) (add (f m) (g m))
          = add (sumBelowK f m) (add (sumBelowK g m) (add (f m) (g m))) := add_assoc _ _ _
      _ = add (sumBelowK f m) (add (add (sumBelowK g m) (f m)) (g m)) := by
            rw [← add_assoc (sumBelowK g m)]
      _ = add (sumBelowK f m) (add (add (f m) (sumBelowK g m)) (g m)) := by
            rw [add_comm (sumBelowK g m) (f m)]
      _ = add (sumBelowK f m) (add (f m) (add (sumBelowK g m) (g m))) := by
            rw [add_assoc (f m)]
      _ = add (add (sumBelowK f m) (f m)) (add (sumBelowK g m) (g m)) := (add_assoc _ _ _).symm

theorem sumBelowK_mul_left (c : K) (f : Nat → K) (m : Nat) :
    mul c (sumBelowK f m) = sumBelowK (fun k => mul c (f k)) m := by
  induction m with
  | zero => exact hd_mul_zero c
  | succ m ih => simp only [sumBelowK, left_distrib, ih]

theorem sumBelowK_mul_right (f : Nat → K) (c : K) (m : Nat) :
    mul (sumBelowK f m) c = sumBelowK (fun k => mul (f k) c) m := by
  rw [mul_comm, sumBelowK_mul_left]
  apply sumBelowK_congr; intro k _; exact mul_comm c (f k)

theorem sumBelowK_append (f : Nat → K) (a b : Nat) :
    sumBelowK f (a + b) = add (sumBelowK f a) (sumBelowK (fun j => f (a + j)) b) := by
  induction b with
  | zero => simp only [Nat.add_zero, sumBelowK, hd_add_zero]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h]; simp only [sumBelowK, ih, add_assoc]

theorem sumBelowK_mul_range (f : Nat → K) (m d : Nat) :
    sumBelowK f (m * d) = sumBelowK (fun i => sumBelowK (fun j => f (i * d + j)) d) m := by
  induction m with
  | zero => simp only [Nat.zero_mul, sumBelowK]
  | succ m ih => rw [Nat.succ_mul, sumBelowK_append, ih]; rfl

theorem sumBelowK_delta (m : Nat) (c : Nat) (hc : c < m) (a : K) :
    sumBelowK (fun k => if k = c then a else zero) m = a := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hcm : c = m
    · subst hcm
      have hpref : sumBelowK (fun k => if k = c then a else zero) c = zero := by
        calc
          sumBelowK (fun k => if k = c then a else zero) c
              = sumBelowK (fun _ => zero) c := by
                apply sumBelowK_congr
                intro k hk
                exact if_neg (by omega)
          _ = zero := sumBelowK_zero c
      simp only [sumBelowK, hpref, ite_true, zero_add]
    · have hne : m ≠ c := fun h => hcm h.symm
      simp only [sumBelowK]
      rw [if_neg hne, hd_add_zero]
      exact ih (by omega)

theorem sumFinK_zero {N : Nat} : sumFinK (fun _ : Fin N => (zero : K)) = zero := by
  unfold sumFinK
  calc
    sumBelowK (fun k => if _ : k < N then (zero : K) else zero) N
        = sumBelowK (fun _ => zero) N := by
          apply sumBelowK_congr; intro k hk; simp only [hk, dite_true]
    _ = zero := sumBelowK_zero N

theorem sumFinK_add {N : Nat} (f g : Fin N → K) :
    sumFinK (fun x => add (f x) (g x)) = add (sumFinK f) (sumFinK g) := by
  unfold sumFinK; rw [← sumBelowK_add]
  apply sumBelowK_congr; intro k hk; simp only [hk, dite_true]

theorem sumFinK_mul_left {N : Nat} (c : K) (f : Fin N → K) :
    mul c (sumFinK f) = sumFinK (fun x => mul c (f x)) := by
  unfold sumFinK; rw [sumBelowK_mul_left]
  apply sumBelowK_congr; intro k hk; simp only [hk, dite_true]

theorem sumFinK_delta {N : Nat} (c : Fin N) (a : K) :
    sumFinK (fun x => if x = c then a else zero) = a := by
  unfold sumFinK
  calc
    sumBelowK (fun k => if h : k < N then if (⟨k, h⟩ : Fin N) = c then a else zero else zero) N
        = sumBelowK (fun k => if k = c.val then a else zero) N := by
          apply sumBelowK_congr
          intro k hk
          simp only [hk, dite_true]
          by_cases hkc : k = c.val
          · have heq : (⟨k, hk⟩ : Fin N) = c := Fin.ext hkc
            rw [if_pos heq, if_pos hkc]
          · have hne : (⟨k, hk⟩ : Fin N) ≠ c := fun h => hkc (congrArg Fin.val h)
            rw [if_neg hne, if_neg hkc]
    _ = a := sumBelowK_delta N c.val c.isLt a

abbrev Vec (K : Type u) (d : Nat) := Fin d → K

def inner {d : Nat} (u v : Vec K d) : K :=
  sumFinK (fun j => mul (conj (u j)) (v j))

def NonzeroVec {d : Nat} (v : Vec K d) : Prop :=
  ∃ j : Fin d, v j ≠ zero

private theorem div_lt_of_lt_mul_right {a d1 d2 : Nat} (h : a < d1 * d2) : a / d2 < d1 := by
  have hd2 : 0 < d2 := by cases d2 with | zero => simp at h | succ _ => omega
  by_cases hlt : a / d2 < d1
  · exact hlt
  · exfalso
    have hmul : d1 * d2 ≤ (a / d2) * d2 := Nat.mul_le_mul_right d2 (by omega)
    have hdm := Nat.div_add_mod a d2
    have hcomm := Nat.mul_comm d2 (a / d2)
    omega

private theorem mod_lt_of_lt_mul_right {a d1 d2 : Nat} (h : a < d1 * d2) : a % d2 < d2 := by
  have hd2 : 0 < d2 := by cases d2 with | zero => simp at h | succ _ => omega
  exact Nat.mod_lt a hd2

private theorem mul_add_div_eq {i j d : Nat} (hj : j < d) : (i * d + j) / d = i := by
  rw [Nat.mul_comm i d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]

private theorem mul_add_mod_eq {i j d : Nat} (hj : j < d) : (i * d + j) % d = j := by
  rw [Nat.mul_comm i d, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

private theorem mul_add_lt_mul {i j d1 d2 : Nat} (hi : i < d1) (hj : j < d2) :
    i * d2 + j < d1 * d2 := by
  have h1 : (i + 1) * d2 ≤ d1 * d2 := Nat.mul_le_mul_right d2 (by omega)
  rw [Nat.succ_mul] at h1
  omega

def kron {d1 d2 : Nat} (u1 : Vec K d1) (u2 : Vec K d2) : Vec K (d1 * d2) :=
  fun idx =>
    mul (u1 ⟨idx.val / d2, div_lt_of_lt_mul_right idx.isLt⟩)
        (u2 ⟨idx.val % d2, mod_lt_of_lt_mul_right idx.isLt⟩)

theorem inner_kron {d1 d2 : Nat} (u1 v1 : Vec K d1) (u2 v2 : Vec K d2) :
    inner (kron u1 u2) (kron v1 v2) = mul (inner u1 v1) (inner u2 v2) := by
  unfold inner sumFinK
  rw [sumBelowK_mul_range, sumBelowK_mul_right]
  apply sumBelowK_congr; intro i hi
  simp only [hi, dite_true]
  rw [sumBelowK_mul_left]
  apply sumBelowK_congr; intro j hj
  have hij : i * d2 + j < d1 * d2 := mul_add_lt_mul hi hj
  simp only [hj, hij, dite_true, kron]
  have hfi : (⟨(i * d2 + j) / d2, div_lt_of_lt_mul_right hij⟩ : Fin d1) = ⟨i, hi⟩ :=
    Fin.ext (mul_add_div_eq hj)
  have hfj : (⟨(i * d2 + j) % d2, mod_lt_of_lt_mul_right hij⟩ : Fin d2) = ⟨j, hj⟩ :=
    Fin.ext (mul_add_mod_eq hj)
  rw [hfi, hfj, conj_mul]
  calc
    mul (mul (conj (u1 ⟨i, hi⟩)) (conj (u2 ⟨j, hj⟩))) (mul (v1 ⟨i, hi⟩) (v2 ⟨j, hj⟩))
        = mul (conj (u1 ⟨i, hi⟩)) (mul (conj (u2 ⟨j, hj⟩)) (mul (v1 ⟨i, hi⟩) (v2 ⟨j, hj⟩))) :=
          mul_assoc _ _ _
    _ = mul (conj (u1 ⟨i, hi⟩)) (mul (mul (conj (u2 ⟨j, hj⟩)) (v1 ⟨i, hi⟩)) (v2 ⟨j, hj⟩)) := by
          rw [← mul_assoc (conj (u2 ⟨j, hj⟩))]
    _ = mul (conj (u1 ⟨i, hi⟩)) (mul (mul (v1 ⟨i, hi⟩) (conj (u2 ⟨j, hj⟩))) (v2 ⟨j, hj⟩)) := by
          rw [mul_comm (conj (u2 ⟨j, hj⟩)) (v1 ⟨i, hi⟩)]
    _ = mul (conj (u1 ⟨i, hi⟩)) (mul (v1 ⟨i, hi⟩) (mul (conj (u2 ⟨j, hj⟩)) (v2 ⟨j, hj⟩))) := by
          rw [mul_assoc (v1 ⟨i, hi⟩)]
    _ = mul (mul (conj (u1 ⟨i, hi⟩)) (v1 ⟨i, hi⟩)) (mul (conj (u2 ⟨j, hj⟩)) (v2 ⟨j, hj⟩)) :=
          (mul_assoc _ _ _).symm

theorem kron_nonzero {d1 d2 : Nat} {u1 : Vec K d1} {u2 : Vec K d2}
    (h1 : NonzeroVec u1) (h2 : NonzeroVec u2) : NonzeroVec (kron u1 u2) := by
  rcases h1 with ⟨i, hi⟩; rcases h2 with ⟨j, hj⟩
  have hij : i.val * d2 + j.val < d1 * d2 := mul_add_lt_mul i.isLt j.isLt
  refine ⟨⟨i.val * d2 + j.val, hij⟩, ?_⟩
  unfold kron; dsimp only
  have hfi : (⟨(i.val * d2 + j.val) / d2, div_lt_of_lt_mul_right hij⟩ : Fin d1) = i :=
    Fin.ext (mul_add_div_eq j.isLt)
  have hfj : (⟨(i.val * d2 + j.val) % d2, mod_lt_of_lt_mul_right hij⟩ : Fin d2) = j :=
    Fin.ext (mul_add_mod_eq j.isLt)
  rw [hfi, hfj]
  intro hzero
  rcases mul_eq_zero _ _ hzero with h1z | h2z
  · exact hi h1z
  · exact hj h2z

end LinearAlgebra

/-! ## 3. Formal Specifications: Bipartite UPB, Tripartite UPB, and Tripartite GUPB -/

structure ProdState2 (K : Type u) (dA dB : Nat) where
  a : Vec K dA
  b : Vec K dB

structure ProdState3 (K : Type u) (d1 d2 d3 : Nat) where
  v1 : Vec K d1
  v2 : Vec K d2
  v3 : Vec K d3

section UPBDefs

variable {K : Type u} [HermitianDomain K]

def IsOrthogonal2 {dA dB : Nat} (ψ φ : ProdState2 K dA dB) : Prop :=
  inner ψ.a φ.a = zero ∨ inner ψ.b φ.b = zero

theorem isOrthogonal2_iff_kron {dA dB : Nat} (ψ φ : ProdState2 K dA dB) :
    IsOrthogonal2 ψ φ ↔ inner (kron ψ.a ψ.b) (kron φ.a φ.b) = zero := by
  rw [inner_kron]
  constructor
  · intro h; rcases h with ha | hb
    · rw [ha, hd_zero_mul]
    · rw [hb, hd_mul_zero]
  · intro h; exact mul_eq_zero _ _ h

def IsUnextendible2 {dA dB m : Nat} (B : Fin m → ProdState2 K dA dB) : Prop :=
  ∀ (x : Vec K dA) (y : Vec K dB),
    (∀ i : Fin m, inner (B i).a x = zero ∨ inner (B i).b y = zero) →
    (∀ j : Fin dA, x j = zero) ∨ (∀ j : Fin dB, y j = zero)

def IsBipartiteUPB {dA dB m : Nat} (B : Fin m → ProdState2 K dA dB) : Prop :=
  m < dA * dB ∧
  (∀ i : Fin m, NonzeroVec (B i).a ∧ NonzeroVec (B i).b) ∧
  (∀ i j : Fin m, i ≠ j → IsOrthogonal2 (B i) (B j)) ∧
  IsUnextendible2 B

def IsOrthogonal3 {d1 d2 d3 : Nat} (ψ φ : ProdState3 K d1 d2 d3) : Prop :=
  inner ψ.v1 φ.v1 = zero ∨ inner ψ.v2 φ.v2 = zero ∨ inner ψ.v3 φ.v3 = zero

def IsUnextendible3 {d1 d2 d3 m : Nat} (B : Fin m → ProdState3 K d1 d2 d3) : Prop :=
  ∀ (x1 : Vec K d1) (x2 : Vec K d2) (x3 : Vec K d3),
    (∀ i : Fin m, inner (B i).v1 x1 = zero ∨ inner (B i).v2 x2 = zero ∨ inner (B i).v3 x3 = zero) →
    (∀ j, x1 j = zero) ∨ (∀ j, x2 j = zero) ∨ (∀ j, x3 j = zero)

def IsTripartiteUPB {d1 d2 d3 m : Nat} (B : Fin m → ProdState3 K d1 d2 d3) : Prop :=
  m < d1 * d2 * d3 ∧
  (∀ i : Fin m, NonzeroVec (B i).v1 ∧ NonzeroVec (B i).v2 ∧ NonzeroVec (B i).v3) ∧
  (∀ i j : Fin m, i ≠ j → IsOrthogonal3 (B i) (B j)) ∧
  IsUnextendible3 B

def cut1_23 {d1 d2 d3 : Nat} (ψ : ProdState3 K d1 d2 d3) : ProdState2 K d1 (d2 * d3) :=
  ⟨ψ.v1, kron ψ.v2 ψ.v3⟩

def cut2_13 {d1 d2 d3 : Nat} (ψ : ProdState3 K d1 d2 d3) : ProdState2 K d2 (d1 * d3) :=
  ⟨ψ.v2, kron ψ.v1 ψ.v3⟩

def cut3_12 {d1 d2 d3 : Nat} (ψ : ProdState3 K d1 d2 d3) : ProdState2 K d3 (d1 * d2) :=
  ⟨ψ.v3, kron ψ.v1 ψ.v2⟩

def IsTripartiteGUPB {d1 d2 d3 m : Nat} (B : Fin m → ProdState3 K d1 d2 d3) : Prop :=
  m < d1 * d2 * d3 ∧
  (∀ i : Fin m, NonzeroVec (B i).v1 ∧ NonzeroVec (B i).v2 ∧ NonzeroVec (B i).v3) ∧
  (∀ i j : Fin m, i ≠ j → IsOrthogonal3 (B i) (B j)) ∧
  IsUnextendible2 (fun i => cut1_23 (B i)) ∧
  IsUnextendible2 (fun i => cut2_13 (B i)) ∧
  IsUnextendible2 (fun i => cut3_12 (B i))

theorem gupb_implies_tripartite_upb {d1 d2 d3 m : Nat} {B : Fin m → ProdState3 K d1 d2 d3}
    (hg : IsTripartiteGUPB B) : IsTripartiteUPB B := by
  refine ⟨hg.1, hg.2.1, hg.2.2.1, ?_⟩
  intro x1 x2 x3 horth
  have hcut : ∀ i : Fin m,
      inner (cut1_23 (B i)).a x1 = zero ∨ inner (cut1_23 (B i)).b (kron x2 x3) = zero := by
    intro i
    rcases horth i with h1 | h2 | h3
    · exact Or.inl h1
    · right; change inner (kron (B i).v2 (B i).v3) (kron x2 x3) = zero
      rw [inner_kron, h2, hd_zero_mul]
    · right; change inner (kron (B i).v2 (B i).v3) (kron x2 x3) = zero
      rw [inner_kron, h3, hd_mul_zero]
  rcases hg.2.2.2.1 x1 (kron x2 x3) hcut with hx1 | hx23
  · exact Or.inl hx1
  · right
    by_cases h2z : ∀ j : Fin d2, x2 j = zero
    · exact Or.inl h2z
    · right
      have h2nz : NonzeroVec x2 := Classical.byContradiction fun hne =>
        h2z fun j => Classical.byContradiction fun hj => hne ⟨j, hj⟩
      intro j3
      exact Classical.byContradiction fun hj3 =>
        let ⟨idx, hidx⟩ := kron_nonzero h2nz ⟨j3, hj3⟩
        hidx (hx23 idx)

end UPBDefs

/-! ## 4. Zero-Trust Integer Spanning Certificate & Branching Tree Verifier -/

def liftVec (K : Type u) [HermitianDomain K] {d : Nat} (v : Fin d → Int) : Vec K d :=
  fun j => ofIntK K (v j)

def liftProd2 (K : Type u) [HermitianDomain K] {dA dB m : Nat}
    (vecsA : Fin m → Fin dA → Int) (vecsB : Fin m → Fin dB → Int) :
    Fin m → ProdState2 K dA dB :=
  fun i => ⟨liftVec K (vecsA i), liftVec K (vecsB i)⟩

def liftProd3 (K : Type u) [HermitianDomain K] {d1 d2 d3 m : Nat}
    (v1 : Fin m → Fin d1 → Int) (v2 : Fin m → Fin d2 → Int) (v3 : Fin m → Fin d3 → Int) :
    Fin m → ProdState3 K d1 d2 d3 :=
  fun i => ⟨liftVec K (v1 i), liftVec K (v2 i), liftVec K (v3 i)⟩

def kronInt {d1 d2 : Nat} (u1 : Fin d1 → Int) (u2 : Fin d2 → Int) : Fin (d1 * d2) → Int :=
  fun idx =>
    u1 ⟨idx.val / d2, div_lt_of_lt_mul_right idx.isLt⟩ *
    u2 ⟨idx.val % d2, mod_lt_of_lt_mul_right idx.isLt⟩

theorem liftVec_kronInt (K : Type u) [HermitianDomain K] {d1 d2 : Nat}
    (u1 : Fin d1 → Int) (u2 : Fin d2 → Int) :
    liftVec K (kronInt u1 u2) = kron (liftVec K u1) (liftVec K u2) := by
  funext idx; exact ofIntK_mul _ _

structure SpanCert (d m : Nat) where
  det : Int
  rows : Fin d → List (Fin m × Int)

def dotRowInt {d m : Nat} (vecs : Fin m → Fin d → Int) (j : Fin d) :
    List (Fin m × Int) → Int
  | [] => 0
  | (i, a) :: rest => a * vecs i j + dotRowInt vecs j rest

private def allFinBoolGo (N : Nat) (p : Fin N → Bool) : (k : Nat) → k ≤ N → Bool
  | 0, _ => true
  | k + 1, hk => allFinBoolGo N p k (by omega) && p ⟨k, by omega⟩

def allFinBool (N : Nat) (p : Fin N → Bool) : Bool :=
  allFinBoolGo N p N (Nat.le_refl N)

private theorem allFinBoolGo_sound {N : Nat} {p : Fin N → Bool} :
    ∀ (k : Nat) (hk : k ≤ N),
      allFinBoolGo N p k hk = true → ∀ i : Fin N, i.val < k → p i = true
  | 0, _, _, i, hi => by omega
  | k + 1, hk, hok, i, hi => by
    simp only [allFinBoolGo, Bool.and_eq_true] at hok
    by_cases heq : i.val = k
    · have hfeq : i = ⟨k, by omega⟩ := Fin.ext heq
      rw [hfeq]; exact hok.2
    · exact allFinBoolGo_sound k (by omega) hok.1 i (by omega)

theorem allFinBool_sound {N : Nat} {p : Fin N → Bool}
    (h : allFinBool N p = true) (i : Fin N) : p i = true :=
  allFinBoolGo_sound N (Nat.le_refl N) h i i.isLt

def rowUsesOnly {m : Nat} (allowed : List (Fin m)) : List (Fin m × Int) → Bool
  | [] => true
  | (i, _) :: rest => allowed.contains i && rowUsesOnly allowed rest

def checkSpanCert {d m : Nat} (vecs : Fin m → Fin d → Int)
    (allowed : List (Fin m)) (cert : SpanCert d m) : Bool :=
  (cert.det != 0) &&
  allFinBool d (fun c =>
    rowUsesOnly allowed (cert.rows c) &&
    allFinBool d (fun j =>
      dotRowInt vecs j (cert.rows c) == (if j == c then cert.det else 0)))

section CertSoundness

variable {K : Type u} [HermitianDomain K]

def linCombInner {d m : Nat} (vecs : Fin m → Fin d → Int) (x : Vec K d) :
    List (Fin m × Int) → K
  | [] => zero
  | (i, a) :: rest =>
    add (mul (ofIntK K a) (inner (liftVec K (vecs i)) x)) (linCombInner vecs x rest)

private theorem linCombInner_eq_zero {d m : Nat} {vecs : Fin m → Fin d → Int} {x : Vec K d}
    {allowed : List (Fin m)}
    (horth : ∀ i : Fin m, allowed.contains i = true → inner (liftVec K (vecs i)) x = zero) :
    ∀ row : List (Fin m × Int), rowUsesOnly allowed row = true →
      linCombInner vecs x row = zero
  | [], _ => rfl
  | (i, a) :: rest, hok => by
    simp only [rowUsesOnly, Bool.and_eq_true] at hok
    simp only [linCombInner]
    rw [horth i hok.1, hd_mul_zero, linCombInner_eq_zero horth rest hok.2, hd_add_zero]

private theorem linCombInner_eq_sum {d m : Nat} (vecs : Fin m → Fin d → Int) (x : Vec K d) :
    ∀ row : List (Fin m × Int),
      linCombInner vecs x row =
        sumFinK (fun j : Fin d => mul (ofIntK K (dotRowInt vecs j row)) (x j))
  | [] => by
    simp only [linCombInner, dotRowInt]
    have hzero : (fun j : Fin d => mul (ofIntK K 0) (x j)) = (fun _ => zero) := by
      funext j; exact hd_zero_mul (x j)
    rw [hzero, sumFinK_zero]
  | (i, a) :: rest => by
    simp only [linCombInner, dotRowInt]
    rw [linCombInner_eq_sum vecs x rest]
    have hterm : mul (ofIntK K a) (inner (liftVec K (vecs i)) x) =
        sumFinK (fun j : Fin d => mul (ofIntK K (a * vecs i j)) (x j)) := by
      unfold inner; rw [sumFinK_mul_left]; unfold sumFinK
      apply sumBelowK_congr; intro k hk
      simp only [hk, dite_true, liftVec, conj_ofIntK, ofIntK_mul]
      exact (mul_assoc _ _ _).symm
    rw [hterm, ← sumFinK_add]; unfold sumFinK
    apply sumBelowK_congr; intro k hk
    simp only [hk, dite_true, ofIntK_add, hd_right_distrib]

theorem checkSpanCert_sound {d m : Nat} {vecs : Fin m → Fin d → Int}
    {allowed : List (Fin m)} {cert : SpanCert d m}
    (hok : checkSpanCert vecs allowed cert = true)
    {x : Vec K d}
    (horth : ∀ i : Fin m, allowed.contains i = true → inner (liftVec K (vecs i)) x = zero) :
    ∀ c : Fin d, x c = zero := by
  simp only [checkSpanCert, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
  have hdet : cert.det ≠ 0 := hok.1
  intro c
  have hc := allFinBool_sound hok.2 c
  simp only [Bool.and_eq_true] at hc
  have h0 := linCombInner_eq_zero horth (cert.rows c) hc.1
  rw [linCombInner_eq_sum] at h0
  have hfun : (fun j : Fin d => mul (ofIntK K (dotRowInt vecs j (cert.rows c))) (x j)) =
      (fun j : Fin d => if j = c then mul (ofIntK K cert.det) (x c) else zero) := by
    funext j
    have hj := allFinBool_sound hc.2 j
    simp only [beq_iff_eq] at hj
    rw [hj]
    by_cases hjc : j = c
    · subst hjc; simp
    · have hbeq : (j == c) = false := beq_false_of_ne hjc
      simp only [hbeq, Bool.false_eq_true, ite_false, hjc]
      exact hd_zero_mul (x j)
  rw [hfun, sumFinK_delta] at h0
  rcases mul_eq_zero _ _ h0 with hdet0 | hxc0
  · exfalso; exact ofIntK_ne_zero hdet hdet0
  · exact hxc0

end CertSoundness

inductive UnextTree (dA dB m : Nat) where
  | leafA (cert : SpanCert dA m) : UnextTree dA dB m
  | leafB (cert : SpanCert dB m) : UnextTree dA dB m
  | branch (i : Fin m) (onA : UnextTree dA dB m) (onB : UnextTree dA dB m) : UnextTree dA dB m

def checkUnextTree {dA dB m : Nat}
    (vecsA : Fin m → Fin dA → Int) (vecsB : Fin m → Fin dB → Int)
    (assA assB : List (Fin m)) : UnextTree dA dB m → Bool
  | .leafA cert => checkSpanCert vecsA assA cert
  | .leafB cert => checkSpanCert vecsB assB cert
  | .branch i onA onB =>
      checkUnextTree vecsA vecsB (i :: assA) assB onA &&
      checkUnextTree vecsA vecsB assA (i :: assB) onB

theorem checkUnextTree_sound {K : Type u} [HermitianDomain K] {dA dB m : Nat}
    {vecsA : Fin m → Fin dA → Int} {vecsB : Fin m → Fin dB → Int}
    (t : UnextTree dA dB m) (assA assB : List (Fin m))
    (hok : checkUnextTree vecsA vecsB assA assB t = true)
    {x : Vec K dA} {y : Vec K dB}
    (hfull : ∀ i : Fin m, inner (liftVec K (vecsA i)) x = zero ∨
                          inner (liftVec K (vecsB i)) y = zero)
    (hA : ∀ i : Fin m, assA.contains i = true → inner (liftVec K (vecsA i)) x = zero)
    (hB : ∀ i : Fin m, assB.contains i = true → inner (liftVec K (vecsB i)) y = zero) :
    (∀ j : Fin dA, x j = zero) ∨ (∀ j : Fin dB, y j = zero) := by
  induction t generalizing assA assB with
  | leafA cert => exact Or.inl (checkSpanCert_sound hok hA)
  | leafB cert => exact Or.inr (checkSpanCert_sound hok hB)
  | branch i onA onB ihA ihB =>
    simp only [checkUnextTree, Bool.and_eq_true] at hok
    rcases hfull i with hiA | hiB
    · refine ihA (i :: assA) assB hok.1 ?_ hB
      intro k hk
      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk with heq | hmem
      · rw [heq]; exact hiA
      · exact hA k hmem
    · refine ihB assA (i :: assB) hok.2 hA ?_
      intro k hk
      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk with heq | hmem
      · rw [heq]; exact hiB
      · exact hB k hmem

private def dotIntGo {d : Nat} (u v : Fin d → Int) : (k : Nat) → k ≤ d → Int
  | 0, _ => 0
  | k + 1, hk => dotIntGo u v k (by omega) + u ⟨k, by omega⟩ * v ⟨k, by omega⟩

def dotInt {d : Nat} (u v : Fin d → Int) : Int :=
  dotIntGo u v d (Nat.le_refl d)

private theorem dotIntGo_lift {K : Type u} [HermitianDomain K] {d : Nat}
    (u v : Fin d → Int) :
    ∀ (k : Nat) (hk : k ≤ d),
      ofIntK K (dotIntGo u v k hk) =
        sumBelowK (fun j => if hj : j < d then
          mul (conj (liftVec K u ⟨j, hj⟩)) (liftVec K v ⟨j, hj⟩) else zero) k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [dotIntGo, sumBelowK, ofIntK_add, dotIntGo_lift u v k (by omega)]
    have hlt : k < d := by omega
    simp only [hlt, dite_true, liftVec, conj_ofIntK, ofIntK_mul]

theorem dotInt_eq_zero_sound {K : Type u} [HermitianDomain K] {d : Nat}
    {u v : Fin d → Int} (h : dotInt u v = 0) :
    inner (liftVec K u) (liftVec K v) = zero := by
  unfold inner sumFinK
  rw [← dotIntGo_lift u v d (Nat.le_refl d)]
  change ofIntK K (dotInt u v) = zero
  rw [h]; rfl

def anyFinBool (N : Nat) (p : Fin N → Bool) : Bool :=
  !allFinBool N (fun i => !p i)

theorem anyFinBool_sound {N : Nat} {p : Fin N → Bool} (h : anyFinBool N p = true) :
    ∃ i : Fin N, p i = true := by
  apply Classical.byContradiction
  intro hno
  have hall : allFinBool N (fun i => !p i) = true := by
    have hgo : ∀ (k : Nat) (hk : k ≤ N), allFinBoolGo N (fun i => !p i) k hk = true := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [allFinBoolGo, Bool.and_eq_true]
        refine ⟨ih (by omega), ?_⟩
        cases hp : p ⟨k, by omega⟩
        · rfl
        · exfalso; exact hno ⟨⟨k, by omega⟩, hp⟩
    exact hgo N (Nat.le_refl N)
  simp only [anyFinBool, hall, Bool.not_true] at h
  contradiction

def checkNonzeroInt {d : Nat} (v : Fin d → Int) : Bool :=
  anyFinBool d (fun j => v j != 0)

theorem checkNonzeroInt_sound {K : Type u} [HermitianDomain K] {d : Nat} {v : Fin d → Int}
    (h : checkNonzeroInt v = true) : NonzeroVec (liftVec K v) := by
  rcases anyFinBool_sound h with ⟨j, hj⟩
  simp only [bne_iff_ne, ne_eq] at hj
  exact ⟨j, ofIntK_ne_zero hj⟩

def checkBipartiteUPB {dA dB m : Nat}
    (vecsA : Fin m → Fin dA → Int) (vecsB : Fin m → Fin dB → Int)
    (t : UnextTree dA dB m) : Bool :=
  decide (m < dA * dB) &&
  allFinBool m (fun i => checkNonzeroInt (vecsA i) && checkNonzeroInt (vecsB i)) &&
  allFinBool m (fun i => allFinBool m (fun j =>
    (i == j) || (dotInt (vecsA i) (vecsA j) == 0) || (dotInt (vecsB i) (vecsB j) == 0))) &&
  checkUnextTree vecsA vecsB [] [] t

theorem checkBipartiteUPB_sound (K : Type u) [HermitianDomain K] {dA dB m : Nat}
    {vecsA : Fin m → Fin dA → Int} {vecsB : Fin m → Fin dB → Int}
    {t : UnextTree dA dB m}
    (hok : checkBipartiteUPB vecsA vecsB t = true) :
    IsBipartiteUPB (liftProd2 K vecsA vecsB) := by
  simp only [checkBipartiteUPB, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hinc, hnz⟩, horth⟩, hunext⟩
  refine ⟨hinc, ?_, ?_, ?_⟩
  · intro i
    have hi := allFinBool_sound hnz i
    simp only [Bool.and_eq_true] at hi
    exact ⟨checkNonzeroInt_sound hi.1, checkNonzeroInt_sound hi.2⟩
  · intro i j hij
    have hij' := allFinBool_sound (allFinBool_sound horth i) j
    have hbeq : (i == j) = false := beq_false_of_ne hij
    simp only [hbeq, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hij'
    rcases hij' with hA | hB
    · exact Or.inl (dotInt_eq_zero_sound hA)
    · exact Or.inr (dotInt_eq_zero_sound hB)
  · intro x y hxy
    exact checkUnextTree_sound t [] [] hunext hxy
      (fun _ h => by simp at h) (fun _ h => by simp at h)

def checkTripartiteGUPB {d1 d2 d3 m : Nat}
    (v1 : Fin m → Fin d1 → Int) (v2 : Fin m → Fin d2 → Int) (v3 : Fin m → Fin d3 → Int)
    (t1 : UnextTree d1 (d2 * d3) m)
    (t2 : UnextTree d2 (d1 * d3) m)
    (t3 : UnextTree d3 (d1 * d2) m) : Bool :=
  decide (m < d1 * d2 * d3) &&
  allFinBool m (fun i =>
    checkNonzeroInt (v1 i) && checkNonzeroInt (v2 i) && checkNonzeroInt (v3 i)) &&
  allFinBool m (fun i => allFinBool m (fun j =>
    (i == j) ||
    (dotInt (v1 i) (v1 j) == 0) ||
    (dotInt (v2 i) (v2 j) == 0) ||
    (dotInt (v3 i) (v3 j) == 0))) &&
  checkUnextTree v1 (fun i => kronInt (v2 i) (v3 i)) [] [] t1 &&
  checkUnextTree v2 (fun i => kronInt (v1 i) (v3 i)) [] [] t2 &&
  checkUnextTree v3 (fun i => kronInt (v1 i) (v2 i)) [] [] t3

theorem checkTripartiteGUPB_sound (K : Type u) [HermitianDomain K] {d1 d2 d3 m : Nat}
    {v1 : Fin m → Fin d1 → Int} {v2 : Fin m → Fin d2 → Int} {v3 : Fin m → Fin d3 → Int}
    {t1 : UnextTree d1 (d2 * d3) m}
    {t2 : UnextTree d2 (d1 * d3) m}
    {t3 : UnextTree d3 (d1 * d2) m}
    (hok : checkTripartiteGUPB v1 v2 v3 t1 t2 t3 = true) :
    IsTripartiteGUPB (liftProd3 K v1 v2 v3) := by
  simp only [checkTripartiteGUPB, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hinc, hnz⟩, horth⟩, ht1⟩, ht2⟩, ht3⟩
  refine ⟨hinc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := allFinBool_sound hnz i
    simp only [Bool.and_eq_true] at hi
    exact ⟨checkNonzeroInt_sound hi.1.1, checkNonzeroInt_sound hi.1.2, checkNonzeroInt_sound hi.2⟩
  · intro i j hij
    have hij' := allFinBool_sound (allFinBool_sound horth i) j
    have hbeq : (i == j) = false := beq_false_of_ne hij
    simp only [hbeq, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hij'
    rcases hij' with (h1 | h2) | h3
    · exact Or.inl (dotInt_eq_zero_sound h1)
    · exact Or.inr (Or.inl (dotInt_eq_zero_sound h2))
    · exact Or.inr (Or.inr (dotInt_eq_zero_sound h3))
  · intro x y hxy
    have hxy' : ∀ i : Fin m,
        inner (liftVec K (v1 i)) x = zero ∨ inner (liftVec K (kronInt (v2 i) (v3 i))) y = zero := by
      intro i; rw [liftVec_kronInt]; exact hxy i
    exact checkUnextTree_sound t1 [] [] ht1 hxy'
      (fun _ h => by simp at h) (fun _ h => by simp at h)
  · intro x y hxy
    have hxy' : ∀ i : Fin m,
        inner (liftVec K (v2 i)) x = zero ∨ inner (liftVec K (kronInt (v1 i) (v3 i))) y = zero := by
      intro i; rw [liftVec_kronInt]; exact hxy i
    exact checkUnextTree_sound t2 [] [] ht2 hxy'
      (fun _ h => by simp at h) (fun _ h => by simp at h)
  · intro x y hxy
    have hxy' : ∀ i : Fin m,
        inner (liftVec K (v3 i)) x = zero ∨ inner (liftVec K (kronInt (v1 i) (v2 i))) y = zero := by
      intro i; rw [liftVec_kronInt]; exact hxy i
    exact checkUnextTree_sound t3 [] [] ht3 hxy'
      (fun _ h => by simp at h) (fun _ h => by simp at h)

/-! ## 5. Exact 3×3 Adjugate Oracle & Kernel Regression Test (`Tiles UPB` in `K³ ⊗ K³`) -/

def mkCert3 {m : Nat} (vecs : Fin m → Fin 3 → Int) (i0 i1 i2 : Fin m) : SpanCert 3 m :=
  let r00 := vecs i0 ⟨0, by omega⟩; let r01 := vecs i0 ⟨1, by omega⟩; let r02 := vecs i0 ⟨2, by omega⟩
  let r10 := vecs i1 ⟨0, by omega⟩; let r11 := vecs i1 ⟨1, by omega⟩; let r12 := vecs i1 ⟨2, by omega⟩
  let r20 := vecs i2 ⟨0, by omega⟩; let r21 := vecs i2 ⟨1, by omega⟩; let r22 := vecs i2 ⟨2, by omega⟩
  let c00 := r11 * r22 - r12 * r21
  let c10 := r02 * r21 - r01 * r22
  let c20 := r01 * r12 - r02 * r11
  let c01 := r12 * r20 - r10 * r22
  let c11 := r00 * r22 - r02 * r20
  let c21 := r02 * r10 - r00 * r12
  let c02 := r10 * r21 - r11 * r20
  let c12 := r01 * r20 - r00 * r21
  let c22 := r00 * r11 - r01 * r10
  let det := r00 * c00 + r10 * c10 + r20 * c20
  { det := det
    rows := fun c =>
      match c.val with
      | 0 => [(i0, c00), (i1, c10), (i2, c20)]
      | 1 => [(i0, c01), (i1, c11), (i2, c21)]
      | _ => [(i0, c02), (i1, c12), (i2, c22)] }

private def buildTilesTree (vecsA vecsB : Fin 5 → Fin 3 → Int) :
    Nat → Nat → List (Fin 5) → List (Fin 5) → UnextTree 3 3 5
  | 0, _, assA, assB =>
    match assA with
    | a2 :: a1 :: a0 :: _ => .leafA (mkCert3 vecsA a0 a1 a2)
    | _ =>
      match assB with
      | b2 :: b1 :: b0 :: _ => .leafB (mkCert3 vecsB b0 b1 b2)
      | _ => .leafA { det := 0, rows := fun _ => [] }
  | fuel + 1, next, assA, assB =>
    match assA with
    | [a2, a1, a0] => .leafA (mkCert3 vecsA a0 a1 a2)
    | _ =>
      match assB with
      | [b2, b1, b0] => .leafB (mkCert3 vecsB b0 b1 b2)
      | _ =>
        if h : next < 5 then
          let i : Fin 5 := ⟨next, h⟩
          .branch i
            (buildTilesTree vecsA vecsB fuel (next + 1) (i :: assA) assB)
            (buildTilesTree vecsA vecsB fuel (next + 1) assA (i :: assB))
        else
          .leafA { det := 0, rows := fun _ => [] }

private def vec3 (x y z : Int) : Fin 3 → Int
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

private def tilesA : Fin 5 → Fin 3 → Int
  | ⟨0, _⟩ => vec3 1 0 0
  | ⟨1, _⟩ => vec3 1 (-1) 0
  | ⟨2, _⟩ => vec3 0 0 1
  | ⟨3, _⟩ => vec3 0 1 (-1)
  | ⟨4, _⟩ => vec3 1 1 1

private def tilesB : Fin 5 → Fin 3 → Int
  | ⟨0, _⟩ => vec3 1 (-1) 0
  | ⟨1, _⟩ => vec3 0 0 1
  | ⟨2, _⟩ => vec3 0 1 (-1)
  | ⟨3, _⟩ => vec3 1 0 0
  | ⟨4, _⟩ => vec3 1 1 1

private def tilesTree : UnextTree 3 3 5 :=
  buildTilesTree tilesA tilesB 6 0 [] []

private theorem tilesUPB_check : checkBipartiteUPB tilesA tilesB tilesTree = true := by decide

theorem tilesUPB_is_bipartiteUPB (K : Type u) [HermitianDomain K] :
    IsBipartiteUPB (liftProd2 K tilesA tilesB) :=
  checkBipartiteUPB_sound K tilesUPB_check

end QuantumUPB

/-! ## 6. Axiom Audit -/

#print axioms QuantumUPB.inner_kron
#print axioms QuantumUPB.gupb_implies_tripartite_upb
#print axioms QuantumUPB.checkSpanCert_sound
#print axioms QuantumUPB.checkBipartiteUPB_sound
#print axioms QuantumUPB.checkTripartiteGUPB_sound
#print axioms QuantumUPB.tilesUPB_is_bipartiteUPB
