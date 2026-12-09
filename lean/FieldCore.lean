/-
  FieldCore.lean
  Self-contained zero-Mathlib linearly ordered field, finite sums,
  powers, weighted sum sandwich, and geometric sum identities.
  Targets Lean 4.36.0 with -DwarningAsError=true and zero sorry.
-/

namespace TypedPipeline

class LinOrdField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  lt : F → F → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)

section FieldBasics

variable {F : Type} [LinOrdField F]

instance : OfNat F 0 := ⟨LinOrdField.zero⟩
instance : OfNat F 1 := ⟨LinOrdField.one⟩
instance : Add F := ⟨LinOrdField.add⟩
instance : Neg F := ⟨LinOrdField.neg⟩
instance : Sub F := ⟨fun a b => LinOrdField.add a (LinOrdField.neg b)⟩
instance : Mul F := ⟨LinOrdField.mul⟩
instance : Div F := ⟨fun a b => LinOrdField.mul a (LinOrdField.inv b)⟩
instance : LE F := ⟨LinOrdField.le⟩
instance : LT F := ⟨LinOrdField.lt⟩

def natCast : Nat → F
  | 0 => 0
  | n + 1 => natCast n + 1

def fpow (a : F) : Nat → F
  | 0 => 1
  | n + 1 => fpow a n * a

@[simp] theorem add_assoc_f (a b c : F) : (a + b) + c = a + (b + c) := LinOrdField.add_assoc a b c
@[simp] theorem add_comm_f (a b : F) : a + b = b + a := LinOrdField.add_comm a b
@[simp] theorem zero_add_f (a : F) : (0 : F) + a = a := LinOrdField.zero_add a
@[simp] theorem add_zero_f (a : F) : a + (0 : F) = a := by rw [add_comm_f, zero_add_f]
@[simp] theorem add_neg_f (a : F) : a + (-a) = (0 : F) := LinOrdField.add_neg_cancel a
@[simp] theorem neg_add_f (a : F) : (-a) + a = (0 : F) := by rw [add_comm_f, add_neg_f]
theorem sub_def_f (a b : F) : a - b = a + (-b) := rfl
@[simp] theorem sub_self_f (a : F) : a - a = (0 : F) := add_neg_f a
@[simp] theorem sub_zero_f (a : F) : a - (0 : F) = a := by
  have h0 : -(0 : F) = 0 := by
    have h := add_neg_f (0 : F)
    rw [zero_add_f] at h
    exact h
  rw [sub_def_f, h0, add_zero_f]

@[simp] theorem mul_assoc_f (a b c : F) : (a * b) * c = a * (b * c) := LinOrdField.mul_assoc a b c
@[simp] theorem mul_comm_f (a b : F) : a * b = b * a := LinOrdField.mul_comm a b
@[simp] theorem one_mul_f (a : F) : (1 : F) * a = a := LinOrdField.one_mul a
@[simp] theorem mul_one_f (a : F) : a * (1 : F) = a := by rw [mul_comm_f, one_mul_f]
theorem left_distrib_f (a b c : F) : a * (b + c) = a * b + a * c := LinOrdField.left_distrib a b c
theorem right_distrib_f (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_f, left_distrib_f, mul_comm_f c a, mul_comm_f c b]

theorem add_left_cancel_f {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  simp only [← add_assoc_f, neg_add_f, zero_add_f] at h1
  exact h1

theorem add_right_cancel_f {a b c : F} (h : b + a = c + a) : b = c := by
  rw [add_comm_f b a, add_comm_f c a] at h
  exact add_left_cancel_f h

theorem neg_eq_of_add_eq_zero {a b : F} (h : a + b = 0) : -a = b := by
  apply add_left_cancel_f (a := a)
  rw [add_neg_f, h]

@[simp] theorem neg_zero_f : -(0 : F) = (0 : F) :=
  neg_eq_of_add_eq_zero (add_zero_f 0)

@[simp] theorem neg_neg_f (a : F) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_f a)

theorem neg_add_rev_f (a b : F) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
        rw [add_assoc_f, ← add_assoc_f b (-a) (-b), add_comm_f b (-a), add_assoc_f (-a) b (-b), ← add_assoc_f]
    _ = 0 + 0 := by rw [add_neg_f, add_neg_f]
    _ = 0 := zero_add_f 0

@[simp] theorem mul_zero_f (a : F) : a * (0 : F) = (0 : F) := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib_f, add_zero_f, add_zero_f]
  exact add_left_cancel_f h

@[simp] theorem zero_mul_f (a : F) : (0 : F) * a = (0 : F) := by
  rw [mul_comm_f, mul_zero_f]

theorem mul_neg_f (a b : F) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib_f, add_neg_f, mul_zero_f]

theorem neg_mul_f (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm_f, mul_neg_f, mul_comm_f]

theorem neg_mul_neg_f (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul_f, mul_neg_f, neg_neg_f]

theorem left_sub_distrib_f (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_def_f, left_distrib_f, mul_neg_f, sub_def_f]

theorem right_sub_distrib_f (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_def_f, right_distrib_f, neg_mul_f, sub_def_f]

theorem sub_add_cancel_f (a b : F) : (a - b) + b = a := by
  rw [sub_def_f, add_assoc_f, neg_add_f, add_zero_f]

theorem add_sub_cancel_f (a b : F) : (a + b) - b = a := by
  rw [sub_def_f, add_assoc_f, add_neg_f, add_zero_f]

theorem sub_eq_zero_iff (a b : F) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x + b) h
    rw [sub_add_cancel_f, zero_add_f] at h1
    exact h1
  · intro h
    rw [h, sub_self_f]

theorem mul_inv_cancel_f {a : F} (h : a ≠ 0) : a * LinOrdField.inv a = 1 :=
  LinOrdField.mul_inv_cancel a h

theorem inv_mul_cancel_f {a : F} (h : a ≠ 0) : LinOrdField.inv a * a = 1 := by
  rw [mul_comm_f, mul_inv_cancel_f h]

theorem div_self_f {a : F} (h : a ≠ 0) : a / a = 1 := mul_inv_cancel_f h

theorem mul_div_cancel_f (a : F) {b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * LinOrdField.inv b) * b = a
  rw [mul_assoc_f, inv_mul_cancel_f hb, mul_one_f]

theorem div_mul_cancel_f (a : F) {b : F} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm_f, mul_div_cancel_f a hb]

theorem mul_eq_zero_iff {a b : F} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => LinOrdField.inv a * x) h
      rw [← mul_assoc_f, inv_mul_cancel_f ha, one_mul_f, mul_zero_f] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, zero_mul_f]
    | inr hb => rw [hb, mul_zero_f]

theorem div_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  change a * LinOrdField.inv c + b * LinOrdField.inv c = (a + b) * LinOrdField.inv c
  rw [right_distrib_f]

theorem div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  change a * LinOrdField.inv c - b * LinOrdField.inv c = (a - b) * LinOrdField.inv c
  rw [right_sub_distrib_f]

theorem mul_div_assoc_f (a b c : F) : a * (b / c) = (a * b) / c := by
  change a * (b * LinOrdField.inv c) = (a * b) * LinOrdField.inv c
  rw [mul_assoc_f]

theorem div_mul_div_f (a b c d : F) {hc : c ≠ 0} {hd : d ≠ 0} :
    (a / c) * (b / d) = (a * b) / (c * d) := by
  have hcd : c * d ≠ 0 := by
    intro h
    rcases mul_eq_zero_iff.mp h with h1 | h2
    · exact hc h1
    · exact hd h2
  have hinv : LinOrdField.inv c * LinOrdField.inv d = LinOrdField.inv (c * d) := by
    have hmul : (c * d) * (LinOrdField.inv c * LinOrdField.inv d) = 1 := by
      calc (c * d) * (LinOrdField.inv c * LinOrdField.inv d)
          = (c * LinOrdField.inv c) * (d * LinOrdField.inv d) := by
            rw [mul_assoc_f, ← mul_assoc_f d (LinOrdField.inv c), mul_comm_f d (LinOrdField.inv c),
                mul_assoc_f (LinOrdField.inv c) d, ← mul_assoc_f]
        _ = 1 * 1 := by rw [mul_inv_cancel_f hc, mul_inv_cancel_f hd]
        _ = 1 := one_mul_f 1
    have h2 := congrArg (fun x => LinOrdField.inv (c * d) * x) hmul
    rw [← mul_assoc_f, inv_mul_cancel_f hcd, one_mul_f, mul_one_f] at h2
    exact h2
  change (a * LinOrdField.inv c) * (b * LinOrdField.inv d) = (a * b) * LinOrdField.inv (c * d)
  rw [← hinv, mul_assoc_f, ← mul_assoc_f (LinOrdField.inv c) b, mul_comm_f (LinOrdField.inv c) b,
      mul_assoc_f b (LinOrdField.inv c), ← mul_assoc_f]

-- Order lemmas
theorem le_refl_f (a : F) : a ≤ a := LinOrdField.le_refl a
theorem le_trans_f {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := LinOrdField.le_trans h1 h2
theorem le_antisymm_f {a b : F} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := LinOrdField.le_antisymm h1 h2
theorem le_total_f (a b : F) : a ≤ b ∨ b ≤ a := LinOrdField.le_total a b
theorem lt_iff_f (a b : F) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := LinOrdField.lt_iff_le_not_le a b

theorem le_of_lt_f {a b : F} (h : a < b) : a ≤ b := ((lt_iff_f a b).mp h).1
theorem ne_of_lt_f {a b : F} (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact ((lt_iff_f b b).mp h).2 (le_refl_f b)
theorem ne_of_gt_f {a b : F} (h : b < a) : a ≠ b := fun heq => ne_of_lt_f h heq.symm

theorem lt_of_le_of_ne_f {a b : F} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by
  rw [lt_iff_f]
  refine ⟨h1, ?_⟩
  intro hba
  exact h2 (le_antisymm_f h1 hba)

theorem lt_of_lt_of_le_f {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_f] at h1 ⊢
  refine ⟨le_trans_f h1.1 h2, ?_⟩
  intro hca
  exact h1.2 (le_trans_f h2 hca)

theorem lt_of_le_of_lt_f {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_f] at h2 ⊢
  refine ⟨le_trans_f h1 h2.1, ?_⟩
  intro hca
  exact h2.2 (le_trans_f hca h1)

theorem lt_trans_f {a b c : F} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le_f h1 (le_of_lt_f h2)

theorem add_le_add_left_f {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b :=
  LinOrdField.add_le_add_left h c

theorem add_le_add_right_f {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm_f a c, add_comm_f b c]
  exact add_le_add_left_f h c

theorem add_le_add_f {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans_f (add_le_add_right_f h1 c) (add_le_add_left_f h2 b)

theorem add_lt_add_left_f {a b : F} (h : a < b) (c : F) : c + a < c + b := by
  apply lt_of_le_of_ne_f (add_le_add_left_f (le_of_lt_f h) c)
  intro heq
  exact ne_of_lt_f h (add_left_cancel_f heq)

theorem add_lt_add_right_f {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm_f a c, add_comm_f b c]
  exact add_lt_add_left_f h c

theorem sub_nonneg_iff {a b : F} : (0 : F) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right_f h b
    rw [zero_add_f, sub_add_cancel_f] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right_f h (-b)
    rw [add_neg_f] at h1
    exact h1

theorem sub_pos_iff {a b : F} : (0 : F) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right_f h b
    rw [zero_add_f, sub_add_cancel_f] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right_f h (-b)
    rw [add_neg_f] at h1
    exact h1

theorem neg_nonneg_of_nonpos {a : F} (h : a ≤ 0) : (0 : F) ≤ -a := by
  have h1 := add_le_add_right_f h (-a)
  rw [add_neg_f, zero_add_f] at h1
  exact h1

theorem neg_le_neg_f {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right_f h ((-a) + (-b))
  have hl : a + ((-a) + (-b)) = -b := by rw [← add_assoc_f, add_neg_f, zero_add_f]
  have hr : b + ((-a) + (-b)) = -a := by
    rw [add_comm_f (-a) (-b), ← add_assoc_f, add_neg_f, zero_add_f]
  rw [hl, hr] at h1
  exact h1

theorem mul_nonneg_f {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  LinOrdField.mul_nonneg ha hb

theorem mul_pos_f {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  apply lt_of_le_of_ne_f (mul_nonneg_f (le_of_lt_f ha) (le_of_lt_f hb))
  intro h
  rcases mul_eq_zero_iff.mp h.symm with h1 | h2
  · exact ne_of_gt_f ha h1
  · exact ne_of_gt_f hb h2

theorem mul_le_mul_of_nonneg_left_f {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonneg_iff, ← left_sub_distrib_f]
  exact mul_nonneg_f hc (sub_nonneg_iff.mpr h)

theorem mul_le_mul_of_nonneg_right_f {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm_f a c, mul_comm_f b c]
  exact mul_le_mul_of_nonneg_left_f h hc

theorem mul_lt_mul_of_pos_left_f {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [← sub_pos_iff, ← left_sub_distrib_f]
  exact mul_pos_f hc (sub_pos_iff.mpr h)

theorem mul_lt_mul_of_pos_right_f {a b c : F} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm_f a c, mul_comm_f b c]
  exact mul_lt_mul_of_pos_left_f h hc

-- Headline Theorem 1: Nonnegativity of squares
theorem sq_nonneg (a : F) : (0 : F) ≤ a * a := by
  rcases le_total_f 0 a with h | h
  · exact mul_nonneg_f h h
  · have hn : 0 ≤ -a := neg_nonneg_of_nonpos h
    have hsq := mul_nonneg_f hn hn
    rw [neg_mul_neg_f] at hsq
    exact hsq

theorem zero_lt_one_f : (0 : F) < (1 : F) := by
  have hle : (0 : F) ≤ 1 := by
    have h := sq_nonneg (1 : F)
    rw [one_mul_f] at h
    exact h
  exact lt_of_le_of_ne_f hle LinOrdField.zero_ne_one

theorem two_pos_f : (0 : F) < (1 : F) + 1 :=
  lt_trans_f zero_lt_one_f (by
    have h := add_lt_add_left_f zero_lt_one_f (1 : F)
    rw [add_zero_f] at h
    exact h)

theorem inv_pos_f {a : F} (ha : 0 < a) : 0 < LinOrdField.inv a := by
  rcases le_total_f (LinOrdField.inv a) 0 with h | h
  · exfalso
    have h1 := mul_le_mul_of_nonneg_left_f h (le_of_lt_f ha)
    rw [mul_inv_cancel_f (ne_of_gt_f ha), mul_zero_f] at h1
    exact ((lt_iff_f (0 : F) 1).mp zero_lt_one_f).2 h1
  · apply lt_of_le_of_ne_f h
    intro h0
    have hm := mul_inv_cancel_f (ne_of_gt_f ha)
    rw [← h0, mul_zero_f] at hm
    exact LinOrdField.zero_ne_one hm

theorem div_nonneg_f {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  mul_nonneg_f ha (le_of_lt_f (inv_pos_f hb))

theorem div_pos_f {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos_f ha (inv_pos_f hb)

theorem div_le_div_of_nonneg_right_f {a b c : F} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right_f h (le_of_lt_f (inv_pos_f hc))

theorem inv_le_inv_f {a b : F} (ha : 0 < a) (hab : a ≤ b) :
    LinOrdField.inv b ≤ LinOrdField.inv a := by
  have hb : 0 < b := lt_of_lt_of_le_f ha hab
  have h1 := mul_le_mul_of_nonneg_left_f hab (le_of_lt_f (inv_pos_f ha))
  rw [inv_mul_cancel_f (ne_of_gt_f ha)] at h1
  have h2 := mul_le_mul_of_nonneg_right_f h1 (le_of_lt_f (inv_pos_f hb))
  rw [one_mul_f, mul_assoc_f, mul_inv_cancel_f (ne_of_gt_f hb), mul_one_f] at h2
  exact h2

theorem div_le_div_of_nonneg_left_f {a b c : F} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b :=
  mul_le_mul_of_nonneg_left_f (inv_le_inv_f hb hbc) ha

theorem fpow_nonneg {a : F} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ fpow a n
  | 0 => le_of_lt_f zero_lt_one_f
  | n + 1 => mul_nonneg_f (fpow_nonneg ha n) ha

theorem fpow_pos {a : F} (ha : 0 < a) : ∀ n : Nat, 0 < fpow a n
  | 0 => zero_lt_one_f
  | n + 1 => mul_pos_f (fpow_pos ha n) ha

theorem fpow_add (a : F) (m : Nat) : ∀ n : Nat, fpow a (m + n) = fpow a m * fpow a n
  | 0 => by simp [fpow]
  | n + 1 => by
    change fpow a (m + n) * a = fpow a m * (fpow a n * a)
    rw [fpow_add a m n, mul_assoc_f]

theorem fpow_le_one {a : F} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ∀ n : Nat, fpow a n ≤ 1
  | 0 => le_refl_f 1
  | n + 1 => by
    change fpow a n * a ≤ 1
    have h1 := mul_le_mul_of_nonneg_right_f (fpow_le_one ha0 ha1 n) ha0
    rw [one_mul_f] at h1
    exact le_trans_f h1 ha1

theorem fpow_lt_one {a : F} (ha0 : 0 ≤ a) (ha1 : a < 1) : ∀ n : Nat, fpow a (n + 1) < 1
  | 0 => by
    change (1 : F) * a < 1
    rw [one_mul_f]
    exact ha1
  | n + 1 => by
    change fpow a (n + 1) * a < 1
    have h1 := mul_le_mul_of_nonneg_right_f (le_of_lt_f (fpow_lt_one ha0 ha1 n)) ha0
    rw [one_mul_f] at h1
    exact lt_of_le_of_lt_f h1 ha1

-- Headline Theorem 2: AM-GM / quadratic inequality 2ab <= a^2 + b^2
theorem am_gm_sq (a b : F) : (1 + 1) * (a * b) ≤ a * a + b * b := by
  have hsq : (0 : F) ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = (a * a + b * b) - (1 + 1) * (a * b) := by
    rw [right_sub_distrib_f, left_sub_distrib_f, left_sub_distrib_f]
    rw [right_distrib_f, one_mul_f]
    rw [sub_def_f, sub_def_f, sub_def_f, sub_def_f, neg_add_rev_f, mul_comm_f b a]
    -- Rearrange: (aa + -(ab)) + -(ab + -(bb)) = (aa + bb) + (-(ab) + -(ab))
    rw [neg_add_rev_f, neg_neg_f]
    rw [add_assoc_f (a * a) (-(a * b)), ← add_assoc_f (-(a * b)) (-(a * b)) (b * b),
        add_comm_f ((-(a * b)) + (-(a * b))) (b * b), ← add_assoc_f]
  rw [hexp] at hsq
  exact sub_nonneg_iff.mp hsq

-- Finite sums over Fin n
def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

@[simp] theorem finSum_zero (f : Fin 0 → F) : finSum f = 0 := rfl

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → F) :
    finSum f = finSum (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc_f, ← add_assoc_f (finSum fun i => g i.castSucc),
        add_comm_f (finSum fun i => g i.castSucc) (f (Fin.last k)),
        add_assoc_f (f (Fin.last k)), ← add_assoc_f]

-- Headline Theorem 3: Nonnegativity of finite sums
theorem finSum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih =>
    rw [finSum_succ]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    have h3 := add_le_add_f h1 h2
    rw [zero_add_f] at h3
    exact h3

-- Headline Theorem 4: Monotonicity of finite sums
theorem finSum_mono {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) : finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    exact add_le_add_f (ih (fun i => h i.castSucc)) (h (Fin.last k))

-- Headline Theorem 5: Linearity (scaling) of finite sums
theorem finSum_scale {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih (fun i => f i.castSucc), left_distrib_f]

-- Headline Theorem 6: Finite sum of differences
theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [sub_def_f, sub_def_f, sub_def_f, neg_add_rev_f]
    rw [add_assoc_f, ← add_assoc_f (-(finSum fun i => g i.castSucc)),
        add_comm_f (-(finSum fun i => g i.castSucc)) (f (Fin.last k)),
        add_assoc_f (f (Fin.last k)), ← add_assoc_f]

theorem finSum_neg {n : Nat} (f : Fin n → F) :
    finSum (fun i => -(f i)) = -(finSum f) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih (fun i => f i.castSucc), neg_add_rev_f]

-- Headline Theorem 7: Weighted finite-sum two-sided sandwich
theorem weighted_sum_sandwich {n : Nat} (a b : F) (w x : Fin n → F)
    (hx : ∀ i, 0 ≤ x i) (hlo : ∀ i, a ≤ w i) (hhi : ∀ i, w i ≤ b) :
    a * finSum x ≤ finSum (fun i => w i * x i) ∧ finSum (fun i => w i * x i) ≤ b * finSum x := by
  constructor
  · rw [← finSum_scale]
    exact finSum_mono (fun i => mul_le_mul_of_nonneg_right_f (hlo i) (hx i))
  · rw [← finSum_scale]
    exact finSum_mono (fun i => mul_le_mul_of_nonneg_right_f (hhi i) (hx i))

-- Headline Theorem 8: Exact geometric sum identity
theorem geom_sum_formula (q : F) :
    ∀ n : Nat, (1 - q) * finSum (fun i : Fin n => fpow q i.val) = 1 - fpow q n
  | 0 => by simp [finSum, fpow]
  | n + 1 => by
    rw [finSum_succ, left_distrib_f]
    have ih := geom_sum_formula q n
    have heq : (fun i : Fin n => fpow q i.castSucc.val) = (fun i : Fin n => fpow q i.val) := rfl
    rw [heq, ih]
    change (1 - fpow q n) + (1 - q) * fpow q n = 1 - fpow q n * q
    rw [right_sub_distrib_f, one_mul_f, mul_comm_f q (fpow q n)]
    rw [sub_def_f, sub_def_f, sub_def_f]
    rw [add_assoc_f 1 (-(fpow q n)), ← add_assoc_f (-(fpow q n)) (fpow q n),
        neg_add_f, zero_add_f]

-- Headline Theorem 9: Exact geometric tail ratio bound for tight-binding boundary weight
theorem geom_tail_ratio_bound {q : F} (hq0 : 0 < q) (hq1 : q < 1) (N : Nat) (hN : 1 ≤ N) :
    0 < ((1 - q * q) / (1 - fpow q (2 * N))) * fpow q (2 * (N - 1)) ∧
    ((1 - q * q) / (1 - fpow q (2 * N))) * fpow q (2 * (N - 1)) ≤ fpow q (2 * (N - 1)) := by
  have hq2_pos : 0 < q * q := mul_pos_f hq0 hq0
  have hq2_lt1 : q * q < 1 := by
    have h1 := mul_lt_mul_of_pos_right_f hq1 hq0
    rw [one_mul_f] at h1
    exact lt_trans_f h1 hq1
  have hnum_pos : 0 < 1 - q * q := sub_pos_iff.mpr hq2_lt1
  have h2N : 2 * N = (2 * N - 1) + 1 := by omega
  have hq2N_lt1 : fpow q (2 * N) < 1 := by
    rw [h2N]
    exact fpow_lt_one (le_of_lt_f hq0) hq1 (2 * N - 1)
  have hden_pos : 0 < 1 - fpow q (2 * N) := sub_pos_iff.mpr hq2N_lt1
  have htail_pos : 0 < fpow q (2 * (N - 1)) := fpow_pos hq0 (2 * (N - 1))
  have h2N_split : 2 * N = 2 + 2 * (N - 1) := by omega
  have hq2_eq : fpow q 2 = q * q := by
    change ((1 : F) * q) * q = q * q
    rw [one_mul_f]
  have hq2N_le_q2 : fpow q (2 * N) ≤ q * q := by
    rw [h2N_split, fpow_add, hq2_eq]
    have hle1 := fpow_le_one (le_of_lt_f hq0) (le_of_lt_f hq1) (2 * (N - 1))
    have h := mul_le_mul_of_nonneg_left_f hle1 (le_of_lt_f hq2_pos)
    rw [mul_one_f] at h
    exact h
  have hnum_le_den : 1 - q * q ≤ 1 - fpow q (2 * N) := by
    rw [sub_def_f, sub_def_f]
    exact add_le_add_left_f (neg_le_neg_f hq2N_le_q2) 1
  have hratio_le1 : (1 - q * q) / (1 - fpow q (2 * N)) ≤ 1 := by
    have h := div_le_div_of_nonneg_right_f hnum_le_den hden_pos
    rw [div_self_f (ne_of_gt_f hden_pos)] at h
    exact h
  constructor
  · exact mul_pos_f (div_pos_f hnum_pos hden_pos) htail_pos
  · have h := mul_le_mul_of_nonneg_right_f hratio_le1 (le_of_lt_f htail_pos)
    rw [one_mul_f] at h
    exact h

end FieldBasics

end TypedPipeline
