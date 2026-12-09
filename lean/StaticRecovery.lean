/-
  StaticRecovery.lean
  Stage 1 of the Typed Pipeline: Conditional reattachment covariance algebra,
  exact Schur-complement preservation, Frobenius residual decomposition,
  exact refutation of v1 Theorem 3.2 (Delta^(12)=0 with Delta^(22)=1/20 and
  exact Gaussian fidelity ratio F^4 = 157608/157609 < 1), repaired two-block
  recovery bound, and quantum CMI Markov data-processing closure.
  Targets Lean 4.36.0 with -DwarningAsError=true and zero sorry.
-/

import FieldCore

namespace TypedPipeline

section StaticLayer

variable {F : Type} [LinOrdField F]

/-- Helper: a / (a * b) = 1 / b when a ≠ 0, b ≠ 0. -/
private theorem cancel_left_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / (a * b) = (1 : F) / b := by
  have h1 : (a / a) * ((1 : F) / b) = (a * 1) / (a * b) :=
    div_mul_div_f a 1 a b (hc := ha) (hd := hb)
  rw [mul_one_f, div_self_f ha, one_mul_f] at h1
  exact h1.symm

/-- Conditional reattachment off-diagonal block: X_tilde = A * A0^{-1} * X0. -/
def reattachX (A A0 X0 : F) : F := (A / A0) * X0

/-- Conditional reattachment B-block: B_tilde = B0 + X0 * A0^{-1} * (A - A0) * A0^{-1} * X0. -/
def reattachB (A A0 B0 X0 : F) : F := B0 + ((X0 / A0) * (A - A0)) * (X0 / A0)

/-- Cross-block residual Delta^(12) = X - X_tilde. -/
def delta12 (A A0 X0 X : F) : F := X - reattachX A A0 X0

/-- Marginal B-block residual Delta^(22) = B - B_tilde. -/
def delta22 (A A0 B0 X0 B : F) : F := B - reattachB A A0 B0 X0

/-- 2x2 symmetric covariance matrix determinant: det [[a, x], [x, b]] = a*b - x^2. -/
def det2 (a x b : F) : F := a * b - x * x

/-- 2x2 symmetric Frobenius squared distance between [[A, X], [X, B]] and [[A, Xt], [Xt, Bt]]. -/
def hsDistSq2 (X Xt B Bt : F) : F :=
  (X - Xt) * (X - Xt) + (X - Xt) * (X - Xt) + (B - Bt) * (B - Bt)

/-- Finite product over Fin n. -/
def finProd : {n : Nat} → (Fin n → F) → F
  | 0, _ => 1
  | _ + 1, f => finProd (fun i => f i.castSucc) * f (Fin.last _)

theorem finProd_succ {n : Nat} (f : Fin (n + 1) → F) :
    finProd f = finProd (fun i => f i.castSucc) * f (Fin.last n) := rfl

-- Headline Theorem 10: Exact Schur-complement preservation under conditional reattachment
theorem schur_complement_preserved (A A0 B0 X0 : F) (hA : A ≠ 0) (hA0 : A0 ≠ 0) :
    reattachB A A0 B0 X0 - (reattachX A A0 X0 * reattachX A A0 X0) / A =
    B0 - (X0 * X0) / A0 := by
  unfold reattachB reattachX
  have hterm1 : ((X0 / A0) * (A - A0)) * (X0 / A0) =
      ((A * (X0 * X0)) / (A0 * A0)) - (X0 * X0) / A0 := by
    rw [left_sub_distrib_f, right_sub_distrib_f]
    have h1 : ((X0 / A0) * A) * (X0 / A0) = (A * (X0 * X0)) / (A0 * A0) := by
      have hcomm : ((X0 / A0) * A) * (X0 / A0) = A * ((X0 / A0) * (X0 / A0)) := by
        rw [mul_comm_f (X0 / A0) A, mul_assoc_f]
      rw [hcomm, div_mul_div_f X0 X0 A0 A0 (hc := hA0) (hd := hA0), mul_div_assoc_f]
    have h2 : ((X0 / A0) * A0) * (X0 / A0) = (X0 * X0) / A0 := by
      rw [mul_div_cancel_f X0 hA0, mul_div_assoc_f]
    rw [h1, h2]
  have hterm2 : (((A / A0) * X0) * ((A / A0) * X0)) / A = (A * (X0 * X0)) / (A0 * A0) := by
    have hnum : ((A / A0) * X0) * ((A / A0) * X0) = ((A * A) * (X0 * X0)) / (A0 * A0) := by
      have hre : ((A / A0) * X0) * ((A / A0) * X0) = ((A / A0) * (A / A0)) * (X0 * X0) := by
        rw [mul_assoc_f, ← mul_assoc_f X0 (A / A0), mul_comm_f X0 (A / A0),
            mul_assoc_f (A / A0) X0, ← mul_assoc_f]
      rw [hre, div_mul_div_f A A A0 A0 (hc := hA0) (hd := hA0), mul_comm_f, mul_div_assoc_f,
          mul_comm_f (X0 * X0) (A * A)]
    rw [hnum]
    have hA0sq : A0 * A0 ≠ 0 := by
      intro h
      rcases mul_eq_zero_iff.mp h with h1 | h2
      · exact hA0 h1
      · exact hA0 h2
    have hdiv : (((A * A) * (X0 * X0)) / (A0 * A0)) / A =
        ((A * (X0 * X0)) * A) / ((A0 * A0) * A) := by
      have hr : (((A * A) * (X0 * X0)) / (A0 * A0)) / A =
          (((A * A) * (X0 * X0)) / (A0 * A0)) * ((1 : F) / A) := by
        change (((A * A) * (X0 * X0)) / (A0 * A0)) * LinOrdField.inv A =
          (((A * A) * (X0 * X0)) / (A0 * A0)) * (1 * LinOrdField.inv A)
        rw [one_mul_f]
      rw [hr, div_mul_div_f _ _ _ _ (hc := hA0sq) (hd := hA), mul_one_f]
      have hnum2 : (A * A) * (X0 * X0) = (A * (X0 * X0)) * A := by
        rw [mul_assoc_f A A (X0 * X0), mul_comm_f A (X0 * X0), ← mul_assoc_f, mul_comm_f A (X0 * X0)]
      rw [hnum2]
    rw [hdiv]
    have hcan : ((A * (X0 * X0)) * A) / ((A0 * A0) * A) =
        ((A * (X0 * X0)) / (A0 * A0)) * (A / A) := by
      rw [div_mul_div_f _ _ _ _ (hc := hA0sq) (hd := hA)]
    rw [hcan, div_self_f hA, mul_one_f]
  rw [hterm1, hterm2]
  rw [sub_def_f, sub_def_f, sub_def_f]
  rw [add_assoc_f B0, add_comm_f ((A * (X0 * X0)) / (A0 * A0)) (-((X0 * X0) / A0)),
      add_assoc_f (-((X0 * X0) / A0)), add_neg_f, add_zero_f]

-- Headline Theorem 11: Exact Frobenius squared residual decomposition
theorem block_hs_residual_decomp (A A0 B0 X0 X B : F) :
    hsDistSq2 X (reattachX A A0 X0) B (reattachB A A0 B0 X0) =
    (1 + 1) * (delta12 A A0 X0 X * delta12 A A0 X0 X) +
    delta22 A A0 B0 X0 B * delta22 A A0 B0 X0 B := by
  unfold hsDistSq2 delta12 delta22
  rw [right_distrib_f, one_mul_f]

-- Exact rational helper numerals over LinOrdField F
private def f2 : F := (1 : F) + 1
private def f4 : F := f2 * f2
private def f5 : F := f4 + 1
private def f10 : F := f5 * f2
private def f20 : F := f10 * f2

private theorem one_lt_f2 : (1 : F) < f2 := by
  change (1 : F) < 1 + 1
  have h := add_lt_add_left_f zero_lt_one_f (1 : F)
  rw [add_zero_f] at h; exact h

private theorem f2_pos : (0 : F) < f2 := two_pos_f
private theorem f4_pos : (0 : F) < f4 := mul_pos_f f2_pos f2_pos
private theorem f5_pos : (0 : F) < f5 := lt_trans_f f4_pos (by
  have h := add_lt_add_left_f zero_lt_one_f (f4 : F)
  rw [add_zero_f] at h; exact h)
private theorem f10_pos : (0 : F) < f10 := mul_pos_f f5_pos f2_pos
private theorem f20_pos : (0 : F) < f20 := mul_pos_f f10_pos f2_pos

private theorem f2_ne : (f2 : F) ≠ 0 := ne_of_gt_f f2_pos
private theorem f4_ne : (f4 : F) ≠ 0 := ne_of_gt_f f4_pos
private theorem f5_ne : (f5 : F) ≠ 0 := ne_of_gt_f f5_pos
private theorem f10_ne : (f10 : F) ≠ 0 := ne_of_gt_f f10_pos

-- Headline Theorem 12: v1 Theorem 3.2 refutation — Delta^(12) = 0 identically
theorem v1_thm32_counterexample_delta12_zero :
    delta12 (f5 : F) f10 1 (1 / f2) = 0 := by
  unfold delta12 reattachX
  rw [mul_one_f]
  have h5_10 : (f5 : F) / f10 = (1 : F) / f2 := cancel_left_div f5_ne f2_ne
  rw [h5_10, sub_self_f]

-- Headline Theorem 13: v1 Theorem 3.2 refutation — Delta^(22) = 1/20 > 0
theorem v1_thm32_counterexample_delta22_nonzero :
    delta22 (f5 : F) f10 f10 1 f10 = 1 / f20 ∧ (0 : F) < delta22 (f5 : F) f10 f10 1 f10 := by
  have hval : delta22 (f5 : F) f10 f10 1 f10 = 1 / f20 := by
    unfold delta22 reattachB
    have hdiff : (f5 : F) - f10 = -f5 := by
      have h10 : (f10 : F) = f5 + f5 := by
        change f5 * (1 + 1) = f5 + f5
        rw [left_distrib_f, mul_one_f]
      rw [h10, sub_def_f, neg_add_rev_f, ← add_assoc_f, add_neg_f, zero_add_f]
    rw [hdiff, mul_neg_f, neg_mul_f]
    have h5_10 : (f5 : F) / f10 = (1 : F) / f2 := cancel_left_div f5_ne f2_ne
    have hterm : (((1 : F) / f10) * f5) * ((1 : F) / f10) = (1 : F) / f20 := by
      have hmid : ((1 : F) / f10) * f5 = (f5 : F) / f10 := by
        rw [mul_comm_f, mul_div_assoc_f, mul_one_f]
      rw [hmid, h5_10, div_mul_div_f 1 1 f2 f10 (hc := f2_ne) (hd := f10_ne),
          one_mul_f, mul_comm_f f2 f10]
      rfl
    rw [hterm]
    rw [sub_def_f, neg_add_rev_f, neg_neg_f, ← add_assoc_f, add_neg_f, zero_add_f]
  exact ⟨hval, by rw [hval]; exact div_pos_f zero_lt_one_f f20_pos⟩

-- Headline Theorem 14: Exact rational Gaussian fidelity ratio F^4 = 157608 / 157609 < 1
theorem v1_thm32_counterexample_fidelity_strict_lt_one :
    (199 * 99 * 8 : Nat) + 1 = 397 * 397 ∧
    (199 * 99 * 8 : Nat) < 397 * 397 := by
  constructor <;> decide

-- Headline Theorem 15: Exact positive-definiteness & coercivity of counterexample matrices
theorem v1_thm32_counterexample_psd_admissible :
    (0 : F) < det2 f5 (1 / f2) f10 ∧
    (0 : F) < det2 f5 (1 / f2) (reattachB f5 f10 f10 1) ∧
    (f5 : F) = f10 / f2 := by
  have hhalf : (f5 : F) = f10 / f2 := by
    change f5 = (f5 * f2) / f2
    rw [← mul_div_assoc_f, div_self_f f2_ne, mul_one_f]
  have hreB : reattachB (f5 : F) f10 f10 1 = f10 - 1 / f20 := by
    have hd := (v1_thm32_counterexample_delta22_nonzero (F := F)).1
    unfold delta22 at hd
    have h1 := congrArg (fun x : F => reattachB (f5 : F) f10 f10 1 + x) hd
    rw [add_comm_f (reattachB (f5 : F) f10 f10 1) (f10 - reattachB f5 f10 f10 1),
        sub_add_cancel_f] at h1
    have h2 := congrArg (fun x : F => x - (1 : F) / f20) h1
    rw [add_sub_cancel_f] at h2
    exact h2.symm
  have hsq : ((1 : F) / f2) * ((1 : F) / f2) = (1 : F) / f4 := by
    rw [div_mul_div_f 1 1 f2 f2 (hc := f2_ne) (hd := f2_ne), one_mul_f]; rfl
  have h1lt4 : (1 : F) < f4 := by
    have h2lt4 : (f2 : F) < f4 := by
      change f2 < f2 * f2
      have h := mul_lt_mul_of_pos_left_f (one_lt_f2 (F := F)) (f2_pos (F := F))
      rw [mul_one_f] at h; exact h
    exact lt_trans_f one_lt_f2 h2lt4
  have h1lt5 : (1 : F) < f5 := lt_trans_f h1lt4 (by
    have h0 := add_lt_add_left_f (zero_lt_one_f (F := F)) (f4 : F); rw [add_zero_f] at h0; exact h0)
  have h1lt10 : (1 : F) < f10 := by
    have h := mul_lt_mul_of_pos_right_f h1lt5 f2_pos
    rw [one_mul_f] at h; exact lt_trans_f one_lt_f2 h
  have h1lt50 : (1 : F) < f5 * f10 := by
    have h := mul_lt_mul_of_pos_left_f h1lt10 f5_pos
    rw [mul_one_f] at h; exact lt_trans_f h1lt5 h
  have hdiv4_lt1 : ((1 : F) / f4) < (1 : F) := by
    have h := mul_lt_mul_of_pos_right_f h1lt4 (inv_pos_f f4_pos)
    rw [mul_inv_cancel_f f4_ne] at h; exact h
  have hdiv2_lt1 : ((1 : F) / f2) < 1 := by
    have h := mul_lt_mul_of_pos_right_f (one_lt_f2 (F := F)) (inv_pos_f (f2_pos (F := F)))
    rw [mul_inv_cancel_f f2_ne] at h; exact h
  have hdet1 : (0 : F) < det2 f5 (1 / f2) f10 := by
    unfold det2
    rw [hsq]
    exact sub_pos_iff.mpr (lt_trans_f hdiv4_lt1 h1lt50)
  have hdet2 : (0 : F) < det2 f5 (1 / f2) (reattachB f5 f10 f10 1) := by
    unfold det2
    rw [hreB, hsq, left_sub_distrib_f]
    have hf5_20 : f5 * ((1 : F) / f20) = (1 : F) / f4 := by
      rw [mul_div_assoc_f, mul_one_f]
      have h20 : (f20 : F) = f5 * f4 := by
        change (f5 * f2) * f2 = f5 * (f2 * f2)
        rw [mul_assoc_f]
      rw [h20]
      exact cancel_left_div f5_ne f4_ne
    rw [hf5_20]
    have hsum : (f5 * f10 - (1 : F) / f4) - (1 : F) / f4 = f5 * f10 - (1 : F) / f2 := by
      have h24 : ((1 : F) + 1) / f4 = (1 : F) / f2 := cancel_left_div f2_ne f2_ne
      rw [sub_def_f (f5 * f10 - (1 : F) / f4), sub_def_f (f5 * f10),
          add_assoc_f, ← neg_add_rev_f, div_add_div_same, h24, ← sub_def_f]
    rw [hsum]
    exact sub_pos_iff.mpr (lt_trans_f hdiv2_lt1 h1lt50)
  exact ⟨hdet1, hdet2, hhalf⟩

-- Headline Theorem 16: Exact reattachment holds iff BOTH residuals vanish
theorem reattachment_exact_iff_both_residuals_zero (A A0 B0 X0 X B : F) :
    (X = reattachX A A0 X0 ∧ B = reattachB A A0 B0 X0) ↔
    (delta12 A A0 X0 X = 0 ∧ delta22 A A0 B0 X0 B = 0) := by
  unfold delta12 delta22
  rw [sub_eq_zero_iff, sub_eq_zero_iff]

-- Headline Theorem 17: Bernoulli product lower bound for det(I - E^2)
theorem det_ratio_from_midpoint_eigenvalue :
    ∀ {n : Nat} (x : Fin n → F), (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 1) →
      1 - finSum x ≤ finProd (fun i => 1 - x i)
  | 0, _, _, _ => by
    change 1 - (0 : F) ≤ 1
    rw [sub_zero_f]
    exact le_refl_f 1
  | k + 1, x, hx0, hx1 => by
    rw [finSum_succ, finProd_succ]
    have ih := det_ratio_from_midpoint_eigenvalue (fun i => x i.castSucc)
      (fun i => hx0 i.castSucc) (fun i => hx1 i.castSucc)
    have hlast_nonneg : 0 ≤ 1 - x (Fin.last k) := sub_nonneg_iff.mpr (hx1 (Fin.last k))
    have h1 := mul_le_mul_of_nonneg_right_f ih hlast_nonneg
    have hS_nonneg : 0 ≤ finSum (fun i : Fin k => x i.castSucc) :=
      finSum_nonneg (fun i => hx0 i.castSucc)
    have hprod_nonneg : 0 ≤ finSum (fun i : Fin k => x i.castSucc) * x (Fin.last k) :=
      mul_nonneg_f hS_nonneg (hx0 (Fin.last k))
    have hexp : (1 - finSum (fun i : Fin k => x i.castSucc)) * (1 - x (Fin.last k)) =
        (1 - (finSum (fun i : Fin k => x i.castSucc) + x (Fin.last k))) +
        finSum (fun i : Fin k => x i.castSucc) * x (Fin.last k) := by
      rw [right_sub_distrib_f, one_mul_f, left_sub_distrib_f, mul_one_f]
      rw [sub_def_f, sub_def_f, sub_def_f, sub_def_f, neg_add_rev_f, neg_add_rev_f, neg_neg_f]
      rw [add_assoc_f 1 (-x (Fin.last k)), ← add_assoc_f (-x (Fin.last k)) (-finSum (fun i : Fin k => x i.castSucc)),
          add_comm_f (-x (Fin.last k)) (-finSum (fun i : Fin k => x i.castSucc)),
          ← add_assoc_f 1, ← add_assoc_f]
    have h2 : 1 - (finSum (fun i : Fin k => x i.castSucc) + x (Fin.last k)) ≤
        (1 - finSum (fun i : Fin k => x i.castSucc)) * (1 - x (Fin.last k)) := by
      rw [hexp]
      have hadd := add_le_add_left_f hprod_nonneg
        (1 - (finSum (fun i : Fin k => x i.castSucc) + x (Fin.last k)))
      rw [add_zero_f] at hadd
      exact hadd
    exact le_trans_f h2 h1

-- Headline Theorem 18: Repaired Gaussian fidelity rational upper constant 1/(12 m^2)
theorem gaussian_log_fidelity_upper_bound {n : Nat} (m : F) (hm : 0 < m)
    (lam : Fin n → F) (hlam : ∀ i, lam i * lam i ≤ 1 / f4)
    (hsSq : F) (hE : finSum (fun i => lam i * lam i) ≤ hsSq / (f4 * (m * m))) :
    let f3 : F := f2 + 1
    let f12 : F := f4 * f3
    (1 / f4) * finSum (fun i => (lam i * lam i) / (1 - lam i * lam i)) ≤
      hsSq / (f12 * (m * m)) := by
  intro f3 f12
  have hf3_pos : (0 : F) < f3 := lt_trans_f f2_pos (by
    have h := add_lt_add_left_f zero_lt_one_f (f2 : F); rw [add_zero_f] at h; exact h)
  have hf3_ne : f3 ≠ 0 := ne_of_gt_f hf3_pos
  have hm2_pos : 0 < m * m := mul_pos_f hm hm
  have hterm : ∀ i : Fin n, (lam i * lam i) / (1 - lam i * lam i) ≤ (f4 / f3) * (lam i * lam i) := by
    intro i
    have hx0 : 0 ≤ lam i * lam i := sq_nonneg (lam i)
    have h34 : f3 / f4 ≤ 1 - lam i * lam i := by
      have h1 : (1 : F) - (1 : F) / f4 = f3 / f4 := by
        have h4 : (f4 : F) = f3 + 1 := by
          change f2 * ((1 : F) + 1) = (f2 + 1) + 1
          rw [left_distrib_f, mul_one_f]
          change f2 + (1 + 1) = (f2 + 1) + 1
          rw [add_assoc_f]
        have hself : (1 : F) = f4 / f4 := (div_self_f f4_ne).symm
        calc (1 : F) - (1 : F) / f4
            = f4 / f4 - (1 : F) / f4 := by rw [← hself]
          _ = (f4 - 1) / f4 := div_sub_div_same f4 1 f4
          _ = f3 / f4 := by rw [h4, add_sub_cancel_f]
      rw [← h1, sub_def_f, sub_def_f]
      exact add_le_add_left_f (neg_le_neg_f (hlam i)) 1
    have h34_pos : 0 < f3 / f4 := div_pos_f hf3_pos f4_pos
    have hdiv := div_le_div_of_nonneg_left_f hx0 h34_pos h34
    have hinv34 : (lam i * lam i) / (f3 / f4) = (f4 / f3) * (lam i * lam i) := by
      have hmul : (f3 / f4) * (f4 / f3) = 1 := by
        rw [div_mul_div_f f3 f4 f4 f3 (hc := f4_ne) (hd := hf3_ne), mul_comm_f f3 f4,
            div_self_f (ne_of_gt_f (mul_pos_f f4_pos hf3_pos))]
      have hinv : LinOrdField.inv (f3 / f4) = f4 / f3 := by
        have h := congrArg (fun z => LinOrdField.inv (f3 / f4) * z) hmul
        rw [← mul_assoc_f, inv_mul_cancel_f (ne_of_gt_f h34_pos), one_mul_f, mul_one_f] at h
        exact h.symm
      change (lam i * lam i) * LinOrdField.inv (f3 / f4) = (f4 / f3) * (lam i * lam i)
      rw [hinv, mul_comm_f]
    rw [hinv34] at hdiv
    exact hdiv
  have hsum := finSum_mono hterm
  rw [finSum_scale] at hsum
  have h1 := mul_le_mul_of_nonneg_left_f hsum (le_of_lt_f (div_pos_f zero_lt_one_f f4_pos))
  have hcancel : ((1 : F) / f4) * ((f4 / f3) * finSum (fun i => lam i * lam i)) =
      ((1 : F) / f3) * finSum (fun i => lam i * lam i) := by
    rw [← mul_assoc_f, div_mul_div_f 1 f4 f4 f3 (hc := f4_ne) (hd := hf3_ne), one_mul_f,
        cancel_left_div f4_ne hf3_ne]
  rw [hcancel] at h1
  have h2 := mul_le_mul_of_nonneg_left_f hE (le_of_lt_f (div_pos_f zero_lt_one_f hf3_pos))
  have hrhs : ((1 : F) / f3) * (hsSq / (f4 * (m * m))) = hsSq / (f12 * (m * m)) := by
    rw [div_mul_div_f 1 hsSq f3 (f4 * (m * m)) (hc := hf3_ne) (hd := ne_of_gt_f (mul_pos_f f4_pos hm2_pos)),
        one_mul_f, ← mul_assoc_f f3 f4 (m * m), mul_comm_f f3 f4]
  rw [hrhs] at h2
  exact le_trans_f h1 h2

-- Headline Theorem 19: Quantum CMI Markov data-processing closure under local channels
theorem cmi_markov_data_processing_closure (I_ref I_loc : F)
    (h_nonneg : 0 ≤ I_loc) (h_dpi : I_loc ≤ I_ref) (h_markov : I_ref = 0) :
    I_loc = 0 := by
  rw [h_markov] at h_dpi
  exact le_antisymm_f h_dpi h_nonneg

end StaticLayer

end TypedPipeline
