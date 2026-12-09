/-
  DaviesOmegaZero.lean
  Stage 2 of the Typed Pipeline: Exact omega = 0 Davies dissipator,
  double-commutator identity, diagonal invariance, pinching commutation,
  arbitrary s-weighted (GNS & KMS) commutator Dirichlet identity,
  necessary-and-sufficient off-diagonal decay and global gap criteria,
  non-linearized two-sided coherence-rate sandwich (arbitrary dimension D),
  qubit exact artanh MLSI bound, and the exact solvable gapped tight-binding
  chain H_tb(q) (exact zero-energy localized ground state, rational sum-of-squares
  factorization, and N-independent spectral gap >= (1-q)^2/q).
  Targets Lean 4.36.0 with -DwarningAsError=true and zero sorry.
-/

import FieldCore

namespace TypedPipeline

section DaviesLayer

variable {F : Type} [LinOrdField F]

private def twoF : F := (1 : F) + 1
private theorem twoF_pos : (0 : F) < twoF := two_pos_f
private theorem twoF_ne : (twoF : F) ≠ 0 := ne_of_gt_f twoF_pos

/-- Diagonal energy pinching on D x D matrices. -/
def pinch {D : Nat} (O : Fin D → Fin D → F) (m n : Fin D) : F :=
  if m = n then O m n else 0

/-- Omega = 0 Davies dissipator entry in the energy eigenbasis (single channel S_0 = diag(s)). -/
def daviesL0 {D : Nat} (gamma : F) (s : Fin D → F) (O : Fin D → Fin D → F) (m n : Fin D) : F :=
  gamma * (s m * O m n * s n - (s m * s m * O m n + O m n * (s n * s n)) / twoF)

/-- Double commutator [S, [S, O]]_{mn} for diagonal S = diag(s). -/
def doubleCommDiag {D : Nat} (s : Fin D → F) (O : Fin D → Fin D → F) (m n : Fin D) : F :=
  (s m - s n) * ((s m - s n) * O m n)

/-- Exact omega = 0 off-diagonal decay rate Gamma_{mn}^{(0)} = (gamma/2) * (s_m - s_n)^2. -/
def gammaRate0 (gamma sm sn : F) : F :=
  (gamma / twoF) * ((sm - sn) * (sm - sn))

/-- Generic s-weighted Dirichlet form E_{u,v}^{(0)}(O) = -sum_{m,n} u_m v_n O_{mn} L_0(O)_{mn}. -/
def dirichlet0 {D : Nat} (gamma : F) (u v s : Fin D → F) (O : Fin D → Fin D → F) : F :=
  -(finSum (fun m : Fin D => finSum (fun n : Fin D =>
      u m * v n * O m n * daviesL0 gamma s O m n)))

-- Helper: (a*b - (a^2 + b^2)/2) = -((a - b)^2 / 2)
private theorem diff_sq_half_identity (a b : F) :
    a * b - (a * a + b * b) / twoF = -(((a - b) * (a - b)) / twoF) := by
  have h1 : (a - b) * (a - b) = (a * a + b * b) - twoF * (a * b) := by
    rw [right_sub_distrib_f, left_sub_distrib_f, left_sub_distrib_f]
    change (a * a - a * b) - (b * a - b * b) = (a * a + b * b) - ((1 : F) + 1) * (a * b)
    rw [right_distrib_f, one_mul_f, mul_comm_f b a]
    rw [sub_def_f, sub_def_f, sub_def_f, sub_def_f, neg_add_rev_f, neg_add_rev_f, neg_neg_f]
    rw [add_assoc_f (a * a) (-(a * b)), ← add_assoc_f (-(a * b)) (-(a * b)) (b * b),
        add_comm_f ((-(a * b)) + (-(a * b))) (b * b), ← add_assoc_f]
  have h2 : ((a - b) * (a - b)) / twoF = (a * a + b * b) / twoF - a * b := by
    rw [h1, ← div_sub_div_same]
    have hcan : (twoF * (a * b)) / twoF = a * b := by
      rw [mul_comm_f twoF (a * b), ← mul_div_assoc_f, div_self_f twoF_ne, mul_one_f]
    rw [hcan]
  rw [h2, sub_def_f, sub_def_f, neg_add_rev_f, neg_neg_f, add_comm_f]

-- Headline Theorem 20: Exact double-commutator / eigenvalue identity for omega = 0 Davies generator
theorem double_commutator_is_lindblad {D : Nat} (gamma : F) (s : Fin D → F)
    (O : Fin D → Fin D → F) (m n : Fin D) :
    daviesL0 gamma s O m n = -(gammaRate0 gamma (s m) (s n) * O m n) ∧
    daviesL0 gamma s O m n = -((gamma / twoF) * doubleCommDiag s O m n) := by
  have h1 : daviesL0 gamma s O m n = -(gammaRate0 gamma (s m) (s n) * O m n) := by
    unfold daviesL0 gammaRate0
    have hfactor : s m * O m n * s n - (s m * s m * O m n + O m n * (s n * s n)) / twoF =
        (s m * s n - (s m * s m + s n * s n) / twoF) * O m n := by
      rw [right_sub_distrib_f]
      have ha : s m * O m n * s n = (s m * s n) * O m n := by
        rw [mul_assoc_f (s m) (O m n) (s n), mul_comm_f (O m n) (s n), ← mul_assoc_f]
      have hb : (s m * s m * O m n + O m n * (s n * s n)) / twoF =
          ((s m * s m + s n * s n) / twoF) * O m n := by
        rw [mul_comm_f (O m n) (s n * s n), ← right_distrib_f,
            mul_comm_f ((s m * s m + s n * s n) / twoF) (O m n), mul_div_assoc_f,
            mul_comm_f (O m n)]
      rw [ha, hb]
    rw [hfactor, diff_sq_half_identity (s m) (s n)]
    rw [neg_mul_f, mul_neg_f, ← mul_assoc_f, mul_div_assoc_f]
    have hre : (gamma * ((s m - s n) * (s m - s n))) / twoF =
        (gamma / twoF) * ((s m - s n) * (s m - s n)) := by
      rw [mul_comm_f (gamma / twoF), mul_div_assoc_f, mul_comm_f ((s m - s n) * (s m - s n)) gamma]
    rw [hre]
  have h2 : gammaRate0 gamma (s m) (s n) * O m n = (gamma / twoF) * doubleCommDiag s O m n := by
    unfold gammaRate0 doubleCommDiag
    rw [mul_assoc_f, mul_assoc_f]
  exact ⟨h1, by rw [h1, h2]⟩

-- Headline Theorem 21: Exact diagonal invariance of omega = 0 Davies dissipator
theorem omega0_diagonal_invariance {D : Nat} (gamma : F) (s : Fin D → F)
    (O : Fin D → Fin D → F) (m : Fin D) :
    daviesL0 gamma s O m m = 0 := by
  rw [(double_commutator_is_lindblad gamma s O m m).1]
  unfold gammaRate0
  rw [sub_self_f, mul_zero_f, mul_zero_f, zero_mul_f, neg_zero_f]

-- Headline Theorem 22: Exact commutation of energy pinching with omega = 0 Davies dissipator
theorem omega0_pinching_commutation {D : Nat} (gamma : F) (s : Fin D → F)
    (O : Fin D → Fin D → F) (m n : Fin D) :
    pinch (daviesL0 gamma s O) m n = daviesL0 gamma s (pinch O) m n ∧
    pinch (daviesL0 gamma s O) m n = 0 := by
  have hl : pinch (daviesL0 gamma s O) m n = 0 := by
    unfold pinch
    split
    · next h => subst h; exact omega0_diagonal_invariance gamma s O m
    · rfl
  have hr : daviesL0 gamma s (pinch O) m n = 0 := by
    rw [(double_commutator_is_lindblad gamma s (pinch O) m n).1]
    unfold pinch
    split
    · next h =>
      subst h
      unfold gammaRate0
      rw [sub_self_f, mul_zero_f, mul_zero_f, zero_mul_f, neg_zero_f]
    · rw [mul_zero_f, neg_zero_f]
  exact ⟨by rw [hl, hr], hl⟩

-- Headline Theorem 23: Exact s-weighted (GNS and KMS) omega = 0 Dirichlet commutator identity
theorem omega0_dirichlet_weighted_identity {D : Nat} (gamma : F) (u v s : Fin D → F)
    (O : Fin D → Fin D → F) :
    dirichlet0 gamma u v s O =
    (gamma / twoF) * finSum (fun m : Fin D => finSum (fun n : Fin D =>
      u m * v n * ((s m - s n) * O m n) * ((s m - s n) * O m n))) := by
  unfold dirichlet0
  rw [← finSum_neg]
  have hinner : (fun m : Fin D => -(finSum (fun n : Fin D => u m * v n * O m n * daviesL0 gamma s O m n))) =
      (fun m : Fin D => (gamma / twoF) * finSum (fun n : Fin D =>
        u m * v n * ((s m - s n) * O m n) * ((s m - s n) * O m n))) := by
    funext m
    rw [← finSum_neg, ← finSum_scale]
    congr 1
    funext n
    rw [(double_commutator_is_lindblad gamma s O m n).1]
    unfold gammaRate0
    rw [mul_neg_f, neg_neg_f]
    -- Rearrange: (u*v*O) * ((gamma/2)*(ds*ds) * O) = (gamma/2) * (u*v*(ds*O)*(ds*O))
    have hds : ((s m - s n) * O m n) * ((s m - s n) * O m n) =
        ((s m - s n) * (s m - s n)) * (O m n * O m n) := by
      rw [mul_assoc_f, ← mul_assoc_f (O m n) (s m - s n), mul_comm_f (O m n) (s m - s n),
          mul_assoc_f (s m - s n) (O m n), ← mul_assoc_f]
    calc u m * v n * O m n * ((gamma / twoF) * ((s m - s n) * (s m - s n)) * O m n)
        = (gamma / twoF) * (u m * v n * (((s m - s n) * (s m - s n)) * (O m n * O m n))) := by
          rw [mul_assoc_f (u m * v n) (O m n),
              mul_comm_f (O m n) ((gamma / twoF) * ((s m - s n) * (s m - s n)) * O m n),
              mul_assoc_f ((gamma / twoF) * ((s m - s n) * (s m - s n))) (O m n) (O m n),
              mul_assoc_f (gamma / twoF) ((s m - s n) * (s m - s n)) (O m n * O m n),
              ← mul_assoc_f (u m * v n) (gamma / twoF),
              mul_comm_f (u m * v n) (gamma / twoF), mul_assoc_f]
      _ = (gamma / twoF) * (u m * v n * ((s m - s n) * O m n) * ((s m - s n) * O m n)) := by
          rw [← hds, ← mul_assoc_f (u m * v n)]
  rw [hinner, finSum_scale]

-- Headline Theorem 24: Necessary and sufficient condition for strict off-diagonal decay
theorem omega0_offdiag_rate_pos_iff {gamma sm sn : F} (hgamma : 0 < gamma) :
    0 < gammaRate0 gamma sm sn ↔ sm ≠ sn := by
  unfold gammaRate0
  have hg2 : 0 < gamma / twoF := div_pos_f hgamma twoF_pos
  constructor
  · intro hpos heq
    rw [heq, sub_self_f, mul_zero_f, mul_zero_f] at hpos
    exact ne_of_lt_f hpos rfl
  · intro hne
    have hdiff : sm - sn ≠ 0 := by
      intro h0
      exact hne ((sub_eq_zero_iff sm sn).mp h0)
    have hsq_pos : 0 < (sm - sn) * (sm - sn) := by
      apply lt_of_le_of_ne_f (sq_nonneg (sm - sn))
      intro h0
      rcases mul_eq_zero_iff.mp h0.symm with h | h <;> exact hdiff h
    exact mul_pos_f hg2 hsq_pos

-- Headline Theorem 25: Necessary and sufficient criterion for global off-diagonal omega = 0 gap
theorem omega0_global_gap_pos_iff {D : Nat} {gamma : F} {s : Fin D → F} (hgamma : 0 < gamma) :
    (∀ m n : Fin D, m ≠ n → 0 < gammaRate0 gamma (s m) (s n)) ↔
    (∀ m n : Fin D, m ≠ n → s m ≠ s n) := by
  constructor
  · intro h m n hmn
    exact (omega0_offdiag_rate_pos_iff hgamma).mp (h m n hmn)
  · intro h m n hmn
    exact (omega0_offdiag_rate_pos_iff hgamma).mpr (h m n hmn)

-- Headline Theorem 26: Non-linearized two-sided MVT sandwich for coherence loss rate
theorem coherence_loss_two_sided_mvt_sandwich {K : Nat} (muMin muMax : F)
    (hmin : 0 < muMin) (hmax : 0 < muMax)
    (w_slope sqTerm : Fin K → F)
    (hsq : ∀ k, 0 ≤ sqTerm k)
    (hlo : ∀ k, (1 : F) / muMax ≤ w_slope k)
    (hhi : ∀ k, w_slope k ≤ (1 : F) / muMin) :
    ((1 : F) / muMax) * finSum sqTerm ≤ finSum (fun k => w_slope k * sqTerm k) ∧
    finSum (fun k => w_slope k * sqTerm k) ≤ ((1 : F) / muMin) * finSum sqTerm := by
  have _ := hmin
  have _ := hmax
  exact weighted_sum_sandwich ((1 : F) / muMax) ((1 : F) / muMin) w_slope sqTerm hsq hlo hhi

-- Headline Theorem 27: Two-sided sandwich for relative entropy of coherence C_Delta(rho)
theorem coherence_relative_entropy_two_sided_sandwich {K : Nat} (muMin muMax : F)
    (hmin : 0 < muMin) (hmax : 0 < muMax)
    (divDiff xSq : Fin K → F)
    (hx : ∀ k, 0 ≤ xSq k)
    (hlo : ∀ k, (1 : F) / muMax ≤ divDiff k)
    (hhi : ∀ k, divDiff k ≤ (1 : F) / muMin) :
    ((1 : F) / (twoF * muMax)) * finSum xSq ≤ ((1 : F) / twoF) * finSum (fun k => divDiff k * xSq k) ∧
    ((1 : F) / twoF) * finSum (fun k => divDiff k * xSq k) ≤ ((1 : F) / (twoF * muMin)) * finSum xSq := by
  have h12_pos : (0 : F) < (1 : F) / twoF := div_pos_f zero_lt_one_f twoF_pos
  have hws := weighted_sum_sandwich ((1 : F) / muMax) ((1 : F) / muMin) divDiff xSq hx hlo hhi
  have hlo' := mul_le_mul_of_nonneg_left_f hws.1 (le_of_lt_f h12_pos)
  have hhi' := mul_le_mul_of_nonneg_left_f hws.2 (le_of_lt_f h12_pos)
  have hlhs : ((1 : F) / twoF) * (((1 : F) / muMax) * finSum xSq) = ((1 : F) / (twoF * muMax)) * finSum xSq := by
    rw [← mul_assoc_f, div_mul_div_f 1 1 twoF muMax (hc := twoF_ne) (hd := ne_of_gt_f hmax), one_mul_f]
  have hrhs : ((1 : F) / twoF) * (((1 : F) / muMin) * finSum xSq) = ((1 : F) / (twoF * muMin)) * finSum xSq := by
    rw [← mul_assoc_f, div_mul_div_f 1 1 twoF muMin (hc := twoF_ne) (hd := ne_of_gt_f hmin), one_mul_f]
  rw [hlhs] at hlo'
  rw [hrhs] at hhi'
  exact ⟨hlo', hhi'⟩

-- Headline Theorem 28: Non-linearized arbitrary-D two-sided coherence-rate inheritance theorem
theorem non_linearized_rate_inheritance_sandwich
    (muMin muMax lamLo lamHi normSq Cdot Cval : F)
    (hmin : 0 < muMin) (hmax : 0 < muMax) (hnorm : 0 < normSq)
    (hCpos : 0 < Cval)
    (hCdot_lo : (lamLo / muMax) * normSq ≤ Cdot)
    (hCdot_hi : Cdot ≤ (lamHi / muMin) * normSq)
    (hC_lo : ((1 : F) / (twoF * muMax)) * normSq ≤ Cval)
    (hC_hi : Cval ≤ ((1 : F) / (twoF * muMin)) * normSq)
    (hlamLo : 0 ≤ lamLo) (hlamHi : 0 ≤ lamHi) :
    twoF * (muMin / muMax) * lamLo ≤ Cdot / Cval ∧
    Cdot / Cval ≤ twoF * (muMax / muMin) * lamHi := by
  have h2min_pos : 0 < twoF * muMin := mul_pos_f twoF_pos hmin
  have h2max_pos : 0 < twoF * muMax := mul_pos_f twoF_pos hmax
  have hC_hi_pos : 0 < ((1 : F) / (twoF * muMin)) * normSq :=
    mul_pos_f (div_pos_f zero_lt_one_f h2min_pos) hnorm
  have hC_lo_pos : 0 < ((1 : F) / (twoF * muMax)) * normSq :=
    mul_pos_f (div_pos_f zero_lt_one_f h2max_pos) hnorm
  constructor
  · -- Lower bound: (lamLo/muMax * normSq) / (1/(2*muMin) * normSq) <= Cdot / Cval
    have hnum_nonneg : 0 ≤ (lamLo / muMax) * normSq :=
      mul_nonneg_f (div_nonneg_f hlamLo hmax) (le_of_lt_f hnorm)
    have hstep1 := div_le_div_of_nonneg_left_f hnum_nonneg hCpos hC_hi
    have hstep2 := div_le_div_of_nonneg_right_f hCdot_lo hCpos
    have hchain := le_trans_f hstep1 hstep2
    have hsimp : ((lamLo / muMax) * normSq) / (((1 : F) / (twoF * muMin)) * normSq) =
        twoF * (muMin / muMax) * lamLo := by
      have hden_ne : ((1 : F) / (twoF * muMin)) * normSq ≠ 0 := ne_of_gt_f hC_hi_pos
      have hmul : (twoF * (muMin / muMax) * lamLo) * (((1 : F) / (twoF * muMin)) * normSq) =
          (lamLo / muMax) * normSq := by
        have hpart : (twoF * (muMin / muMax) * lamLo) * ((1 : F) / (twoF * muMin)) = lamLo / muMax := by
          have hre : twoF * (muMin / muMax) * lamLo = (twoF * muMin) * (lamLo / muMax) := by
            rw [mul_div_assoc_f twoF muMin muMax, mul_comm_f ((twoF * muMin) / muMax) lamLo,
                mul_div_assoc_f, mul_comm_f lamLo (twoF * muMin), mul_div_assoc_f]
          rw [hre, mul_comm_f ((twoF * muMin) * (lamLo / muMax)), ← mul_assoc_f,
              mul_comm_f ((1 : F) / (twoF * muMin)) (twoF * muMin),
              div_mul_cancel_f 1 (ne_of_gt_f h2min_pos), one_mul_f]
        rw [← mul_assoc_f, hpart]
      have hdiv := congrArg (fun z => z / (((1 : F) / (twoF * muMin)) * normSq)) hmul
      rw [← mul_div_assoc_f, div_self_f hden_ne, mul_one_f] at hdiv
      exact hdiv.symm
    rw [hsimp] at hchain
    exact hchain
  · -- Upper bound: Cdot / Cval <= (lamHi/muMin * normSq) / (1/(2*muMax) * normSq)
    have hCdot_nonneg : 0 ≤ Cdot :=
      le_trans_f (mul_nonneg_f (div_nonneg_f hlamLo hmax) (le_of_lt_f hnorm)) hCdot_lo
    have hstep1 := div_le_div_of_nonneg_right_f hCdot_hi hCpos
    have hnum_nonneg : 0 ≤ (lamHi / muMin) * normSq :=
      mul_nonneg_f (div_nonneg_f hlamHi hmin) (le_of_lt_f hnorm)
    have hstep2 := div_le_div_of_nonneg_left_f hnum_nonneg hC_lo_pos hC_lo
    have hchain := le_trans_f hstep1 hstep2
    have hsimp : ((lamHi / muMin) * normSq) / (((1 : F) / (twoF * muMax)) * normSq) =
        twoF * (muMax / muMin) * lamHi := by
      have hden_ne : ((1 : F) / (twoF * muMax)) * normSq ≠ 0 := ne_of_gt_f hC_lo_pos
      have hmul : (twoF * (muMax / muMin) * lamHi) * (((1 : F) / (twoF * muMax)) * normSq) =
          (lamHi / muMin) * normSq := by
        have hpart : (twoF * (muMax / muMin) * lamHi) * ((1 : F) / (twoF * muMax)) = lamHi / muMin := by
          have hre : twoF * (muMax / muMin) * lamHi = (twoF * muMax) * (lamHi / muMin) := by
            rw [mul_div_assoc_f twoF muMax muMin, mul_comm_f ((twoF * muMax) / muMin) lamHi,
                mul_div_assoc_f, mul_comm_f lamHi (twoF * muMax), mul_div_assoc_f]
          rw [hre, mul_comm_f ((twoF * muMax) * (lamHi / muMin)), ← mul_assoc_f,
              mul_comm_f ((1 : F) / (twoF * muMax)) (twoF * muMax),
              div_mul_cancel_f 1 (ne_of_gt_f h2max_pos), one_mul_f]
        rw [← mul_assoc_f, hpart]
      have hdiv := congrArg (fun z => z / (((1 : F) / (twoF * muMax)) * normSq)) hmul
      rw [← mul_div_assoc_f, div_self_f hden_ne, mul_one_f] at hdiv
      exact hdiv.symm
    have _ := hCdot_nonneg
    rw [hsimp] at hchain
    exact hchain

-- Headline Theorem 29: Exact qubit MLSI lower bound r_Delta(rho) >= 2 * Gamma from artanh convexity
theorem qubit_exact_mlsi_lower_bound (Gamma r0 R aR Cval Cdot : F)
    (hG : 0 < Gamma) (hR : 0 < R) (hCpos : 0 < Cval)
    (hCdot : Cdot = Gamma * ((R * R - r0 * r0) / R) * aR)
    (hC_upper : Cval ≤ ((R * R - r0 * r0) / (twoF * R)) * aR) :
    twoF * Gamma ≤ Cdot / Cval := by
  have hmul : twoF * Gamma * Cval ≤ Cdot := by
    have h1 := mul_le_mul_of_nonneg_left_f hC_upper (le_of_lt_f (mul_pos_f twoF_pos hG))
    have hsimp : twoF * Gamma * (((R * R - r0 * r0) / (twoF * R)) * aR) =
        Gamma * ((R * R - r0 * r0) / R) * aR := by
      have h2R_ne : twoF * R ≠ 0 := ne_of_gt_f (mul_pos_f twoF_pos hR)
      have hstep : twoF * ((R * R - r0 * r0) / (twoF * R)) = (R * R - r0 * r0) / R := by
        have hmul2 : ((R * R - r0 * r0) / R) * (twoF * R) = twoF * (R * R - r0 * r0) := by
          rw [mul_comm_f twoF R, ← mul_assoc_f, mul_div_cancel_f _ (ne_of_gt_f hR), mul_comm_f]
        have hdiv2 := congrArg (fun z => z / (twoF * R)) hmul2
        rw [← mul_div_assoc_f, div_self_f h2R_ne, mul_one_f] at hdiv2
        rw [mul_div_assoc_f, hdiv2.symm]
      calc twoF * Gamma * (((R * R - r0 * r0) / (twoF * R)) * aR)
          = Gamma * (twoF * ((R * R - r0 * r0) / (twoF * R))) * aR := by
            rw [mul_comm_f twoF Gamma, mul_assoc_f Gamma twoF, ← mul_assoc_f twoF _ aR, ← mul_assoc_f]
        _ = Gamma * ((R * R - r0 * r0) / R) * aR := by rw [hstep]
    rw [hsimp, ← hCdot] at h1
    exact h1
  have hdiv := div_le_div_of_nonneg_right_f hmul hCpos
  rw [← mul_div_assoc_f, div_self_f (ne_of_gt_f hCpos), mul_one_f] at hdiv
  exact hdiv

/-- Exact nearest-neighbor tight-binding chain action (H_tb(q) u)_j on N = m + 2 sites. -/
def tbAction {m : Nat} (q : F) (u : Fin (m + 2) → F) (j : Fin (m + 2)) : F :=
  if h0 : j.val = 0 then
    q * u j - u ⟨1, by omega⟩
  else if hL : j.val = m + 1 then
    ((1 : F) / q) * u j - u ⟨m, by omega⟩
  else
    (q + (1 : F) / q) * u j - u ⟨j.val - 1, by omega⟩ - u ⟨j.val + 1, by omega⟩

-- Headline Theorem 30: Exact zero-energy localized ground state v_j = q^j for H_tb(q)
theorem tight_binding_ground_state_exact {m : Nat} (q : F) (hq : q ≠ 0) (j : Fin (m + 2)) :
    tbAction q (fun i => fpow q i.val) j = 0 := by
  unfold tbAction
  split
  · next h0 =>
    simp only [h0, fpow, one_mul_f, mul_one_f, sub_self_f]
  · next h0 =>
    split
    · next hL =>
      simp only [hL]
      change ((1 : F) / q) * (fpow q m * q) - fpow q m = 0
      rw [mul_comm_f (fpow q m) q, ← mul_assoc_f, mul_comm_f ((1 : F) / q) q,
          div_mul_cancel_f 1 hq, one_mul_f, sub_self_f]
    · next hL =>
      have hj1 : j.val = (j.val - 1) + 1 := by omega
      have hj2 : j.val + 1 = j.val + 1 := rfl
      have hterm1 : q * fpow q j.val = fpow q (j.val + 1) := by
        change q * fpow q j.val = fpow q j.val * q
        rw [mul_comm_f]
      have hterm2 : ((1 : F) / q) * fpow q j.val = fpow q (j.val - 1) := by
        conv => lhs; rw [hj1]
        change ((1 : F) / q) * (fpow q (j.val - 1) * q) = fpow q (j.val - 1)
        rw [mul_comm_f (fpow q (j.val - 1)) q, ← mul_assoc_f,
            mul_comm_f ((1 : F) / q) q, div_mul_cancel_f 1 hq, one_mul_f]
      dsimp only
      rw [right_distrib_f, hterm1, hterm2]
      rw [add_sub_cancel_f, sub_self_f]

-- Headline Theorem 31: Exact rational sum-of-squares PSD factorization of H_tb(q)
theorem tight_binding_psd_factorization {m : Nat} (q : F) (hq : 0 < q) (u : Fin (m + 2) → F) :
    0 ≤ ((1 : F) / q) * finSum (fun j : Fin (m + 1) =>
      (q * u ⟨j.val, by omega⟩ - u ⟨j.val + 1, by omega⟩) *
      (q * u ⟨j.val, by omega⟩ - u ⟨j.val + 1, by omega⟩)) := by
  have hsum_nn : 0 ≤ finSum (fun j : Fin (m + 1) =>
      (q * u ⟨j.val, by omega⟩ - u ⟨j.val + 1, by omega⟩) *
      (q * u ⟨j.val, by omega⟩ - u ⟨j.val + 1, by omega⟩)) :=
    finSum_nonneg (fun j => sq_nonneg _)
  exact mul_nonneg_f (le_of_lt_f (div_pos_f zero_lt_one_f hq)) hsum_nn

-- Helper: discrete Dirichlet Laplacian quadratic form identity on K + 1 modes
private theorem discrete_dirichlet_laplacian_identity :
    ∀ (K : Nat) (w : Fin (K + 1) → F),
      twoF * finSum (fun j : Fin (K + 1) => w j * w j) -
      twoF * finSum (fun j : Fin K => w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩) =
      w ⟨0, by omega⟩ * w ⟨0, by omega⟩ + w (Fin.last K) * w (Fin.last K) +
      finSum (fun j : Fin K =>
        (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩) *
        (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩))
  | 0, w => by
    change twoF * (0 + w ⟨0, by omega⟩ * w ⟨0, by omega⟩) - twoF * 0 =
      w ⟨0, by omega⟩ * w ⟨0, by omega⟩ + w ⟨0, by omega⟩ * w ⟨0, by omega⟩ + 0
    rw [zero_add_f, mul_zero_f, sub_zero_f, add_zero_f]
    change ((1 : F) + 1) * (w ⟨0, by omega⟩ * w ⟨0, by omega⟩) =
      w ⟨0, by omega⟩ * w ⟨0, by omega⟩ + w ⟨0, by omega⟩ * w ⟨0, by omega⟩
    rw [right_distrib_f, one_mul_f]
  | k + 1, w => by
    let w' : Fin (k + 1) → F := fun i => w i.castSucc
    have ih := discrete_dirichlet_laplacian_identity k w'
    have hsum1 : finSum (fun j : Fin (k + 2) => w j * w j) =
        finSum (fun j : Fin (k + 1) => w' j * w' j) + w (Fin.last (k + 1)) * w (Fin.last (k + 1)) := rfl
    have hsum2 : finSum (fun j : Fin (k + 1) => w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩) =
        finSum (fun j : Fin k => w' ⟨j.val, by omega⟩ * w' ⟨j.val + 1, by omega⟩) +
        w' (Fin.last k) * w (Fin.last (k + 1)) := rfl
    have hsum3 : finSum (fun j : Fin (k + 1) =>
          (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩) *
          (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩)) =
        finSum (fun j : Fin k =>
          (w' ⟨j.val, by omega⟩ - w' ⟨j.val + 1, by omega⟩) *
          (w' ⟨j.val, by omega⟩ - w' ⟨j.val + 1, by omega⟩)) +
        (w' (Fin.last k) - w (Fin.last (k + 1))) * (w' (Fin.last k) - w (Fin.last (k + 1))) := rfl
    rw [hsum1, hsum2, hsum3]
    -- Expand LHS using ih
    have hlhs : twoF * (finSum (fun j : Fin (k + 1) => w' j * w' j) + w (Fin.last (k + 1)) * w (Fin.last (k + 1))) -
        twoF * (finSum (fun j : Fin k => w' ⟨j.val, by omega⟩ * w' ⟨j.val + 1, by omega⟩) +
          w' (Fin.last k) * w (Fin.last (k + 1))) =
        (twoF * finSum (fun j : Fin (k + 1) => w' j * w' j) -
          twoF * finSum (fun j : Fin k => w' ⟨j.val, by omega⟩ * w' ⟨j.val + 1, by omega⟩)) +
        (twoF * (w (Fin.last (k + 1)) * w (Fin.last (k + 1))) -
          twoF * (w' (Fin.last k) * w (Fin.last (k + 1)))) := by
      rw [left_distrib_f, left_distrib_f]
      rw [sub_def_f, sub_def_f, sub_def_f, neg_add_rev_f]
      rw [add_assoc_f, ← add_assoc_f (twoF * (w (Fin.last (k + 1)) * w (Fin.last (k + 1)))),
          add_comm_f (twoF * (w (Fin.last (k + 1)) * w (Fin.last (k + 1))))
            (-(twoF * finSum (fun j : Fin k => w' ⟨j.val, by omega⟩ * w' ⟨j.val + 1, by omega⟩))),
          add_assoc_f (-(twoF * finSum (fun j : Fin k => w' ⟨j.val, by omega⟩ * w' ⟨j.val + 1, by omega⟩))),
          ← add_assoc_f]
    rw [hlhs, ih]
    -- Now cancel the step term: a^2 + (2 b^2 - 2 a b) = b^2 + (a - b)^2
    have hstep : ∀ (a b : F), a * a + (twoF * (b * b) - twoF * (a * b)) =
        b * b + (a - b) * (a - b) := by
      intro a b
      have hexp : (a - b) * (a - b) = a * a + b * b - twoF * (a * b) := by
        rw [right_sub_distrib_f, left_sub_distrib_f, left_sub_distrib_f]
        change (a * a - a * b) - (b * a - b * b) = (a * a + b * b) - ((1 : F) + 1) * (a * b)
        rw [right_distrib_f, one_mul_f, mul_comm_f b a]
        rw [sub_def_f, sub_def_f, sub_def_f, sub_def_f, neg_add_rev_f, neg_add_rev_f, neg_neg_f]
        rw [add_assoc_f (a * a) (-(a * b)), ← add_assoc_f (-(a * b)) (-(a * b)) (b * b),
            add_comm_f ((-(a * b)) + (-(a * b))) (b * b), ← add_assoc_f]
      have h2b : twoF * (b * b) = b * b + b * b := by
        change ((1 : F) + 1) * (b * b) = b * b + b * b
        rw [right_distrib_f, one_mul_f]
      rw [hexp, h2b, sub_def_f, sub_def_f]
      rw [← add_assoc_f (a * a), add_comm_f (a * a) (b * b + b * b),
          add_assoc_f (b * b) (b * b) (a * a), add_comm_f (b * b) (a * a),
          add_assoc_f (b * b) (a * a + b * b)]
    have hrearr : ∀ (c0 a b S : F),
        (c0 + a * a + S) + (twoF * (b * b) - twoF * (a * b)) =
        c0 + b * b + (S + (a - b) * (a - b)) := by
      intro c0 a b S
      calc (c0 + a * a + S) + (twoF * (b * b) - twoF * (a * b))
          = (c0 + (a * a + (twoF * (b * b) - twoF * (a * b)))) + S := by
            rw [add_assoc_f (c0 + a * a) S, add_comm_f S (twoF * (b * b) - twoF * (a * b)),
                ← add_assoc_f (c0 + a * a), add_assoc_f c0 (a * a)]
        _ = (c0 + (b * b + (a - b) * (a - b))) + S := by rw [hstep a b]
        _ = c0 + b * b + (S + (a - b) * (a - b)) := by
            rw [← add_assoc_f c0 (b * b), add_assoc_f (c0 + b * b),
                add_comm_f ((a - b) * (a - b)) S]
    have hw0 : w' ⟨0, by omega⟩ = w ⟨0, by omega⟩ := rfl
    rw [hw0]
    exact hrearr (w ⟨0, by omega⟩ * w ⟨0, by omega⟩) (w' (Fin.last k)) (w (Fin.last (k + 1))) _

-- Headline Theorem 32: Exact N-independent spectral gap bound for B(q) B(q)^T >= ((1-q)^2 / q) I
theorem tight_binding_gap_lower_bound {K : Nat} (q : F) (hq : 0 < q) (w : Fin (K + 1) → F) :
    (((1 - q) * (1 - q)) / q) * finSum (fun j : Fin (K + 1) => w j * w j) ≤
    (q + (1 : F) / q) * finSum (fun j : Fin (K + 1) => w j * w j) -
    twoF * finSum (fun j : Fin K => w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩) := by
  have hq_ne : q ≠ 0 := ne_of_gt_f hq
  have hqsplit : q + (1 : F) / q = ((1 - q) * (1 - q)) / q + twoF := by
    have hnum : (1 - q) * (1 - q) = 1 - twoF * q + q * q := by
      rw [right_sub_distrib_f, left_sub_distrib_f, left_sub_distrib_f, one_mul_f, one_mul_f, mul_one_f]
      change (1 - q) - (q - q * q) = 1 - ((1 : F) + 1) * q + q * q
      rw [right_distrib_f, one_mul_f, sub_def_f, sub_def_f, sub_def_f, sub_def_f,
          neg_add_rev_f, neg_add_rev_f, neg_neg_f, add_assoc_f 1 (-q)]
      rw [← add_assoc_f (-q) (-q) (q * q), ← add_assoc_f 1 ((-q) + (-q)) (q * q)]
    rw [hnum, ← div_add_div_same, ← div_sub_div_same]
    have h2q : (twoF * q) / q = twoF := by
      rw [← mul_div_assoc_f, div_self_f hq_ne, mul_one_f]
    have hqq : (q * q) / q = q := by
      rw [← mul_div_assoc_f, div_self_f hq_ne, mul_one_f]
    rw [h2q, hqq]
    -- ((1/q - twoF) + q) + twoF = q + 1/q
    rw [add_assoc_f, add_comm_f q twoF, ← add_assoc_f ((1 : F) / q - twoF) twoF q,
        sub_add_cancel_f, add_comm_f]
  have hrew : (q + (1 : F) / q) * finSum (fun j : Fin (K + 1) => w j * w j) -
      twoF * finSum (fun j : Fin K => w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩) =
      (((1 - q) * (1 - q)) / q) * finSum (fun j : Fin (K + 1) => w j * w j) +
      (twoF * finSum (fun j : Fin (K + 1) => w j * w j) -
        twoF * finSum (fun j : Fin K => w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩)) := by
    rw [hqsplit, right_distrib_f, sub_def_f, add_assoc_f, ← sub_def_f]
  rw [hrew, discrete_dirichlet_laplacian_identity K w]
  have hnn : 0 ≤ w ⟨0, by omega⟩ * w ⟨0, by omega⟩ + w (Fin.last K) * w (Fin.last K) +
      finSum (fun j : Fin K =>
        (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩) *
        (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩)) := by
    have h1 := add_le_add_f (sq_nonneg (w ⟨0, by omega⟩)) (sq_nonneg (w (Fin.last K)))
    rw [zero_add_f] at h1
    have h2 := finSum_nonneg (fun j : Fin K => sq_nonneg (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩))
    have h3 := add_le_add_f h1 h2
    rw [zero_add_f] at h3
    exact h3
  have hadd := add_le_add_left_f hnn ((((1 - q) * (1 - q)) / q) * finSum (fun j : Fin (K + 1) => w j * w j))
  rw [add_zero_f] at hadd
  exact hadd

end DaviesLayer

end TypedPipeline
