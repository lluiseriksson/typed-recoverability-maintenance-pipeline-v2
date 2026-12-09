/-
  AuditAxioms.lean
  Exhaustive axiom audit of all 45 headline theorems across
  FieldCore, StaticRecovery, DaviesOmegaZero, and MaintenanceAndPipeline.
  Every audited theorem must depend strictly on standard Lean axioms
  within [propext, Classical.choice, Quot.sound] (0 sorryAx, 0 native_decide).
-/

import FieldCore
import StaticRecovery
import DaviesOmegaZero
import MaintenanceAndPipeline

open TypedPipeline

-- FieldCore (1-9)
#print axioms sq_nonneg
#print axioms am_gm_sq
#print axioms finSum_nonneg
#print axioms finSum_mono
#print axioms finSum_scale
#print axioms finSum_sub
#print axioms weighted_sum_sandwich
#print axioms geom_sum_formula
#print axioms geom_tail_ratio_bound

-- StaticRecovery (10-19)
#print axioms schur_complement_preserved
#print axioms block_hs_residual_decomp
#print axioms v1_thm32_counterexample_delta12_zero
#print axioms v1_thm32_counterexample_delta22_nonzero
#print axioms v1_thm32_counterexample_fidelity_strict_lt_one
#print axioms v1_thm32_counterexample_psd_admissible
#print axioms reattachment_exact_iff_both_residuals_zero
#print axioms det_ratio_from_midpoint_eigenvalue
#print axioms gaussian_log_fidelity_upper_bound
#print axioms cmi_markov_data_processing_closure

-- DaviesOmegaZero (20-32)
#print axioms double_commutator_is_lindblad
#print axioms omega0_diagonal_invariance
#print axioms omega0_pinching_commutation
#print axioms omega0_dirichlet_weighted_identity
#print axioms omega0_offdiag_rate_pos_iff
#print axioms omega0_global_gap_pos_iff
#print axioms coherence_loss_two_sided_mvt_sandwich
#print axioms coherence_relative_entropy_two_sided_sandwich
#print axioms non_linearized_rate_inheritance_sandwich
#print axioms qubit_exact_mlsi_lower_bound
#print axioms tight_binding_ground_state_exact
#print axioms tight_binding_psd_factorization
#print axioms tight_binding_gap_lower_bound

-- MaintenanceAndPipeline (33-45)
#print axioms bato_exact_work_identity
#print axioms bato_fresh_battery_lower_bound
#print axioms v1_work_sign_bug_refutation
#print axioms bato_pinching_total_power_lower_bound
#print axioms bato_eps_efficient_extra_power_lower_bound
#print axioms bato_swap_exact_achievability
#print axioms obstruction_v1_thm54_wasteful_baseline
#print axioms obstruction_v1_cor63_lower_not_upper
#print axioms obstruction_4level_dfs_fixed_point_loophole
#print axioms obstruction_incoherent_battery_nogo
#print axioms obstruction_battery_correlation_borrowing
#print axioms typed_pipeline_two_sided_composition
#print axioms end_to_end_collar_power_suppression
