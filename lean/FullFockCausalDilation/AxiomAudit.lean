import Lean
import FullFockCausalDilation.Core
import FullFockCausalDilation.StinespringDilation
import FullFockCausalDilation.RankTwoObstruction
import FullFockCausalDilation.FockLocalization

/-!
# AxiomAudit — Build-Time Transitive Dependency Gate

Audits every designated headline theorem (26 targets) and every non-internal declaration in
`FullFockCausalDilation.*` via `#print axioms` and compile-time `Lean.collectAxioms`,
confirming strictly standard Lean 4 foundations (`[propext, Classical.choice, Quot.sound]`),
zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom declarations.
-/

-- 1. Core (6 headline theorems)
#print axioms FullFockCausalDilation.QComplex.conj_mul_self
#print axioms FullFockCausalDilation.QComplex.normSq_nonneg
#print axioms FullFockCausalDilation.matQMul_assoc
#print axioms FullFockCausalDilation.matQTrans_mul
#print axioms FullFockCausalDilation.vecDotQ_matQVec_left
#print axioms FullFockCausalDilation.matQVec_mul

-- 2. StinespringDilation — Theorem A supporting algebra (6 headline theorems)
#print axioms FullFockCausalDilation.stinespring_isometry_block
#print axioms FullFockCausalDilation.stinespring_isometry_gram
#print axioms FullFockCausalDilation.stinespring_dilation_delta_relation
#print axioms FullFockCausalDilation.stinespring_unital
#print axioms FullFockCausalDilation.stinespring_symmetric
#print axioms FullFockCausalDilation.fock_damping_normal

-- 3. RankTwoObstruction — Theorem B supporting algebra (6 headline theorems)
#print axioms FullFockCausalDilation.rotated_basis_orthogonal
#print axioms FullFockCausalDilation.rotated_basis_diagonalizes_swap
#print axioms FullFockCausalDilation.rank2_resolvent_diff_formula
#print axioms FullFockCausalDilation.rank2_resolvent_mismatch
#print axioms FullFockCausalDilation.rank2_sharp_at_delta_zero
#print axioms FullFockCausalDilation.rank2_second_moment_mismatch

-- 4. FockLocalization — Theorems C & D supporting algebra (8 headline theorems)
#print axioms FullFockCausalDilation.block_ldu_vacuum_schur
#print axioms FullFockCausalDilation.block_ldu_depth2_exact
#print axioms FullFockCausalDilation.real_k_im_omega_identity
#print axioms FullFockCausalDilation.real_k_im_omega_threshold_iff
#print axioms FullFockCausalDilation.complex_k_tube_implies_localized
#print axioms FullFockCausalDilation.analytic_h_gt_2_separation
#print axioms FullFockCausalDilation.analytic_h_gt_2_critical_root
#print axioms FullFockCausalDilation.tube_exit_necessity_ratio

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    `FullFockCausalDilation.QComplex.conj_mul_self,
    `FullFockCausalDilation.QComplex.normSq_nonneg,
    `FullFockCausalDilation.matQMul_assoc,
    `FullFockCausalDilation.matQTrans_mul,
    `FullFockCausalDilation.vecDotQ_matQVec_left,
    `FullFockCausalDilation.matQVec_mul,
    `FullFockCausalDilation.stinespring_isometry_block,
    `FullFockCausalDilation.stinespring_isometry_gram,
    `FullFockCausalDilation.stinespring_dilation_delta_relation,
    `FullFockCausalDilation.stinespring_unital,
    `FullFockCausalDilation.stinespring_symmetric,
    `FullFockCausalDilation.fock_damping_normal,
    `FullFockCausalDilation.rotated_basis_orthogonal,
    `FullFockCausalDilation.rotated_basis_diagonalizes_swap,
    `FullFockCausalDilation.rank2_resolvent_diff_formula,
    `FullFockCausalDilation.rank2_resolvent_mismatch,
    `FullFockCausalDilation.rank2_sharp_at_delta_zero,
    `FullFockCausalDilation.rank2_second_moment_mismatch,
    `FullFockCausalDilation.block_ldu_vacuum_schur,
    `FullFockCausalDilation.block_ldu_depth2_exact,
    `FullFockCausalDilation.real_k_im_omega_identity,
    `FullFockCausalDilation.real_k_im_omega_threshold_iff,
    `FullFockCausalDilation.complex_k_tube_implies_localized,
    `FullFockCausalDilation.analytic_h_gt_2_separation,
    `FullFockCausalDilation.analytic_h_gt_2_critical_root,
    `FullFockCausalDilation.tube_exit_necessity_ratio
  ]
  for n in targets do
    if !(env.contains n) then
      throwError s!"MISSING AUDIT TARGET {n}!"
    let axs := (← Lean.collectAxioms n).toList
    for ax in axs do
      if !(allowed.contains ax) then
        throwError s!"FORBIDDEN DEPENDENCY {ax} in audited theorem {n}!"
  let mut count := 0
  for (n, _) in env.constants.map₁.toList do
    if n.getRoot == `FullFockCausalDilation && !n.isInternal then
      count := count + 1
      let axs := (← Lean.collectAxioms n).toList
      for ax in axs do
        if !(allowed.contains ax) then
          throwError s!"FORBIDDEN DEPENDENCY {ax} in declaration {n}!"
  if count != 173 then
    throwError s!"EXPECTED 173 non-internal FullFockCausalDilation declarations, found {count}!"
  IO.println s!"[AUDIT GATE PASSED] {targets.length} headline theorems + ALL {count} non-internal FullFockCausalDilation.* declarations verified strictly within [propext, Classical.choice, Quot.sound]."
