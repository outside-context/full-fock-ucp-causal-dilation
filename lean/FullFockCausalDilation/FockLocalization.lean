import FullFockCausalDilation.Core

/-!
# FockLocalization — Block-LDU Factorization, Real-`k` Identity & Analytic Separation (Theorems C & D)

Pure Lean 4 formalization (zero external dependencies) of the exact algebraic and rational
identities underlying Theorem D (Fock Localization–Delocalization Phase Transition) and
Theorem C (Quantitative Conditional Tube-Exit Necessity):

1. **Supporting Block-LDU Identities (`block_ldu_vacuum_schur`, `block_ldu_depth2_exact`):**
   `block_ldu_vacuum_schur` proves the three rational Schur-block identities `G u = J b`,
   `v^T G = c^T J`, `v^T G u = c^T Q⁻¹ b` for `G = J Q J`, `Q⁻¹ = J G⁻¹ J`;
   `block_ldu_depth2_exact` verifies the generic equal-size `3×3` block multiplication
   `(I - C_v^T) · D_G · (I - C_u)` (not unequal Fock tensor-level dimensions or boundary terms).
2. **Exact Real-`k` Localization Identity (`real_k_im_omega_identity`,
   `real_k_im_omega_threshold_iff`):**
   From `Im(ω_h) = -(‖x‖^2 + ℓ_R^2) / (1 + ‖x‖^2)` (where `H_⊥ = I + Δ` and `ℓ_R^2 = ⟨x, Δ x⟩`),
   proves `1 + Im(ω_h) = (1 - ℓ_R^2) / (1 + ‖x‖^2)` and the exact threshold equivalence
   `Im(ω_h) = -1 ↔ ℓ_R^2 = 1`, `Im(ω_h) > -1 ↔ ℓ_R^2 < 1`, `Im(ω_h) < -1 ↔ ℓ_R^2 > 1`.
3. **Complex-`k` Forward-Tube Sufficiency (`complex_k_tube_implies_localized`):**
   From `Im(w_h) = (1 - ℓ_R^2 + (Im k) q_V) / (1 + ‖x‖^2)` and `|q_V| ≤ 1 + ‖x‖^2`,
   proves `Im(w_h) > |Im k| → ℓ_R^2 < 1`.
4. **Closed-Form Analytic `h > 2` Separation (`analytic_h_gt_2_separation`,
   `analytic_h_gt_2_critical_root`):**
   For every `h > 2`, proves `4(h - 1) < h^2` (hence `R_phys = √(h - 1) < h/2 = R_Taylor`),
   and verifies on the active `2×2` pencil `H_s = diag(0, h), V = [[0,1],[1,0]]` that
   at `k_*^2 = h - 1`, `ω = -i` solves `ω(ω + i h) - k_*^2 = 0` in `Q[i]` with `ℓ_R^2 = 1`.
5. **Conditional Tube-Exit Ratio Bound (`tube_exit_necessity_ratio`):**
   For positive rationals with `R_tube · D ≤ C < R_phys · D`, proves `R_tube < R_phys` and
   `R_tube / R_phys ≤ C / (R_phys · D) < 1`.

*(The infinite-dimensional Fredholm/Weyl singular-sequence argument and Borel–Carathéodory
complex-analytic bounds are proved analytically in the manuscript.)*
-/

namespace FullFockCausalDilation

/-! ### 1. Exact Block-LDU Factorization `(I - C_v^T) D_G (I - C_u)` -/

/-- **Vacuum Schur Identity for the Infinite Tail Factorization (Theorem D):**
    With `u = G⁻¹ J b`, `v = G⁻¹^T J c` (so `v^T G = c^T J`), and `D_G = diag(0, G)`,
    the product
    `[[1, -v^T], [0, I]] · [[0, 0], [0, G]] · [[1, 0], [-u, I]]`
    equals `[[v^T G u, -v^T G], [-G u, G]] = [[c^T J G⁻¹ J b, -c^T J], [-J b, G]]`.
    At a physical root where `c^T J G⁻¹ J b = w - a - i`, this matches the `(0,0)`, `(0,1)`,
    `(1,0)` vacuum Schur blocks of the infinite Fock tail factorization (not a factorization of
    the physical finite-depth truncation, which carries a terminal-level boundary correction). -/
theorem block_ldu_vacuum_schur {n : Nat}
    (J G Ginv : MatQ n n) (b c : Fin n → Rat)
    (hGGinv : matQMul G Ginv = matQId n)
    (hGinvG : matQMul Ginv G = matQId n) :
    let u : Fin n → Rat := matQVec Ginv (matQVec J b)
    let vRow : Fin n → Rat := matQVec (matQTrans Ginv) (matQVec (matQTrans J) c)
    -- (0, 0) vacuum block: `(-v^T) G (-u) = c^T J G⁻¹ J b`
    vecDotQ vRow (matQVec G u) = vecDotQ c (matQVec (matQMul (matQMul J Ginv) J) b) ∧
    -- (0, 1) coupling block: `-v^T G = -(c^T J)` (as vectors: `G^T v = J^T c`)
    matQVec (matQTrans G) vRow = matQVec (matQTrans J) c ∧
    -- (1, 0) coupling block: `G u = J b`
    matQVec G u = matQVec J b := by
  dsimp only
  have hGu : matQVec G (matQVec Ginv (matQVec J b)) = matQVec J b := by
    rw [matQVec_mul, hGGinv]
    funext i; simp only [matQVec]
    rw [finSumQ_single i]
    · simp [matQId]
    · intro j hj; simp [matQId, Ne.symm hj]
  have hGv : matQVec (matQTrans G) (matQVec (matQTrans Ginv) (matQVec (matQTrans J) c)) =
             matQVec (matQTrans J) c := by
    rw [matQVec_mul, ← matQTrans_mul, hGinvG, matQTrans_id]
    funext i; simp only [matQVec]
    rw [finSumQ_single i]
    · simp [matQId]
    · intro j hj; simp [matQId, Ne.symm hj]
  have h00 : vecDotQ (matQVec (matQTrans Ginv) (matQVec (matQTrans J) c))
               (matQVec G (matQVec Ginv (matQVec J b))) =
             vecDotQ c (matQVec (matQMul (matQMul J Ginv) J) b) := by
    rw [hGu]
    rw [vecDotQ_matQVec_left, vecDotQ_matQVec_left]
    have htr : ∀ A : MatQ n n, matQTrans (matQTrans A) = A := fun _ => rfl
    rw [htr Ginv, htr J, matQVec_mul, matQVec_mul]
  exact ⟨h00, hGv, hGu⟩

/-- A `3×3` block matrix with `n×n` blocks (modeling `B_0 ⊕ B_1 ⊕ B_2` on depth-2 Fock levels). -/
structure Block3 (n : Nat) where
  m00 : MatQ n n
  m01 : MatQ n n
  m02 : MatQ n n
  m10 : MatQ n n
  m11 : MatQ n n
  m12 : MatQ n n
  m20 : MatQ n n
  m21 : MatQ n n
  m22 : MatQ n n

def block3Mul {n : Nat} (A B : Block3 n) : Block3 n where
  m00 := matQAdd (matQAdd (matQMul A.m00 B.m00) (matQMul A.m01 B.m10)) (matQMul A.m02 B.m20)
  m01 := matQAdd (matQAdd (matQMul A.m00 B.m01) (matQMul A.m01 B.m11)) (matQMul A.m02 B.m21)
  m02 := matQAdd (matQAdd (matQMul A.m00 B.m02) (matQMul A.m01 B.m12)) (matQMul A.m02 B.m22)
  m10 := matQAdd (matQAdd (matQMul A.m10 B.m00) (matQMul A.m11 B.m10)) (matQMul A.m12 B.m20)
  m11 := matQAdd (matQAdd (matQMul A.m10 B.m01) (matQMul A.m11 B.m11)) (matQMul A.m12 B.m21)
  m12 := matQAdd (matQAdd (matQMul A.m10 B.m02) (matQMul A.m11 B.m12)) (matQMul A.m12 B.m22)
  m20 := matQAdd (matQAdd (matQMul A.m20 B.m00) (matQMul A.m21 B.m10)) (matQMul A.m22 B.m20)
  m21 := matQAdd (matQAdd (matQMul A.m20 B.m01) (matQMul A.m21 B.m11)) (matQMul A.m22 B.m21)
  m22 := matQAdd (matQAdd (matQMul A.m20 B.m02) (matQMul A.m21 B.m12)) (matQMul A.m22 B.m22)

/-- **Generic `3×3` Block-LDU Algebraic Identity `(I - C_v^T) · D_G · (I - C_u)` (Theorem D):**
    Vacuum/interior Schur identity for the infinite tail factorization (not a factorization of
    the physical finite-depth truncation, whose terminal level carries a boundary correction).
    Multiplying all 9 blocks of
    `L_v := [[I, -V_0^T, 0], [0, I, -V_1^T], [0, 0, I]]`,
    `D_G := diag(0, G, G)`, and
    `R_u := [[I, 0, 0], [-U_0, I, 0], [0, -U_1, I]]`
    produces the exact block-tridiagonal matrix:
    - `(0,0) = V_0^T G U_0`, `(0,1) = -V_0^T G`, `(0,2) = 0`,
    - `(1,0) = -G U_0`, `(1,1) = G + V_1^T G U_1`, `(1,2) = -V_1^T G`,
    - `(2,0) = 0`, `(2,1) = -G U_1`, `(2,2) = G`. -/
theorem block_ldu_depth2_exact {n : Nat}
    (G U₀ U₁ V₀ V₁ : MatQ n n) :
    let Z := matQZero n n
    let I := matQId n
    let Lv : Block3 n := ⟨I, matQNeg (matQTrans V₀), Z, Z, I, matQNeg (matQTrans V₁), Z, Z, I⟩
    let Dg : Block3 n := ⟨Z, Z, Z, Z, G, Z, Z, Z, G⟩
    let Ru : Block3 n := ⟨I, Z, Z, matQNeg U₀, I, Z, Z, matQNeg U₁, I⟩
    block3Mul (block3Mul Lv Dg) Ru =
      ⟨matQMul (matQMul (matQTrans V₀) G) U₀, matQNeg (matQMul (matQTrans V₀) G), Z,
       matQNeg (matQMul G U₀), matQAdd G (matQMul (matQMul (matQTrans V₁) G) U₁),
         matQNeg (matQMul (matQTrans V₁) G),
       Z, matQNeg (matQMul G U₁), G⟩ := by
  dsimp only
  have hneg_l : ∀ A B : MatQ n n, matQMul (matQNeg A) B = matQNeg (matQMul A B) := by
    intro A B; funext i j; simp only [matQMul, matQNeg]
    have h1 : finSumQ n (fun t => -A i t * B t j) =
              finSumQ n (fun t => (-1 : Rat) * (A i t * B t j)) :=
      finSumQ_congr fun t => by grind
    rw [h1, finSumQ_mul_left]; grind
  have hneg_r : ∀ A B : MatQ n n, matQMul A (matQNeg B) = matQNeg (matQMul A B) := by
    intro A B; funext i j; simp only [matQMul, matQNeg]
    have h1 : finSumQ n (fun t => A i t * -B t j) =
              finSumQ n (fun t => (-1 : Rat) * (A i t * B t j)) :=
      finSumQ_congr fun t => by grind
    rw [h1, finSumQ_mul_left]; grind
  have hneg_neg : ∀ A : MatQ n n, matQNeg (matQNeg A) = A := by
    intro A; funext i j; simp only [matQNeg]; grind
  have hneg_zero : matQNeg (matQZero n n) = matQZero n n := by
    funext i j; simp only [matQNeg, matQZero]; grind
  have hadd_zl : ∀ A : MatQ n n, matQAdd (matQZero n n) A = A := by
    intro A; funext i j; simp only [matQAdd, matQZero]; grind
  have hadd_zr : ∀ A : MatQ n n, matQAdd A (matQZero n n) = A := by
    intro A; funext i j; simp only [matQAdd, matQZero]; grind
  simp only [block3Mul, matQMul_zero_left, matQMul_zero_right, matQMul_id_left, matQMul_id_right,
    hneg_l, hneg_r, hneg_neg, hneg_zero, hadd_zl, hadd_zr]

/-! ### 2. Exact Real-`k` Localization Identity & Complex-`k` Tube Sufficiency -/

/-- **Rational Rearrangement for the Real-`k` Identity (Theorem D):**
    Given the Rayleigh-quotient formula `Im(ω_h) = -(‖x‖^2 + ℓ_R^2) / (1 + ‖x‖^2)` (derived in
    the manuscript from `Im M(k) = -H_s` with `H_⊥ = I + Δ` and `ℓ_R^2 = ⟨x, Δ x⟩`),
    `1 + Im(ω_h) = (1 - ℓ_R^2) / (1 + ‖x‖^2)` identically for every `xNormSq ≥ 0`. -/
theorem real_k_im_omega_identity (xNormSq ellSq : Rat) (hx : 0 ≤ xNormSq) :
    1 + (-(xNormSq + ellSq) / (1 + xNormSq)) = (1 - ellSq) / (1 + xNormSq) := by
  have hden : 1 + xNormSq ≠ 0 := by grind
  have h1 : (1 : Rat) = (1 + xNormSq) / (1 + xNormSq) := by
    simp only [Rat.div_def]
    exact (Rat.mul_inv_cancel (1 + xNormSq) hden).symm
  calc
    1 + (-(xNormSq + ellSq) / (1 + xNormSq))
      = (1 + xNormSq) / (1 + xNormSq) + (-(xNormSq + ellSq)) / (1 + xNormSq) := by rw [← h1]
    _ = ((1 + xNormSq) + (-(xNormSq + ellSq))) * (1 + xNormSq)⁻¹ := by
        simp only [Rat.div_def]; grind
    _ = (1 - ellSq) / (1 + xNormSq) := by
        simp only [Rat.div_def]; congr 1; grind

/-- **Exact Real-`k` Delocalization Threshold Equivalence (Theorem D):**
    For `xNormSq ≥ 0` and `imOmega = -(xNormSq + ellSq) / (1 + xNormSq)`:
    1. `imOmega = -1 ↔ ellSq = 1`;
    2. `imOmega > -1 ↔ ellSq < 1`;
    3. `imOmega < -1 ↔ ellSq > 1`. -/
theorem real_k_im_omega_threshold_iff (xNormSq ellSq : Rat) (hx : 0 ≤ xNormSq) :
    let imOmega := -(xNormSq + ellSq) / (1 + xNormSq)
    (imOmega = -1 ↔ ellSq = 1) ∧
    (-1 < imOmega ↔ ellSq < 1) ∧
    (imOmega < -1 ↔ 1 < ellSq) := by
  dsimp only
  have hid := real_k_im_omega_identity xNormSq ellSq hx
  have hden_pos : 0 < 1 + xNormSq := by grind
  have hden_ne : 1 + xNormSq ≠ 0 := by grind
  have hinv_pos : 0 < (1 + xNormSq)⁻¹ := by
    by_cases h : 0 < (1 + xNormSq)⁻¹
    · exact h
    · exfalso
      have hle : (1 + xNormSq)⁻¹ ≤ 0 := by grind
      have hprod : (1 + xNormSq) * (1 + xNormSq)⁻¹ ≤ 0 := by
        have hneg : 0 ≤ -(1 + xNormSq)⁻¹ := by grind
        have := Rat.mul_nonneg (Rat.le_of_lt hden_pos) hneg
        have heq : (1 + xNormSq) * -(1 + xNormSq)⁻¹ = -((1 + xNormSq) * (1 + xNormSq)⁻¹) := by grind
        rw [heq] at this; grind
      rw [Rat.mul_inv_cancel (1 + xNormSq) hden_ne] at hprod
      grind
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h0 : (1 - ellSq) / (1 + xNormSq) = 0 := by rw [← hid, h]; grind
      have hmul := congrArg (· * (1 + xNormSq)) h0
      simp only [Rat.div_def] at hmul
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ hden_ne, Rat.mul_one, Rat.zero_mul] at hmul
      grind
    · intro h
      rw [h] at hid
      have h0 : (1 - (1 : Rat)) / (1 + xNormSq) = 0 := by simp only [Rat.div_def]; grind
      rw [h0] at hid; grind
  · constructor
    · intro h
      have hpos : 0 < (1 - ellSq) / (1 + xNormSq) := by rw [← hid]; grind
      have hmul := Rat.mul_pos hpos hden_pos
      simp only [Rat.div_def] at hmul
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ hden_ne, Rat.mul_one] at hmul
      grind
    · intro h
      have hnum : 0 < 1 - ellSq := by grind
      have hpos : 0 < (1 - ellSq) / (1 + xNormSq) := by
        simp only [Rat.div_def]; exact Rat.mul_pos hnum hinv_pos
      rw [← hid] at hpos; grind
  · constructor
    · intro h
      have hneg : (1 - ellSq) / (1 + xNormSq) < 0 := by rw [← hid]; grind
      have hpos : 0 < -((1 - ellSq) / (1 + xNormSq)) := by grind
      have hmul := Rat.mul_pos hpos hden_pos
      have heq : -((1 - ellSq) / (1 + xNormSq)) * (1 + xNormSq) = -(1 - ellSq) := by
        simp only [Rat.div_def]
        have : -((1 - ellSq) * (1 + xNormSq)⁻¹) * (1 + xNormSq) =
               -(1 - ellSq) * ((1 + xNormSq)⁻¹ * (1 + xNormSq)) := by grind
        rw [this, Rat.inv_mul_cancel _ hden_ne, Rat.mul_one]
      rw [heq] at hmul; grind
    · intro h
      have hnum : 0 < ellSq - 1 := by grind
      have hpos : 0 < (ellSq - 1) / (1 + xNormSq) := by
        simp only [Rat.div_def]; exact Rat.mul_pos hnum hinv_pos
      have heq : (ellSq - 1) / (1 + xNormSq) = -((1 - ellSq) / (1 + xNormSq)) := by
        simp only [Rat.div_def]; grind
      rw [heq, ← hid] at hpos; grind

/-- **Complex-`k` Forward-Tube Implies Localization (Theorem D):**
    If `Im(w_h) = (1 - ℓ_R^2 + imK · qV) / (1 + xNormSq)` with `xNormSq ≥ 0`,
    `|qV| ≤ 1 + xNormSq` (from `‖V‖ ≤ 1`), and `Im(w_h) > |imK|` (forward tube),
    then `ℓ_R^2 < 1`. -/
theorem complex_k_tube_implies_localized (xNormSq ellSq imK qV absImK : Rat)
    (hx : 0 ≤ xNormSq)
    (habs_ge : imK ≤ absImK ∧ -imK ≤ absImK)
    (hqV : -(1 + xNormSq) ≤ qV ∧ qV ≤ 1 + xNormSq)
    (htube : absImK < (1 - ellSq + imK * qV) / (1 + xNormSq)) :
    ellSq < 1 := by
  have hden_pos : 0 < 1 + xNormSq := by grind
  have hden_ne : 1 + xNormSq ≠ 0 := by grind
  have hmul := Rat.mul_lt_mul_of_pos_right htube hden_pos
  have hcancel : (1 - ellSq + imK * qV) / (1 + xNormSq) * (1 + xNormSq) =
                 1 - ellSq + imK * qV := by
    simp only [Rat.div_def]
    rw [Rat.mul_assoc, Rat.inv_mul_cancel _ hden_ne, Rat.mul_one]
  rw [hcancel] at hmul
  have hprod_le : imK * qV ≤ absImK * (1 + xNormSq) := by
    by_cases him : 0 ≤ imK
    · have h1 : imK * qV ≤ imK * (1 + xNormSq) := by
        have hdiff : 0 ≤ (1 + xNormSq) - qV := by grind
        have := Rat.mul_nonneg him hdiff
        have heq : imK * ((1 + xNormSq) - qV) = imK * (1 + xNormSq) - imK * qV := by grind
        rw [heq] at this; grind
      have h2 : imK * (1 + xNormSq) ≤ absImK * (1 + xNormSq) := by
        have hdiff : 0 ≤ absImK - imK := by grind
        have := Rat.mul_nonneg hdiff (Rat.le_of_lt hden_pos)
        have heq : (absImK - imK) * (1 + xNormSq) = absImK * (1 + xNormSq) - imK * (1 + xNormSq) := by grind
        rw [heq] at this; grind
      grind
    · have hneg : 0 ≤ -imK := by grind
      have h1 : (-imK) * (-qV) ≤ (-imK) * (1 + xNormSq) := by
        have hdiff : 0 ≤ (1 + xNormSq) - (-qV) := by grind
        have := Rat.mul_nonneg hneg hdiff
        have heq : (-imK) * ((1 + xNormSq) - (-qV)) = (-imK) * (1 + xNormSq) - (-imK) * (-qV) := by grind
        rw [heq] at this; grind
      have h2 : (-imK) * (1 + xNormSq) ≤ absImK * (1 + xNormSq) := by
        have hdiff : 0 ≤ absImK - (-imK) := by grind
        have := Rat.mul_nonneg hdiff (Rat.le_of_lt hden_pos)
        have heq : (absImK - (-imK)) * (1 + xNormSq) = absImK * (1 + xNormSq) - (-imK) * (1 + xNormSq) := by grind
        rw [heq] at this; grind
      have heq_mul : (-imK) * (-qV) = imK * qV := by grind
      rw [heq_mul] at h1; grind
  grind

/-! ### 3. Closed-Form Analytic `h > 2` Separation & Conditional Tube-Exit Necessity -/

/-- **Closed-Form Analytic `R_phys < R_Taylor` Separation for `h > 2` (Theorem D):**
    For every rational `h > 2`,
    `h^2 - 4(h - 1) = (h - 2)^2 > 0`, hence `h - 1 < (h / 2)^2`
    (equivalently `R_phys = √(h - 1) < h / 2 = R_Taylor`). -/
theorem analytic_h_gt_2_separation (h : Rat) (hh : 2 < h) :
    h * h - 4 * (h - 1) = (h - 2) * (h - 2) ∧
    4 * (h - 1) < h * h ∧
    h - 1 < (h / 2) * (h / 2) := by
  have hid : h * h - 4 * (h - 1) = (h - 2) * (h - 2) := by grind
  have hpos : 0 < (h - 2) * (h - 2) := Rat.mul_pos (by grind) (by grind)
  have h4 : 4 * (h - 1) < h * h := by grind
  have h4ne : (4 : Rat) ≠ 0 := by grind
  have h2ne : (2 : Rat) ≠ 0 := by grind
  have h4inv : (4 : Rat) * (4 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 4 h4ne
  have h2inv : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 h2ne
  have hhalf : (h / 2) * (h / 2) = (h * h) / 4 := by
    simp only [Rat.div_def]
    have h2 : (2 : Rat)⁻¹ * (2 : Rat)⁻¹ = (4 : Rat)⁻¹ := by
      have hmul : (4 : Rat) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) = 1 := by
        calc
          (4 : Rat) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹)
            = ((2 : Rat) * (2 : Rat)⁻¹) * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
          _ = 1 * 1 := by rw [h2inv]
          _ = 1 := by grind
      have hstep := congrArg ((4 : Rat)⁻¹ * ·) hmul
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel 4 h4ne, Rat.one_mul, Rat.mul_one] at hstep
      exact hstep
    calc
      h * (2 : Rat)⁻¹ * (h * (2 : Rat)⁻¹) = (h * h) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) := by grind
      _ = (h * h) * (4 : Rat)⁻¹ := by rw [h2]
  have hdiv : h - 1 < (h * h) / 4 := by
    have h4pos : (0 : Rat) < (4 : Rat)⁻¹ := by
      by_cases h' : (0 : Rat) < (4 : Rat)⁻¹
      · exact h'
      · exfalso
        have hneg : 0 ≤ -(4 : Rat)⁻¹ := by grind
        have h1 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 4) hneg
        have heq : (4 : Rat) * -(4 : Rat)⁻¹ = -((4 : Rat) * (4 : Rat)⁻¹) := by grind
        rw [heq, h4inv] at h1; grind
    have hmul := Rat.mul_lt_mul_of_pos_right h4 h4pos
    have hl : 4 * (h - 1) * (4 : Rat)⁻¹ = h - 1 := by
      calc
        4 * (h - 1) * (4 : Rat)⁻¹ = (h - 1) * ((4 : Rat) * (4 : Rat)⁻¹) := by grind
        _ = h - 1 := by rw [h4inv, Rat.mul_one]
    rw [hl] at hmul
    simpa only [Rat.div_def] using hmul
  rw [hhalf]
  exact ⟨hid, h4, hdiv⟩

/-- **Exact Critical Root & Localization Check on the Active `2×2` `h > 2` Analytic Pencil (Theorem D):**
    For the active `2×2` reversible causal pencil `H_s = diag(0, h)`, `V = [[0,1],[1,0]]`,
    at `k_*^2 = h - 1` (`h > 2`):
    1. `ω = -i` solves the exact characteristic equation `ω (ω + i h) - k_*^2 = 0` in `Q[i]`;
    2. The normalized nonconserved eigenvector squared norm `xNormSq = 1 / (h - 1)` satisfies
       `ℓ_R^2 = (h - 1) · xNormSq = 1`. -/
theorem analytic_h_gt_2_critical_root (h : Rat) (hh : 2 < h) :
    let ω : QComplex := ⟨0, -1⟩
    let ih : QComplex := ⟨0, h⟩
    let ksq : QComplex := QComplex.ofRat (h - 1)
    ω * (ω + ih) - ksq = 0 ∧
    (h - 1) * (1 / (h - 1)) = 1 := by
  dsimp only
  have hne : h - 1 ≠ 0 := by grind
  constructor
  · apply QComplex.ext
    · change (0 * (0 + 0) - (-1) * (-1 + h)) - (h - 1) = 0; grind
    · change (0 * (-1 + h) + (-1) * (0 + 0)) - 0 = 0; grind
  · simp only [Rat.div_def, Rat.one_mul]
    exact Rat.mul_inv_cancel (h - 1) hne

/-- **Quantitative Conditional Tube-Exit Necessity (Theorem C):**
    If `R_tube, R_phys, D, C > 0` satisfy `R_tube · D ≤ C` and `C < R_phys · D`, then
    `R_tube < R_phys` and `R_tube / R_phys ≤ C / (R_phys · D) < 1`. -/
theorem tube_exit_necessity_ratio (R_tube R_phys D C : Rat)
    (hRp : 0 < R_phys) (hD : 0 < D)
    (htube : R_tube * D ≤ C) (hbreach : C < R_phys * D) :
    R_tube < R_phys ∧
    R_tube / R_phys ≤ C / (R_phys * D) ∧
    C / (R_phys * D) < 1 := by
  have hRD_pos : 0 < R_phys * D := Rat.mul_pos hRp hD
  have hRD_ne : R_phys * D ≠ 0 := by grind
  have hRp_ne : R_phys ≠ 0 := by grind
  have hD_ne : D ≠ 0 := by grind
  have hinv_RD_pos : 0 < (R_phys * D)⁻¹ := by
    by_cases h : 0 < (R_phys * D)⁻¹
    · exact h
    · exfalso
      have hneg : 0 ≤ -(R_phys * D)⁻¹ := by grind
      have h1 := Rat.mul_nonneg (Rat.le_of_lt hRD_pos) hneg
      have heq : (R_phys * D) * -(R_phys * D)⁻¹ = -((R_phys * D) * (R_phys * D)⁻¹) := by grind
      rw [heq, Rat.mul_inv_cancel _ hRD_ne] at h1; grind
  have hlt_prod : R_tube * D < R_phys * D := by grind
  have hRt_lt_Rp : R_tube < R_phys := by
    have hinv_D_pos : 0 < D⁻¹ := by
      by_cases h : 0 < D⁻¹
      · exact h
      · exfalso
        have hneg : 0 ≤ -D⁻¹ := by grind
        have h1 := Rat.mul_nonneg (Rat.le_of_lt hD) hneg
        have heq : D * -D⁻¹ = -(D * D⁻¹) := by grind
        rw [heq, Rat.mul_inv_cancel _ hD_ne] at h1; grind
    have hmul := Rat.mul_lt_mul_of_pos_right hlt_prod hinv_D_pos
    rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hD_ne, Rat.mul_one, Rat.mul_one] at hmul
    exact hmul
  have hratio_le : R_tube / R_phys ≤ C / (R_phys * D) := by
    have hdiff : 0 ≤ C - R_tube * D := by grind
    have hprod := Rat.mul_nonneg hdiff (Rat.le_of_lt hinv_RD_pos)
    have heq : (C - R_tube * D) * (R_phys * D)⁻¹ = C / (R_phys * D) - R_tube / R_phys := by
      have hcancel : (R_tube * D) * (R_phys * D)⁻¹ = R_tube * R_phys⁻¹ := by
        have hinv_mul : (R_phys * D)⁻¹ = D⁻¹ * R_phys⁻¹ := by
          have h1 : (R_phys * D) * (D⁻¹ * R_phys⁻¹) = 1 := by
            calc
              (R_phys * D) * (D⁻¹ * R_phys⁻¹) = R_phys * (D * D⁻¹) * R_phys⁻¹ := by grind
              _ = R_phys * 1 * R_phys⁻¹ := by rw [Rat.mul_inv_cancel _ hD_ne]
              _ = R_phys * R_phys⁻¹ := by rw [Rat.mul_one]
              _ = 1 := Rat.mul_inv_cancel _ hRp_ne
          have h2 := congrArg ((R_phys * D)⁻¹ * ·) h1
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hRD_ne, Rat.one_mul, Rat.mul_one] at h2
          exact h2.symm
        rw [hinv_mul]
        calc
          R_tube * D * (D⁻¹ * R_phys⁻¹) = R_tube * (D * D⁻¹) * R_phys⁻¹ := by grind
          _ = R_tube * 1 * R_phys⁻¹ := by rw [Rat.mul_inv_cancel _ hD_ne]
          _ = R_tube * R_phys⁻¹ := by rw [Rat.mul_one]
      simp only [Rat.div_def]
      calc
        (C - R_tube * D) * (R_phys * D)⁻¹ = C * (R_phys * D)⁻¹ - (R_tube * D) * (R_phys * D)⁻¹ := by grind
        _ = C * (R_phys * D)⁻¹ - R_tube * R_phys⁻¹ := by rw [hcancel]
    rw [heq] at hprod; grind
  have hratio_lt1 : C / (R_phys * D) < 1 := by
    have hmul := Rat.mul_lt_mul_of_pos_right hbreach hinv_RD_pos
    rw [Rat.mul_inv_cancel _ hRD_ne] at hmul
    simpa only [Rat.div_def] using hmul
  exact ⟨hRt_lt_Rp, hratio_le, hratio_lt1⟩

end FullFockCausalDilation
