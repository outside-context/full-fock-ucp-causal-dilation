import FullFockCausalDilation.Core

/-!
# RankTwoObstruction — Exact Rank-2 Obstruction Algebra for Theorem B

Pure Lean 4 formalization (zero external dependencies) of the exact rational and `2×2` / `3×3`
matrix identities underlying the Rank-2 Linear-Lift Obstruction at `S = diag(1, 1, -δ)`
(Theorem B, ruling out universal real-linear lifts on all of `Herm(3)` matching both selected
root functions on `C^+`):

1. **Rotated Orthogonal Basis (`rotated_basis_orthogonal`, `rotated_basis_diagonalizes_swap`):**
   On the conserved 2-plane `Q^2`, `u_+ = (1, 1)` and `u_- = (1, -1)` are orthogonal,
   diagonalize the swap matrix `X = [[0, 1], [1, 0]]` with eigenvalues `+1, -1`, and couple
   under `diag(b_1, b_2)` with off-diagonal matrix element `b_1 - b_2`.
2. **Exact Scalar-Resolvent Mismatch (`rank2_resolvent_diff_formula`,
   `rank2_resolvent_mismatch`, `rank2_sharp_at_delta_zero`):**
   For every `δ > 0` and distinct `b_1 ≠ b_2`,
   `1 / ((1 + δ) w - δ b_1) ≠ 1 / ((1 + δ) w - δ b_2)`
   at every `w` where both denominators are nonzero, whereas at `δ = 0` both resolvents
   collapse identically to `1 / w` (exact algebraic boundary at `δ = 0`).
3. **Laurent-Moment Proportionality Obstruction (`rank2_second_moment_mismatch`):**
   Expanding `((1 + δ) w - δ b)^{-1}` at infinity, the `w^{-2}` coefficient `δ b / (1 + δ)^2`
   distinguishes `b_1 ≠ b_2` whenever `δ > 0`, obstructing any real-linear Hermiticity-preserving
   compression matching both spectra simultaneously.

*(The large-`w` spectral-asymptotic rigidity and Schur-complement perturbation argument
completing Theorem B over arbitrary Hilbert spaces is proved analytically in the manuscript.)*
-/

namespace FullFockCausalDilation

/-- Unnormalized rotated basis vectors `u_+ = (1, 1)` and `u_- = (1, -1)` on `Q^2`. -/
def rotPlus : Fin 2 → Rat := fun i => match i.val with | 0 => 1 | _ => 1
def rotMinus : Fin 2 → Rat := fun i => match i.val with | 0 => 1 | _ => -1

/-- Swap matrix `X = [[0, 1], [1, 0]]` on `Q^2`. -/
def swapMat2 : MatQ 2 2 := fun i j => if i = j then 0 else 1

/-- Diagonal matrix `diag(b_1, b_2)` on `Q^2`. -/
def diagMat2 (b₁ b₂ : Rat) : MatQ 2 2 := fun i j =>
  if i = j then (match i.val with | 0 => b₁ | _ => b₂) else 0

/-- **Orthogonality & Norm-Squared of the Rotated Basis `u_±`:**
    `⟨u_+, u_-⟩ = 0` and `⟨u_+, u_+⟩ = ⟨u_-, u_-⟩ = 2`. -/
theorem rotated_basis_orthogonal :
    vecDotQ rotPlus rotMinus = 0 ∧
    vecDotQ rotPlus rotPlus = 2 ∧
    vecDotQ rotMinus rotMinus = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [vecDotQ, finSumQ, rotPlus, rotMinus]; grind
  · simp only [vecDotQ, finSumQ, rotPlus]; grind
  · simp only [vecDotQ, finSumQ, rotMinus]; grind

/-- **Eigenvalue & Off-Diagonal Coupling Identities in the Rotated Basis:**
    1. `X u_+ = u_+` and `X u_- = -u_-` (`u_±` diagonalizes `swapMat2`);
    2. `⟨u_+, diag(b₁, b₂) u_-⟩ = b₁ - b₂` (nonzero iff `b₁ ≠ b₂`). -/
theorem rotated_basis_diagonalizes_swap (b₁ b₂ : Rat) :
    matQVec swapMat2 rotPlus = rotPlus ∧
    matQVec swapMat2 rotMinus = (fun i => -rotMinus i) ∧
    vecDotQ rotPlus (matQVec (diagMat2 b₁ b₂) rotMinus) = b₁ - b₂ := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => simp only [matQVec, finSumQ, swapMat2, rotPlus]; grind
    | 1 => simp only [matQVec, finSumQ, swapMat2, rotPlus]; grind
  · funext i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => simp only [matQVec, finSumQ, swapMat2, rotMinus]; grind
    | 1 => simp only [matQVec, finSumQ, swapMat2, rotMinus]; grind
  · simp only [vecDotQ, matQVec, finSumQ, rotPlus, rotMinus, diagMat2]
    grind

/-- **Exact Scalar-Resolvent Difference Formula (Theorem B):**
    Whenever both denominators `(1 + δ) w - δ b₁` and `(1 + δ) w - δ b₂` are nonzero,
    `((1 + δ) w - δ b₁)⁻¹ - ((1 + δ) w - δ b₂)⁻¹ = δ (b₁ - b₂) / (((1 + δ) w - δ b₁)((1 + δ) w - δ b₂))`. -/
theorem rank2_resolvent_diff_formula (δ w b₁ b₂ : Rat)
    (h1 : (1 + δ) * w - δ * b₁ ≠ 0) (h2 : (1 + δ) * w - δ * b₂ ≠ 0) :
    1 / ((1 + δ) * w - δ * b₁) - 1 / ((1 + δ) * w - δ * b₂) =
    (δ * (b₁ - b₂)) / (((1 + δ) * w - δ * b₁) * ((1 + δ) * w - δ * b₂)) := by
  let d₁ := (1 + δ) * w - δ * b₁
  let d₂ := (1 + δ) * w - δ * b₂
  have hd₁ : d₁ ≠ 0 := h1
  have hd₂ : d₂ ≠ 0 := h2
  have hd₁₂ : d₁ * d₂ ≠ 0 := fun h => by
    have : d₁ = 0 ∨ d₂ = 0 := by
      by_cases h' : d₁ = 0
      · exact Or.inl h'
      · right
        have hinv := congrArg (d₁⁻¹ * ·) h
        have hl : d₁⁻¹ * (d₁ * d₂) = d₂ := by
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel d₁ h', Rat.one_mul]
        rw [hl, Rat.mul_zero] at hinv
        exact hinv
    rcases this with h' | h'
    · exact hd₁ h'
    · exact hd₂ h'
  have hnum : d₂ - d₁ = δ * (b₁ - b₂) := by dsimp only [d₁, d₂]; grind
  have hmul : (1 / d₁ - 1 / d₂) * (d₁ * d₂) = d₂ - d₁ := by
    have h1' : (1 / d₁) * d₁ = 1 := by
      simp only [Rat.div_def, Rat.one_mul]; exact Rat.inv_mul_cancel d₁ hd₁
    have h2' : (1 / d₂) * d₂ = 1 := by
      simp only [Rat.div_def, Rat.one_mul]; exact Rat.inv_mul_cancel d₂ hd₂
    have hexp : (1 / d₁ - 1 / d₂) * (d₁ * d₂) = ((1 / d₁) * d₁) * d₂ - ((1 / d₂) * d₂) * d₁ := by
      grind
    rw [hexp, h1', h2']; grind
  have hdiv : (1 / d₁ - 1 / d₂) = (d₂ - d₁) / (d₁ * d₂) := by
    have hstep := congrArg (· * (d₁ * d₂)⁻¹) hmul
    have hl : (1 / d₁ - 1 / d₂) * (d₁ * d₂) * (d₁ * d₂)⁻¹ = 1 / d₁ - 1 / d₂ := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel (d₁ * d₂) hd₁₂, Rat.mul_one]
    rw [hl] at hstep
    simpa only [Rat.div_def] using hstep
  rw [← hnum]
  exact hdiv

/-- **Rank-2 Scalar-Resolvent Mismatch (`δ > 0, b₁ ≠ b₂`):**
    For EVERY `δ > 0`, `b₁ ≠ b₂`, and every `w` with nonzero denominators,
    `1 / ((1 + δ) w - δ b₁) ≠ 1 / ((1 + δ) w - δ b₂)`. -/
theorem rank2_resolvent_mismatch (δ w b₁ b₂ : Rat)
    (hδ : 0 < δ) (hb : b₁ ≠ b₂)
    (h1 : (1 + δ) * w - δ * b₁ ≠ 0) (h2 : (1 + δ) * w - δ * b₂ ≠ 0) :
    1 / ((1 + δ) * w - δ * b₁) ≠ 1 / ((1 + δ) * w - δ * b₂) := by
  intro heq
  have hdiff := rank2_resolvent_diff_formula δ w b₁ b₂ h1 h2
  rw [heq, Rat.sub_self] at hdiff
  let d₁ := (1 + δ) * w - δ * b₁
  let d₂ := (1 + δ) * w - δ * b₂
  have hnum0 : δ * (b₁ - b₂) = 0 := by
    have hmul := congrArg (· * (d₁ * d₂)) hdiff.symm
    have hd₁₂ : d₁ * d₂ ≠ 0 := fun h => by
      by_cases h' : d₁ = 0
      · exact h1 h'
      · have hinv := congrArg (d₁⁻¹ * ·) h
        have hl : d₁⁻¹ * (d₁ * d₂) = d₂ := by
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel d₁ h', Rat.one_mul]
        rw [hl, Rat.mul_zero] at hinv
        exact h2 hinv
    have hcancel : (δ * (b₁ - b₂)) / (d₁ * d₂) * (d₁ * d₂) = δ * (b₁ - b₂) := by
      simp only [Rat.div_def]
      rw [Rat.mul_assoc, Rat.inv_mul_cancel (d₁ * d₂) hd₁₂, Rat.mul_one]
    rw [hcancel, Rat.zero_mul] at hmul
    exact hmul
  have hδne : δ ≠ 0 := by grind
  have hinv := congrArg (δ⁻¹ * ·) hnum0
  have hl : δ⁻¹ * (δ * (b₁ - b₂)) = b₁ - b₂ := by
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel δ hδne, Rat.one_mul]
  rw [hl, Rat.mul_zero] at hinv
  exact hb (by grind)

/-- **Sharpness at `δ = 0` (Theorem B):**
    At `δ = 0`, both resolvents collapse identically to `1 / w` for all `b₁, b₂`. -/
theorem rank2_sharp_at_delta_zero (w b₁ b₂ : Rat) :
    1 / ((1 + (0 : Rat)) * w - 0 * b₁) = 1 / ((1 + (0 : Rat)) * w - 0 * b₂) := by
  have h1 : (1 + (0 : Rat)) * w - 0 * b₁ = w := by grind
  have h2 : (1 + (0 : Rat)) * w - 0 * b₂ = w := by grind
  rw [h1, h2]

/-- **Exact `O(w^{-2})` Laurent-Moment Mismatch (`δ > 0, b₁ ≠ b₂`):**
    The `w^{-2}` coefficient `δ b / (1 + δ)^2` of `((1 + δ) w - δ b)^{-1}` strictly
    separates `b₁ ≠ b₂` whenever `δ > 0`. -/
theorem rank2_second_moment_mismatch (δ b₁ b₂ : Rat) (hδ : 0 < δ) (hb : b₁ ≠ b₂) :
    (δ * b₁) / ((1 + δ) * (1 + δ)) ≠ (δ * b₂) / ((1 + δ) * (1 + δ)) := by
  intro heq
  have h1δ : (1 + δ) * (1 + δ) ≠ 0 := by
    have hpos : 0 < 1 + δ := by grind
    have hmul := Rat.mul_pos hpos hpos
    grind
  have hmul := congrArg (· * ((1 + δ) * (1 + δ))) heq
  have hcancel : ∀ x : Rat, x / ((1 + δ) * (1 + δ)) * ((1 + δ) * (1 + δ)) = x := fun x => by
    simp only [Rat.div_def]
    rw [Rat.mul_assoc, Rat.inv_mul_cancel _ h1δ, Rat.mul_one]
  rw [hcancel, hcancel] at hmul
  have hδne : δ ≠ 0 := by grind
  have hinv := congrArg (δ⁻¹ * ·) hmul
  have hl1 : δ⁻¹ * (δ * b₁) = b₁ := by rw [← Rat.mul_assoc, Rat.inv_mul_cancel δ hδne, Rat.one_mul]
  have hl2 : δ⁻¹ * (δ * b₂) = b₂ := by rw [← Rat.mul_assoc, Rat.inv_mul_cancel δ hδne, Rat.one_mul]
  rw [hl1, hl2] at hinv
  exact hb hinv

end FullFockCausalDilation
