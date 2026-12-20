import FullFockCausalDilation.Core

/-!
# StinespringDilation — Finite-Dimensional Algebraic Identities for Theorem A

Pure Lean 4 formalization (zero external dependencies) of the finite-dimensional matrix and
inner-product identities underlying the Rank-1 Full-Fock UCP Selected-Root Dilation (Theorem A):

1. **Stinespring Isometry & `J^2 + L^2 = I` Block Identities (`stinespring_isometry_block`,
   `stinespring_isometry_gram`, `stinespring_dilation_delta_relation`):**
   For any dimension `n` and symmetric `J, L : MatQ n n` with `J^2 + L^2 = I`, the Fock
   Stinespring map `W(ξ ⊗ x) = (ξ ⊗ L x) ⊗ e_0 + ξ ⊗ J x` is isometric on every tensor level
   (`⟨L x, L y⟩ + ⟨J x, J y⟩ = ⟨x, y⟩`).
2. **Depth-1 Stinespring Compression (`stinespring_unital`, `stinespring_symmetric`):**
   Unitality `Φ_1(I) = I` and symmetry preservation for the finite-depth `(1 + n)` compression.
3. **Strict Normality of the Lifted Damping Block (`fock_damping_normal`):**
   For any symmetric `J` and real skew-symmetric `B` (`B^T = -B`), the lifted non-conserved
   damping block `H_hat = I + J B J` has symmetric part `I` (`H_hat + H_hat^T = 2 I`) and
   is strictly normal (`H_hat^T H_hat = H_hat H_hat^T`).

*(The infinite-dimensional Fock-space operator convergence, global `(D+1)`D tube agreement,
and all-orders Taylor matching are established analytically in the manuscript.)*
-/

namespace FullFockCausalDilation

/-- **Stinespring Level Isometry (Matrix Form):**
    If `J, L : MatQ n n` are symmetric (`J^T = J, L^T = L`) and satisfy `J^2 + L^2 = I`,
    then `L^T L + J^T J = I`. -/
theorem stinespring_isometry_block {n : Nat} (J L : MatQ n n)
    (hJ : matQTrans J = J) (hL : matQTrans L = L)
    (hJL : matQAdd (matQMul J J) (matQMul L L) = matQId n) :
    matQAdd (matQMul (matQTrans L) L) (matQMul (matQTrans J) J) = matQId n := by
  rw [hL, hJ]
  funext i j
  have h := congrFun (congrFun hJL i) j
  simp only [matQAdd] at h ⊢
  grind

/-- **Stinespring Level Isometry (Inner-Product Form):**
    Under `J^T = J`, `L^T = L`, and `J^2 + L^2 = I`, the Stinespring channel
    `x ↦ (L x, J x)` preserves the inner product identically:
    `⟨L x, L y⟩ + ⟨J x, J y⟩ = ⟨x, y⟩` for all `x, y ∈ Q^n`. -/
theorem stinespring_isometry_gram {n : Nat} (J L : MatQ n n)
    (hJ : matQTrans J = J) (hL : matQTrans L = L)
    (hJL : matQAdd (matQMul J J) (matQMul L L) = matQId n)
    (x y : Fin n → Rat) :
    vecDotQ (matQVec L x) (matQVec L y) + vecDotQ (matQVec J x) (matQVec J y) = vecDotQ x y := by
  rw [vecDotQ_matQVec_left, vecDotQ_matQVec_left, matQVec_mul, matQVec_mul]
  rw [hL, hJ]
  simp only [vecDotQ, matQVec]
  rw [← finSumQ_add]
  refine finSumQ_congr fun i => ?_
  have hlin : x i * finSumQ n (fun j => matQMul L L i j * y j) +
              x i * finSumQ n (fun j => matQMul J J i j * y j) =
              x i * finSumQ n (fun j => (matQMul J J i j + matQMul L L i j) * y j) := by
    have hsum : finSumQ n (fun j => matQMul L L i j * y j) +
                finSumQ n (fun j => matQMul J J i j * y j) =
                finSumQ n (fun j => (matQMul J J i j + matQMul L L i j) * y j) := by
      rw [← finSumQ_add]
      refine finSumQ_congr fun j => by grind
    rw [← hsum]; grind
  rw [hlin]
  have hid : finSumQ n (fun j => (matQMul J J i j + matQMul L L i j) * y j) = y i := by
    have hcongr : finSumQ n (fun j => (matQMul J J i j + matQMul L L i j) * y j) =
                  finSumQ n (fun j => matQId n i j * y j) := by
      refine finSumQ_congr fun j => ?_
      have h := congrFun (congrFun hJL i) j
      simp only [matQAdd] at h
      rw [h]
    rw [hcongr, finSumQ_single i]
    · simp [matQId]
    · intro j hj; simp [matQId, Ne.symm hj]
  rw [hid]

/-- **Relation Between `J^2 + L^2 = I` and `Δ = H_⊥ - I`:**
    If `J^2 H_⊥ = I` and `H_⊥ = I + Δ`, then `J^2 + L^2 = I ↔ L^2 = J^2 Δ`. -/
theorem stinespring_dilation_delta_relation {n : Nat} (J L Hperp Delta : MatQ n n)
    (hH : Hperp = matQAdd (matQId n) Delta)
    (hJinv : matQMul (matQMul J J) Hperp = matQId n) :
    matQAdd (matQMul J J) (matQMul L L) = matQId n ↔
    matQMul L L = matQMul (matQMul J J) Delta := by
  have hexp : matQAdd (matQMul J J) (matQMul (matQMul J J) Delta) = matQId n := by
    rw [hH, matQMul_add_right, matQMul_id_right] at hJinv
    exact hJinv
  constructor
  · intro hJL
    funext i j
    have h1 := congrFun (congrFun hJL i) j
    have h2 := congrFun (congrFun hexp i) j
    simp only [matQAdd] at h1 h2
    grind
  · intro hLD
    rw [hLD]
    exact hexp

/-- Depth-1 Stinespring compression of a `(1 + n) × (1 + n)` block matrix
    `T = [[a, b^T], [c, C]]` under `W_1 = [[1, 0], [0, J]]` with vacuum-feedback block `a L^2`:
    - `(0, 0)` scalar entry: `a`
    - `(0, 1)` row vector: `b^T J`
    - `(1, 0)` column vector: `J c`
    - `(1, 1)` matrix block: `J C J + a L^2`. -/
structure Depth1Block (n : Nat) where
  a : Rat
  b : Fin n → Rat
  c : Fin n → Rat
  C : MatQ n n

def depth1Compress {n : Nat} (J L : MatQ n n) (T : Depth1Block n) : Depth1Block n where
  a := T.a
  b := matQVec (matQTrans J) T.b
  c := matQVec J T.c
  C := matQAdd (matQMul (matQMul J T.C) J) (matQSmul T.a (matQMul (matQTrans L) L))

def depth1Id (n : Nat) : Depth1Block n where
  a := 1
  b := fun _ => 0
  c := fun _ => 0
  C := matQId n

/-- **Depth-1 Stinespring Unitality (`Φ_1(I) = I`):**
    When `J^T = J`, `L^T = L`, and `J^2 + L^2 = I`, `depth1Compress J L (depth1Id n) = depth1Id n`. -/
theorem stinespring_unital {n : Nat} (J L : MatQ n n)
    (_hJ : matQTrans J = J) (hL : matQTrans L = L)
    (hJL : matQAdd (matQMul J J) (matQMul L L) = matQId n) :
    depth1Compress J L (depth1Id n) = depth1Id n := by
  have hb : matQVec (matQTrans J) (fun _ => (0 : Rat)) = fun _ => 0 := by
    funext i; simp only [matQVec]
    rw [finSumQ_congr (g := fun _ => 0)]
    · exact finSumQ_zero n
    · intro j; grind
  have hc : matQVec J (fun _ => (0 : Rat)) = fun _ => 0 := by
    funext i; simp only [matQVec]
    rw [finSumQ_congr (g := fun _ => 0)]
    · exact finSumQ_zero n
    · intro j; grind
  have hC : matQAdd (matQMul (matQMul J (matQId n)) J)
              (matQSmul 1 (matQMul (matQTrans L) L)) = matQId n := by
    rw [matQMul_id_right, hL]
    have hsmul : matQSmul 1 (matQMul L L) = matQMul L L := by
      funext i j; simp only [matQSmul]; grind
    rw [hsmul]
    exact hJL
  simp only [depth1Compress, depth1Id, hb, hc, hC]

/-- **Depth-1 Stinespring Symmetry Preservation:**
    If `T` is symmetric (`b = c` and `C^T = C`) and `J^T = J`, then `depth1Compress J L T`
    is symmetric. -/
theorem stinespring_symmetric {n : Nat} (J L : MatQ n n) (T : Depth1Block n)
    (hJ : matQTrans J = J) (hbc : T.b = T.c) (hC : matQTrans T.C = T.C) :
    (depth1Compress J L T).b = (depth1Compress J L T).c ∧
    matQTrans (depth1Compress J L T).C = (depth1Compress J L T).C := by
  constructor
  · simp only [depth1Compress, hJ, hbc]
  · simp only [depth1Compress, matQTrans_add, matQTrans_mul, hJ, hC]
    congr 1
    · rw [matQMul_assoc]
    · funext i j
      simp only [matQTrans, matQSmul, matQMul]
      have hswap : finSumQ n (fun t => L t j * L t i) = finSumQ n (fun t => L t i * L t j) :=
        finSumQ_congr fun t => by grind
      rw [hswap]

/-- **Strict Normality of the Lifted Damping Block `H_hat = I + J B J` (Theorem A):**
    For ANY dimension `n`, ANY symmetric `J : MatQ n n` (`J^T = J`), and ANY real
    skew-symmetric `B : MatQ n n` (`B^T = -B`), the lifted damping block
    `H_hat := I + J B J` satisfies:
    1. Its symmetric part is `I`: `H_hat + H_hat^T = 2 I`;
    2. It is strictly normal: `H_hat^T H_hat = H_hat H_hat^T`. -/
theorem fock_damping_normal {n : Nat} (J B : MatQ n n)
    (hJ : matQTrans J = J) (hB : matQTrans B = matQNeg B) :
    let K := matQMul (matQMul J B) J
    let Hhat := matQAdd (matQId n) K
    matQAdd Hhat (matQTrans Hhat) = matQSmul 2 (matQId n) ∧
    matQMul (matQTrans Hhat) Hhat = matQMul Hhat (matQTrans Hhat) := by
  dsimp only
  let K := matQMul (matQMul J B) J
  have hK_skew : matQTrans K = matQNeg K := by
    simp only [K, matQTrans_mul, hJ, hB, matQMul_assoc]
    funext i j
    simp only [matQNeg, matQMul]
    have h1 : finSumQ n (fun t => J i t * finSumQ n (fun s => -B t s * J s j)) =
              finSumQ n (fun t => -(J i t * finSumQ n (fun s => B t s * J s j))) := by
      refine finSumQ_congr fun t => ?_
      have hs : finSumQ n (fun s => -B t s * J s j) = -finSumQ n (fun s => B t s * J s j) := by
        have hneg : finSumQ n (fun s => -B t s * J s j) =
                    finSumQ n (fun s => (-1 : Rat) * (B t s * J s j)) :=
          finSumQ_congr fun s => by grind
        rw [hneg, finSumQ_mul_left]; grind
      rw [hs]; grind
    have h2 : finSumQ n (fun t => -(J i t * finSumQ n (fun s => B t s * J s j))) =
              -finSumQ n (fun t => J i t * finSumQ n (fun s => B t s * J s j)) := by
      have hneg : finSumQ n (fun t => -(J i t * finSumQ n (fun s => B t s * J s j))) =
                  finSumQ n (fun t => (-1 : Rat) * (J i t * finSumQ n (fun s => B t s * J s j))) :=
        finSumQ_congr fun t => by grind
      rw [hneg, finSumQ_mul_left]; grind
    rw [h1, h2]
  have hH_trans : matQTrans (matQAdd (matQId n) K) = matQSub (matQId n) K := by
    rw [matQTrans_add, matQTrans_id, hK_skew]
    funext i j; simp only [matQAdd, matQSub, matQNeg]; grind
  constructor
  · rw [hH_trans]
    funext i j; simp only [matQAdd, matQSub, matQSmul]; grind
  · rw [hH_trans]
    rw [matQMul_sub_left, matQMul_add_right, matQMul_add_right]
    rw [matQMul_sub_right, matQMul_add_left, matQMul_add_left]
    simp only [matQMul_id_left, matQMul_id_right]
    funext i j; simp only [matQAdd, matQSub]; grind

end FullFockCausalDilation
