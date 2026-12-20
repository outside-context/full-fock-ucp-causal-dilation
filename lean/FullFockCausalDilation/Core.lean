/-!
# Core — Self-Contained Rational & Gaussian-Rational Matrix Algebra

Zero-dependency Lean 4 algebraic infrastructure over `Rat` and `Q[i]` (`QComplex`) for
arbitrary finite dimensions `Fin m → Fin n → ...`, providing the exact matrix, inner-product,
and adjoint identities used across the supporting algebraic formalizations of Theorems A–D:

1. Gaussian rationals `QComplex := (re, im : Rat)` with exact ring operations, conjugation,
   and squared modulus `normSq`.
2. Finite sums `finSumQ` over `Fin n` with linearity, swapping, and Kronecker selection.
3. Rectangular rational matrices `MatQ m n` with multiplication associativity, transpose
   reversal `(A B)^T = B^T A^T`, and bilinear inner products.
-/

namespace FullFockCausalDilation

/-! ### 1. Gaussian Rationals `Q[i]` -/

/-- A Gaussian rational `re + i · im ∈ Q[i]`. -/
structure QComplex where
  re : Rat
  im : Rat
  deriving DecidableEq

namespace QComplex

def zero : QComplex := ⟨0, 0⟩
def one : QComplex := ⟨1, 0⟩
def I : QComplex := ⟨0, 1⟩
def ofRat (r : Rat) : QComplex := ⟨r, 0⟩

def add (z w : QComplex) : QComplex := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : QComplex) : QComplex := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : QComplex) : QComplex := ⟨-z.re, -z.im⟩
def mul (z w : QComplex) : QComplex :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : QComplex) : QComplex := ⟨z.re, -z.im⟩
def normSq (z : QComplex) : Rat := z.re * z.re + z.im * z.im

instance : Zero QComplex := ⟨zero⟩
instance : One QComplex := ⟨one⟩
instance : Add QComplex := ⟨add⟩
instance : Sub QComplex := ⟨sub⟩
instance : Neg QComplex := ⟨neg⟩
instance : Mul QComplex := ⟨mul⟩

theorem ext {z w : QComplex} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; subst hre; subst him; rfl

theorem add_comm (z w : QComplex) : z + w = w + z :=
  ext (by change z.re + w.re = w.re + z.re; grind)
      (by change z.im + w.im = w.im + z.im; grind)

theorem add_assoc (a b c : QComplex) : (a + b) + c = a + (b + c) :=
  ext (by change (a.re + b.re) + c.re = a.re + (b.re + c.re); grind)
      (by change (a.im + b.im) + c.im = a.im + (b.im + c.im); grind)

theorem zero_add (z : QComplex) : (0 : QComplex) + z = z :=
  ext (by change 0 + z.re = z.re; grind) (by change 0 + z.im = z.im; grind)

theorem add_zero (z : QComplex) : z + (0 : QComplex) = z :=
  ext (by change z.re + 0 = z.re; grind) (by change z.im + 0 = z.im; grind)

theorem mul_comm (z w : QComplex) : z * w = w * z :=
  ext (by change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; grind)
      (by change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; grind)

theorem mul_assoc (a b c : QComplex) : (a * b) * c = a * (b * c) :=
  ext (by change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
                 a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); grind)
      (by change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
                 a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); grind)

theorem one_mul (z : QComplex) : (1 : QComplex) * z = z :=
  ext (by change 1 * z.re - 0 * z.im = z.re; grind)
      (by change 1 * z.im + 0 * z.re = z.im; grind)

theorem mul_one (z : QComplex) : z * (1 : QComplex) = z :=
  ext (by change z.re * 1 - z.im * 0 = z.re; grind)
      (by change z.re * 0 + z.im * 1 = z.im; grind)

theorem zero_mul (z : QComplex) : (0 : QComplex) * z = 0 :=
  ext (by change 0 * z.re - 0 * z.im = 0; grind)
      (by change 0 * z.im + 0 * z.re = 0; grind)

theorem mul_zero (z : QComplex) : z * (0 : QComplex) = 0 :=
  ext (by change z.re * 0 - z.im * 0 = 0; grind)
      (by change z.re * 0 + z.im * 0 = 0; grind)

theorem mul_add (a b c : QComplex) : a * (b + c) = a * b + a * c :=
  ext (by change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
                 (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); grind)
      (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
                 (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); grind)

theorem add_mul (a b c : QComplex) : (a + b) * c = a * c + b * c :=
  ext (by change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
                 (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); grind)
      (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
                 (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); grind)

theorem conj_conj (z : QComplex) : conj (conj z) = z :=
  ext rfl (by change -(-z.im) = z.im; grind)

theorem conj_add (z w : QComplex) : conj (z + w) = conj z + conj w :=
  ext rfl (by change -(z.im + w.im) = -z.im + -w.im; grind)

theorem conj_mul (z w : QComplex) : conj (z * w) = conj z * conj w :=
  ext (by change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im); grind)
      (by change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re; grind)

theorem conj_mul_self (z : QComplex) : conj z * z = ofRat (normSq z) :=
  ext (by change z.re * z.re - (-z.im) * z.im = z.re * z.re + z.im * z.im; grind)
      (by change z.re * z.im + (-z.im) * z.re = 0; grind)

theorem normSq_nonneg (z : QComplex) : 0 ≤ normSq z := by
  unfold normSq
  have h1 : 0 ≤ z.re * z.re := by
    by_cases h : 0 ≤ z.re
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -z.re := by grind
      have := Rat.mul_nonneg h' h'
      have heq : (-z.re) * (-z.re) = z.re * z.re := by grind
      rw [← heq]; exact this
  have h2 : 0 ≤ z.im * z.im := by
    by_cases h : 0 ≤ z.im
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -z.im := by grind
      have := Rat.mul_nonneg h' h'
      have heq : (-z.im) * (-z.im) = z.im * z.im := by grind
      rw [← heq]; exact this
  exact Rat.add_nonneg h1 h2

end QComplex

/-! ### 2. Finite Sums Over `Rat` and `QComplex` -/

def finSumQ : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSumQ n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSumQ_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    finSumQ n f = finSumQ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumQ]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSumQ_zero (n : Nat) : finSumQ n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumQ, ih]; grind

theorem finSumQ_add {n : Nat} (f g : Fin n → Rat) :
    finSumQ n (fun i => f i + g i) = finSumQ n f + finSumQ n g := by
  induction n with
  | zero => simp only [finSumQ]; grind
  | succ n ih =>
    simp only [finSumQ]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    grind

theorem finSumQ_sub {n : Nat} (f g : Fin n → Rat) :
    finSumQ n (fun i => f i - g i) = finSumQ n f - finSumQ n g := by
  induction n with
  | zero => simp only [finSumQ]; grind
  | succ n ih =>
    simp only [finSumQ]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    grind

theorem finSumQ_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    finSumQ n (fun i => c * f i) = c * finSumQ n f := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih =>
    simp only [finSumQ]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    grind

theorem finSumQ_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    finSumQ n (fun i => f i * c) = finSumQ n f * c := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih =>
    simp only [finSumQ]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    grind

theorem finSumQ_swap {m n : Nat} (f : Fin m → Fin n → Rat) :
    finSumQ m (fun i => finSumQ n (fun j => f i j)) =
    finSumQ n (fun j => finSumQ m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSumQ, finSumQ_zero]
  | succ m ih =>
    simp only [finSumQ]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← finSumQ_add]

theorem finSumQ_single {n : Nat} (k : Fin n) (f : Fin n → Rat)
    (h0 : ∀ i : Fin n, i ≠ k → f i = 0) :
    finSumQ n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumQ]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have hz : finSumQ n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [finSumQ_congr (g := fun _ => 0)]
        · exact finSumQ_zero n
        · intro i
          exact h0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun h => by
            have hv : i.val = n := congrArg Fin.val h
            have hlt := i.isLt; omega)
      rw [hz]; grind
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin n := ⟨k.val, hlt⟩
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 :=
        h0 ⟨n, Nat.lt_succ_self n⟩ (fun h => hk (congrArg Fin.val h).symm)
      have hrec := ih k' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi =>
        h0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun h => hi (Fin.ext (by
          have hv : i.val = k.val := congrArg Fin.val h
          exact hv))))
      have hk_eq : (⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ : Fin (n + 1)) = k := Fin.ext rfl
      rw [hrec, hlast, hk_eq]; grind

theorem finSumQ_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSumQ n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [finSumQ]
    exact Rat.add_nonneg (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

/-! ### 3. Rational Matrices `MatQ m n` -/

abbrev MatQ (m n : Nat) : Type := Fin m → Fin n → Rat

def matQZero (m n : Nat) : MatQ m n := fun _ _ => 0
def matQId (n : Nat) : MatQ n n := fun i j => if i = j then 1 else 0
def matQAdd {m n : Nat} (A B : MatQ m n) : MatQ m n := fun i j => A i j + B i j
def matQSub {m n : Nat} (A B : MatQ m n) : MatQ m n := fun i j => A i j - B i j
def matQNeg {m n : Nat} (A : MatQ m n) : MatQ m n := fun i j => -A i j
def matQSmul {m n : Nat} (c : Rat) (A : MatQ m n) : MatQ m n := fun i j => c * A i j
def matQTrans {m n : Nat} (A : MatQ m n) : MatQ n m := fun i j => A j i
def matQMul {m k n : Nat} (A : MatQ m k) (B : MatQ k n) : MatQ m n :=
  fun i j => finSumQ k (fun t => A i t * B t j)

def matQVec {m n : Nat} (A : MatQ m n) (x : Fin n → Rat) : Fin m → Rat :=
  fun i => finSumQ n (fun j => A i j * x j)

def vecDotQ {n : Nat} (x y : Fin n → Rat) : Rat :=
  finSumQ n (fun i => x i * y i)

theorem matQMul_assoc {m k l n : Nat} (A : MatQ m k) (B : MatQ k l) (C : MatQ l n) :
    matQMul (matQMul A B) C = matQMul A (matQMul B C) := by
  funext i j
  simp only [matQMul]
  have h1 : finSumQ l (fun s => finSumQ k (fun t => A i t * B t s) * C s j) =
            finSumQ l (fun s => finSumQ k (fun t => A i t * B t s * C s j)) :=
    finSumQ_congr (fun s => (finSumQ_mul_right _ _).symm)
  have h2 : finSumQ k (fun t => A i t * finSumQ l (fun s => B t s * C s j)) =
            finSumQ k (fun t => finSumQ l (fun s => A i t * (B t s * C s j))) :=
    finSumQ_congr (fun t => (finSumQ_mul_left _ _).symm)
  rw [h1, h2, finSumQ_swap]
  refine finSumQ_congr fun t => finSumQ_congr fun s => by grind

theorem matQMul_id_left {m n : Nat} (A : MatQ m n) : matQMul (matQId m) A = A := by
  funext i j
  simp only [matQMul]
  rw [finSumQ_single i]
  · simp [matQId]
  · intro t ht; simp [matQId, Ne.symm ht]

theorem matQMul_id_right {m n : Nat} (A : MatQ m n) : matQMul A (matQId n) = A := by
  funext i j
  simp only [matQMul]
  rw [finSumQ_single j]
  · simp [matQId]
  · intro t ht; simp [matQId, ht]

theorem matQMul_zero_left {m k n : Nat} (A : MatQ k n) :
    matQMul (matQZero m k) A = matQZero m n := by
  funext i j; simp only [matQMul, matQZero]
  rw [finSumQ_congr (g := fun _ => 0)]
  · exact finSumQ_zero k
  · intro t; grind

theorem matQMul_zero_right {m k n : Nat} (A : MatQ m k) :
    matQMul A (matQZero k n) = matQZero m n := by
  funext i j; simp only [matQMul, matQZero]
  rw [finSumQ_congr (g := fun _ => 0)]
  · exact finSumQ_zero k
  · intro t; grind

theorem matQMul_add_left {m k n : Nat} (A B : MatQ m k) (C : MatQ k n) :
    matQMul (matQAdd A B) C = matQAdd (matQMul A C) (matQMul B C) := by
  funext i j; simp only [matQMul, matQAdd]
  rw [← finSumQ_add]
  refine finSumQ_congr fun t => by grind

theorem matQMul_add_right {m k n : Nat} (A : MatQ m k) (B C : MatQ k n) :
    matQMul A (matQAdd B C) = matQAdd (matQMul A B) (matQMul A C) := by
  funext i j; simp only [matQMul, matQAdd]
  rw [← finSumQ_add]
  refine finSumQ_congr fun t => by grind

theorem matQMul_sub_left {m k n : Nat} (A B : MatQ m k) (C : MatQ k n) :
    matQMul (matQSub A B) C = matQSub (matQMul A C) (matQMul B C) := by
  funext i j; simp only [matQMul, matQSub]
  rw [← finSumQ_sub]
  refine finSumQ_congr fun t => by grind

theorem matQMul_sub_right {m k n : Nat} (A : MatQ m k) (B C : MatQ k n) :
    matQMul A (matQSub B C) = matQSub (matQMul A B) (matQMul A C) := by
  funext i j; simp only [matQMul, matQSub]
  rw [← finSumQ_sub]
  refine finSumQ_congr fun t => by grind

theorem matQTrans_mul {m k n : Nat} (A : MatQ m k) (B : MatQ k n) :
    matQTrans (matQMul A B) = matQMul (matQTrans B) (matQTrans A) := by
  funext i j; simp only [matQTrans, matQMul]
  refine finSumQ_congr fun t => by grind

theorem matQTrans_add {m n : Nat} (A B : MatQ m n) :
    matQTrans (matQAdd A B) = matQAdd (matQTrans A) (matQTrans B) := rfl

theorem matQTrans_sub {m n : Nat} (A B : MatQ m n) :
    matQTrans (matQSub A B) = matQSub (matQTrans A) (matQTrans B) := rfl

theorem matQTrans_id (n : Nat) : matQTrans (matQId n) = matQId n := by
  funext i j; simp only [matQTrans, matQId]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h; simp [h, h']

/-- Adjoint identity for real rational matrices: `⟨A x, y⟩ = ⟨x, A^T y⟩`. -/
theorem vecDotQ_matQVec_left {m n : Nat} (A : MatQ m n) (x : Fin n → Rat) (y : Fin m → Rat) :
    vecDotQ (matQVec A x) y = vecDotQ x (matQVec (matQTrans A) y) := by
  simp only [vecDotQ, matQVec, matQTrans]
  have h1 : finSumQ m (fun i => finSumQ n (fun j => A i j * x j) * y i) =
            finSumQ m (fun i => finSumQ n (fun j => A i j * x j * y i)) :=
    finSumQ_congr (fun i => (finSumQ_mul_right _ _).symm)
  have h2 : finSumQ n (fun j => x j * finSumQ m (fun i => A i j * y i)) =
            finSumQ n (fun j => finSumQ m (fun i => x j * (A i j * y i))) :=
    finSumQ_congr (fun j => (finSumQ_mul_left _ _).symm)
  rw [h1, h2, finSumQ_swap]
  refine finSumQ_congr fun j => finSumQ_congr fun i => by grind

/-- Composition of matrix-vector actions: `A (B x) = (A B) x`. -/
theorem matQVec_mul {m k n : Nat} (A : MatQ m k) (B : MatQ k n) (x : Fin n → Rat) :
    matQVec A (matQVec B x) = matQVec (matQMul A B) x := by
  funext i; simp only [matQVec, matQMul]
  have h1 : finSumQ k (fun t => A i t * finSumQ n (fun j => B t j * x j)) =
            finSumQ k (fun t => finSumQ n (fun j => A i t * (B t j * x j))) :=
    finSumQ_congr (fun t => (finSumQ_mul_left _ _).symm)
  have h2 : finSumQ n (fun j => finSumQ k (fun t => A i t * B t j) * x j) =
            finSumQ n (fun j => finSumQ k (fun t => A i t * B t j * x j)) :=
    finSumQ_congr (fun j => (finSumQ_mul_right _ _).symm)
  rw [h1, h2, finSumQ_swap]
  refine finSumQ_congr fun j => finSumQ_congr fun t => by grind

end FullFockCausalDilation
