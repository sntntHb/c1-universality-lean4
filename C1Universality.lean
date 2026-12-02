/-
  C1Universality.lean — Pure Lean 4 v4.36.0 core formalization of the exact algebraic,
  combinatorial, spin-structure, Grassmann, Ward-identity, and Casimir-cancellation core
  for ORB-PHYS-68 (c = 1 universality in non-solvable Ashkin–Teller / coupled-Ising models).

  Zero external imports, zero `sorry`, zero `admit`, zero `native_decide`.
  Only standard axioms [propext, Classical.choice, Quot.sound].
-/

namespace C1Universality

/-! ## 1. Spin-Structure Characters, 4-Sector & 16-Sector Torus Decompositions -/

def boolSign (b : Bool) : Int := if b then -1 else 1

theorem boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> rfl

/-- Quadratic form sign (-1)^{q_{αβ}(w)} on homology class `w = (w₀, w₁)` for sector `(α, β)`.
    Here (false, false) = PP, (false, true) = PA, (true, false) = AP, (true, true) = AA. -/
def sectorHomologySign (sec w : Bool × Bool) : Int :=
  match sec, w with
  | (true, true),   (true, true)   => -1
  | (true, true),   _              => 1
  | (true, false),  (false, true)  => -1
  | (true, false),  _              => 1
  | (false, true),  (true, false)  => -1
  | (false, true),  _              => 1
  | (false, false), (false, false) => 1
  | (false, false), _              => -1

/-- Spin-twist sign η_{αβ}(c) expressing Z^{αβ} = (1/2) Σ_c η_{αβ}(c) Z_spin(c). -/
def spinTwistSign (sec c : Bool × Bool) : Int :=
  match sec, c with
  | (true, true),   (true, true)   => -1
  | (true, true),   _              => 1
  | (true, false),  (true, false)  => -1
  | (true, false),  _              => 1
  | (false, true),  (false, true)  => -1
  | (false, true),  _              => 1
  | (false, false), (false, false) => -1
  | (false, false), _              => 1

/-- Sector sign σ_{αβ} in Z_Ising = (1/2) Σ_{α,β} σ_{αβ} Z^{αβ}. -/
def sectorCombineSign (sec : Bool × Bool) : Int :=
  match sec with
  | (false, false) => -1
  | _              => 1

/-- Homology character (-1)^{c₀ w₀ + c₁ w₁} relating Z_spin(c) and homology sums Σ_w. -/
def twistChar (c w : Bool × Bool) : Int :=
  boolSign ((c.1 && w.1) != (c.2 && w.2))

def allPairs : List (Bool × Bool) :=
  [(false, false), (true, false), (false, true), (true, true)]

/-- Exact 4-sector inversion: for every spin-structure sector `sec`,
    2 * sectorHomologySign sec w = Σ_c spinTwistSign sec c * twistChar c w. -/
theorem four_sector_inversion (sec w : Bool × Bool) :
    (allPairs.map fun c => spinTwistSign sec c * twistChar c w).foldl (· + ·) 0 =
      2 * sectorHomologySign sec w := by
  cases sec with | mk a b =>
  cases a <;> cases b <;> cases w with | mk w0 w1 =>
  cases w0 <;> cases w1 <;> decide

/-- Exact single-Ising Kac-Ward / Grassmann partition function reconstruction from 4 sectors:
    Σ_{sec} σ_{sec} * spinTwistSign sec c = 4 if c = (false,false) else 0. -/
theorem single_ising_reconstruction (c : Bool × Bool) :
    (allPairs.map fun sec => sectorCombineSign sec * spinTwistSign sec c).foldl (· + ·) 0 =
      (if c == (false, false) then 4 else 0) := by
  cases c with | mk c0 c1 =>
  cases c0 <;> cases c1 <;> decide

/-- Two-copy 16-sector reconstruction identity:
    Σ_{s₁, s₂} σ_{s₁} σ_{s₂} η_{s₁}(c₁) η_{s₂}(c₂) = 16 if (c₁, c₂) = ((0,0),(0,0)) else 0. -/
theorem two_copy_16sector_reconstruction (c1 c2 : Bool × Bool) :
    (allPairs.map fun s1 =>
      (allPairs.map fun s2 =>
        sectorCombineSign s1 * sectorCombineSign s2 *
          spinTwistSign s1 c1 * spinTwistSign s2 c2).foldl (· + ·) 0).foldl (· + ·) 0 =
      (if c1 == (false, false) && c2 == (false, false) then 16 else 0) := by
  cases c1 with | mk a1 b1 =>
  cases c2 with | mk a2 b2 =>
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

/-! ## 2. Non-Perturbative Sector Dominance Bounds (Pillar 1B) -/

/-- The 4× Z^{(AA),(AA)} linear combination in 2 copies, expressed on 16 spin-twist weights. -/
def twoCopyAAAA_times4 (Z : Bool × Bool → Bool × Bool → Int) : Int :=
  (allPairs.map fun c1 =>
    (allPairs.map fun c2 =>
      spinTwistSign (true, true) c1 * spinTwistSign (true, true) c2 * Z c1 c2).foldl (· + ·) 0
  ).foldl (· + ·) 0

/-- Upper bound: if 0 ≤ Z(c₁, c₂) ≤ Z((0,0), (0,0)) for all 16 spin twists,
    then 4 * Z^{(AA),(AA)} ≤ 10 * Z((0,0), (0,0)), i.e. Z^{(AA),(AA)} ≤ (5/2) Z_spin(0,0). -/
theorem twoCopyAAAA_upper_bound (Z : Bool × Bool → Bool × Bool → Int)
    (hNonneg : ∀ c1 c2, 0 ≤ Z c1 c2)
    (hMax : ∀ c1 c2, Z c1 c2 ≤ Z (false, false) (false, false)) :
    twoCopyAAAA_times4 Z ≤ 10 * Z (false, false) (false, false) := by
  unfold twoCopyAAAA_times4 allPairs
  simp only [List.map, List.foldl, spinTwistSign]
  have h0000 := hMax (false, false) (false, false)
  have h0010 := hMax (false, false) (true, false)
  have h0001 := hMax (false, false) (false, true)
  have h0011 := hNonneg (false, false) (true, true)
  have h1000 := hMax (true, false) (false, false)
  have h1010 := hMax (true, false) (true, false)
  have h1001 := hMax (true, false) (false, true)
  have h1011 := hNonneg (true, false) (true, true)
  have h0100 := hMax (false, true) (false, false)
  have h0110 := hMax (false, true) (true, false)
  have h0101 := hMax (false, true) (false, true)
  have h0111 := hNonneg (false, true) (true, true)
  have h1100 := hNonneg (true, true) (false, false)
  have h1110 := hNonneg (true, true) (true, false)
  have h1101 := hNonneg (true, true) (false, true)
  have h1111 := hMax (true, true) (true, true)
  omega

/-- Transfer-matrix parity representation of the 16 spin twists:
    For spatial BC `(a₁, a₂)` and parity sector `(ε₁, ε₂)` (`false` = +, `true` = -),
    `T_tr a₁ a₂ ε₁ ε₂` denotes Tr(T_{a₁,a₂; ε₁,ε₂}^L).
    Then Z_spin((a₁, b₁), (a₂, b₂)) = Σ_{ε₁,ε₂} (-1)^{b₁ ε₁ + b₂ ε₂} T_tr a₁ a₂ ε₁ ε₂. -/
def spinTwistFromTM (T_tr : Bool → Bool → Bool → Bool → Int)
    (c1 c2 : Bool × Bool) : Int :=
  (allPairs.map fun eps =>
    boolSign (c1.2 && eps.1) * boolSign (c2.2 && eps.2) *
      T_tr c1.1 c2.1 eps.1 eps.2).foldl (· + ·) 0

/-- Exact identity: 4 * Z^{(AA),(AA)} = 4 * (T_{PP,++} + T_{AP,-+} + T_{PA,+-} + T_{AA,--}). -/
theorem twoCopyAAAA_transfer_matrix_identity (T_tr : Bool → Bool → Bool → Bool → Int) :
    twoCopyAAAA_times4 (spinTwistFromTM T_tr) =
      4 * (T_tr false false false false +
           T_tr true false true false +
           T_tr false true false true +
           T_tr true true true true) := by
  simp [twoCopyAAAA_times4, spinTwistFromTM, allPairs, spinTwistSign, boolSign]
  omega

/-- Exact lower bound: if T_{AP,-+}, T_{PA,+-}, T_{AA,--} ≥ 0 (reflection positivity
    in the L-direction for all four spatial boundary conditions),
    then T_{PP,++} ≤ Z^{(AA),(AA)}. -/
theorem twoCopyAAAA_lower_bound (T_tr : Bool → Bool → Bool → Bool → Int)
    (hAP : 0 ≤ T_tr true false true false)
    (hPA : 0 ≤ T_tr false true false true)
    (hAA : 0 ≤ T_tr true true true true) :
    4 * T_tr false false false false ≤ twoCopyAAAA_times4 (spinTwistFromTM T_tr) := by
  rw [twoCopyAAAA_transfer_matrix_identity]
  omega

/-- Periodic spin partition function in transfer-matrix parity sectors:
    Z_spin((0,0),(0,0)) = T_{PP,++} + T_{PP,-+} + T_{PP,+-} + T_{PP,--}. -/
theorem periodicZ_transfer_matrix_identity (T_tr : Bool → Bool → Bool → Bool → Int) :
    spinTwistFromTM T_tr (false, false) (false, false) =
      T_tr false false false false + T_tr false false true false +
      T_tr false false false true + T_tr false false true true := by
  simp [spinTwistFromTM, allPairs, boolSign]

/-! ## 3. Walsh–Hadamard Convolution Positivity Theorem (for both λ > 0 and λ < 0) -/

/-- Function on the n-dimensional hypercube {±1}^n represented as a binary tree. -/
inductive WHFunc : Nat → Type where
  | leaf : Int → WHFunc 0
  | node : {n : Nat} → WHFunc n → WHFunc n → WHFunc (n + 1)

namespace WHFunc

def add : {n : Nat} → WHFunc n → WHFunc n → WHFunc n
  | 0, leaf a, leaf b => leaf (a + b)
  | _ + 1, node f0 f1, node g0 g1 => node (add f0 g0) (add f1 g1)

def sub : {n : Nat} → WHFunc n → WHFunc n → WHFunc n
  | 0, leaf a, leaf b => leaf (a - b)
  | _ + 1, node f0 f1, node g0 g1 => node (sub f0 g0) (sub f1 g1)

def scale (c : Int) : {n : Nat} → WHFunc n → WHFunc n
  | 0, leaf a => leaf (c * a)
  | _ + 1, node f0 f1 => node (scale c f0) (scale c f1)

def mul : {n : Nat} → WHFunc n → WHFunc n → WHFunc n
  | 0, leaf a, leaf b => leaf (a * b)
  | _ + 1, node f0 f1, node g0 g1 => node (mul f0 g0) (mul f1 g1)

/-- Unnormalized Walsh–Hadamard transform (equals 2^n * f̂). -/
def wh : {n : Nat} → WHFunc n → WHFunc n
  | 0, leaf a => leaf a
  | _ + 1, node f0 f1 =>
    let w0 := wh f0
    let w1 := wh f1
    node (add w0 w1) (sub w0 w1)

def allNonneg : {n : Nat} → WHFunc n → Prop
  | 0, leaf a => 0 ≤ a
  | _ + 1, node f0 f1 => allNonneg f0 ∧ allNonneg f1

theorem allNonneg_add {n : Nat} {f g : WHFunc n} (hf : allNonneg f) (hg : allNonneg g) :
    allNonneg (add f g) := by
  induction n with
  | zero => cases f; cases g; exact Int.add_nonneg hf hg
  | succ n ih =>
    cases f with | node f0 f1 =>
    cases g with | node g0 g1 =>
    exact ⟨ih hf.1 hg.1, ih hf.2 hg.2⟩

theorem scale_allNonneg_back : ∀ {n : Nat} {c : Int} {f : WHFunc n},
    0 < c → allNonneg (scale c f) → allNonneg f
  | 0, c, leaf a, hc, hcf => by
    simp only [scale, allNonneg] at hcf
    cases Int.le_total 0 a with
    | inl h => exact h
    | inr h =>
      by_cases ha : a = 0
      · subst ha; exact Int.le_refl 0
      · have haneg : a < 0 := by omega
        have hmul : c * a < 0 := Int.mul_neg_of_pos_of_neg hc haneg
        omega
  | n + 1, c, node f0 f1, hc, hcf =>
    ⟨scale_allNonneg_back hc hcf.1, scale_allNonneg_back hc hcf.2⟩

theorem scale_add {n : Nat} (c : Int) (f g : WHFunc n) :
    scale c (add f g) = add (scale c f) (scale c g) := by
  induction n with
  | zero => cases f; cases g; simp [scale, add, Int.mul_add]
  | succ n ih => cases f; cases g; simp [scale, add, ih]

theorem scale_sub {n : Nat} (c : Int) (f g : WHFunc n) :
    scale c (sub f g) = sub (scale c f) (scale c g) := by
  induction n with
  | zero => cases f; cases g; simp [scale, sub, Int.mul_sub]
  | succ n ih => cases f; cases g; simp [scale, sub, ih]

theorem wh_add {n : Nat} (f g : WHFunc n) : wh (add f g) = add (wh f) (wh g) := by
  induction n with
  | zero => cases f; cases g; rfl
  | succ n ih =>
    cases f with | node f0 f1 =>
    cases g with | node g0 g1 =>
    simp only [add, wh, ih]
    have h1 : ∀ {m} (a b c d : WHFunc m), add (add a b) (add c d) = add (add a c) (add b d) := by
      intro m
      induction m with
      | zero => intro a b c d; cases a; cases b; cases c; cases d; simp [add]; omega
      | succ m ihm =>
        intro a b c d; cases a; cases b; cases c; cases d
        simp [add, ihm]
    have h2 : ∀ {m} (a b c d : WHFunc m), sub (add a b) (add c d) = add (sub a c) (sub b d) := by
      intro m
      induction m with
      | zero => intro a b c d; cases a; cases b; cases c; cases d; simp [add, sub]; omega
      | succ m ihm =>
        intro a b c d; cases a; cases b; cases c; cases d
        simp [add, sub, ihm]
    rw [h1, h2]

theorem wh_sub {n : Nat} (f g : WHFunc n) : wh (sub f g) = sub (wh f) (wh g) := by
  induction n with
  | zero => cases f; cases g; rfl
  | succ n ih =>
    cases f with | node f0 f1 =>
    cases g with | node g0 g1 =>
    simp only [sub, wh, ih]
    have h1 : ∀ {m} (a b c d : WHFunc m), add (sub a b) (sub c d) = sub (add a c) (add b d) := by
      intro m
      induction m with
      | zero => intro a b c d; cases a; cases b; cases c; cases d; simp [add, sub]; omega
      | succ m ihm =>
        intro a b c d; cases a; cases b; cases c; cases d
        simp [add, sub, ihm]
    have h2 : ∀ {m} (a b c d : WHFunc m), sub (sub a b) (sub c d) = sub (sub a c) (sub b d) := by
      intro m
      induction m with
      | zero => intro a b c d; cases a; cases b; cases c; cases d; simp [sub]; omega
      | succ m ihm =>
        intro a b c d; cases a; cases b; cases c; cases d
        simp [sub, ihm]
    rw [h1, h2]

theorem wh_scale {n : Nat} (c : Int) (f : WHFunc n) : wh (scale c f) = scale c (wh f) := by
  induction n with
  | zero => cases f; rfl
  | succ n ih =>
    cases f with | node f0 f1 =>
    simp only [scale, wh, ih, scale_add, scale_sub]

/-- Main Walsh–Hadamard Convolution Positivity Theorem:
    If f and g have nonnegative Walsh–Hadamard spectra on {±1}^n,
    then their pointwise product f * g also has a nonnegative Walsh–Hadamard spectrum. -/
theorem wh_mul_nonneg {n : Nat} : ∀ (f g : WHFunc n),
    allNonneg (wh f) → allNonneg (wh g) → allNonneg (wh (mul f g)) := by
  induction n with
  | zero =>
    intro f g hf hg
    cases f; cases g
    exact Int.mul_nonneg hf hg
  | succ n ih =>
    intro f g hf hg
    cases f with | node f0 f1 =>
    cases g with | node g0 g1 =>
    simp only [wh, allNonneg] at hf hg
    simp only [mul, wh, allNonneg]
    have h2p : scale 2 (add (mul f0 g0) (mul f1 g1)) =
               add (mul (add f0 f1) (add g0 g1)) (mul (sub f0 f1) (sub g0 g1)) := by
      clear hf hg ih
      induction n with
      | zero =>
        cases f0; cases f1; cases g0; cases g1
        simp only [scale, add, sub, mul]
        congr 1
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
        omega
      | succ m ihm =>
        cases f0; cases f1; cases g0; cases g1
        simp [scale, add, sub, mul, ihm]
    have h2m : scale 2 (sub (mul f0 g0) (mul f1 g1)) =
               add (mul (add f0 f1) (sub g0 g1)) (mul (sub f0 f1) (add g0 g1)) := by
      clear hf hg ih h2p
      induction n with
      | zero =>
        cases f0; cases f1; cases g0; cases g1
        simp only [scale, add, sub, mul]
        congr 1
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
        omega
      | succ m ihm =>
        cases f0; cases f1; cases g0; cases g1
        simp [scale, add, sub, mul, ihm]
    have hp_nonneg : allNonneg (scale 2 (add (wh (mul f0 g0)) (wh (mul f1 g1)))) := by
      rw [← wh_add, ← wh_scale, h2p, wh_add]
      apply allNonneg_add
      · apply ih (add f0 f1) (add g0 g1) <;> rw [wh_add]
        · exact hf.1
        · exact hg.1
      · apply ih (sub f0 f1) (sub g0 g1) <;> rw [wh_sub]
        · exact hf.2
        · exact hg.2
    have hm_nonneg : allNonneg (scale 2 (sub (wh (mul f0 g0)) (wh (mul f1 g1)))) := by
      rw [← wh_sub, ← wh_scale, h2m, wh_add]
      apply allNonneg_add
      · apply ih (add f0 f1) (sub g0 g1)
        · rw [wh_add]; exact hf.1
        · rw [wh_sub]; exact hg.2
      · apply ih (sub f0 f1) (add g0 g1)
        · rw [wh_sub]; exact hf.2
        · rw [wh_add]; exact hg.1
    exact ⟨scale_allNonneg_back (by omega) hp_nonneg,
           scale_allNonneg_back (by omega) hm_nonneg⟩

end WHFunc

/-! ## 4. Recursive 4-Generator Grassmann Algebra & Uniqueness of Marginal Quartic Coupling -/

/-- Gaussian integers Z[i]. -/
structure GI where
  re : Int
  im : Int
  deriving DecidableEq

namespace GI

def zero : GI := ⟨0, 0⟩
def one : GI := ⟨1, 0⟩
def iUnit : GI := ⟨0, 1⟩
def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GI) : GI := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GI) : GI := ⟨-a.re, -a.im⟩
def mul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

theorem ext {a b : GI} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; dsimp at hr hi; subst hr; subst hi; rfl

theorem mul_comm (x y : GI) : mul x y = mul y x := by
  rcases x with ⟨xr, xi⟩; rcases y with ⟨yr, yi⟩
  apply ext <;> simp only [mul]
  · rw [Int.mul_comm xr yr, Int.mul_comm xi yi]
  · rw [Int.mul_comm xr yi, Int.mul_comm xi yr, Int.add_comm]

theorem mul_assoc (x y z : GI) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z
  apply ext <;> simp only [mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc] <;> omega

theorem sub_mul_left (x y z : GI) : mul x (sub y z) = sub (mul x y) (mul x z) := by
  cases x; cases y; cases z
  apply ext <;> simp only [mul, sub, Int.mul_sub] <;> omega

theorem scale_mul (k : Int) (x : GI) : mul ⟨k, 0⟩ x = ⟨k * x.re, k * x.im⟩ := by
  cases x; apply ext <;> simp only [mul, Int.zero_mul, Int.sub_zero, Int.add_zero]

theorem mul_scale (k : Int) (x : GI) : mul x ⟨k, 0⟩ = ⟨x.re * k, x.im * k⟩ := by
  rw [mul_comm, scale_mul]; apply ext <;> exact Int.mul_comm _ _

end GI

/-- Recursive Grassmann exterior algebra Λ(e₀, ..., e_{n-1}) over Z[i]:
    `Grassmann 0` is Z[i], and `Grassmann (n+1)` consists of pairs `(a, b)` representing `a + e_n ∧ b`. -/
def Grassmann : Nat → Type
  | 0     => GI
  | n + 1 => Grassmann n × Grassmann n

namespace Grassmann

def zero : {n : Nat} → Grassmann n
  | 0     => GI.zero
  | _ + 1 => (zero, zero)

def add : {n : Nat} → Grassmann n → Grassmann n → Grassmann n
  | 0, a, b => GI.add a b
  | _ + 1, (a0, a1), (b0, b1) => (add a0 b0, add a1 b1)

def sub : {n : Nat} → Grassmann n → Grassmann n → Grassmann n
  | 0, a, b => GI.sub a b
  | _ + 1, (a0, a1), (b0, b1) => (sub a0 b0, sub a1 b1)

def scaleGI (c : GI) : {n : Nat} → Grassmann n → Grassmann n
  | 0, a => GI.mul c a
  | _ + 1, (a0, a1) => (scaleGI c a0, scaleGI c a1)

/-- Parity grading automorphism x ↦ (-1)^{deg x} x (for Koszul sign e_n ∧ a = flip(a) ∧ e_n). -/
def flip : {n : Nat} → Grassmann n → Grassmann n
  | 0, a => a
  | _ + 1, (a0, a1) => (flip a0, scaleGI ⟨-1, 0⟩ (flip a1))

/-- Grassmann wedge multiplication: (a₀ + e_n b₀)(a₁ + e_n b₁) = a₀ a₁ + e_n (flip(a₀) b₁ + b₀ a₁). -/
def mul : {n : Nat} → Grassmann n → Grassmann n → Grassmann n
  | 0, a, b => GI.mul a b
  | _ + 1, (a0, b0), (a1, b1) => (mul a0 a1, add (mul (flip a0) b1) (mul b0 a1))

def one : {n : Nat} → Grassmann n
  | 0     => GI.one
  | _ + 1 => (one, zero)

/-- Generator embeddings for the 4-generator algebra Λ(ψ₁⁺, ψ₁⁻, ψ₂⁺, ψ₂⁻). -/
def gen0 : Grassmann 4 := ((((GI.zero, GI.one), zero), zero), zero)
def gen1 : Grassmann 4 := (((zero, (GI.one, GI.zero)), zero), zero)
def gen2 : Grassmann 4 := ((zero, (one, zero)), zero)
def gen3 : Grassmann 4 := (zero, one)

/-- Anticommutation checks of generators. -/
theorem gen0_sq : mul gen0 gen0 = zero := rfl
theorem gen1_sq : mul gen1 gen1 = zero := rfl
theorem gen2_sq : mul gen2 gen2 = zero := rfl
theorem gen3_sq : mul gen3 gen3 = zero := rfl
theorem gen0_gen1_anti : add (mul gen0 gen1) (mul gen1 gen0) = zero := rfl
theorem gen1_gen2_anti : add (mul gen1 gen2) (mul gen2 gen1) = zero := rfl

/-- Dirac fermion combinations Ψ_± = ψ₁^± + i ψ₂^±,  barΨ_± = ψ₁^± - i ψ₂^± (up to 1/√2). -/
def diracP : Grassmann 4 := add gen0 (scaleGI GI.iUnit gen2)
def diracM : Grassmann 4 := add gen1 (scaleGI GI.iUnit gen3)
def barDiracP : Grassmann 4 := sub gen0 (scaleGI GI.iUnit gen2)
def barDiracM : Grassmann 4 := sub gen1 (scaleGI GI.iUnit gen3)

/-- Pauli exclusion / nilpotency of all four Dirac components: Ψ_±² = 0, barΨ_±² = 0. -/
theorem diracP_sq_zero : mul diracP diracP = zero := rfl
theorem diracM_sq_zero : mul diracM diracM = zero := rfl
theorem barDiracP_sq_zero : mul barDiracP barDiracP = zero := rfl
theorem barDiracM_sq_zero : mul barDiracM barDiracM = zero := rfl

/-- Exact quartic identity:
    (barΨ_+ Ψ_+) (barΨ_- Ψ_-) = +4 * (ψ₁^+ ψ₁^- ψ₂^+ ψ₂^-),
    so with 1/√2 normalization per field, barΨ_+ Ψ_+ barΨ_- Ψ_- = + ψ₁^+ ψ₁^- ψ₂^+ ψ₂^-,
    confirming the unique marginal local 4-fermion interaction has emergent U(1) symmetry. -/
theorem dirac_quartic_eq_majorana :
    mul (mul barDiracP diracP) (mul barDiracM diracM) =
      scaleGI ⟨4, 0⟩ (mul (mul gen0 gen1) (mul gen2 gen3)) := rfl

/-- Top degree-4 monomial e₀ ∧ e₁ ∧ e₂ ∧ e₃. -/
def topMonomial4 : Grassmann 4 := mul (mul gen0 gen1) (mul gen2 gen3)

theorem topMonomial4_val :
    topMonomial4 = (zero, (zero, (zero, (zero, GI.one)))) := rfl

/-- Degree-4 homogeneity predicate in Grassmann 4 (only the top component `x.2.2.2.2` is nonzero). -/
def isDeg4 (x : Grassmann 4) : Prop :=
  x.1 = zero ∧ x.2.1 = zero ∧ x.2.2.1 = zero ∧ x.2.2.2.1 = zero

theorem deg4_unique_spanning (x : Grassmann 4) (hx : isDeg4 x) :
    x = scaleGI x.2.2.2.2 topMonomial4 := by
  rcases x with ⟨x0, ⟨x1, ⟨x2, ⟨x3, x4⟩⟩⟩⟩
  rcases hx with ⟨h0, h1, h2, h3⟩
  dsimp at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3
  rw [topMonomial4_val]
  have hzero : ∀ (m : Nat) (c : GI), scaleGI c (@zero m) = @zero m := by
    intro m c
    induction m with
    | zero => apply GI.ext <;> simp [scaleGI, zero, GI.mul, GI.zero]
    | succ m ihm =>
      change (scaleGI c (@zero m), scaleGI c (@zero m)) = (@zero m, @zero m)
      rw [ihm]
  have hone : scaleGI x4 (one : Grassmann 0) = x4 := by
    rcases x4 with ⟨r, i⟩
    apply GI.ext <;> simp [scaleGI, one, GI.mul, GI.one]
  change ((@zero 3, (@zero 2, (@zero 1, (@zero 0, x4))))) =
         (scaleGI x4 (@zero 3), (scaleGI x4 (@zero 2), (scaleGI x4 (@zero 1),
           (scaleGI x4 (@zero 0), scaleGI x4 (one : Grassmann 0)))))
  rw [hzero 3 x4, hzero 2 x4, hzero 1 x4, hzero 0 x4, hone]

end Grassmann

/-! ## 5. Chiral Ward Identities, Schwinger Bubble Shift & Abel Summation (Pillar 3) -/

/-- Gaussian rationals Q[i] (unreduced pair with nonzero integer denominator). -/
structure GQRat where
  re : Int
  im : Int
  den : Int
  hden : den ≠ 0

namespace GQRat

def eqv (a b : GQRat) : Prop :=
  a.re * b.den = b.re * a.den ∧ a.im * b.den = b.im * a.den

def ofGI (re im : Int) : GQRat := ⟨re, im, 1, by omega⟩

def one : GQRat := ofGI 1 0

def add (a b : GQRat) : GQRat :=
  ⟨a.re * b.den + b.re * a.den, a.im * b.den + b.im * a.den,
   a.den * b.den, Int.mul_ne_zero a.hden b.hden⟩

def sub (a b : GQRat) : GQRat :=
  ⟨a.re * b.den - b.re * a.den, a.im * b.den - b.im * a.den,
   a.den * b.den, Int.mul_ne_zero a.hden b.hden⟩

def mul (a b : GQRat) : GQRat :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re,
   a.den * b.den, Int.mul_ne_zero a.hden b.hden⟩

/-- Inverse chiral Dirac propagator 1 / D_ω(k₀, k₁) = (ω k₁ + i k₀) / (k₀² + k₁²) in Q[i]. -/
def chiralProp (om k0 k1 : Int) (hk : om * k1 * (om * k1) + k0 * k0 ≠ 0) : GQRat :=
  ⟨om * k1, k0, om * k1 * (om * k1) + k0 * k0, hk⟩

/-- General algebraic cancellation in Z[i] for 1/z₁ - 1/z₂ = (z₂ - z₁)/(z₁ z₂):
    if z₂ = z₁ + z₃, then (1/z₃)*(1/z₁ - 1/z₂) = 1/(z₁ z₂) in Q[i]. -/
theorem inv_diff_identity (a1 b1 a3 b3 : Int)
    (h1 : a1 * a1 + b1 * b1 ≠ 0)
    (h2 : (a1 + a3) * (a1 + a3) + (b1 + b3) * (b1 + b3) ≠ 0)
    (h3 : a3 * a3 + b3 * b3 ≠ 0) :
    let p1 : GQRat := ⟨a1, -b1, a1 * a1 + b1 * b1, h1⟩
    let p2 : GQRat := ⟨a1 + a3, -(b1 + b3), (a1 + a3) * (a1 + a3) + (b1 + b3) * (b1 + b3), h2⟩
    let p3 : GQRat := ⟨a3, -b3, a3 * a3 + b3 * b3, h3⟩
    eqv (mul p3 (sub p1 p2)) (mul p1 p2) := by
  intro p1 p2 p3
  let z1 : GI := ⟨a1, b1⟩
  let z3 : GI := ⟨a3, b3⟩
  let z2 : GI := GI.add z1 z3
  let c1 : GI := ⟨a1, -b1⟩
  let c2 : GI := ⟨a1 + a3, -(b1 + b3)⟩
  let c3 : GI := ⟨a3, -b3⟩
  let N1 : Int := a1 * a1 + b1 * b1
  let N2 : Int := (a1 + a3) * (a1 + a3) + (b1 + b3) * (b1 + b3)
  let N3 : Int := a3 * a3 + b3 * b3
  have hc1z1 : GI.mul c1 z1 = ⟨N1, 0⟩ := by
    apply GI.ext <;> simp only [GI.mul, c1, z1, N1, Int.neg_mul]
    · omega
    · rw [Int.mul_comm a1 b1]; omega
  have hc2z2 : GI.mul c2 z2 = ⟨N2, 0⟩ := by
    apply GI.ext <;> simp only [GI.mul, GI.add, c2, z2, z1, z3, N2, Int.neg_mul]
    · omega
    · rw [Int.mul_comm (a1 + a3) (b1 + b3)]; omega
  have hc3z3 : GI.mul c3 z3 = ⟨N3, 0⟩ := by
    apply GI.ext <;> simp only [GI.mul, c3, z3, N3, Int.neg_mul]
    · omega
    · rw [Int.mul_comm a3 b3]; omega
  have hsubz : GI.sub z2 z1 = z3 := by
    apply GI.ext <;> simp only [GI.sub, GI.add, z2, z1, z3] <;> omega
  have hmain : GI.mul c3 (GI.sub (GI.mul c1 ⟨N2, 0⟩) (GI.mul c2 ⟨N1, 0⟩)) =
               GI.mul (GI.mul c1 c2) ⟨N3, 0⟩ := by
    rw [← hc2z2, ← hc1z1]
    have hstep1 : GI.sub (GI.mul c1 (GI.mul c2 z2)) (GI.mul c2 (GI.mul c1 z1)) =
                  GI.mul (GI.mul c1 c2) (GI.sub z2 z1) := by
      rw [← GI.mul_assoc c1 c2 z2, ← GI.mul_assoc c2 c1 z1, GI.mul_comm c2 c1, GI.sub_mul_left]
    rw [hstep1, hsubz, ← GI.mul_assoc, GI.mul_comm c3 (GI.mul c1 c2), GI.mul_assoc, hc3z3]
  have hre := congrArg (fun x => x.re * (N1 * N2)) hmain
  have him := congrArg (fun x => x.im * (N1 * N2)) hmain
  have hL : GI.mul c3 (GI.sub (GI.mul c1 ⟨N2, 0⟩) (GI.mul c2 ⟨N1, 0⟩)) =
            ⟨(mul p3 (sub p1 p2)).re, (mul p3 (sub p1 p2)).im⟩ := by
    apply GI.ext <;> simp only [GI.mul, GI.sub, mul, sub, p1, p2, p3, c1, c2, c3, N1, N2,
      Int.mul_zero, Int.zero_add, Int.sub_zero]
  have hR : GI.mul (GI.mul c1 c2) ⟨N3, 0⟩ =
            ⟨(mul p1 p2).re * N3, (mul p1 p2).im * N3⟩ := by
    rw [GI.mul_scale]; apply GI.ext <;> simp only [GI.mul, mul, p1, p2, c1, c2, N3]
  rw [hL, hR] at hre him
  have hd1 : p1.den = N1 := rfl
  have hd2 : p2.den = N2 := rfl
  have hd3 : p3.den = N3 := rfl
  refine ⟨?_, ?_⟩
  · show (mul p3 (sub p1 p2)).re * (p1.den * p2.den) = (mul p1 p2).re * (p3.den * (p1.den * p2.den))
    rw [hd1, hd2, hd3, ← Int.mul_assoc (mul p1 p2).re]; exact hre
  · show (mul p3 (sub p1 p2)).im * (p1.den * p2.den) = (mul p1 p2).im * (p3.den * (p1.den * p2.den))
    rw [hd1, hd2, hd3, ← Int.mul_assoc (mul p1 p2).im]; exact him

/-- Exact Propagator Partial-Fraction Identity (algebraic core of the Closed Loop Theorem):
    (1 / D_ω(p)) * (1 / D_ω(k) - 1 / D_ω(k + p)) = 1 / (D_ω(k) * D_ω(k + p)). -/
theorem propagator_partial_fraction
    (om k0 k1 p0 p1 : Int)
    (hk  : om * k1 * (om * k1) + k0 * k0 ≠ 0)
    (hkp : om * (k1 + p1) * (om * (k1 + p1)) + (k0 + p0) * (k0 + p0) ≠ 0)
    (hp  : om * p1 * (om * p1) + p0 * p0 ≠ 0) :
    eqv (mul (chiralProp om p0 p1 hp) (sub (chiralProp om k0 k1 hk) (chiralProp om (k0 + p0) (k1 + p1) hkp)))
        (mul (chiralProp om k0 k1 hk) (chiralProp om (k0 + p0) (k1 + p1) hkp)) := by
  have hkp' : (om * k1 + om * p1) * (om * k1 + om * p1) + (-k0 + -p0) * (-k0 + -p0) ≠ 0 := by
    have heq : (om * k1 + om * p1) * (om * k1 + om * p1) + (-k0 + -p0) * (-k0 + -p0) =
               om * (k1 + p1) * (om * (k1 + p1)) + (k0 + p0) * (k0 + p0) := by
      simp only [Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg]
      omega
    rw [heq]; exact hkp
  have hk' : (om * k1) * (om * k1) + (-k0) * (-k0) ≠ 0 := by
    simpa [Int.neg_mul, Int.mul_neg] using hk
  have hp' : (om * p1) * (om * p1) + (-p0) * (-p0) ≠ 0 := by
    simpa [Int.neg_mul, Int.mul_neg] using hp
  have hid := inv_diff_identity (om * k1) (-k0) (om * p1) (-p0) hk' hkp' hp'
  dsimp only at hid
  have heq_p1 : (⟨om * k1, -(-k0), om * k1 * (om * k1) + (-k0) * (-k0), hk'⟩ : GQRat) =
                chiralProp om k0 k1 hk := by
    simp only [chiralProp, Int.neg_neg, Int.neg_mul, Int.mul_neg]
  have heq_p3 : (⟨om * p1, -(-p0), om * p1 * (om * p1) + (-p0) * (-p0), hp'⟩ : GQRat) =
                chiralProp om p0 p1 hp := by
    simp only [chiralProp, Int.neg_neg, Int.neg_mul, Int.mul_neg]
  have heq_p2 : (⟨om * k1 + om * p1, -(-k0 + -p0),
                  (om * k1 + om * p1) * (om * k1 + om * p1) + (-k0 + -p0) * (-k0 + -p0), hkp'⟩ : GQRat) =
                chiralProp om (k0 + p0) (k1 + p1) hkp := by
    have hr : om * k1 + om * p1 = om * (k1 + p1) := (Int.mul_add om k1 p1).symm
    have hi : -(-k0 + -p0) = k0 + p0 := by omega
    have hd : (om * k1 + om * p1) * (om * k1 + om * p1) + (-k0 + -p0) * (-k0 + -p0) =
              om * (k1 + p1) * (om * (k1 + p1)) + (k0 + p0) * (k0 + p0) := by
      rw [hr]; simp only [Int.neg_mul, Int.mul_neg, Int.add_mul, Int.mul_add]; omega
    simp only [chiralProp]; congr 1
  rw [heq_p1, heq_p2, heq_p3] at hid
  exact hid

/-- Normalized SO(2) polarization bubble 4π Π_+^{SO(2)}(p₀, p₁) = (p₁ + i p₀) / (-p₁ + i p₀). -/
def bubbleSO2Plus (p0 p1 : Int) (hp : p0 * p0 + p1 * p1 ≠ 0) : GQRat :=
  ⟨p0 * p0 - p1 * p1, -2 * p0 * p1, p0 * p0 + p1 * p1, hp⟩

/-- Normalized SO(2) polarization bubble 4π Π_-^{SO(2)}(p₀, p₁) = (-p₁ + i p₀) / (p₁ + i p₀). -/
def bubbleSO2Minus (p0 p1 : Int) (hp : p0 * p0 + p1 * p1 ≠ 0) : GQRat :=
  ⟨p0 * p0 - p1 * p1, 2 * p0 * p1, p0 * p0 + p1 * p1, hp⟩

/-- Normalized Hamiltonian polarization bubble 4π Π_+^{Ham}(p₀, p₁) = 2 i p₀ / (-p₁ + i p₀). -/
def bubbleHamPlus (p0 p1 : Int) (hp : p0 * p0 + p1 * p1 ≠ 0) : GQRat :=
  ⟨2 * p0 * p0, -2 * p0 * p1, p0 * p0 + p1 * p1, hp⟩

/-- Exact Schwinger Anomaly Shift Identity:
    4π Π_+^{SO(2)}(p) + 1 = 4π Π_+^{Ham}(p)  (i.e. Π_+^{SO(2)}(p) + 1/(4π) = Π_+^{Ham}(p)). -/
theorem bubble_schwinger_shift (p0 p1 : Int) (hp : p0 * p0 + p1 * p1 ≠ 0) :
    eqv (add (bubbleSO2Plus p0 p1 hp) one) (bubbleHamPlus p0 p1 hp) := by
  simp only [eqv, add, one, ofGI, bubbleSO2Plus, bubbleHamPlus]
  constructor
  · simp only [Int.mul_one, Int.one_mul, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_assoc]
    omega
  · simp only [Int.mul_one, Int.zero_mul, Int.add_zero, Int.mul_assoc]

/-- Exact Constant-Product Identity (Casimir Cancellation in the Euclidean Luttinger Model):
    (4π Π_+^{SO(2)}(p)) * (4π Π_-^{SO(2)}(p)) = 1 for all p ≠ 0,
    so Π_+^{SO(2)}(p) * Π_-^{SO(2)}(p) ≡ 1/(16π²) is independent of p = (p₀, p₁)! -/
theorem bubble_product_constant (p0 p1 : Int) (hp : p0 * p0 + p1 * p1 ≠ 0) :
    eqv (mul (bubbleSO2Plus p0 p1 hp) (bubbleSO2Minus p0 p1 hp)) one := by
  simp only [eqv, mul, one, ofGI, bubbleSO2Plus, bubbleSO2Minus]
  constructor
  · have hzz : GI.mul ⟨p0, p1⟩ ⟨p0, -p1⟩ = ⟨p0 * p0 + p1 * p1, 0⟩ := by
      apply GI.ext <;> simp only [GI.mul, Int.mul_neg]
      · omega
      · rw [Int.mul_comm p1 p0]; omega
    have hz2 : GI.mul ⟨p0, p1⟩ ⟨p0, p1⟩ = ⟨p0 * p0 - p1 * p1, 2 * p0 * p1⟩ := by
      apply GI.ext <;> simp only [GI.mul]
      rw [Int.mul_comm p1 p0, Int.mul_assoc]; omega
    have hcz2 : GI.mul ⟨p0, -p1⟩ ⟨p0, -p1⟩ = ⟨p0 * p0 - p1 * p1, -2 * p0 * p1⟩ := by
      apply GI.ext <;> simp only [GI.mul, Int.neg_mul, Int.mul_neg]
      · omega
      · rw [Int.mul_comm p1 p0, Int.mul_assoc]; omega
    have hprod : GI.mul ⟨p0 * p0 - p1 * p1, -2 * p0 * p1⟩ ⟨p0 * p0 - p1 * p1, 2 * p0 * p1⟩ =
                 GI.mul ⟨p0 * p0 + p1 * p1, 0⟩ ⟨p0 * p0 + p1 * p1, 0⟩ := by
      rw [← hcz2, ← hz2, ← hzz]
      let z : GI := ⟨p0, p1⟩
      let cz : GI := ⟨p0, -p1⟩
      show GI.mul (GI.mul cz cz) (GI.mul z z) = GI.mul (GI.mul z cz) (GI.mul z cz)
      rw [GI.mul_assoc cz cz (GI.mul z z), ← GI.mul_assoc cz z z, GI.mul_comm (GI.mul cz z) z,
          ← GI.mul_assoc cz z (GI.mul cz z), GI.mul_comm cz z]
    have hre := congrArg GI.re hprod
    dsimp [GI.mul] at hre
    simpa [Int.zero_mul, Int.sub_zero, Int.mul_one, Int.one_mul] using hre
  · simp only [Int.mul_one, Int.zero_mul]
    have hcomm : (p0 * p0 - p1 * p1) * (2 * p0 * p1) = (2 * p0 * p1) * (p0 * p0 - p1 * p1) :=
      Int.mul_comm _ _
    simp only [Int.neg_mul]
    rw [hcomm]
    omega

end GQRat

/-! ## 6. Abel Summation (Summation-by-Parts) Eliminating Spurious log(ℓ) Growth -/

def sumNat : Nat → (Nat → Int) → Int
  | 0, _     => 0
  | n + 1, f => sumNat n f + f n

def tailSum (N : Nat) (eta : Nat → Int) (k : Nat) : Int :=
  sumNat N (fun j => if k ≤ j then eta j else 0)

theorem abel_summation_by_parts (N : Nat) (eta df : Nat → Int) :
    sumNat N (fun h => tailSum N eta h * df h) =
      sumNat N (fun j => eta j * sumNat (j + 1) df) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have h_prefix : ∀ k, k ≤ N →
        sumNat k (fun h => tailSum (N + 1) eta h * df h) =
          sumNat k (fun h => tailSum N eta h * df h) + eta N * sumNat k df := by
      intro k hk
      induction k with
      | zero => simp [sumNat, Int.mul_zero]
      | succ k ihk =>
        have hkN : k ≤ N := by omega
        have htail : tailSum (N + 1) eta k = tailSum N eta k + eta N := by
          simp [tailSum, sumNat, hkN]
        simp only [sumNat, ihk hkN, htail, Int.add_mul, Int.mul_add]
        omega
    have h_tailN : tailSum (N + 1) eta N = eta N := by
      have hzero : ∀ k, k ≤ N → sumNat k (fun j => if N ≤ j then eta j else 0) = 0 := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          have : ¬ (N ≤ k) := by omega
          simp [sumNat, ihk (by omega), this]
      simp [tailSum, sumNat, hzero N (Nat.le_refl N)]
    simp only [sumNat, h_prefix N (Nat.le_refl N), h_tailN, ih, Int.mul_add]
    omega

end C1Universality
