import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Common
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Definitions used by the statements

All algebras are finite-dimensional complex vector spaces `Fin n → ℂ` with a multilinear
product given by structure constants in the standard basis `e₀, …, e_{n-1}`
(the paper's `e₁, …, eₙ`; Lean counts from `0`).
-/

namespace MBLean
open Finset

/-! ## Binary algebras -/

/-- Structure constants of a complex algebra of dimension `n`:
`eᵢ eⱼ = ∑ₖ c i j k • eₖ`. -/
abbrev SC (n : ℕ) := Fin n → Fin n → Fin n → ℂ

/-- The product of two vectors, given by their coordinates. -/
def mul {n : ℕ} (c : SC n) (x y : Fin n → ℂ) : Fin n → ℂ :=
  fun k => ∑ i, ∑ j, x i * y j * c i j k

/-- Definition 1. `b` is a *multiplicative basis*: a basis such that every product `bᵢ bⱼ` is a
scalar multiple (the scalar `0` allowed) of some basis vector `bₖ`. -/
def IsMultBasis {n : ℕ} (c : SC n) (b : Fin n → Fin n → ℂ) : Prop :=
  LinearIndependent ℂ b ∧ ∀ i j, ∃ k, ∃ t : ℂ, mul c (b i) (b j) = t • b k

/-- The algebra has a multiplicative basis. -/
def HasMultBasis {n : ℕ} (c : SC n) : Prop := ∃ b, IsMultBasis c b

/-- The algebras `c` and `d` (on the same space) are isomorphic. -/
def Iso {n : ℕ} (c d : SC n) : Prop :=
  ∃ φ : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ x y, φ (mul c x y) = mul d (φ x) (φ y)

/-- The algebra `c` is isomorphic to a subalgebra of the algebra `d`:
there is an injective linear map compatible with the products. -/
def Embeds {n N : ℕ} (c : SC n) (d : SC N) : Prop :=
  ∃ φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ), Function.Injective φ ∧
    ∀ x y, φ (mul c x y) = mul d (φ x) (φ y)

/-- The opposite algebra: `x ·ₒₚ y = y x`. -/
def op {n : ℕ} (c : SC n) : SC n := fun i j k => c j i k

/-- A two-dimensional algebra given by the coordinate vectors of `e₁e₁, e₁e₂, e₂e₁, e₂e₂`. -/
def tab2 (p11 p12 p21 p22 : Fin 2 → ℂ) : SC 2 := ![![p11, p12], ![p21, p22]]

/-- An algebra given by a table `eᵢ eⱼ = L i j • e_{K i j}` (one basis vector per product). -/
def tabT {n : ℕ} (K : Fin n → Fin n → Fin n) (L : Fin n → Fin n → ℂ) : SC n :=
  fun i j k => if k = K i j then L i j else 0

/-- The standard basis `e₀, …, e_{n-1}`. -/
def stdB (n : ℕ) : Fin n → Fin n → ℂ := fun i => Pi.single i 1

/-- The algebra is associative: `(xy)z = x(yz)` for all `x, y, z`. -/
def IsAssoc {n : ℕ} (c : SC n) : Prop := ∀ x y z, mul c (mul c x y) z = mul c x (mul c y z)

/-- The algebra is commutative. -/
def IsComm {n : ℕ} (c : SC n) : Prop := ∀ x y, mul c x y = mul c y x

/-- The algebra is anticommutative. -/
def IsAnticomm {n : ℕ} (c : SC n) : Prop := ∀ x y, mul c x y = - mul c y x

/-! ## Zariski closure and degenerations -/

/-- The structure constants as a point of `ℂ^{n³}`. -/
def pt {n : ℕ} (c : SC n) : Fin n × Fin n × Fin n → ℂ := fun p => c p.1 p.2.1 p.2.2

/-- Zariski closure of a set of algebras in the space `ℂ^{n³}` of structure constants: the points
where every polynomial vanishing on the set vanishes. -/
def ZarClosure {n : ℕ} (S : Set (SC n)) : Set (SC n) :=
  {d | ∀ P : MvPolynomial (Fin n × Fin n × Fin n) ℂ,
      (∀ c ∈ S, MvPolynomial.eval (pt c) P = 0) → MvPolynomial.eval (pt d) P = 0}

/-- A set of algebras is (Zariski) closed in `ℂ^{n³}`. -/
def ZarClosed {n : ℕ} (S : Set (SC n)) : Prop := ZarClosure S ⊆ S

/-- `c` degenerates to `d`: `d` lies in the Zariski closure of the orbit of `c`
(the orbit is the set of algebras isomorphic to `c`). -/
def Degenerates {n : ℕ} (c d : SC n) : Prop := d ∈ ZarClosure {e | Iso c e}

/-! ## Quasi-multiplicative bases -/

/-- Quasi-multiplicative basis (before Proposition 10): `A = V ⊕ W` as vector spaces, `W ≠ 0`, and
a basis `e₀, …, e_{m-1}` of `W` with
(1) each `eᵢeⱼ` lies in some `ℂeₖ` or in `V`;
(2) for each `i` there are `j, j'` with `eᵢV ⊆ ℂeⱼ` and `Veᵢ ⊆ ℂe_{j'}`;
(3) `VV ⊆ ℂeₖ` for some `k`, or `VV ⊆ V`. -/
def HasQuasiMultBasis {n : ℕ} (c : SC n) : Prop :=
  ∃ (V W : Submodule ℂ (Fin n → ℂ)) (m : ℕ) (e : Fin m → Fin n → ℂ),
    IsCompl V W ∧ W ≠ ⊥ ∧ LinearIndependent ℂ e ∧ Submodule.span ℂ (Set.range e) = W ∧
    (∀ i j, (∃ k, ∃ t : ℂ, mul c (e i) (e j) = t • e k) ∨ mul c (e i) (e j) ∈ V) ∧
    (∀ i, (∃ j, ∀ v ∈ V, ∃ t : ℂ, mul c (e i) v = t • e j) ∧
          (∃ j, ∀ v ∈ V, ∃ t : ℂ, mul c v (e i) = t • e j)) ∧
    ((∃ k, ∀ v ∈ V, ∀ w ∈ V, ∃ t : ℂ, mul c v w = t • e k) ∨
      (∀ v ∈ V, ∀ w ∈ V, mul c v w ∈ V))

/-! ## Operations of arbitrary arity -/

/-- Structure constants of an `m`-ary operation on `ℂ^N`:
`μ(e_{i 0}, …, e_{i (m-1)}) = ∑ₖ c i k • eₖ`. -/
abbrev SCm (N m : ℕ) := (Fin m → Fin N) → Fin N → ℂ

/-- The value of an `m`-ary multilinear operation on `m` vectors. -/
def mulm {N m : ℕ} (c : SCm N m) (x : Fin m → Fin N → ℂ) : Fin N → ℂ :=
  fun k => ∑ i : Fin m → Fin N, (∏ r, x r (i r)) * c i k

/-- An algebra of type `(m₀, …, m_{K-1})` on `ℂ^N`: one `m s`-ary operation for each `s`. -/
abbrev SCT (N K : ℕ) (m : Fin K → ℕ) := ∀ s : Fin K, SCm N (m s)

/-- A multiplicative basis of an algebra of type `m`: every value of every operation on basis
vectors is a scalar multiple of a basis vector. -/
def IsMultBasisT {N K : ℕ} {m : Fin K → ℕ} (c : SCT N K m) (b : Fin N → Fin N → ℂ) : Prop :=
  LinearIndependent ℂ b ∧
    ∀ s (i : Fin (m s) → Fin N), ∃ k, ∃ t : ℂ, mulm (c s) (fun r => b (i r)) = t • b k

def HasMultBasisT {N K : ℕ} {m : Fin K → ℕ} (c : SCT N K m) : Prop := ∃ b, IsMultBasisT c b

/-- `c` is isomorphic to a subalgebra of `d` (both of type `m`). -/
def EmbedsT {n N K : ℕ} {m : Fin K → ℕ} (c : SCT n K m) (d : SCT N K m) : Prop :=
  ∃ φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ), Function.Injective φ ∧
    ∀ s (x : Fin (m s) → Fin n → ℂ), φ (mulm (c s) x) = mulm (d s) (fun r => φ (x r))

/-- A canonical multiplicative basis of an `m`-ary algebra (before Theorem 2): multiplicative, and
`μ(bᵢ, …, bᵢ) ∈ {0, b₀, …, b_{N-1}}` for every `i`. -/
def IsCanonical {N m : ℕ} (c : SCm N m) (b : Fin N → Fin N → ℂ) : Prop :=
  IsMultBasisT (K := 1) (m := fun _ => m) (fun _ => c) b ∧
    ∀ i, mulm c (fun _ => b i) = 0 ∨ ∃ k, mulm c (fun _ => b i) = b k

/-! ## Rows of Table 1 used below (the paper's `e₁, e₂` are `![1,0], ![0,1]`) -/

def A01 : SC 2 := tab2 0 0 ![1, 0] 0
def A02 (α : ℂ) : SC 2 := tab2 0 ![1, 0] ![α, 0] 0
def A03 : SC 2 := tab2 0 ![1, 0] ![0, 1] 0
def A04 : SC 2 := tab2 0 ![0, 1] ![1, 0] 0
def A05 : SC 2 := tab2 0 0 0 ![1, 0]
def A06 : SC 2 := tab2 0 0 ![1, 0] ![1, 0]
def A07 : SC 2 := tab2 0 0 ![0, 1] ![1, 0]
def A08 (α : ℂ) : SC 2 := tab2 0 ![1, 0] ![α, 0] ![1, 0]
def A09 (α : ℂ) : SC 2 := tab2 0 ![1, 0] ![0, α] ![1, 0]
def A10 (α : ℂ) : SC 2 := tab2 0 ![0, 1] ![α, 0] ![1, 0]
def A11 (α : ℂ) : SC 2 := tab2 0 ![0, 1] ![0, α] ![1, 0]
def A12 (α β : ℂ) : SC 2 := tab2 0 ![α, 0] ![β, 0] ![0, 1]
def A13 (α : ℂ) : SC 2 := tab2 0 ![α, 0] ![0, 1] ![0, 1]
def A14 (α : ℂ) : SC 2 := tab2 0 ![0, 1] ![α, 0] ![0, 1]
def A15 (α : ℂ) : SC 2 := tab2 0 ![0, 1] ![0, α] ![0, 1]
def A16 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![α, 0] ![β, 0] ![1, 0]
def A17 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![α, 0] ![0, β] ![1, 0]
def A18 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![0, α] ![β, 0] ![1, 0]
def A19 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![0, α] ![0, β] ![1, 0]
def A20 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![α, 0] ![β, 0] ![0, 1]
def A21 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![α, 0] ![0, β] ![0, 1]
def A22 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![0, α] ![β, 0] ![0, 1]
def A23 (α β : ℂ) : SC 2 := tab2 ![0, 1] ![α, 0] ![β, 0] ![1, 0]
def A24 (α β : ℂ) : SC 2 := tab2 ![0, 1] ![α, 0] ![0, β] ![1, 0]
def A25 (α β : ℂ) : SC 2 := tab2 ![0, 1] ![0, α] ![β, 0] ![1, 0]

/-! ## Algebras of the Kaygorodov–Volkov list (Table 2) used below -/

def KA1 (α : ℂ) : SC 2 := tab2 ![1, 1] ![0, α] ![0, 1 - α] 0
def KA3 : SC 2 := tab2 ![0, 1] 0 0 0
def KC (α β : ℂ) : SC 2 := tab2 ![0, 1] ![1 - α, β] ![α, -β] ![0, 1]
def KD4 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![1 - α, β] ![α, 1 - β] 0
def KE4 : SC 2 := tab2 ![1, 0] ![1, 1] 0 ![0, 1]

end MBLean

namespace MBLean

/-- `f` has no Jordan block of size `≥ 2` with a non-zero eigenvalue:
for every `λ ≠ 0`, `ker (f - λ)² = ker (f - λ)`. -/
def NoJordan {N : ℕ} (f : (Fin N → ℂ) → (Fin N → ℂ)) : Prop :=
  ∀ l : ℂ, l ≠ 0 → ∀ v, f (f v - l • v) - l • (f v - l • v) = 0 → f v - l • v = 0

/-- The operator `T^{s,r}_x(y) = μ_s(x, …, x, y, x, …, x)` (`y` in position `r`). -/
def Top {N K : ℕ} {m : Fin K → ℕ} (c : SCT N K m) (s : Fin K) (r : Fin (m s))
    (x : Fin N → ℂ) : (Fin N → ℂ) → (Fin N → ℂ) :=
  fun y => mulm (c s) (Function.update (fun _ => x) r y)

/-- The set `S(A)` of Corollary 44. -/
def SA {N K : ℕ} {m : Fin K → ℕ} (c : SCT N K m) : Set (Fin N → ℂ) :=
  {x | ∀ s r, NoJordan (Top c s r x)}

/-- `S(A)` for a binary algebra: `L_x` and `R_x` have no such Jordan block. -/
def SA2 {N : ℕ} (c : SC N) : Set (Fin N → ℂ) :=
  {x | NoJordan (mul c x) ∧ NoJordan (fun y => mul c y x)}

/-- The algebra of Example 11 in the basis `v₁, v₂, e`:
`v₁v₁ = v₁ + v₂`, `v₁v₂ = v₂`, `ee = v₁`. -/
def C11 : SC 3 := ![![![1, 1, 0], ![0, 1, 0], 0], ![0, 0, 0], ![0, 0, ![1, 0, 0]]]

/-- The four-dimensional algebra of Corollary 35 in the basis `g₀, g₁, g₂, g₃`. -/
def G4 : SC 4 :=
  tabT ![![0, 3, 1, 1], ![3, 0, 0, 0], ![3, 3, 0, 3], ![3, 0, 0, 0]]
       ![![1, 1, -1, 1], ![-2, 0, 0, 0], ![-3, -1, 1, 1], ![2, 0, 0, 0]]

/-- The ternary operation of Example 47: `μ(x, y, z) = (xy)z` with the product of `KA1(1)`. -/
def C47 : SCT 2 1 (fun _ => 3) := fun _ i k =>
  mul (KA1 1) (mul (KA1 1) (Pi.single (i 0) 1) (Pi.single (i 1) 1)) (Pi.single (i 2) 1) k

/-- An embedding of a 2-dimensional algebra into a 3-dimensional one with multiplicative standard
basis, given by the matrix `M` whose columns are the images of `e₁, e₂`. -/
def EmbedVia (c : SC 2) (d : SC 3) (M : Matrix (Fin 3) (Fin 2) ℂ) : Prop :=
  IsMultBasis d (stdB 3) ∧ Function.Injective M.mulVecLin ∧
    ∀ x y, M.mulVec (mul c x y) = mul d (M.mulVec x) (M.mulVec y)

end MBLean
