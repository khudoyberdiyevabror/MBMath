import MBLean.Claims
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Statements of the results of Section 2 and of the open-questions section

One `def <id>.Claim : Prop` per result, with the paper's text as docstring. Conventions:
`τ = (m₀, …, m_{K-1})` is `m : Fin K → ℕ`; the paper's indices `1, 2, 3` are `0, 1, 2`.
-/

set_option linter.all false
namespace MBLean
open Finset Function

/-- The value `∏ᵣ φ_{i r}(u r)` of the tensor `φ_{i 0} ⊗ ⋯ ⊗ φ_{i (m-1)}` at `(u 0, …, u (m-1))`. -/
def tens {n M m : ℕ} (φ : Fin M → Module.Dual ℂ (Fin n → ℂ)) (i : Fin m → Fin M)
    (u : Fin m → Fin n → ℂ) : ℂ := ∏ r, φ (i r) (u r)

/-- Condition (14) for an operation `μ` (structure constants `c`), forms `φ` and labelling `κ`:
for every `l`, `φ_l ∘ μ` is a linear combination of the tensors `φ_{i₁} ⊗ ⋯ ⊗ φ_{i_m}` with
`κ(i) = l`. -/
def Crit {n M m : ℕ} (c : SCm n m) (φ : Fin M → Module.Dual ℂ (Fin n → ℂ))
    (κ : (Fin m → Fin M) → Fin M) : Prop :=
  ∀ l, ∃ lam : (Fin m → Fin M) → ℂ, ∀ u : Fin m → Fin n → ℂ,
    φ l (mulm c u) = ∑ i, if κ i = l then lam i * tens φ i u else 0

/-! ## Section 2 -/

/-- Remark 18. The multiplicative basis of `B` is governed by the magma structure on
`S = {1,…,n}²` with the `m`-ary operations `((i₁,k₁),…,(i_m,k_m)) ↦ (k₁,k_m)` (the value may be
chosen arbitrarily when the product vanishes); only the scalars `c^{s,k}_{i₁…i_m}` depend on `A`.
Since some two-dimensional algebras have no multiplicative basis, the dimension `n²` cannot be
replaced by `n`.

(Formalized: the claim about `n` for the type `(2)`, `n = 2`. The first sentence describes the
construction in the proof of Theorem 17 and claims nothing beyond Theorem 17.) -/
def rem_18.Claim : Prop :=
  ∃ c : SC 2, ¬ HasMultBasis c ∧ ∀ d : SC 2, HasMultBasis d → ¬ Embeds c d

/-- Remark 19. The hypothesis `m_s ≥ 2` cannot be dropped. Let `A = ℂ²` with one unary operation
`φ` given by the Jordan block `φ(a₁) = a₁`, `φ(a₂) = a₁ + a₂`. … Consequently `A` is not a
subalgebra of a finite-dimensional algebra with a multiplicative basis. -/
def rem_19.Claim : Prop :=
  ∀ (N : ℕ) (d : SCT N 1 (fun _ => 1)), HasMultBasisT d → ¬ EmbedsT jordan1 d

/-- Lemma 20. Let `A` be an algebra of type `τ` over `ℂ` with operations `μ_s`. Then `A` is
isomorphic to a subalgebra of an `N`-dimensional algebra of type `τ` with a multiplicative basis
if and only if there exist linear forms `φ₁, …, φ_N ∈ A*` spanning `A*` and maps
`κ_s : {1,…,N}^{m_s} → {1,…,N}` such that for all `s` and `l` the `m_s`-linear form `φ_l ∘ μ_s`
lies in `Span{φ_{i₁} ⊗ ⋯ ⊗ φ_{i_{m_s}} : κ_s(i₁,…,i_{m_s}) = l}`. -/
def lem_20.Claim : Prop :=
  ∀ (n N K : ℕ) (m : Fin K → ℕ), (∀ s, 2 ≤ m s) → ∀ c : SCT n K m,
    (∃ d : SCT N K m, HasMultBasisT d ∧ EmbedsT c d) ↔
    ∃ φ : Fin N → Module.Dual ℂ (Fin n → ℂ), Submodule.span ℂ (Set.range φ) = ⊤ ∧
      ∃ κ : ∀ s, (Fin (m s) → Fin N) → Fin N, ∀ s, Crit (c s) φ (κ s)

/-- Lemma 21. Let `τ = (m₁,…,m_k)` with `m_s ≥ 2` for all `s`. Then some two-dimensional complex
algebra of type `τ` has no multiplicative basis. In particular `N_τ(2) ≥ 3`.

(`k ≥ 1`: a type has at least one operation; with no operations every basis is multiplicative.) -/
def lem_21.Claim : Prop :=
  ∀ (K : ℕ) (m : Fin K → ℕ), 0 < K → (∀ s, 2 ≤ m s) →
    (∃ c : SCT 2 K m, ¬ HasMultBasisT c) ∧ 3 ≤ NT K m 2

/-- Lemma 22. Let `dim A = 2` and let `φ₁, φ₂, φ₃ ∈ A*` be pairwise non-proportional. For every
`m ≥ 3` there are pairwise disjoint sets `G₁, G₂, G₃ ⊆ {1,2,3}^m` such that, for each `l`, the
tensors `φ_{i₁} ⊗ ⋯ ⊗ φ_{i_m}`, `(i₁,…,i_m) ∈ G_l`, span `(A*)^{⊗m}`.

(Spanning: every `m`-linear form on `A` is a linear combination of them.) -/
def lem_22.Claim : Prop :=
  ∀ φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ), FrameI φ → ∀ m, 3 ≤ m →
    ∃ G : Fin 3 → Finset (Fin m → Fin 3),
      (∀ l l', l ≠ l' → Disjoint (G l) (G l')) ∧
      ∀ l, ∀ f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => Fin 2 → ℂ) ℂ,
        ∃ lam : (Fin m → Fin 3) → ℂ, ∀ u, f u = ∑ i ∈ G l, lam i * tens φ i u

/-- Proposition 23. Let `τ = (m₁,…,m_k)` with all `m_s ≥ 3`. Then `N_τ(2) = 3`. -/
def prop_23.Claim : Prop :=
  ∀ (K : ℕ) (m : Fin K → ℕ), 0 < K → (∀ s, 3 ≤ m s) → NT K m 2 = 3

/-- The algebra `c` written in the basis `(x, y)` (columns of an invertible matrix `P`):
the structure constants of the algebra `d` with `P` an isomorphism `d → c`. -/
def InBasis (c d : SC 2) (P : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsUnit P.det ∧ ∀ u v, P.mulVec (mul d u v) = mul c (P.mulVec u) (P.mulVec v)

/-- Lemma 25. Let `A` be a two-dimensional complex algebra. Then either `A` has a multiplicative
basis, or `A` has a basis `x, y` such that one of the hypotheses (A)–(E) of Lemma 24 holds for
`A` or for `A^op`. -/
def lem_25.Claim : Prop :=
  ∀ c : SC 2, HasMultBasis c ∨
    ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (d : SC 2),
      (InBasis c d P ∧ (hypA d ∨ hypB d ∨ hypC d ∨ hypD d ∨ hypE d)) ∨
      (InBasis (op c) d P ∧ (hypA d ∨ hypB d ∨ hypC d ∨ hypD d ∨ hypE d))

/-- Corollary 26. Let `A` be a two-dimensional complex algebra. Then `A` has a basis `x, y` and
there is a labelling `κ : {1,2,3}² → {1,2,3}` such that the forms `φ₁ = x*`, `φ₂ = y*` and
`φ₃ = x* + y*` satisfy the conditions of Lemma 20. In particular `A` embeds into a
three-dimensional algebra with a multiplicative basis in such a way that the three coordinate forms
of the embedding are non-zero and pairwise non-proportional (a frame of type (I)).

(`x*, y*` are the dual basis of a basis `x, y`; equivalently, any two linearly independent forms.
The embedding is written with the multiplicative basis as the standard basis of `ℂ³`.) -/
def cor_26.Claim : Prop :=
  ∀ c : SC 2,
    (∃ ψ : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ), LinearIndependent ℂ ψ ∧
      ∃ κ : (Fin 2 → Fin 3) → Fin 3,
        Crit (m := 2) (fun i k => c (i 0) (i 1) k) ![ψ 0, ψ 1, ψ 0 + ψ 1] κ) ∧
    ∃ (d : SC 3) (ι : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)),
      IsMultBasis d (stdB 3) ∧ Injective ι ∧ (∀ x y, ι (mul c x y) = mul d (ι x) (ι y)) ∧
      FrameI (fun l => (LinearMap.proj l).comp ι)

/-- Theorem 27. Let `τ = (m₁,…,m_k)` with all `m_s ≥ 2`, and let `b` be the number of indices `s`
with `m_s = 2`. If `b ≤ 1`, then every two-dimensional complex algebra of type `τ` is isomorphic to
a subalgebra of a three-dimensional algebra of type `τ` with a multiplicative basis, and
`N_τ(2) = 3`. In particular, for `τ = (2)` every two-dimensional complex algebra is isomorphic to a
subalgebra of a three-dimensional algebra with a multiplicative basis, and `N(2) = 3`. -/
def thm_27.Claim : Prop :=
  (∀ (K : ℕ) (m : Fin K → ℕ), 0 < K → (∀ s, 2 ≤ m s) → nbin m ≤ 1 →
    (∀ c : SCT 2 K m, ∃ d : SCT 3 K m, HasMultBasisT d ∧ EmbedsT c d) ∧ NT K m 2 = 3) ∧
  (∀ c : SC 2, EmbMB c 3) ∧ Nn 2 = 3

/-- Lemma 28. For every frame `Φ` and every `κ`: `dim L(Φ,κ) ≤ 5` in types (I) and (II), and
`dim L(Φ,κ) ≤ 4` in type (III). -/
def lem_28.Claim : Prop :=
  ∀ (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : Fin 3 → Fin 3 → Fin 3),
    ((FrameI Φ ∨ FrameII Φ) → Module.finrank ℂ (Lspace Φ κ) ≤ 5) ∧
    (FrameIII Φ → Module.finrank ℂ (Lspace Φ κ) ≤ 4)

/-- The two-dimensional algebras of type `m` embeddable into a 3-dimensional algebra of type `m`
with a multiplicative basis, as a set of points of the space of structure constants. -/
def Emb3 {K : ℕ} (m : Fin K → ℕ) : Set ((Σ s : Fin K, (Fin (m s) → Fin 2) × Fin 2) → ℂ) :=
  {p | ∃ c : SCT 2 K m, p = ptT c ∧ ∃ d : SCT 3 K m, HasMultBasisT d ∧ EmbedsT c d}

/-- Theorem 29. Let `τ = (m₁,…,m_k)` with all `m_s ≥ 2`, let `b` be the number of indices `s` with
`m_s = 2`, and let `D = ∑_s 2^{m_s+1}`. If `b ≥ 2`, then the two-dimensional complex algebras of
type `τ` that are isomorphic to a subalgebra of a 3-dimensional algebra of type `τ` with a
multiplicative basis form a constructible subset of dimension at most `D − 3b + 3` in the
`D`-dimensional space of all two-dimensional algebras of type `τ`; in particular a generic algebra
of type `τ` is not such a subalgebra, and `N_τ(2) = 4`. -/
def thm_29.Claim : Prop :=
  ∀ (K : ℕ) (m : Fin K → ℕ), (∀ s, 2 ≤ m s) → 2 ≤ nbin m →
    IsConstr (Emb3 m) ∧ zdim (Emb3 m) ≤ ((Dτ m - 3 * nbin m + 3 : ℕ) : ℕ∞) ∧
    GenericNot (Emb3 m) Set.univ ∧ NT K m 2 = 4

/-- Theorem B (B). For two-dimensional algebras of type `τ = (m₁,…,m_k)`, the least dimension
`N_τ(2)` of such an ambient algebra is `3` if at most one `m_s` equals `2`, and `4` otherwise; in
particular `N(2) = 3`. -/
def thmB_b.Claim : Prop :=
  (∀ (K : ℕ) (m : Fin K → ℕ), 0 < K → (∀ s, 2 ≤ m s) →
    (nbin m ≤ 1 → NT K m 2 = 3) ∧ (2 ≤ nbin m → NT K m 2 = 4)) ∧ Nn 2 = 3

/-! ## Open questions section -/

/-- Proposition 33. Let `N(n)` be the smallest number such that every complex `n`-dimensional
algebra is a subalgebra of an `N(n)`-dimensional algebra with a multiplicative basis. Then
`N(n)² + (n−1)N(n) ≥ n³`; in particular `N(n) ≥ n^{3/2} − (n−1)/2`, and `N(n) ≤ n²` by
Theorem 17.

(Formalized for `n ≥ 1`: an algebra has positive dimension. For `n = 0` the second inequality
would read `1/2 ≤ 0`.) -/
def prop_33.Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ^ 3 ≤ Nn n ^ 2 + (n - 1) * Nn n ∧
    (n : ℝ) ^ ((3 : ℝ) / 2) - ((n : ℝ) - 1) / 2 ≤ Nn n ∧ Nn n ≤ n ^ 2

/-- Proposition 34. Let `A` be an `n`-dimensional algebra and `D = ℂe` with `e² = eA = Ae = 0`,
then (A) `A ⊕ D` has a quasi-multiplicative basis; hence `N_q(n) ≤ min{n+1, N(n)}`.
(B) `N(n−1) ≤ N_qm(n) ≤ N(n)` for `n ≥ 2`. (C) `N_q(1) = N(1) = 1`, `N_q(2) = N(2) = 3`,
`N_q(3) = 4` and `N_qm(2) = 2`.

(`n ≥ 1` in (A): an algebra has positive dimension; for `n = 0`, `N(0) = 0 < 1 = N_q(0)`.) -/
def prop_34.Claim : Prop :=
  (∀ n, 1 ≤ n → (∀ c : SC n, HasQuasiMultBasis (dsum c D0)) ∧ Nq n ≤ min (n + 1) (Nn n)) ∧
  (∀ n, 2 ≤ n → Nn (n - 1) ≤ Nqm n ∧ Nqm n ≤ Nn n) ∧
  (Nq 1 = 1 ∧ Nn 1 = 1 ∧ Nq 2 = 3 ∧ Nn 2 = 3 ∧ Nq 3 = 4 ∧ Nqm 2 = 2)

/-- Corollary 36. `N_qm(n) ≥ (n−1)^{3/2} − (n−2)/2` for `n ≥ 3`. Hence `N_qm(n) > n+1 ≥ N_q(n)` for
`n ≥ 5`, and `N_qm(n) > n+1` for `n ≥ 4` if Conjecture 2 (`N(n) = n² − n + 1` for `n ≥ 2`)
holds. -/
def cor_36.Claim : Prop :=
  (∀ n : ℕ, 3 ≤ n → ((n : ℝ) - 1) ^ ((3 : ℝ) / 2) - ((n : ℝ) - 2) / 2 ≤ Nqm n) ∧
  (∀ n : ℕ, 5 ≤ n → n + 1 < Nqm n ∧ Nq n ≤ n + 1) ∧
  ((∀ n : ℕ, 2 ≤ n → Nn n = n ^ 2 - n + 1) → ∀ n : ℕ, 4 ≤ n → n + 1 < Nqm n)

/-- The points of `ℂ^{n³}` of the algebras with a multiplicative basis among those satisfying `P`. -/
def MBset (n : ℕ) (P : SC n → Prop) : Set (Fin n × Fin n × Fin n → ℂ) :=
  {p | ∃ c : SC n, p = pt c ∧ P c ∧ HasMultBasis c}

/-- The points of the algebras satisfying `P`. -/
def Allset (n : ℕ) (P : SC n → Prop) : Set (Fin n × Fin n × Fin n → ℂ) :=
  {p | ∃ c : SC n, p = pt c ∧ P c}

/-- Proposition 37. Over `ℂ`, the `n`-dimensional algebras with a multiplicative basis form a
subset of dimension at most `2n² − n` of the `n³`-dimensional space of all algebras. The
commutative ones form a subset of dimension at most `(3n² − n)/2` of the `n²(n+1)/2`-dimensional
space of commutative algebras, and the anticommutative ones form a subset of dimension at most
`3n(n−1)/2` of the `n²(n−1)/2`-dimensional space of anticommutative algebras. Consequently, for
`n ≥ 2` a generic algebra and a generic commutative algebra have no multiplicative basis, and for
`n ≥ 4` a generic anticommutative algebra has none. -/
def prop_37.Claim : Prop :=
  ∀ n : ℕ,
    zdim (MBset n fun _ => True) ≤ ((2 * n ^ 2 - n : ℕ) : ℕ∞) ∧
    zdim (MBset n IsComm) ≤ (((3 * n ^ 2 - n) / 2 : ℕ) : ℕ∞) ∧
    zdim (MBset n IsAnticomm) ≤ ((3 * n * (n - 1) / 2 : ℕ) : ℕ∞) ∧
    (2 ≤ n → GenericNot (MBset n fun _ => True) (Allset n fun _ => True) ∧
      GenericNot (MBset n IsComm) (Allset n IsComm)) ∧
    (4 ≤ n → GenericNot (MBset n IsAnticomm) (Allset n IsAnticomm))

/-- Proposition 38. For every `n` the set of finite values of `N(A)` over the `n`-dimensional
algebras `A` is bounded, so `M(n) < ∞`, and `M(n) ≥ N(ℂⁿ)`. -/
def prop_38.Claim : Prop :=
  ∀ n : ℕ, (∃ B : ℕ, ∀ c : SC n, NMB c ≠ ⊤ → NMB c ≤ B) ∧ Mn n < ⊤ ∧ NMB (Cn n) ≤ Mn n

/-- `b` extended by the vector `e` of `D`: a basis of `A ⊕ D`. -/
def extBasis {n : ℕ} (b : Fin n → Fin n → ℂ) : Fin (n + 1) → Fin (n + 1) → ℂ :=
  Fin.lastCases (Pi.single (Fin.last n) 1) (fun i => Fin.lastCases 0 (b i))

/-- Remark 39. If `D` is the one-dimensional algebra with `D² = 0`, every multiplicative basis of
`A` together with a vector of `D` is a multiplicative basis of the direct sum of algebras
`A ⊕ D`, but `N(A ⊕ D)` may be infinite: for instance `ℂ ⊕ D ≅ A₁₂^{0,0}` has infinitely many
multiplicative bases, although `N(ℂ) = 1`. -/
def rem_39.Claim : Prop :=
  (∀ (n : ℕ) (c : SC n) (b : Fin n → Fin n → ℂ), IsMultBasis c b →
    IsMultBasis (dsum c D0) (extBasis b)) ∧
  Iso (dsum (Cn 1) D0) (A12 0 0) ∧ NMB (dsum (Cn 1) D0) = ⊤ ∧ NMB (Cn 1) = 1

/-- Proposition 40 (A). `N(ℂⁿ) ≥ n!` for every `n ≥ 1`. -/
def prop_40a.Claim : Prop := ∀ n : ℕ, 1 ≤ n → ((n.factorial : ℕ) : ℕ∞) ≤ NMB (Cn n)

/-- Proposition 40 (B). `N(ℂ³) = 32`. In particular `M(3) ≥ 32 > 3²`, so the finite values of
`N(A)` for `n`-dimensional algebras are not contained in `{0,1,…,n²}`. -/
def prop_40b.Claim : Prop := NMB (Cn 3) = 32 ∧ 32 ≤ Mn 3 ∧ (3 ^ 2 : ℕ∞) < 32

/-- The lines `ℂbᵢ`, `ℂbⱼ` multiply into the line `ℂbₖ` with a non-zero product. -/
def LMul {n : ℕ} (c : SC n) (b : Fin n → Fin n → ℂ) (i j k : Fin n) : Prop :=
  ∃ t : ℂ, t ≠ 0 ∧ mul c (b i) (b j) = t • b k

/-- Two multiplicative bases have isomorphic semigroups `T` (lines together with `0`). -/
def SameType {n : ℕ} (c : SC n) (b b' : Fin n → Fin n → ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j k,
    (LMul c b i j k ↔ LMul c b' (σ i) (σ j) (σ k)) ∧
    (mul c (b i) (b j) = 0 ↔ mul c (b' (σ i)) (b' (σ j)) = 0)

/-- Proposition 41 (structure). A multiplicative basis of `ℂⁿ` is the same as a commutative
semigroup `T` with zero and `n+1` elements, isomorphic to a semilattice of abelian groups, together
with an isomorphism onto `ℂⁿ` of a twisted contracted semigroup algebra `ℂ₀^λ[T]`, in which
`v_s v_t = λ_{s,t} v_{st}`.

(Formalized, first direction: the lines of a multiplicative basis of `ℂⁿ`, with `0`, form a
commutative semigroup in which every element lies in a subgroup, i.e. a semilattice of abelian
groups: an idempotent line `e` with `i·e = i` and an inverse line `k` with `i·k = e`.) -/
def prop_41a.Claim : Prop :=
  ∀ (n : ℕ) (b : Fin n → Fin n → ℂ), IsMultBasis (Cn n) b →
    (∀ i j, ∃ k, ∃ t : ℂ, mul (Cn n) (b i) (b j) = t • b k) ∧
    (∀ i j, mul (Cn n) (b i) (b j) = mul (Cn n) (b j) (b i)) ∧
    ∀ i, ∃ e k, LMul (Cn n) b e e e ∧ LMul (Cn n) b i e i ∧ LMul (Cn n) b i k e

/-- Proposition 41 (structure, converse). … together with an isomorphism onto `ℂⁿ` of a twisted
contracted semigroup algebra `ℂ₀^λ[T]`, in which `v_s v_t = λ_{s,t} v_{st}`.

(Formalized: the image of the standard basis of any algebra in which it is multiplicative, under an
isomorphism onto `ℂⁿ`, is a multiplicative basis of `ℂⁿ`.) -/
def prop_41b.Claim : Prop :=
  ∀ (n : ℕ) (d : SC n), IsMultBasis d (stdB n) → ∀ φ : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
    (∀ x y, φ (mul d x y) = mul (Cn n) (φ x) (φ y)) → IsMultBasis (Cn n) (fun i => φ (stdB n i))

/-- Proposition 41 (orbit formula). For a fixed basis, the bases obtained from it by permuting
coordinates have the same type and form `n!/|Aut_ℓ|` equivalence classes, where `Aut_ℓ ≤ S_n` is the
group of coordinate permutations that preserves the set of its `n` lines; bases of the same type need
not arise in this way.

(Formalized as: the line sets of the bases `k ↦ b i (π k)` are line sets of bases of the same type,
and their number times `|Aut_ℓ|` is `n!`.) -/
def prop_41c.Claim : Prop :=
  ∀ (n : ℕ) (b : Fin n → Fin n → ℂ), IsMultBasis (Cn n) b →
    {L | ∃ π : Equiv.Perm (Fin n), L = Set.range (fun i => ℂ ∙ (fun k => b i (π k)))} ⊆
      {L ∈ MBLines (Cn n) | ∃ b', IsMultBasis (Cn n) b' ∧
        L = Set.range (fun i => ℂ ∙ b' i) ∧ SameType (Cn n) b b'} ∧
    ({L | ∃ π : Equiv.Perm (Fin n), L = Set.range (fun i => ℂ ∙ (fun k => b i (π k)))}.encard) *
      ({π : Equiv.Perm (Fin n) | Set.range (fun i => ℂ ∙ (fun k => b i (π k))) =
          Set.range (fun i => ℂ ∙ b i)}.encard) = (n.factorial : ℕ∞)

/-- Proposition 41 (values). In particular `N(ℂ)=1`, `N(ℂ²)=4`, `N(ℂ³)=32`. -/
def prop_41d.Claim : Prop := NMB (Cn 1) = 1 ∧ NMB (Cn 2) = 4 ∧ NMB (Cn 3) = 32

/-- Proposition 41 (value for `n = 4`). In particular … `N(ℂ⁴)=444`. -/
def prop_41e.Claim : Prop := NMB (Cn 4) = 444

/-- Proposition 43 (A). Let `{e₁,…,eₙ}` be a multiplicative basis of an algebra of type
`(m₁,…,m_k)` and `M = T^{s,r}_{eᵢ}`. Then the characteristic polynomial of `M` has the form
`x^m ∏_c (x^{k_c} − μ_c)` with `μ_c ∈ ℂ^×` and `m + ∑_c k_c = n`. -/
def prop_43a.Claim : Prop :=
  ∀ (N K : ℕ) (m : Fin K → ℕ) (c : SCT N K m) (b : Fin N → Fin N → ℂ), IsMultBasisT c b →
    ∀ s r i, ∃ (e : ℕ) (F : Multiset (ℕ × ℂ)), (∀ p ∈ F, 1 ≤ p.1 ∧ p.2 ≠ 0) ∧
      e + (F.map Prod.fst).sum = N ∧
      LinearMap.charpoly (TopL c s r (b i)) =
        Polynomial.X ^ e * (F.map fun p => Polynomial.X ^ p.1 - Polynomial.C p.2).prod

/-- Proposition 48. Let `A` be an algebra with `A² = A`, or an algebra of dimension at most two,
and let `D = ℂe` with `e² = 0`. If the direct sum of algebras `A ⊕ D` has a multiplicative basis,
then `A` has one. -/
def prop_48.Claim : Prop :=
  ∀ (n : ℕ) (c : SC n), (SqFull c ∨ n ≤ 2) → HasMultBasis (dsum c D0) → HasMultBasis c

end MBLean
