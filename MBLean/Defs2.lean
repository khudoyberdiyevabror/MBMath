import MBLean.Defs

/-!
# Further definitions used by the statements

Tables of an algebra in a basis, the rows of Table 1 as one indexed family, the number `N(A)` of
multiplicative bases, (almost) strictly multiplicative bases, direct sums, embedding dimensions,
dimension of a set of structure constants, constructible sets, frames.
-/

namespace MBLean
open Finset

/-- Vectors of `ℂ^N`. -/
abbrev V (N : ℕ) := Fin N → ℂ

/-! ## Tables -/

/-- `d` is the multiplication table of `c` in the basis `b`: `bᵢ bⱼ = ∑ₖ d i j k • bₖ`. -/
def TabIn {n : ℕ} (c : SC n) (b : Fin n → Fin n → ℂ) (d : SC n) : Prop :=
  ∀ i j, mul c (b i) (b j) = ∑ k, d i j k • b k

/-- The pair `(c, b)` is equivalent to the pair `(d, standard basis)`: after permuting and rescaling
the vectors of `b`, the table of `c` is `d`. -/
def EquivTo (c : SC 2) (b : Fin 2 → Fin 2 → ℂ) (d : SC 2) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 2)) (t : Fin 2 → ℂ), (∀ i, t i ≠ 0) ∧ TabIn c (fun i => t i • b (σ i)) d

/-- The 25 rows of Table 1 as one family: `row 0 = A01`, …, `row 24 = A25`. A row with fewer than
two parameters ignores the unused ones. -/
def row (k : Fin 25) (α β : ℂ) : SC 2 :=
  ![A01, A02 α, A03, A04, A05, A06, A07, A08 α, A09 α, A10 α, A11 α, A12 α β, A13 α, A14 α,
    A15 α, A16 α β, A17 α β, A18 α β, A19 α β, A20 α β, A21 α β, A22 α β, A23 α β, A24 α β,
    A25 α β] k

/-- Number of parameters of each row. -/
def npar : Fin 25 → ℕ := ![0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

/-- The parameters actually used by row `k` are non-zero. -/
def ParNZ (k : Fin 25) (α β : ℂ) : Prop := (1 ≤ npar k → α ≠ 0) ∧ (2 ≤ npar k → β ≠ 0)

/-- The parameter changes of the last column of Table 1 (the group they generate):
`A10, A17`: `α ↦ -α`; `A16`: `(α,β) ↦ (-α,-β)`; `A18`: `β ↦ -β`; `A21, A22`: `(α,β) ↦ (β,α)`;
`A23`: `(α,β) ↦ (ω²α, ω²β)`; `A24`: `(α,β) ↦ (ω²α, ωβ)` and `(β,α)`; `A25`: `(α,β) ↦ (ωα, ω²β)`
and `(β,α)`, with `ω = e^{2πi/3}` (the generated groups consist of the maps listed, `ζ` running
over the cube roots of unity). All other rows: the identity only. -/
def lastCol (k : Fin 25) : Set (ℂ × ℂ → ℂ × ℂ) :=
  if k = 9 ∨ k = 16 then {id, fun p => (-p.1, p.2)}
  else if k = 15 then {id, fun p => (-p.1, -p.2)}
  else if k = 17 then {id, fun p => (p.1, -p.2)}
  else if k = 20 ∨ k = 21 then {id, fun p => (p.2, p.1)}
  else if k = 22 then {g | ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ g = fun p => (ζ * p.1, ζ * p.2)}
  else if k = 23 then {g | ∃ ζ : ℂ, ζ ^ 3 = 1 ∧
    (g = (fun p => (ζ ^ 2 * p.1, ζ * p.2)) ∨ g = fun p => (ζ ^ 2 * p.2, ζ * p.1))}
  else if k = 24 then {g | ∃ ζ : ℂ, ζ ^ 3 = 1 ∧
    (g = (fun p => (ζ * p.1, ζ ^ 2 * p.2)) ∨ g = fun p => (ζ * p.2, ζ ^ 2 * p.1))}
  else {id}

/-- The equal tables of part (a) after Corollary 5 (for rows `k < k'`), together with the
equalities they imply ("in particular …"). -/
def coincA (k k' : Fin 25) (α β α' β' : ℂ) : Prop :=
  (k = 7 ∧ k' = 8 ∧ α = 0 ∧ α' = 0) ∨ (k = 9 ∧ k' = 10 ∧ α = 0 ∧ α' = 0) ∨
  (k = 13 ∧ k' = 14 ∧ α = 0 ∧ α' = 0) ∨
  (k = 15 ∧ k' = 16 ∧ β = 0 ∧ β' = 0 ∧ α = α') ∨ (k = 15 ∧ k' = 17 ∧ α = 0 ∧ α' = 0 ∧ β = β') ∨
  (k = 15 ∧ k' = 18 ∧ α = 0 ∧ β = 0 ∧ α' = 0 ∧ β' = 0) ∨
  (k = 16 ∧ k' = 17 ∧ α = 0 ∧ β = 0 ∧ α' = 0 ∧ β' = 0) ∨
  (k = 16 ∧ k' = 18 ∧ α = 0 ∧ α' = 0 ∧ β = β') ∨ (k = 17 ∧ k' = 18 ∧ β = 0 ∧ β' = 0 ∧ α = α') ∨
  (k = 19 ∧ k' = 20 ∧ β = 0 ∧ β' = 0 ∧ α = α') ∨ (k = 19 ∧ k' = 21 ∧ α = 0 ∧ α' = 0 ∧ β = β') ∨
  (k = 20 ∧ k' = 21 ∧ α = 0 ∧ β = 0 ∧ α' = 0 ∧ β' = 0) ∨
  (k = 22 ∧ k' = 23 ∧ β = 0 ∧ β' = 0 ∧ α = α') ∨ (k = 22 ∧ k' = 24 ∧ α = 0 ∧ α' = 0 ∧ β = β') ∨
  (k = 23 ∧ k' = 24 ∧ α = 0 ∧ β = 0 ∧ α' = 0 ∧ β' = 0)

/-- The 19 rows of the list `𝓑` of Corollary 5. -/
def rowB (r : Fin 19) (α β : ℂ) : SC 2 :=
  ![A01, A02 α, A05, A08 (-1), A09 α, A10 α, A11 α, A12 α β, A13 α, A14 α, A17 α β, A18 α β,
    A19 α β, A20 α β, A21 α β, A22 α β, A23 α β, A24 α β, A25 α β] r

/-- The algebra has non-zero multiplication (`A² ≠ 0`). -/
def NonZeroAlg {n : ℕ} (c : SC n) : Prop := ∃ x y, mul c x y ≠ 0

/-! ## The number of multiplicative bases -/

/-- The sets of lines `{ℂb₁, …, ℂbₙ}` of the multiplicative bases `b` of `c`. Two multiplicative
bases are equivalent exactly when they give the same set of lines. -/
def MBLines {n : ℕ} (c : SC n) : Set (Set (Submodule ℂ (Fin n → ℂ))) :=
  {L | ∃ b, IsMultBasis c b ∧ L = Set.range (fun i => ℂ ∙ b i)}

/-- `N(A)`: the number of equivalence classes of multiplicative bases (`⊤` if infinite). -/
noncomputable def NMB {n : ℕ} (c : SC n) : ℕ∞ := (MBLines c).encard

/-- `M(n)`: the supremum of the finite values of `N(A)` over the `n`-dimensional algebras. -/
noncomputable def Mn (n : ℕ) : ℕ∞ := ⨆ (c : SC n) (_ : NMB c ≠ ⊤), NMB c

/-! ## Strictly and almost strictly multiplicative bases (Definition 1) -/

def IsStrictMB {n : ℕ} (c : SC n) (b : Fin n → Fin n → ℂ) : Prop :=
  LinearIndependent ℂ b ∧ ∀ i j, ∃ k, mul c (b i) (b j) = b k

def IsAlmostStrictMB {n : ℕ} (c : SC n) (b : Fin n → Fin n → ℂ) : Prop :=
  LinearIndependent ℂ b ∧ ∀ i j, mul c (b i) (b j) = 0 ∨ ∃ k, mul c (b i) (b j) = b k

/-! ## Direct sums and special algebras -/

/-- `ℂⁿ = ℂ ⊕ ⋯ ⊕ ℂ` with componentwise product. -/
def Cn (n : ℕ) : SC n := fun i j k => if i = j ∧ j = k then 1 else 0

/-- The direct sum of algebras `A ⊕ B` (componentwise product), basis of `A` first. -/
def dsum {n m : ℕ} (c : SC n) (d : SC m) : SC (n + m) := fun i j k =>
  Fin.addCases (motive := fun _ => ℂ)
    (fun i => Fin.addCases (motive := fun _ => ℂ)
      (fun j => Fin.addCases (motive := fun _ => ℂ) (fun k => c i j k) (fun _ => 0) k)
      (fun _ => 0) j)
    (fun i => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0)
      (fun j => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0) (fun k => d i j k) k) j) i

/-- The one-dimensional algebra `D = ℂe` with `e² = 0`. -/
def D0 : SC 1 := fun _ _ _ => 0

/-- `A² = A`: the products span the algebra. -/
def SqFull {n : ℕ} (c : SC n) : Prop :=
  Submodule.span ℂ {w | ∃ x y, w = mul c x y} = ⊤

/-- `A = V ⊕ ℂe` (vector spaces) with the product of `V`, `ee = v`, `eV = Ve = 0`
(Remark 12); `e` is the last basis vector. -/
def extE {m : ℕ} (V : SC m) (v : Fin m → ℂ) : SC (m + 1) := fun i j k =>
  Fin.lastCases (motive := fun _ => ℂ)
    (Fin.lastCases (motive := fun _ => ℂ) (Fin.lastCases (motive := fun _ => ℂ) 0 (fun k => v k) k)
      (fun _ => 0) j)
    (fun i => Fin.lastCases (motive := fun _ => ℂ) 0
      (fun j => Fin.lastCases (motive := fun _ => ℂ) 0 (fun k => V i j k) k) j) i

/-- `V_m` of Remark 12: `v₁v₁ = v₁+v₂`, `v₁v₂ = v₂`, `vᵢvᵢ = vᵢ` (`3 ≤ i ≤ m`). -/
def Vm (m : ℕ) : SC m := fun i j k =>
  if i.val = 0 ∧ j.val = 0 ∧ (k.val = 0 ∨ k.val = 1) then 1
  else if i.val = 0 ∧ j.val = 1 ∧ k.val = 1 then 1
  else if 2 ≤ i.val ∧ i = j ∧ j = k then 1 else 0

/-- The Lie algebra of Example 13 in the basis `h, x, y`:
`hx = x, xh = -x, hy = x+y, yh = -x-y`. -/
def L13 : SC 3 := ![![0, ![0, 1, 0], ![0, 1, 1]], ![![0, -1, 0], 0, 0], ![![0, -1, -1], 0, 0]]

/-! ## Embedding dimensions -/

/-- `c` is a subalgebra of an `N`-dimensional algebra with a multiplicative basis. -/
def EmbMB {n : ℕ} (c : SC n) (N : ℕ) : Prop := ∃ d : SC N, HasMultBasis d ∧ Embeds c d

/-- `N(n)`. -/
noncomputable def Nn (n : ℕ) : ℕ := sInf {N | ∀ c : SC n, EmbMB c N}
/-- `N_q(n)`. -/
noncomputable def Nq (n : ℕ) : ℕ :=
  sInf {N | ∀ c : SC n, ∃ d : SC N, HasQuasiMultBasis d ∧ Embeds c d}
/-- `N_qm(n)`. -/
noncomputable def Nqm (n : ℕ) : ℕ := sInf {N | ∀ c : SC n, HasQuasiMultBasis c → EmbMB c N}
/-- `N_τ(n)` for the type `τ = (m₀, …, m_{K-1})`. -/
noncomputable def NT (K : ℕ) (m : Fin K → ℕ) (n : ℕ) : ℕ :=
  sInf {N | ∀ c : SCT n K m, ∃ d : SCT N K m, HasMultBasisT d ∧ EmbedsT c d}

/-- The number `b` of binary operations in a type. -/
def nbin {K : ℕ} (m : Fin K → ℕ) : ℕ := (Finset.univ.filter (fun s => m s = 2)).card

/-- `D = ∑ₛ 2^{mₛ+1}`, the dimension of the space of algebra structures of type `m` on `ℂ²`. -/
def Dτ {K : ℕ} (m : Fin K → ℕ) : ℕ := ∑ s, 2 ^ (m s + 1)

/-! ## Dimension of a set of structure constants -/

/-- The polynomial functions `g₁, …, g_r` are algebraically independent on `S`: no non-zero
polynomial relation between them holds at all points of `S`. -/
def AlgIndepOn {ι : Type*} {r : ℕ} (S : Set (ι → ℂ)) (g : Fin r → MvPolynomial ι ℂ) : Prop :=
  ∀ G : MvPolynomial (Fin r) ℂ,
    (∀ s ∈ S, MvPolynomial.eval (fun i => MvPolynomial.eval s (g i)) G = 0) → G = 0

/-- The dimension of `S ⊆ ℂ^ι` (that is, of its Zariski closure): the largest number of polynomial
functions that are algebraically independent on `S`. -/
noncomputable def zdim {ι : Type*} (S : Set (ι → ℂ)) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : ∃ g : Fin r → MvPolynomial ι ℂ, AlgIndepOn S g), (r : ℕ∞)

/-- A generic point of `T` is not in `S`: some polynomial vanishes on `S` but not on `T`. -/
def GenericNot {ι : Type*} (S T : Set (ι → ℂ)) : Prop :=
  ∃ P : MvPolynomial ι ℂ, (∃ x ∈ T, MvPolynomial.eval x P ≠ 0) ∧ ∀ x ∈ S, MvPolynomial.eval x P = 0

/-- Constructible subsets of `ℂ^ι`: the Boolean algebra generated by the Zariski closed sets. -/
inductive IsConstr {ι : Type*} : Set (ι → ℂ) → Prop
  | closed (T : Set (MvPolynomial ι ℂ)) : IsConstr {x | ∀ P ∈ T, MvPolynomial.eval x P = 0}
  | compl {S : Set (ι → ℂ)} : IsConstr S → IsConstr Sᶜ
  | union {S S' : Set (ι → ℂ)} : IsConstr S → IsConstr S' → IsConstr (S ∪ S')

/-- The structure constants of an algebra of type `m` on `ℂ^N` as a point. -/
def ptT {N K : ℕ} {m : Fin K → ℕ} (c : SCT N K m) :
    (Σ s : Fin K, (Fin (m s) → Fin N) × Fin N) → ℂ := fun p => c p.1 p.2.1 p.2.2

/-! ## Frames (Lemmas 20, 28, Corollary 26) -/

/-- The forms `φ₁ = x*, φ₂ = y*, φ₃ = x* + y*` on `ℂ²`. -/
def phi3 : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ) :=
  let p : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ) := fun i => LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i
  ![p 0, p 1, p 0 + p 1]

/-- Condition (14) of Lemma 20 for one binary operation and three forms: every `φ_l ∘ μ` lies in
the span of the `φᵢ ⊗ φⱼ` with `κ(i,j) = l`. -/
def CritL (d : SC 2) (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : Fin 3 → Fin 3 → Fin 3) : Prop :=
  ∀ l, ∃ lam : Fin 3 → Fin 3 → ℂ, ∀ u v,
    Φ l (mul d u v) = ∑ i, ∑ j, if κ i j = l then lam i j * (Φ i u * Φ j v) else 0

theorem mul_add_c {n : ℕ} (c c' : SC n) (u v : Fin n → ℂ) :
    mul (c + c') u v = mul c u v + mul c' u v := by
  funext k; simp [mul, mul_add, Finset.sum_add_distrib]

theorem mul_smul_c {n : ℕ} (t : ℂ) (c : SC n) (u v : Fin n → ℂ) :
    mul (t • c) u v = t • mul c u v := by
  funext k; simp only [mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The space `L(Φ, κ)` of binary operations satisfying condition (14). -/
def Lspace (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : Fin 3 → Fin 3 → Fin 3) :
    Submodule ℂ (SC 2) where
  carrier := {d | CritL d Φ κ}
  zero_mem' l := ⟨0, fun u v => by
    have : mul (0 : SC 2) u v = 0 := by funext k; simp [mul]
    simp [this]⟩
  add_mem' {d d'} hd hd' l := by
    obtain ⟨a, ha⟩ := hd l
    obtain ⟨a', ha'⟩ := hd' l
    refine ⟨a + a', fun u v => ?_⟩
    rw [mul_add_c, map_add, ha, ha', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [add_mul]
  smul_mem' t d hd l := by
    obtain ⟨a, ha⟩ := hd l
    refine ⟨t • a, fun u v => ?_⟩
    rw [mul_smul_c, map_smul, ha, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_assoc]

/-- Frame of type (I): all forms non-zero and pairwise non-proportional. -/
def FrameI (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) : Prop :=
  ∀ i j, i ≠ j → LinearIndependent ℂ ![Φ i, Φ j]

/-- Frame of type (II): two non-zero proportional forms and a third one independent of them. -/
def FrameII (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) : Prop :=
  ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Φ i ≠ 0 ∧ Φ j ≠ 0 ∧ ¬ LinearIndependent ℂ ![Φ i, Φ j] ∧
    LinearIndependent ℂ ![Φ i, Φ k]

/-- Frame of type (III): one form zero, the other two independent. -/
def FrameIII (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) : Prop :=
  ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Φ k = 0 ∧ LinearIndependent ℂ ![Φ i, Φ j]

/-- The unary operation of Remark 19 on `ℂ²`: the Jordan block `a₁ ↦ a₁`, `a₂ ↦ a₁ + a₂`. -/
def jordan1 : SCT 2 1 (fun _ => 1) := fun _ i k => if i 0 = 0 then (if k = 0 then 1 else 0) else 1


open Function in
theorem top_apply {N K : ℕ} {m : Fin K → ℕ} (c : SCT N K m) (s : Fin K) (r : Fin (m s))
    (x y : V N) (k : Fin N) :
    Top c s r x y k = ∑ i : Fin (m s) → Fin N,
      y (i r) * (∏ r' ∈ Finset.univ \ {r}, x (i r')) * c s i k := by
  simp only [Top, mulm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hF : (fun r' => (update (fun _ => x) r y r') (i r')) =
      update (fun r' => x (i r')) r (y (i r)) := by
    funext r'; by_cases h : r' = r
    · subst h; simp
    · simp [update_of_ne h]
  rw [show (∏ r', (update (fun _ => x) r y r') (i r')) = ∏ r', update (fun r' => x (i r')) r (y (i r)) r'
    from congrArg (fun F => ∏ r', F r') hF]
  rw [Finset.prod_update_of_mem (Finset.mem_univ r)]

/-- `T^{s,r}_x` as a linear map. -/
def TopL {N K : ℕ} {m : Fin K → ℕ} (c : SCT N K m) (s : Fin K) (r : Fin (m s)) (x : V N) :
    V N →ₗ[ℂ] V N where
  toFun := Top c s r x
  map_add' y z := by
    funext k; simp only [top_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t y := by
    funext k
    simp only [top_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

end MBLean
