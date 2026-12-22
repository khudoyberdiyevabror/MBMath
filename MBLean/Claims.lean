import MBLean.Defs2

/-!
# Statements

One `def <id>.Claim : Prop` per result, with the paper's text as docstring.
Conventions: the paper's basis `e₁, e₂, …` is Lean's `e₀, e₁, …` (`Pi.single 0 1`, …);
two-dimensional vectors are written `![a, b] = a e₁ + b e₂`.
-/

namespace MBLean
open Matrix

/-! ## Section 1 -/

/-- Theorem 2. Let `A` be an `n`-ary algebra over `ℂ`, `n ≥ 2`, and let `{e₁,…,e_N}` be a
multiplicative basis of `A`. Then there are non-zero scalars `t₁,…,t_N` such that
`{t₁e₁,…,t_Ne_N}` is a canonical multiplicative basis. In particular, every multiplicative basis
is equivalent to a canonical one. -/
def thm_2.Claim : Prop :=
  ∀ (n N : ℕ), 2 ≤ n → ∀ (c : SCm N n) (b : Fin N → Fin N → ℂ),
    IsMultBasisT (K := 1) (m := fun _ => n) (fun _ => c) b →
    ∃ t : Fin N → ℂ, (∀ i, t i ≠ 0) ∧ IsCanonical c (fun i => t i • b i)

/-- Remark 3. If `A² = 0`, then every basis of `A` is multiplicative, so the algebra with zero
multiplication does have a multiplicative basis. It is the only algebra with `dim A² = 0`
(up to isomorphism). -/
def rem_3.Claim : Prop :=
  ∀ (n : ℕ) (c : SC n), (∀ x y, mul c x y = 0) →
    (∀ b : Fin n → Fin n → ℂ, LinearIndependent ℂ b → IsMultBasis c b) ∧
    (∀ d : SC n, (∀ x y, mul d x y = 0) → Iso c d)

/-- Corollary 5, part (a). At zero values of the parameters the displayed tables coincide:
`A08⁰ = A09⁰, A10⁰ = A11⁰, A14⁰ = A15⁰, A16^{α,0} = A17^{α,0}, A16^{0,β} = A18^{0,β},
A17^{0,β} = A19^{0,β}, A18^{α,0} = A19^{α,0}, A20^{α,0} = A21^{α,0}, A20^{0,β} = A22^{0,β},
A23^{α,0} = A24^{α,0}, A23^{0,β} = A25^{0,β}`. -/
def cor_5a.Claim : Prop :=
  A08 0 = A09 0 ∧ A10 0 = A11 0 ∧ A14 0 = A15 0 ∧
  ∀ α β : ℂ, A16 α 0 = A17 α 0 ∧ A16 0 β = A18 0 β ∧ A17 0 β = A19 0 β ∧
    A18 α 0 = A19 α 0 ∧ A20 α 0 = A21 α 0 ∧ A20 0 β = A22 0 β ∧
    A23 α 0 = A24 α 0 ∧ A23 0 β = A25 0 β

/-- Corollary 5, part (b). `A03 ≅ A19^{-1,1}`, `A04 ≅ A19^{1,-1}`, `A07 ≅ A24^{-1,-1}`,
`A08^α ≅ A02^α (α ≠ -1)`, `A06 ≅ A01`;
`A16^{α,β} ≅ A17^{p,0} = A16^{p,0}`, `p² = (α-β)²/(1-αβ)` (`αβ ≠ 1`);
`A15^γ ≅ A17^{p,0}`, `p² = -(1-γ)²γ⁻¹` (`γ ≠ 0`);
`A16^{α,β} ≅ A14⁰ = A15⁰` (`αβ = 1, α ≠ β`); `A16^{1,1} ≅ A16^{-1,-1} ≅ A12^{0,0}`. -/
def cor_5b.Claim : Prop :=
  Iso A03 (A19 (-1) 1) ∧ Iso A04 (A19 1 (-1)) ∧ Iso A07 (A24 (-1) (-1)) ∧
  (∀ α : ℂ, α ≠ -1 → Iso (A08 α) (A02 α)) ∧ Iso A06 A01 ∧
  (∀ α β p : ℂ, α * β ≠ 1 → p ^ 2 = (α - β) ^ 2 / (1 - α * β) →
      Iso (A16 α β) (A17 p 0) ∧ A17 p 0 = A16 p 0) ∧
  (∀ γ p : ℂ, γ ≠ 0 → p ^ 2 = -(1 - γ) ^ 2 / γ → Iso (A15 γ) (A17 p 0)) ∧
  (∀ α β : ℂ, α * β = 1 → α ≠ β → Iso (A16 α β) (A14 0) ∧ A14 0 = A15 0) ∧
  Iso (A16 1 1) (A16 (-1) (-1)) ∧ Iso (A16 (-1) (-1)) (A12 0 0)

/-- Remark 7 (associativity). The associative algebras of Table 1 are `A05`, `A12^{α,β}` with
`α,β ∈ {0,1}`, `A16^{1,1}`, `A16^{-1,-1}`, `A19^{1,1}`, and `A20^{α,β}`, `A21^{α,β}`, `A22^{α,β}`
with `α = β ∈ {0,1}` (all other rows, for all parameters, are not associative). -/
def rem_7a.Claim : Prop :=
  IsAssoc A05 ∧
  (∀ α β, IsAssoc (A12 α β) ↔ (α = 0 ∨ α = 1) ∧ (β = 0 ∨ β = 1)) ∧
  (∀ α β, IsAssoc (A16 α β) ↔ (α = 1 ∧ β = 1) ∨ (α = -1 ∧ β = -1)) ∧
  (∀ α β, IsAssoc (A19 α β) ↔ α = 1 ∧ β = 1) ∧
  (∀ α β, IsAssoc (A20 α β) ↔ α = β ∧ (α = 0 ∨ α = 1)) ∧
  (∀ α β, IsAssoc (A21 α β) ↔ α = β ∧ (α = 0 ∨ α = 1)) ∧
  (∀ α β, IsAssoc (A22 α β) ↔ α = β ∧ (α = 0 ∨ α = 1)) ∧
  ¬ IsAssoc A01 ∧ (∀ α, ¬ IsAssoc (A02 α)) ∧ ¬ IsAssoc A03 ∧ ¬ IsAssoc A04 ∧
  ¬ IsAssoc A06 ∧ ¬ IsAssoc A07 ∧ (∀ α, ¬ IsAssoc (A08 α)) ∧ (∀ α, ¬ IsAssoc (A09 α)) ∧
  (∀ α, ¬ IsAssoc (A10 α)) ∧ (∀ α, ¬ IsAssoc (A11 α)) ∧ (∀ α, ¬ IsAssoc (A13 α)) ∧
  (∀ α, ¬ IsAssoc (A14 α)) ∧ (∀ α, ¬ IsAssoc (A15 α)) ∧ (∀ α β, ¬ IsAssoc (A17 α β)) ∧
  (∀ α β, ¬ IsAssoc (A18 α β)) ∧ (∀ α β, ¬ IsAssoc (A23 α β)) ∧
  (∀ α β, ¬ IsAssoc (A24 α β)) ∧ (∀ α β, ¬ IsAssoc (A25 α β))

/-- Remark 7 (commutativity). The commutative ones are `A02¹, A05, A08¹, A11¹, A15¹` and
`A12^{α,α}, A16^{α,α}, A19^{α,α}, A20^{α,α}, A23^{α,α}` (up to the equal tables of part (a)
after Corollary 5, i.e. the rows `A17, A18, A21, A22, A24, A25` are commutative exactly at
`α = β = 0`). -/
def rem_7b.Claim : Prop :=
  ¬ IsComm A01 ∧ (∀ α, IsComm (A02 α) ↔ α = 1) ∧ ¬ IsComm A03 ∧ ¬ IsComm A04 ∧ IsComm A05 ∧
  ¬ IsComm A06 ∧ ¬ IsComm A07 ∧ (∀ α, IsComm (A08 α) ↔ α = 1) ∧ (∀ α, ¬ IsComm (A09 α)) ∧
  (∀ α, ¬ IsComm (A10 α)) ∧ (∀ α, IsComm (A11 α) ↔ α = 1) ∧
  (∀ α β, IsComm (A12 α β) ↔ α = β) ∧ (∀ α, ¬ IsComm (A13 α)) ∧ (∀ α, ¬ IsComm (A14 α)) ∧
  (∀ α, IsComm (A15 α) ↔ α = 1) ∧ (∀ α β, IsComm (A16 α β) ↔ α = β) ∧
  (∀ α β, IsComm (A17 α β) ↔ α = 0 ∧ β = 0) ∧ (∀ α β, IsComm (A18 α β) ↔ α = 0 ∧ β = 0) ∧
  (∀ α β, IsComm (A19 α β) ↔ α = β) ∧ (∀ α β, IsComm (A20 α β) ↔ α = β) ∧
  (∀ α β, IsComm (A21 α β) ↔ α = 0 ∧ β = 0) ∧ (∀ α β, IsComm (A22 α β) ↔ α = 0 ∧ β = 0) ∧
  (∀ α β, IsComm (A23 α β) ↔ α = β) ∧ (∀ α β, IsComm (A24 α β) ↔ α = 0 ∧ β = 0) ∧
  (∀ α β, IsComm (A25 α β) ↔ α = 0 ∧ β = 0)

/-- Remark 7 (anticommutativity). The anticommutative ones (among the rows of Table 1) are
the algebras `A02^{-1}` only. -/
def rem_7c.Claim : Prop :=
  ¬ IsAnticomm A01 ∧ (∀ α, IsAnticomm (A02 α) ↔ α = -1) ∧ ¬ IsAnticomm A03 ∧ ¬ IsAnticomm A04 ∧
  ¬ IsAnticomm A05 ∧ ¬ IsAnticomm A06 ∧ ¬ IsAnticomm A07 ∧ (∀ α, ¬ IsAnticomm (A08 α)) ∧
  (∀ α, ¬ IsAnticomm (A09 α)) ∧ (∀ α, ¬ IsAnticomm (A10 α)) ∧ (∀ α, ¬ IsAnticomm (A11 α)) ∧
  (∀ α β, ¬ IsAnticomm (A12 α β)) ∧ (∀ α, ¬ IsAnticomm (A13 α)) ∧
  (∀ α, ¬ IsAnticomm (A14 α)) ∧ (∀ α, ¬ IsAnticomm (A15 α)) ∧
  (∀ α β, ¬ IsAnticomm (A16 α β)) ∧ (∀ α β, ¬ IsAnticomm (A17 α β)) ∧
  (∀ α β, ¬ IsAnticomm (A18 α β)) ∧ (∀ α β, ¬ IsAnticomm (A19 α β)) ∧
  (∀ α β, ¬ IsAnticomm (A20 α β)) ∧ (∀ α β, ¬ IsAnticomm (A21 α β)) ∧
  (∀ α β, ¬ IsAnticomm (A22 α β)) ∧ (∀ α β, ¬ IsAnticomm (A23 α β)) ∧
  (∀ α β, ¬ IsAnticomm (A24 α β)) ∧ (∀ α β, ¬ IsAnticomm (A25 α β))

/-- Proposition 8 (the bases listed for `N(A) = 4` and `N(A) = 3` are multiplicative).
`A19^{1,1}`: `{e₁,e₁+e₂}, {e₁,e₁-e₂}, {e₁+e₂,e₁-e₂}`;
`A19^{-1,-1}`: `{e₁+e₂,e₁-e₂}, {e₁+i√3e₂, e₁-(i/√3)e₂}, {e₁-i√3e₂, e₁+(i/√3)e₂}`;
`A20^{0,0}`: `{e₁,e₁+e₂}, {e₂,e₁+e₂}, {e₁+e₂,e₁-e₂}`;
`A20^{1,1}`: `{e₁,e₁-e₂}, {e₂,e₁-e₂}, {e₂,e₁-½e₂}`;
`A23^{0,0}`: `{e₁+e₂,e₁-e₂}, {e₁+ωe₂,e₁-ωe₂}, {e₁+ω²e₂,e₁-ω²e₂}`;
`A20^{ψ,ψ}` (`ψ² = ψ+1`): `{e₁, e₁-(2ψ-1)⁻¹e₂}`, `{e₁+(1-ψ)e₂, e₁+(ψ-2)e₂}`;
`A23^{ζ,ζ}` (`ζ³ = 1`): `{e₁-ζe₂, e₁+φζe₂}` and `{e₁-ζe₂, e₁+φ'ζe₂}`, `φ,φ'` the roots of
`x²+x-1`. (Here `ω` is any root of `ω²+ω+1 = 0`, which includes `e^{2πi/3}`, and `√3` is any
`s` with `s² = 3`.) -/
def prop_8a.Claim : Prop :=
  (IsMultBasis (A19 1 1) ![![1, 0], ![1, 1]] ∧ IsMultBasis (A19 1 1) ![![1, 0], ![1, -1]] ∧
    IsMultBasis (A19 1 1) ![![1, 1], ![1, -1]]) ∧
  (∀ s : ℂ, s ^ 2 = 3 →
    IsMultBasis (A19 (-1) (-1)) ![![1, 1], ![1, -1]] ∧
    IsMultBasis (A19 (-1) (-1)) ![![1, Complex.I * s], ![1, -(Complex.I / s)]] ∧
    IsMultBasis (A19 (-1) (-1)) ![![1, -(Complex.I * s)], ![1, Complex.I / s]]) ∧
  (IsMultBasis (A20 0 0) ![![1, 0], ![1, 1]] ∧ IsMultBasis (A20 0 0) ![![0, 1], ![1, 1]] ∧
    IsMultBasis (A20 0 0) ![![1, 1], ![1, -1]]) ∧
  (IsMultBasis (A20 1 1) ![![1, 0], ![1, -1]] ∧ IsMultBasis (A20 1 1) ![![0, 1], ![1, -1]] ∧
    IsMultBasis (A20 1 1) ![![0, 1], ![1, -1/2]]) ∧
  (∀ ω : ℂ, ω ^ 2 + ω + 1 = 0 →
    IsMultBasis (A23 0 0) ![![1, 1], ![1, -1]] ∧ IsMultBasis (A23 0 0) ![![1, ω], ![1, -ω]] ∧
    IsMultBasis (A23 0 0) ![![1, ω ^ 2], ![1, -ω ^ 2]]) ∧
  (∀ ψ : ℂ, ψ ^ 2 = ψ + 1 →
    IsMultBasis (A20 ψ ψ) ![![1, 0], ![1, -1 / (2 * ψ - 1)]] ∧
    IsMultBasis (A20 ψ ψ) ![![1, 1 - ψ], ![1, ψ - 2]]) ∧
  (∀ ζ φ : ℂ, ζ ^ 3 = 1 → φ ^ 2 + φ - 1 = 0 →
    IsMultBasis (A23 ζ ζ) ![![1, -ζ], ![1, φ * ζ]])

/-- Proposition 8 (the second bases listed for `N(A) = 2` are multiplicative).
`A03`, `A04`: `{e₁+e₂, e₁-e₂}`;
`A17^{α,β}`: `{e₁, e₁-αe₂}` if `β = 1, α ≠ 0`; `{e₁-αe₂, e₁-αβe₂}` if `β²+β = 1, α²β = 1`;
`A18^{α,β}`: `{e₁, e₁-βe₂}` if `α = 1, β ≠ 0`; `{e₁-βe₂, e₁-αβe₂}` if `α²+α = 1, αβ² = 1`;
`A19^{α,β}`: `{e₁+γe₂, e₁-γe₂}` with `γ² = αβ`, if `(α²-1)(β²-1) = 0`, `αβ ≠ 0`;
`A20^{α,β}`: `{e₁, e₁+(1-α-β)⁻¹e₂}` if `α+β ≠ 1`; `{e₁-e₂, e₂}` if `(α,β) ∈ {(1,0),(0,1)}`;
`A21^{α,β}`: `{e₁+(1-β)e₂, e₂}` if `α = 0, β ∉ {0,1}`; `{e₁-e₂, e₂}` if `α = 1 ≠ β`;
  `{e₁, e₁+(1-α)⁻¹e₂}` if `β = 0, α ∉ {0,1}`; `{e₁, e₁-e₂}` if `β = 1 ≠ α`;
  `{e₁+e₂, e₁-e₂}` if `α = β ∉ {0,1,-1}`;
`A22^{α,β}`: `{e₁, e₁+(1-β)⁻¹e₂}` if `α = 0, β ∉ {0,1}`; `{e₁, e₁-e₂}` if `α = 1 ≠ β`;
  `{e₁+(1-α)e₂, e₂}` if `β = 0, α ∉ {0,1}`; `{e₁-e₂, e₂}` if `β = 1 ≠ α`;
  `{e₁+e₂, e₁-e₂}` if `α = β ∉ {0,1,-1}`;
`A24^{α,β}`: `{e₁+(β/α)e₂, e₁-(β/α)e₂}` and `A25^{α,β}`: `{e₁+(α/β)e₂, e₁-(α/β)e₂}` if
`α³ = β³, α ≠ 0, αβ ≠ 1`. (Only the multiplicativity of the listed bases is stated here, not
that they are all the multiplicative bases.) -/
def prop_8b.Claim : Prop :=
  IsMultBasis A03 ![![1, 1], ![1, -1]] ∧ IsMultBasis A04 ![![1, 1], ![1, -1]] ∧
  (∀ α : ℂ, α ≠ 0 → IsMultBasis (A17 α 1) ![![1, 0], ![1, -α]]) ∧
  (∀ α β : ℂ, β ^ 2 + β = 1 → α ^ 2 * β = 1 → IsMultBasis (A17 α β) ![![1, -α], ![1, -(α * β)]]) ∧
  (∀ β : ℂ, β ≠ 0 → IsMultBasis (A18 1 β) ![![1, 0], ![1, -β]]) ∧
  (∀ α β : ℂ, α ^ 2 + α = 1 → α * β ^ 2 = 1 → IsMultBasis (A18 α β) ![![1, -β], ![1, -(α * β)]]) ∧
  (∀ α β γ : ℂ, γ ^ 2 = α * β → (α ^ 2 - 1) * (β ^ 2 - 1) = 0 → α * β ≠ 0 →
    IsMultBasis (A19 α β) ![![1, γ], ![1, -γ]]) ∧
  (∀ α β : ℂ, α + β ≠ 1 → IsMultBasis (A20 α β) ![![1, 0], ![1, 1 / (1 - α - β)]]) ∧
  IsMultBasis (A20 1 0) ![![1, -1], ![0, 1]] ∧ IsMultBasis (A20 0 1) ![![1, -1], ![0, 1]] ∧
  (∀ β : ℂ, β ≠ 0 → β ≠ 1 → IsMultBasis (A21 0 β) ![![1, 1 - β], ![0, 1]]) ∧
  (∀ β : ℂ, β ≠ 1 → IsMultBasis (A21 1 β) ![![1, -1], ![0, 1]]) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → IsMultBasis (A21 α 0) ![![1, 0], ![1, 1 / (1 - α)]]) ∧
  (∀ α : ℂ, α ≠ 1 → IsMultBasis (A21 α 1) ![![1, 0], ![1, -1]]) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → α ≠ -1 → IsMultBasis (A21 α α) ![![1, 1], ![1, -1]]) ∧
  (∀ β : ℂ, β ≠ 0 → β ≠ 1 → IsMultBasis (A22 0 β) ![![1, 0], ![1, 1 / (1 - β)]]) ∧
  (∀ β : ℂ, β ≠ 1 → IsMultBasis (A22 1 β) ![![1, 0], ![1, -1]]) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → IsMultBasis (A22 α 0) ![![1, 1 - α], ![0, 1]]) ∧
  (∀ α : ℂ, α ≠ 1 → IsMultBasis (A22 α 1) ![![1, -1], ![0, 1]]) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → α ≠ -1 → IsMultBasis (A22 α α) ![![1, 1], ![1, -1]]) ∧
  (∀ α β : ℂ, α ^ 3 = β ^ 3 → α ≠ 0 → α * β ≠ 1 →
    IsMultBasis (A24 α β) ![![1, β / α], ![1, -(β / α)]]) ∧
  (∀ α β : ℂ, α ^ 3 = β ^ 3 → α ≠ 0 → α * β ≠ 1 →
    IsMultBasis (A25 α β) ![![1, α / β], ![1, -(α / β)]])

/-- Example 11. Let `A` be the three-dimensional algebra with basis `v₁, v₂, e` and non-zero
products `v₁v₁ = v₁+v₂, v₁v₂ = v₂, ee = v₁`. Then `A` admits a quasi-multiplicative basis, but no
multiplicative basis. -/
def ex_11.Claim : Prop := HasQuasiMultBasis C11 ∧ ¬ HasMultBasis C11

/-- Proposition 16. (A) `C(α,0)` has the multiplicative basis `{e₁,e₂}` and degenerates to
`A₁(α)`, which has no multiplicative basis; `D₄(0,0) ≅ A13¹` degenerates to `A₁(0)` and
`D₄(1,1) ≅ A14¹` degenerates to `A₁(1)`. (B) `A₁(α)` degenerates to `A₃`, which has a
multiplicative basis. (C) The set of two-dimensional algebras with a multiplicative basis is not
closed in `ℂ⁸`, its complement is not closed either, and neither of them is closed under
degenerations. -/
def prop_16.Claim : Prop :=
  (∀ α : ℂ, IsMultBasis (KC α 0) (stdB 2) ∧ ¬ HasMultBasis (KA1 α) ∧
      Degenerates (KC α 0) (KA1 α)) ∧
  Iso (KD4 0 0) (A13 1) ∧ Degenerates (KD4 0 0) (KA1 0) ∧
  Iso (KD4 1 1) (A14 1) ∧ Degenerates (KD4 1 1) (KA1 1) ∧
  (∀ α : ℂ, Degenerates (KA1 α) KA3) ∧ HasMultBasis KA3 ∧
  ¬ ZarClosed {c : SC 2 | HasMultBasis c} ∧ ¬ ZarClosed {c : SC 2 | ¬ HasMultBasis c} ∧
  (∃ c d : SC 2, HasMultBasis c ∧ Degenerates c d ∧ ¬ HasMultBasis d) ∧
  (∃ c d : SC 2, ¬ HasMultBasis c ∧ Degenerates c d ∧ HasMultBasis d)

/-- Remark after Example 47 (unnumbered). In `E₄` the elements `e₁+e₂` and `e₁+2e₂` have
diagonalizable operators `L_x, R_x` with distinct eigenvalues, but `E₄` has no multiplicative
basis. -/
def txt_E4.Claim : Prop :=
  (∀ x ∈ ({![1, 1], ![1, 2]} : Set (Fin 2 → ℂ)),
    (∃ l₁ l₂ : ℂ, ∃ v w : Fin 2 → ℂ, l₁ ≠ l₂ ∧ LinearIndependent ℂ ![v, w] ∧
        mul KE4 x v = l₁ • v ∧ mul KE4 x w = l₂ • w) ∧
    (∃ l₁ l₂ : ℂ, ∃ v w : Fin 2 → ℂ, l₁ ≠ l₂ ∧ LinearIndependent ℂ ![v, w] ∧
        mul KE4 v x = l₁ • v ∧ mul KE4 w x = l₂ • w)) ∧
  ¬ HasMultBasis KE4

/-! ### Types of a multiplicative basis -/

/-- Interchange of `e₁, e₂` acting on a type `τ : {1,2}² → {0,1,2}` (indices `0,1` are `e₁,e₂`;
values `0,1,2` mean `eᵢeⱼ = 0`, `∈ ℂe₁`, `∈ ℂe₂`). -/
def swapT (τ : Fin 2 → Fin 2 → Fin 3) : Fin 2 → Fin 2 → Fin 3 :=
  fun i j => ![0, 2, 1] (τ (1 - i) (1 - j))
/-- The class of `τ` under the interchange. -/
def orbT (τ : Fin 2 → Fin 2 → Fin 3) : Finset (Fin 2 → Fin 2 → Fin 3) := {τ, swapT τ}
/-- `τ` takes both values `1` and `2`. -/
def bothT (τ : Fin 2 → Fin 2 → Fin 3) : Prop := (∃ i j, τ i j = 1) ∧ ∃ i j, τ i j = 2
instance : DecidablePred bothT := fun τ => by unfold bothT; infer_instance

/-- Section 1, before Remark 3. Among the `3⁴ = 81` maps `τ` exactly `50` take both values;
`8` of them are fixed by the interchange `e₁ ↔ e₂`, so there are `(50-8)/2+8 = 29` types with
`A² = A` up to interchanging the basis vectors. -/
def txt_types.Claim : Prop :=
  Fintype.card (Fin 2 → Fin 2 → Fin 3) = 81 ∧ (Finset.univ.filter bothT).card = 50 ∧
  (Finset.univ.filter (fun τ => bothT τ ∧ swapT τ = τ)).card = 8 ∧
  ((Finset.univ.filter bothT).image orbT).card = 29

/-- Introduction, after Theorem A. In dimension two there are `3⁴ = 81` maps `τ` and, up to
interchanging the two vectors, `44` non-zero types. -/
def txt_44.Claim : Prop := ((Finset.univ.filter (fun τ => τ ≠ 0)).image orbT).card = 44

/-! ## Section 2 -/

/-- Theorem B (A). Every `n`-dimensional algebra of type `(m₁,…,m_k)`, `m_s ≥ 2`, is a subalgebra of an
`n²`-dimensional algebra of the same type with a multiplicative basis (Theorem 17). -/
def thmB_a.Claim : Prop :=
  ∀ (n K : ℕ) (m : Fin K → ℕ), (∀ s, 2 ≤ m s) → ∀ c : SCT n K m,
    ∃ d : SCT (n ^ 2) K m, HasMultBasisT d ∧ EmbedsT c d

/-- Theorem 17. Let `A` be an `n`-dimensional algebra of type `(m₁,…,m_k)` with all `m_s ≥ 2`
over `ℂ`. Then `A` is isomorphic to a subalgebra of an `n²`-dimensional algebra of the same type
with a multiplicative basis. -/
def thm_17.Claim : Prop :=
  ∀ (n K : ℕ) (m : Fin K → ℕ), (∀ s, 2 ≤ m s) → ∀ c : SCT n K m,
    ∃ d : SCT (n ^ 2) K m, HasMultBasisT d ∧ EmbedsT c d

/-- Hypotheses (A)–(E) of Lemma 24, with `c i j k = c^{k+1}_{(i+1)(j+1)}`. -/
def hypA (c : SC 2) : Prop := c 0 0 1 = 0 ∧ c 0 1 1 = 0 ∧ c 1 0 1 = 0
def hypB (c : SC 2) : Prop := c 0 0 1 = 0 ∧ c 1 1 0 = 0 ∧ c 0 0 0 = c 1 1 1
def hypC (c : SC 2) : Prop := c 0 0 1 = 0 ∧ c 1 1 0 = 0 ∧ c 0 1 0 = c 0 0 0
def hypD (c : SC 2) : Prop := c 0 0 1 = 0 ∧ c 1 1 1 = 0 ∧ c 0 1 1 = -c 0 1 0
def hypE (c : SC 2) : Prop :=
  c 0 0 0 = 0 ∧ c 0 0 1 = 0 ∧ c 0 1 1 = -c 0 1 0 ∧ c 1 1 0 = c 1 0 0

/-- The tables of Lemma 24 (`fᵢfⱼ = L i j • f_{K i j}`, indices `0,1,2` for `f₁,f₂,f₃`). -/
def tabA (c : SC 2) : SC 3 := tabT ![![0, 0, 0], ![0, 0, 1], ![0, 0, 2]]
  ![![c 0 0 0, c 0 1 0, 0], ![c 1 0 0, c 1 1 0, c 1 1 1], ![0, 0, c 1 1 1]]
def tabB (c : SC 2) : SC 3 := tabT ![![0, 2, 0], ![2, 1, 1], ![0, 1, 2]]
  ![![c 0 0 0 - c 0 1 0 - c 1 0 0, c 0 1 0 + c 0 1 1 - c 0 0 0, c 0 1 0],
    ![c 1 0 0 + c 1 0 1 - c 0 0 0, c 0 0 0 - c 0 1 1 - c 1 0 1, c 1 0 1],
    ![c 1 0 0, c 0 1 1, c 0 0 0]]
def tabC (c : SC 2) : SC 3 := tabT ![![2, 1, 0], ![0, 2, 1], ![2, 1, 2]]
  ![![c 0 0 0 - c 1 0 0 - c 1 0 1, c 0 1 1 + c 1 0 1 - c 1 1 1, c 0 0 0],
    ![c 1 0 0, c 1 1 1 - c 0 1 0 - c 0 1 1, c 1 0 1],
    ![c 1 0 0 + c 1 0 1 - c 0 1 0 - c 0 1 1, c 1 1 1 - c 1 0 1, c 0 1 0 + c 0 1 1]]
def tabD (c : SC 2) : SC 3 := tabT ![![0, 1, 0], ![1, 2, 2], ![2, 0, 0]]
  ![![c 0 0 0 - c 0 1 0 - c 1 0 0 + c 1 1 0, c 0 1 1, c 0 1 0 - c 1 1 0],
    ![c 1 0 1, c 0 0 0 - c 1 0 0 - c 1 0 1 + c 1 1 0, c 1 0 0 + c 1 0 1 - c 0 0 0],
    ![c 0 0 0, c 1 1 0 - c 1 0 0, c 1 0 0]]
def tabE (c : SC 2) : SC 3 := tabT ![![0, 0, 1], ![1, 2, 2], ![1, 1, 0]]
  ![![-c 1 0 0, c 0 1 0 - c 1 0 0, -(c 0 1 0 + c 1 1 1)],
    ![c 1 0 1 - c 0 1 0 - c 1 1 1, c 1 1 1 - c 1 0 1, c 1 0 0 + c 1 0 1],
    ![c 0 1 0 + c 1 1 1, c 1 1 1, c 1 0 0]]

/-- `e₁ ↦ f₁, e₂ ↦ f₂ + f₃` (case A) and `e₁ ↦ f₁ + f₃, e₂ ↦ f₂ + f₃` (cases B–E). -/
def MA : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 1]
def MB : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 1, 1]

/-- Lemma 24. Let `A` be a two-dimensional complex algebra with structure constants `c^k_{ij}`.
In each of the cases (A)–(E) `A` is isomorphic to a subalgebra of a three-dimensional algebra
`B` with a multiplicative basis `{f₁,f₂,f₃}`, with the given tables and embeddings. The same
holds if `A` is replaced by its opposite algebra `A^op` in (A)–(E). -/
def lem_24.Claim : Prop :=
  ∀ c : SC 2,
    (hypA c → EmbedVia c (tabA c) MA) ∧ (hypB c → EmbedVia c (tabB c) MB) ∧
    (hypC c → EmbedVia c (tabC c) MB) ∧ (hypD c → EmbedVia c (tabD c) MB) ∧
    (hypE c → EmbedVia c (tabE c) MB) ∧
    (hypA (op c) ∨ hypB (op c) ∨ hypC (op c) ∨ hypD (op c) ∨ hypE (op c) →
      ∃ d : SC 3, HasMultBasis d ∧ Embeds c d)

/-! ## Open questions section -/

/-- The embedding `x ↦ g₀+g₃, y ↦ g₁+g₃, e ↦ g₂+g₃` of Corollary 35. -/
def M35 : Matrix (Fin 4) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, 1, 1]

/-- Corollary 35. `N_qm(3) ≥ 4`. The algebra of Example 11 is contained in the four-dimensional
algebra with basis `g₀,…,g₃` and the given products; the basis `{g₀,…,g₃}` is multiplicative,
and `x = g₀+g₃, y = g₁+g₃, e = g₂+g₃` span a copy of the algebra of Example 11. That algebra
has no multiplicative basis, so it is not a subalgebra of an algebra of dimension `≤ 3` with a
multiplicative basis (its `m` equals `4`). -/
def cor_35.Claim : Prop :=
  IsMultBasis G4 (stdB 4) ∧
  (Function.Injective M35.mulVecLin ∧
    ∀ x y, M35.mulVec (mul C11 x y) = mul G4 (M35.mulVec x) (M35.mulVec y)) ∧
  (∀ N ≤ 3, ∀ d : SC N, HasMultBasis d → ¬ Embeds C11 d) ∧
  (∃ c : SC 3, HasQuasiMultBasis c ∧ ∀ N ≤ 3, ∀ d : SC N, HasMultBasis d → ¬ Embeds c d)

/-- Proposition 43 (B). Let `{e₁,…,eₙ}` be a multiplicative basis of an algebra of type
`(m₁,…,m_k)` and `M = T^{s,r}_{eᵢ}`. Then for every non-zero eigenvalue of `M` the algebraic and
geometric multiplicities coincide, i.e. `M` has no Jordan blocks of size `≥ 2` with non-zero
eigenvalue. -/
def prop_43b.Claim : Prop :=
  ∀ (N K : ℕ) (m : Fin K → ℕ) (c : SCT N K m) (b : Fin N → Fin N → ℂ), IsMultBasisT c b →
    ∀ s r i, NoJordan (Top c s r (b i))

/-- Corollary 44. If `S(A)` is contained in a proper linear subspace of `A`, then `A` has no
multiplicative basis. -/
def cor_44.Claim : Prop :=
  ∀ (N K : ℕ) (m : Fin K → ℕ) (c : SCT N K m),
    (∃ U : Submodule ℂ (Fin N → ℂ), U ≠ ⊤ ∧ SA c ⊆ U) → ¬ HasMultBasisT c

/-- Example 46. In `A₁(1)` we have `e₁e₁ = e₁+e₂`, `e₁e₂ = e₂`, and for `x = se₁+te₂` the operator
`L_x` has the matrix `(s 0; s s)`. For `s ≠ 0` this is a Jordan block with eigenvalue `s`, so the
condition of Corollary 44 holds only on the line `⟨e₂⟩`, and `A₁(1)` has no multiplicative
basis. -/
def ex_46.Claim : Prop :=
  (∀ x y : Fin 2 → ℂ, mul (KA1 1) x y = ![x 0 * y 0, x 0 * y 0 + x 0 * y 1]) ∧
  SA2 (KA1 1) = {x | x 0 = 0} ∧ ¬ HasMultBasis (KA1 1)

/-- Example 47. Let `A = ℂ²` with the ternary operation `μ(x,y,z) = (xy)z`, `xy` the product of
`A₁(1)`. Then `μ(x,y,z) = (x₁y₁z₁, x₁y₁(z₁+z₂))`, `S(A) = ⟨e₂⟩`, and `A` has no multiplicative
basis. -/
def ex_47.Claim : Prop :=
  (∀ x : Fin 3 → Fin 2 → ℂ, mulm (C47 0) x =
      ![x 0 0 * x 1 0 * x 2 0, x 0 0 * x 1 0 * (x 2 0 + x 2 1)]) ∧
  SA C47 = {x | x 0 = 0} ∧ ¬ HasMultBasisT C47

end MBLean
