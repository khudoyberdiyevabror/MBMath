import MBLean.Claims2

/-!
# Statements of Section 1 (remaining results)

Theorem 4, Corollary 5, Propositions 6, 8, 10, Remark 7 (associative classes), Theorem 9,
Remark 12, Example 13, Theorem 14, Corollary 15 and Theorem A.
Conventions as in `Claims.lean`: the paper's `e₁, e₂` are `![1,0], ![0,1]`, rows `A01 … A25` are
`row 0 … row 24`.
-/

namespace MBLean
noncomputable section
open Matrix

/-! ## Theorem 4 -/

/-- The parameters used by row `k` agree. -/
def ParEq (k : Fin 25) (p q : ℂ × ℂ) : Prop :=
  (1 ≤ npar k → p.1 = q.1) ∧ (2 ≤ npar k → p.2 = q.2)

/-- Theorem 4. Let `A` be a two-dimensional complex algebra with a multiplicative basis `B` and
`A² ≠ 0`. Then `(A,B)` is equivalent to a pair formed by one row of Table 1 and a choice of its
parameters; for non-zero values of the parameters the row and the parameters are unique up to the
transformations of the last column, and the coincidences at zero values are those of (a) after
Corollary 5.

(Equivalence of pairs: the table of `A` in `B` may be changed only by rescaling and interchanging
the basis vectors (`EquivTo`). "Unique up to the transformations of the last column": the
transformations of the last column are realised by equivalent bases, and they are the only
parameter changes. Only the parameters a row actually uses are compared. "The coincidences at zero
values are those of (a)": two different rows have equal tables exactly in the cases listed in (a)
and their consequences, `coincA`.) -/
def thm_4.Claim : Prop :=
  (∀ (c : SC 2) (b : Fin 2 → Fin 2 → ℂ), IsMultBasis c b → NonZeroAlg c →
    ∃ k α β, EquivTo c b (row k α β)) ∧
  (∀ k α β, ∀ g ∈ lastCol k, EquivTo (row k α β) (stdB 2) (row k (g (α, β)).1 (g (α, β)).2)) ∧
  (∀ k α β k' α' β', ParNZ k α β → ParNZ k' α' β' →
    EquivTo (row k α β) (stdB 2) (row k' α' β') → k = k' ∧ ∃ g ∈ lastCol k, ParEq k (g (α, β)) (α', β')) ∧
  (∀ (k k' : Fin 25) α β α' β', k < k' → (row k α β = row k' α' β' ↔ coincA k k' α β α' β'))

/-! ## Corollary 5 -/

/-- Corollary 5. Every two-dimensional complex algebra with a multiplicative basis is isomorphic to
an algebra of the following list `𝓑` of `3` individual algebras, `6` one-parameter and `10`
two-parameter families, and no row of the list can be omitted. In each row the displayed basis is
multiplicative.

(`A² ≠ 0`: the zero algebra is excluded throughout, Remark 3. "No row can be omitted": for some
value of its parameters a row is isomorphic to no algebra of the other rows.) -/
def cor_5.Claim : Prop :=
  (∀ c : SC 2, HasMultBasis c → NonZeroAlg c → ∃ r α β, Iso c (rowB r α β)) ∧
  (∀ r α β, IsMultBasis (rowB r α β) (stdB 2)) ∧
  (∀ r, ∃ α β, ∀ r', r' ≠ r → ∀ α' β', ¬ Iso (rowB r α β) (rowB r' α' β')) ∧
  ((Finset.univ.filter fun r : Fin 19 => ![0,1,0,0,1,1,1,2,1,1,2,2,2,2,2,2,2,2,2] r = 0).card = 3 ∧
   (Finset.univ.filter fun r : Fin 19 => ![0,1,0,0,1,1,1,2,1,1,2,2,2,2,2,2,2,2,2] r = 1).card = 6 ∧
   (Finset.univ.filter fun r : Fin 19 => ![0,1,0,0,1,1,1,2,1,1,2,2,2,2,2,2,2,2,2] r = 2).card = 10)

/-! ## Proposition 6 -/

/-- Commutative algebras as points of `ℂ⁶` (the constants `c^k_{ij}` with `i ≤ j`). -/
def ptC (c : SC 2) : {p : Fin 2 × Fin 2 × Fin 2 // p.1 ≤ p.2.1} → ℂ := fun p => c p.1.1 p.1.2.1 p.1.2.2

/-- The commutative algebras with a multiplicative basis, in `ℂ⁶`. -/
def CommMB6 : Set ({p : Fin 2 × Fin 2 × Fin 2 // p.1 ≤ p.2.1} → ℂ) :=
  {q | ∃ c : SC 2, IsComm c ∧ HasMultBasis c ∧ q = ptC c}

/-- Proposition 6. In the space `ℂ⁸` of structure constants, the algebras with a multiplicative
basis form a subset of dimension `6`; in the `6`-dimensional space of commutative algebras the
commutative algebras with a multiplicative basis form a subset of dimension `5`. In particular, a
generic algebra and a generic commutative algebra have no multiplicative basis. -/
def prop_6.Claim : Prop :=
  zdim (MBset 2 fun _ => True) = 6 ∧ zdim CommMB6 = 5 ∧
  GenericNot (MBset 2 fun _ => True) Set.univ ∧ GenericNot CommMB6 Set.univ

/-! ## Remark 7 (associative classes) -/

/-- The six associative classes. -/
def assoc6 : Fin 6 → SC 2 := ![A05, A12 0 0, A12 0 1, A12 1 0, A12 1 1, A20 0 0]

/-- Remark 7 (associative classes). Up to isomorphism the associative algebras of Table 1 form
the six classes `A05, A12^{0,0}, A12^{0,1}, A12^{1,0}, A12^{1,1}, A20^{0,0}`, and together with
the zero algebra these are exactly the two-dimensional associative algebras. -/
def rem_7d.Claim : Prop :=
  (∀ i, IsAssoc (assoc6 i)) ∧ (∀ i j, i ≠ j → ¬ Iso (assoc6 i) (assoc6 j)) ∧
  (∀ k α β, IsAssoc (row k α β) → ∃ i, Iso (row k α β) (assoc6 i)) ∧
  (∀ c : SC 2, IsAssoc c → (∀ x y, mul c x y = 0) ∨ ∃ i, Iso c (assoc6 i))

/-! ## Proposition 8 -/

/-- `N(A)` for the rows of Table 1, as listed in Proposition 8 (equal tables of part (a) after
Corollary 5 get the value of the row where they are listed). -/
noncomputable def nmbVal (k : Fin 25) (α β : ℂ) : ℕ∞ := by
  classical
  exact
  if k ∈ ({0, 1, 4, 5, 6, 7, 14, 15} : Finset (Fin 25)) then ⊤
  else if k = 2 ∨ k = 3 then 2
  else if k ∈ ({8, 9, 10, 12, 13} : Finset (Fin 25)) then (if α = 0 then ⊤ else 1)
  else if k = 11 then
    (if α + β = 1 ∨ (α, β) = (0, 0) ∨ (α, β) = (0, -1) ∨ (α, β) = (-1, 0) then ⊤ else 1)
  else if k = 16 then
    (if β = 0 then ⊤ else if (β = 1 ∧ α ≠ 0) ∨ (β ^ 2 + β = 1 ∧ α ^ 2 * β = 1) then 2 else 1)
  else if k = 17 then
    (if α = 0 then ⊤ else if (α = 1 ∧ β ≠ 0) ∨ (α ^ 2 + α = 1 ∧ α * β ^ 2 = 1) then 2 else 1)
  else if k = 18 then
    (if (α, β) = (0, 0) then ⊤ else if (α, β) = (1, 1) ∨ (α, β) = (-1, -1) then 4
     else if (α ^ 2 - 1) * (β ^ 2 - 1) = 0 ∧ α * β ≠ 0 then 2 else 1)
  else if k = 19 then
    (if (α, β) = (0, 0) ∨ (α, β) = (1, 1) then 4 else if α = β ∧ α ^ 2 = α + 1 then 3
     else if α + β ≠ 1 ∨ (α, β) = (1, 0) ∨ (α, β) = (0, 1) then 2 else 1)
  else if k = 20 ∨ k = 21 then
    (if (α, β) = (1, 1) ∨ (α, β) = (-1, -1) then ⊤ else if (α, β) = (0, 0) then 4
     else if (α = 0 ∧ β ≠ 1) ∨ (α = 1 ∧ β ≠ 1) ∨ (β = 0 ∧ α ≠ 1) ∨ (β = 1 ∧ α ≠ 1) ∨
       (α = β ∧ α ≠ 0 ∧ α ≠ 1 ∧ α ≠ -1) then 2 else 1)
  else if k = 22 then
    (if (α, β) = (0, 0) then 4 else if α = β ∧ α ^ 3 = 1 then 3 else 1)
  else
    (if α * β = 1 then ⊤ else if (α, β) = (0, 0) then 4
     else if α ^ 3 = β ^ 3 ∧ α ≠ 0 then 2 else 1)

/-- The two lines of a basis `{u, v}`. -/
def lines2 (u v : Fin 2 → ℂ) : Set (Submodule ℂ (Fin 2 → ℂ)) := {ℂ ∙ u, ℂ ∙ v}

/-- The lines of the standard basis. -/
def stdL : Set (Submodule ℂ (Fin 2 → ℂ)) := lines2 ![1, 0] ![0, 1]

/-- Proposition 8. For every two-dimensional complex algebra `A` one has
`N(A) ∈ {0,1,2,3,4,∞}`, and all these values occur. For the algebras of Table 1 the value `N(A)`
and, when it is finite and greater than `1`, all multiplicative bases are as follows [the list of
Proposition 8]. In particular, a two-dimensional algebra with finitely many multiplicative bases
has at most four of them. Up to isomorphism, `N(A) = 4` exactly for
`A20^{0,0} ≅ A19^{1,1} ≅ A20^{1,1} ≅ ℂ ⊕ ℂ` and for `A23^{0,0} ≅ A19^{-1,-1}`, and `N(A) = 3`
exactly for `A23^{1,1} ≅ A23^{ζ,ζ} ≅ A20^{ψ,ψ}`.

(The values are `nmbVal`. The complete lists of bases are stated as equalities of the sets of
pairs of lines; `ω` is any root of `ω²+ω+1`, `√3` any `s` with `s² = 3`, `ψ` any root of
`ψ² = ψ+1`, `ζ` any cube root of unity, `φ, φ'` the two roots of `x²+x-1`.) -/
def prop_8.Claim : Prop :=
  (∀ c : SC 2, NMB c ∈ ({0, 1, 2, 3, 4, ⊤} : Set ℕ∞)) ∧
  (∀ v ∈ ({0, 1, 2, 3, 4, ⊤} : Set ℕ∞), ∃ c : SC 2, NMB c = v) ∧
  (∀ k α β, NMB (row k α β) = nmbVal k α β) ∧
  -- N = 4
  MBLines (A19 1 1) = {stdL, lines2 ![1, 0] ![1, 1], lines2 ![1, 0] ![1, -1], lines2 ![1, 1] ![1, -1]} ∧
  (∀ s : ℂ, s ^ 2 = 3 → MBLines (A19 (-1) (-1)) = {stdL, lines2 ![1, 1] ![1, -1],
    lines2 ![1, Complex.I * s] ![1, -(Complex.I / s)], lines2 ![1, -(Complex.I * s)] ![1, Complex.I / s]}) ∧
  MBLines (A20 0 0) = {stdL, lines2 ![1, 0] ![1, 1], lines2 ![0, 1] ![1, 1], lines2 ![1, 1] ![1, -1]} ∧
  MBLines (A20 1 1) = {stdL, lines2 ![1, 0] ![1, -1], lines2 ![0, 1] ![1, -1], lines2 ![0, 1] ![1, -1/2]} ∧
  (∀ ω : ℂ, ω ^ 2 + ω + 1 = 0 → MBLines (A23 0 0) = {stdL, lines2 ![1, 1] ![1, -1],
    lines2 ![1, ω] ![1, -ω], lines2 ![1, ω ^ 2] ![1, -ω ^ 2]}) ∧
  -- N = 3
  (∀ ψ : ℂ, ψ ^ 2 = ψ + 1 → MBLines (A20 ψ ψ) = {stdL, lines2 ![1, 0] ![1, -1 / (2 * ψ - 1)],
    lines2 ![1, 1 - ψ] ![1, ψ - 2]}) ∧
  (∀ ζ φ φ' : ℂ, ζ ^ 3 = 1 → φ ^ 2 + φ - 1 = 0 → φ' ^ 2 + φ' - 1 = 0 → φ ≠ φ' →
    MBLines (A23 ζ ζ) = {stdL, lines2 ![1, -ζ] ![1, φ * ζ], lines2 ![1, -ζ] ![1, φ' * ζ]}) ∧
  -- N = 2
  MBLines A03 = {stdL, lines2 ![1, 1] ![1, -1]} ∧ MBLines A04 = {stdL, lines2 ![1, 1] ![1, -1]} ∧
  (∀ α : ℂ, α ≠ 0 → MBLines (A17 α 1) = {stdL, lines2 ![1, 0] ![1, -α]}) ∧
  (∀ α β : ℂ, β ^ 2 + β = 1 → α ^ 2 * β = 1 →
    MBLines (A17 α β) = {stdL, lines2 ![1, -α] ![1, -(α * β)]}) ∧
  (∀ β : ℂ, β ≠ 0 → MBLines (A18 1 β) = {stdL, lines2 ![1, 0] ![1, -β]}) ∧
  (∀ α β : ℂ, α ^ 2 + α = 1 → α * β ^ 2 = 1 →
    MBLines (A18 α β) = {stdL, lines2 ![1, -β] ![1, -(α * β)]}) ∧
  (∀ α β γ : ℂ, γ ^ 2 = α * β → (α ^ 2 - 1) * (β ^ 2 - 1) = 0 → α * β ≠ 0 →
    (α, β) ≠ (1, 1) → (α, β) ≠ (-1, -1) → MBLines (A19 α β) = {stdL, lines2 ![1, γ] ![1, -γ]}) ∧
  (∀ α β : ℂ, α + β ≠ 1 → (α, β) ≠ (0, 0) → (α, β) ≠ (1, 1) → ¬ (α = β ∧ α ^ 2 = α + 1) →
    MBLines (A20 α β) = {stdL, lines2 ![1, 0] ![1, 1 / (1 - α - β)]}) ∧
  MBLines (A20 1 0) = {stdL, lines2 ![1, -1] ![0, 1]} ∧ MBLines (A20 0 1) = {stdL, lines2 ![1, -1] ![0, 1]} ∧
  (∀ β : ℂ, β ≠ 0 → β ≠ 1 → MBLines (A21 0 β) = {stdL, lines2 ![1, 1 - β] ![0, 1]}) ∧
  (∀ β : ℂ, β ≠ 1 → MBLines (A21 1 β) = {stdL, lines2 ![1, -1] ![0, 1]}) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → MBLines (A21 α 0) = {stdL, lines2 ![1, 0] ![1, 1 / (1 - α)]}) ∧
  (∀ α : ℂ, α ≠ 1 → MBLines (A21 α 1) = {stdL, lines2 ![1, 0] ![1, -1]}) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → α ≠ -1 → MBLines (A21 α α) = {stdL, lines2 ![1, 1] ![1, -1]}) ∧
  (∀ β : ℂ, β ≠ 0 → β ≠ 1 → MBLines (A22 0 β) = {stdL, lines2 ![1, 0] ![1, 1 / (1 - β)]}) ∧
  (∀ β : ℂ, β ≠ 1 → MBLines (A22 1 β) = {stdL, lines2 ![1, 0] ![1, -1]}) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → MBLines (A22 α 0) = {stdL, lines2 ![1, 1 - α] ![0, 1]}) ∧
  (∀ α : ℂ, α ≠ 1 → MBLines (A22 α 1) = {stdL, lines2 ![1, -1] ![0, 1]}) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → α ≠ -1 → MBLines (A22 α α) = {stdL, lines2 ![1, 1] ![1, -1]}) ∧
  (∀ α β : ℂ, α ^ 3 = β ^ 3 → α ≠ 0 → α * β ≠ 1 →
    MBLines (A24 α β) = {stdL, lines2 ![1, β / α] ![1, -(β / α)]}) ∧
  (∀ α β : ℂ, α ^ 3 = β ^ 3 → α ≠ 0 → α * β ≠ 1 →
    MBLines (A25 α β) = {stdL, lines2 ![1, α / β] ![1, -(α / β)]}) ∧
  -- in particular, and the classification up to isomorphism
  (∀ c : SC 2, NMB c ≠ ⊤ → NMB c ≤ 4) ∧
  (∀ c : SC 2, NMB c = 4 ↔ Iso c (A20 0 0) ∨ Iso c (A23 0 0)) ∧
  Iso (A20 0 0) (A19 1 1) ∧ Iso (A20 0 0) (A20 1 1) ∧ Iso (A20 0 0) (Cn 2) ∧
  Iso (A23 0 0) (A19 (-1) (-1)) ∧
  (∀ c : SC 2, NMB c = 3 ↔ Iso c (A23 1 1)) ∧
  (∀ ζ : ℂ, ζ ^ 3 = 1 → Iso (A23 1 1) (A23 ζ ζ)) ∧
  (∀ ψ : ℂ, ψ ^ 2 = ψ + 1 → Iso (A23 1 1) (A20 ψ ψ))

/-! ## Theorem 9 -/

/-- The nine algebras of Theorem 9 (A). -/
def strict9 : Fin 9 → SC 2 :=
  ![A16 1 1, A17 1 1, A18 1 1, A20 1 1, A21 1 1, A22 1 1, A23 1 1, A24 1 1, A25 1 1]

/-- The twenty-two algebras of Theorem 9 (B). -/
def almost22 : Fin 22 → SC 2 :=
  ![A01, A02 0, A02 1, A03, A04, A05, A07, A09 1, A10 0, A10 1, A11 1, A12 1 1, A13 0, A13 1,
    A14 1, A15 1, A16 0 1, A17 0 1, A18 1 0, A23 0 0, A23 0 1, A23 1 0]

/-- Theorem 9. (A) A two-dimensional algebra has a strictly multiplicative basis if and only if it
is isomorphic to one of the `9` pairwise non-isomorphic algebras `A16^{1,1}, A17^{1,1},
A18^{1,1}, A20^{1,1}, A21^{1,1}, A22^{1,1}, A23^{1,1}, A24^{1,1}, A25^{1,1}`. (B) A
two-dimensional algebra without a strictly multiplicative basis has an almost strictly
multiplicative basis if and only if it is isomorphic to one of the following `22` pairwise
non-isomorphic algebras [list]. The zero algebra also has an almost strictly multiplicative basis;
it is omitted because it is excluded throughout. -/
def thm_9.Claim : Prop :=
  (∀ c : SC 2, (∃ b, IsStrictMB c b) ↔ ∃ i, Iso c (strict9 i)) ∧
  (∀ i j, i ≠ j → ¬ Iso (strict9 i) (strict9 j)) ∧
  (∀ c : SC 2, NonZeroAlg c →
    ((¬ ∃ b, IsStrictMB c b) ∧ (∃ b, IsAlmostStrictMB c b) ↔ ∃ i, Iso c (almost22 i))) ∧
  (∀ i j, i ≠ j → ¬ Iso (almost22 i) (almost22 j)) ∧
  (∃ b, IsAlmostStrictMB (0 : SC 2) b)

/-! ## Proposition 10, Remark 12, Example 13 -/

/-- Proposition 10. A two-dimensional algebra admits a quasi-multiplicative basis if and only if it
admits a multiplicative basis. -/
def prop_10.Claim : Prop := ∀ c : SC 2, HasQuasiMultBasis c ↔ HasMultBasis c

/-- Remark 12. For every `n ≥ 3` there is an `n`-dimensional algebra with a quasi-multiplicative
basis and without a multiplicative basis. Let `V` be an algebra of dimension `n-1` without a
multiplicative basis and with `V² = V`, let `v ∈ V`, and let `A = V ⊕ ℂe` with the product of `V`
and with `ee = v`, `eV = Ve = 0`. Then `A` has a quasi-multiplicative basis and no multiplicative
basis. In every dimension `m = n-1 ≥ 2` the algebra `V_m` (`v₁v₁ = v₁+v₂`, `v₁v₂ = v₂`,
`vᵢvᵢ = vᵢ` for `3 ≤ i ≤ m`) satisfies `V_m² = V_m` and has no multiplicative basis. -/
def rem_12.Claim : Prop :=
  (∀ n, 3 ≤ n → ∃ c : SC n, HasQuasiMultBasis c ∧ ¬ HasMultBasis c) ∧
  (∀ m, 2 ≤ m → ∀ (V : SC m) (v : Fin m → ℂ), ¬ HasMultBasis V → SqFull V →
    HasQuasiMultBasis (extE V v) ∧ ¬ HasMultBasis (extE V v)) ∧
  (∀ m, 2 ≤ m → SqFull (Vm m) ∧ ¬ HasMultBasis (Vm m))

/-- Example 13. Let `A` be the three-dimensional Lie algebra with basis `{h,x,y}` and non-zero
products `hx = x, xh = -x, hy = x+y, yh = -x-y`. Then `A` has no quasi-multiplicative basis.
(That `A` is a Lie algebra is part of the statement.) -/
def ex_13.Claim : Prop :=
  IsAnticomm L13 ∧
  (∀ x y z, mul L13 x (mul L13 y z) + mul L13 y (mul L13 z x) + mul L13 z (mul L13 x y) = 0) ∧
  ¬ HasQuasiMultBasis L13

/-! ## The Kaygorodov–Volkov list (Table 2) -/

def KA2 : SC 2 := tab2 ![0, 1] ![0, 1] ![0, -1] 0
def KA4 (α : ℂ) : SC 2 := tab2 ![α, 1] ![1, α] ![-1, 0] 0
def KB1 (α : ℂ) : SC 2 := tab2 0 ![1 - α, 1] ![α, -1] 0
def KB2 (α : ℂ) : SC 2 := tab2 0 ![1 - α, 0] ![α, 0] 0
def KB3 : SC 2 := tab2 0 ![0, 1] ![0, -1] 0
def KD1 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![1 - α, β] ![α, -β] 0
def KD2 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![0, α] ![0, β] 0
def KD3 (α β : ℂ) : SC 2 := tab2 ![1, 0] ![1, α] ![-1, β] 0
def KE1 (α β γ δ : ℂ) : SC 2 := tab2 ![1, 0] ![α, β] ![γ, δ] ![0, 1]
def KE2 (α β γ : ℂ) : SC 2 := tab2 ![1, 0] ![1 - α, β] ![α, γ] ![0, 1]
noncomputable def KE3 (α β γ : ℂ) : SC 2 := tab2 ![1, 0] ![(1 - α) * γ, β / γ] ![α * γ, (1 - β) / γ] ![0, 1]
def KE5 (α : ℂ) : SC 2 := tab2 ![1, 0] ![1 - α, α] ![α, 1 - α] ![0, 1]

/-- The algebras of Table 2 with their parameters. -/
inductive KVLabel
  | A1 (α : ℂ) | A2 | A3 | A4 (α : ℂ) | B1 (α : ℂ) | B2 (α : ℂ) | B3
  | C (α β : ℂ) | D1 (α β : ℂ) | D2 (α β : ℂ) | D3 (α β : ℂ) | D4 (α β : ℂ)
  | E1 (α β γ δ : ℂ) | E2 (α β γ : ℂ) | E3 (α β γ : ℂ) | E4 | E5 (α : ℂ)

/-- The algebra of Table 2 with a given label. -/
noncomputable def KV : KVLabel → SC 2
  | .A1 α => KA1 α | .A2 => KA2 | .A3 => KA3 | .A4 α => KA4 α | .B1 α => KB1 α | .B2 α => KB2 α
  | .B3 => KB3 | .C α β => KC α β | .D1 α β => KD1 α β | .D2 α β => KD2 α β | .D3 α β => KD3 α β
  | .D4 α β => KD4 α β | .E1 α β γ δ => KE1 α β γ δ | .E2 α β γ => KE2 α β γ
  | .E3 α β γ => KE3 α β γ | .E4 => KE4 | .E5 α => KE5 α

/-- `D(Γ)`, `C₁(Γ)`, `C₂(Γ)`, `C₃(Γ)` for `Γ = (α,β,γ,δ)`. -/
def DΓ (α β γ δ : ℂ) : ℂ := (α + γ) * (β + δ) - 1
noncomputable def C3Γ (α β γ δ : ℂ) : ℂ × ℂ :=
  ((β * γ - (α - 1) * (δ - 1)) / DΓ α β γ δ, (α * δ - (β - 1) * (γ - 1)) / DΓ α β γ δ)

/-- The parameter conditions of Table 2 (the exclusions `∉ T`, `β+γ ≠ 1`, `γ ∉ {0,1}`,
`D(Γ) ≠ 0`, `C₁(Γ), C₂(Γ) ∉ T`; the choice of orbit representatives is expressed by `KVequiv`). -/
def KVvalid : KVLabel → Prop
  | .D2 α β => α + β ≠ 1
  | .D3 α β => α + β ≠ 1
  | .E1 α β γ δ => DΓ α β γ δ ≠ 0 ∧ β + δ ≠ 1 ∧ γ + α ≠ 1
  | .E2 _ β γ => β + γ ≠ 1
  | .E3 _ _ γ => γ ≠ 0 ∧ γ ≠ 1
  | _ => True

/-- The triple `(C₁, C₂, C₃)` of `E₁(Γ)`. -/
noncomputable def Ctrip (α β γ δ : ℂ) : Fin 3 → ℂ × ℂ := ![(β, δ), (γ, α), C3Γ α β γ δ]

/-- The identifications of Table 2: `A₄(α) = A₄(-α)`, `C(α,β) = C(α,-β)`,
`D₁(α,β) = D₁(1-α+β,β)`, `E₃(α,β,γ) = E₃(β,α,γ⁻¹)`, and `E₁(Γ) = E₁(Γ')` if `Γ, Γ'` lie in the
same `S₃`-orbit (permutations of `(C₁,C₂,C₃)`). -/
def KVequiv : KVLabel → KVLabel → Prop
  | .A4 α, .A4 α' => α' = α ∨ α' = -α
  | .C α β, .C α' β' => α' = α ∧ (β' = β ∨ β' = -β)
  | .D1 α β, .D1 α' β' => β' = β ∧ (α' = α ∨ α' = 1 - α + β)
  | .E3 α β γ, .E3 α' β' γ' => (α', β', γ') = (α, β, γ) ∨ (α', β', γ') = (β, α, γ⁻¹)
  | .E1 α β γ δ, .E1 α' β' γ' δ' =>
      ∃ σ : Equiv.Perm (Fin 3), ∀ i, Ctrip α' β' γ' δ' i = Ctrip α β γ δ (σ i)
  | L, L' => L = L'

/-- `c` is isomorphic to the algebra of Table 2 with label `L`, whose parameters are admissible. -/
def IsoKV (c : SC 2) (L : KVLabel) : Prop := KVvalid L ∧ Iso c (KV L)

/-- Kaygorodov–Volkov, Theorem 3 (cited): every non-zero two-dimensional algebra over `ℂ` is
isomorphic to exactly one algebra of Table 2 (up to the identifications of the table). -/
def KVTheorem3 : Prop :=
  (∀ c : SC 2, NonZeroAlg c → ∃ L, IsoKV c L) ∧
  (∀ L L', KVvalid L → KVvalid L' → Iso (KV L) (KV L') → KVequiv L L')

/-! ## Theorem 14 -/

/-- `Δ = 4α³ + 4β³ + α²β² + 18αβ - 27`. -/
def Δ24 (α β : ℂ) : ℂ := 4 * α ^ 3 + 4 * β ^ 3 + α ^ 2 * β ^ 2 + 18 * α * β - 27

/-- `θ₁, θ₂` are two of the three roots, counted with multiplicities, of the cubic (eq:cubic). -/
def TwoRoots24 (α β θ₁ θ₂ : ℂ) : Prop :=
  ∃ θ₃ : ℂ, ∀ θ : ℂ, (α * β - 1) * θ ^ 3 + (α ^ 3 + β ^ 3 + α * β - 3) * θ ^ 2 +
    (α ^ 2 * β ^ 2 + 2 * α * β - 3) * θ - (α * β - 1) ^ 2 =
    (α * β - 1) * ((θ - θ₁) * (θ - θ₂) * (θ - θ₃))

/-- The enumeration of Theorem 14: every row of Table 1 is isomorphic to the algebra of Table 2
given there, for all values of the parameters. -/
def Enum14 : Prop :=
  IsoKV A01 (.B2 1) ∧ IsoKV A06 (.B2 1) ∧
  (∀ α : ℂ, α ≠ -1 → IsoKV (A02 α) (.B2 (α / (1 + α))) ∧ IsoKV (A08 α) (.B2 (α / (1 + α)))) ∧
  IsoKV (A02 (-1)) .B3 ∧
  IsoKV A03 (.D1 0 (-1)) ∧ IsoKV (A19 (-1) 1) (.D1 0 (-1)) ∧
  IsoKV A04 (.D1 1 1) ∧ IsoKV (A19 1 (-1)) (.D1 1 1) ∧
  IsoKV A05 .A3 ∧
  IsoKV A07 (.E3 1 1 (-1)) ∧ IsoKV (A22 (-1) (-1)) (.E3 1 1 (-1)) ∧
    IsoKV (A24 (-1) (-1)) (.E3 1 1 (-1)) ∧
  IsoKV (A08 (-1)) .A2 ∧
  (∀ α γ : ℂ, α ≠ 0 → α ≠ -1/4 → α * γ ^ 2 + (2 * α + 1) * γ + α = 0 →
    IsoKV (A09 α) (.E3 (-γ⁻¹) (-γ) γ)) ∧
  IsoKV (A09 (-1/4)) (.D4 0 (-1)) ∧ IsoKV (A09 0) (.B2 0) ∧
  (∀ α γ : ℂ, α ^ 2 ≠ -4 → γ ^ 2 + (α ^ 2 + 2) * γ + 1 = 0 →
    IsoKV (A10 α) (.E3 ((γ + 1) / γ) (γ + 1) γ)) ∧
  (∀ α : ℂ, α ^ 2 = -4 → IsoKV (A10 α) (.D4 1 2)) ∧ IsoKV (A10 0) (.E3 0 0 (-1)) ∧
  (∀ α : ℂ, α ≠ -1 → IsoKV (A11 α) (.E3 (α / (α + 1)) (α / (α + 1)) (-1))) ∧
  IsoKV (A11 (-1)) (.A4 0) ∧
  (∀ α β : ℂ, α + β ≠ 1 → IsoKV (A12 α β) (.D2 β α)) ∧
  (∀ α : ℂ, IsoKV (A12 α (1 - α)) (.E5 (1 - α))) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → IsoKV (A13 α) (.E3 0 (1 - α) α)) ∧
  IsoKV (A13 1) (.D4 0 0) ∧ IsoKV (A13 0) (.D1 0 0) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → IsoKV (A14 α) (.E3 1 α α)) ∧
  IsoKV (A14 1) (.D4 1 1) ∧ IsoKV (A14 0) (.D1 0 0) ∧
  (∀ α : ℂ, α ≠ -1 → IsoKV (A15 α) (.D1 (1 / (1 + α)) 0)) ∧ IsoKV (A15 (-1)) (.D3 0 0) ∧
  (∀ α β a : ℂ, (α + β) ^ 2 ≠ 4 →
    (4 - (α + β) ^ 2) * a ^ 2 + ((α + β) ^ 2 - 4) * a + 1 - α * β = 0 →
    IsoKV (A16 α β) (.D1 a 0)) ∧
  (∀ α β : ℂ, (α + β) ^ 2 = 4 → α ≠ β → IsoKV (A16 α β) (.D3 0 0)) ∧
  IsoKV (A16 1 1) (.D2 0 0) ∧ IsoKV (A16 (-1) (-1)) (.D2 0 0) ∧ IsoKV (A12 0 0) (.D2 0 0) ∧
  (∀ α β t : ℂ, β ≠ 0 → β ≠ 1 → α ^ 2 ≠ 4 * (1 - β) →
    β ^ 2 * t ^ 2 + β * (α ^ 2 - 2) * t + 1 - α ^ 2 * β = 0 →
    IsoKV (A17 α β) (.E1 t 0 ((1 - β) / β) β)) ∧
  (∀ α β : ℂ, α ^ 2 = 4 * (1 - β) → β ≠ 0 → β ≠ 1 → IsoKV (A17 α β) (.E2 ((1 - β) / β) 0 β)) ∧
  (∀ α : ℂ, α ≠ 0 → IsoKV (A17 α 1) (.E2 0 0 (1 - α ^ 2))) ∧ IsoKV (A17 0 1) (.C 0 0) ∧
  (∀ α a : ℂ, α ^ 2 ≠ 4 → (4 - α ^ 2) * a ^ 2 + (α ^ 2 - 4) * a + 1 = 0 →
    IsoKV (A17 α 0) (.D1 a 0)) ∧
  IsoKV (A17 2 0) (.D3 0 0) ∧ IsoKV (A17 (-2) 0) (.D3 0 0) ∧
  (∀ α β u : ℂ, α ≠ 0 → α ≠ 1 → β ^ 2 ≠ 4 * (1 - α) →
    α ^ 2 * u ^ 2 + α * (β ^ 2 - 2) * u + 1 - α * β ^ 2 = 0 →
    IsoKV (A18 α β) (.E1 ((1 - α) / α) α u 0)) ∧
  (∀ α β : ℂ, β ^ 2 = 4 * (1 - α) → α ≠ 0 → α ≠ 1 →
    IsoKV (A18 α β) (.E2 ((2 * α - 1) / α) α 0)) ∧
  (∀ β : ℂ, β ≠ 0 → IsoKV (A18 1 β) (.E2 1 (1 - β ^ 2) 0)) ∧ IsoKV (A18 1 0) (.C 1 0) ∧
  (∀ β a : ℂ, β ^ 2 ≠ 4 → (4 - β ^ 2) * a ^ 2 + (β ^ 2 - 4) * a + 1 = 0 →
    IsoKV (A18 0 β) (.D1 a 0)) ∧
  IsoKV (A18 0 2) (.D3 0 0) ∧ IsoKV (A18 0 (-2)) (.D3 0 0) ∧
  (∀ α β : ℂ, α + β ≠ 0 → α + β ≠ 1 →
    IsoKV (A19 α β) (.E1 ((1 - α) / (α + β)) α ((1 - β) / (α + β)) β)) ∧
  (∀ α : ℂ, IsoKV (A19 α (-α)) (.D1 ((1 + α) / 2) α)) ∧
  (∀ α : ℂ, IsoKV (A19 α (1 - α)) (.C α 0)) ∧
  (∀ α β : ℂ, α + β ≠ 1 → IsoKV (A20 α β) (.E1 α 0 β 0)) ∧
  (∀ α : ℂ, IsoKV (A20 α (1 - α)) (.E2 (1 - α) 0 0)) ∧
  (∀ α β : ℂ, α ≠ 1 → β ≠ 1 → α * β ≠ 1 → IsoKV (A21 α β) (.E1 α 0 0 β)) ∧
  (∀ β : ℂ, β ≠ 1 → IsoKV (A21 1 β) (.E2 0 0 β) ∧ IsoKV (A21 β 1) (.E2 0 0 β)) ∧
  IsoKV (A21 1 1) (.E5 0) ∧ IsoKV (A12 1 0) (.E5 0) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → IsoKV (A21 α α⁻¹) (.E3 0 0 α)) ∧
  (∀ α β : ℂ, α ≠ 1 → β ≠ 1 → α * β ≠ 1 → IsoKV (A22 α β) (.E1 0 α β 0)) ∧
  (∀ β : ℂ, β ≠ 1 → IsoKV (A22 1 β) (.E2 1 β 0) ∧ IsoKV (A22 β 1) (.E2 1 β 0)) ∧
  IsoKV (A22 1 1) (.E5 1) ∧ IsoKV (A12 0 1) (.E5 1) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → IsoKV (A22 α α⁻¹) (.E3 1 1 α)) ∧
  (∀ α β x₁ x₂ : ℂ, 4 * (α + β) ^ 3 ≠ 27 → x₁ ≠ x₂ → x₁ ^ 3 + (α + β) * x₁ ^ 2 = 1 →
    x₂ ^ 3 + (α + β) * x₂ ^ 2 = 1 →
    IsoKV (A23 α β) (.E1 (α * x₂ ^ 2 - 1) (β * x₁ ^ 2 - 1) (β * x₂ ^ 2 - 1) (α * x₁ ^ 2 - 1))) ∧
  (∀ α β : ℂ, 4 * (α + β) ^ 3 = 27 →
    IsoKV (A23 α β) (.E2 (3 * β / (α + β) - 1) (3 * β / (4 * (α + β)) - 1)
      (3 * α / (4 * (α + β)) - 1))) ∧
  (∀ α β θ₁ θ₂ : ℂ, α * β ≠ 1 → Δ24 α β ≠ 0 → TwoRoots24 α β θ₁ θ₂ →
    IsoKV (A24 α β) (.E1 θ₂ (-1) (-1) θ₁) ∧ IsoKV (A25 α β) (.E1 (-1) θ₁ θ₂ (-1))) ∧
  (∀ α β : ℂ, Δ24 α β = 0 → α * β ≠ 1 → α * β ≠ 9 →
    IsoKV (A24 α β) (.E2 (-1) (-1) ((α * β - 1) / 4)) ∧
    IsoKV (A25 α β) (.E2 2 ((α * β - 1) / 4) (-1))) ∧
  (∀ α β : ℂ, α ^ 3 = -27 → β ^ 3 = -27 → α * β = 9 →
    IsoKV (A24 α β) (.C (-1) 0) ∧ IsoKV (A25 α β) (.C 2 0)) ∧
  (∀ α : ℂ, α ≠ 0 → α ^ 3 ≠ 1 →
    IsoKV (A24 α α⁻¹) (.E3 1 1 (-1)) ∧ IsoKV (A25 α α⁻¹) (.E3 0 0 (-1))) ∧
  (∀ α : ℂ, α ^ 3 = 1 →
    IsoKV (A24 α α⁻¹) (.D2 (-1) 0) ∧ IsoKV (A12 0 (-1)) (.D2 (-1) 0) ∧
    IsoKV (A25 α α⁻¹) (.D2 0 (-1)) ∧ IsoKV (A12 (-1) 0) (.D2 0 (-1)))

/-- Theorem 14. Every algebra of Table 1 is isomorphic to exactly one algebra of Table 2, namely to
the algebra given, for all values of the parameters, by the enumeration below. Consequently an
algebra of Table 2 has a multiplicative basis if and only if it occurs in that enumeration.

(The enumeration is `Enum14`; "exactly one": any two admissible algebras of Table 2 isomorphic to
the same row are identified in Table 2. The consequence is the first part of Corollary 15.) -/
def thm_14.Claim : Prop :=
  Enum14 ∧
  (∀ k α β L L', IsoKV (row k α β) L → IsoKV (row k α β) L' → KVequiv L L')

/-- Kaygorodov–Volkov, Theorem 3. -/
def thm_14.Cited : Prop := KVTheorem3

/-! ## Corollary 15 -/

/-- The parameter forms of class `E₂` that occur (Corollary 15 (E)). -/
def E2occ (α β γ : ℂ) : Prop :=
  (β = 0 ∧ γ = 0) ∨ (α = 0 ∧ β = 0) ∨ (α = 1 ∧ γ = 0) ∨ (β = 0 ∧ γ * (1 + α) = 1) ∨
  (γ = 0 ∧ β * (2 - α) = 1) ∨ (β = (α - 3) / 4 ∧ γ = -(α + 2) / 4) ∨
  (α = -1 ∧ β = -1 ∧ γ ≠ 0) ∨ (α = 2 ∧ γ = -1 ∧ β ≠ 0)

/-- The parameter forms of class `E₃` that occur (Corollary 15 (E)). -/
def E3occ (α β γ : ℂ) : Prop :=
  (α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 1) ∨ (α = β ∧ γ = -1) ∨ (α = 0 ∧ β = 1 - γ) ∨
  (α = 1 ∧ β = γ) ∨ (α = -1 / γ ∧ β = -γ) ∨ (α = (γ + 1) / γ ∧ β = γ + 1)

/-- The algebras of Table 2 without a multiplicative basis, class by class (Corollary 15 (A)–(E)). -/
def NoMB15 : KVLabel → Prop
  | .A1 _ => True
  | .A4 α => α ≠ 0
  | .B1 _ => True
  | .C _ β => β ≠ 0
  | .D1 α β => β ≠ 0 ∧ 2 * α ≠ 1 + β
  | .D3 α β => (α, β) ≠ (0, 0)
  | .D4 α β => (α, β) ≠ (0, 0) ∧ (α, β) ≠ (1, 1) ∧ (α, β) ≠ (0, -1) ∧ (α, β) ≠ (1, 2)
  | .E4 => True
  | .E2 α β γ => ¬ E2occ α β γ
  | .E3 α β γ => ¬ E3occ α β γ ∧ ¬ E3occ β α γ⁻¹
  | .E1 α β γ δ => ¬ ∃ (k : Fin 25) (a b : ℂ), 16 ≤ k.val ∧ Iso (KE1 α β γ δ) (row k a b)
  | _ => False

/-- Corollary 15. An algebra of Table 2 has a multiplicative basis if and only if it occurs in the
enumeration of Theorem 14. Class by class, the algebras of Table 2 without a multiplicative basis
are the following. (A) Class A: all `A₁(α)`, and `A₄(α)` with `α ≠ 0`. (B) Class B: all `B₁(α)`.
(C) Class C: `C(α,β)` with `β ≠ 0`. (D) Class D: `D₁(α,β)` with `β ≠ 0` and `2α ≠ 1+β`;
`D₃(α,β)` with `(α,β) ≠ (0,0)`; `D₄(α,β)` with `(α,β) ∉ {(0,0),(1,1),(0,-1),(1,2)}`. (E) Class
E: `E₄`; the `E₂(α,β,γ)` whose parameters are not of one of the forms [`E2occ`]; the
`E₃(α,β,γ)` such that neither `(α,β,γ)` nor `(β,α,γ⁻¹)` is of one of the forms [`E3occ`]; and the
`E₁(Γ)` that are not isomorphic to any algebra of the families `E₁` occurring in the items
`A17`–`A25` of that enumeration.

("Occurs in the enumeration": is isomorphic to a row of Table 1; for `E₁` the items `A17`–`A25`
are the rows `16 ≤ k`.) -/
def cor_15.Claim : Prop :=
  ∀ L, KVvalid L →
    (HasMultBasis (KV L) ↔ ∃ k α β, Iso (KV L) (row k α β)) ∧ (HasMultBasis (KV L) ↔ ¬ NoMB15 L)

/-- Kaygorodov–Volkov, Theorem 3. -/
def cor_15.Cited : Prop := KVTheorem3

/-! ## Theorem A -/

/-- Theorem A. The two-dimensional complex algebras with a multiplicative basis are classified and
counted as follows. (A) The pairs `(A,B)` are classified by the rows of Table 1: `6` individual
algebras, `8` one-parameter and `11` two-parameter families (Theorem 4); up to isomorphism the
algebras are the `3` individual algebras, `6` one-parameter and `10` two-parameter families of
Corollary 5. (B) Up to rescaling and reordering, such an algebra has `0,1,2,3,4` or infinitely many
multiplicative bases, every value occurs; up to isomorphism `4` exactly for `A20^{0,0} ≅ ℂ⊕ℂ` and
`A23^{0,0}`, and `3` exactly for `A23^{1,1}`. (C) Every algebra of Table 1 is isomorphic to exactly
one algebra of the Kaygorodov–Volkov list (Theorem 14); the algebras of that list with a
multiplicative basis are exactly those occurring there (Corollary 15). -/
def thmA.Claim : Prop :=
  (thm_4.Claim ∧ cor_5.Claim ∧
    (Finset.univ.filter fun k => npar k = 0).card = 6 ∧
    (Finset.univ.filter fun k => npar k = 1).card = 8 ∧
    (Finset.univ.filter fun k => npar k = 2).card = 11) ∧
  ((∀ c : SC 2, NMB c ∈ ({0, 1, 2, 3, 4, ⊤} : Set ℕ∞)) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4, ⊤} : Set ℕ∞), ∃ c : SC 2, NMB c = v) ∧
    (∀ c : SC 2, NMB c = 4 ↔ Iso c (A20 0 0) ∨ Iso c (A23 0 0)) ∧ Iso (A20 0 0) (Cn 2) ∧
    (∀ c : SC 2, NMB c = 3 ↔ Iso c (A23 1 1))) ∧
  (thm_14.Claim ∧ cor_15.Claim)

/-- Kaygorodov–Volkov, Theorem 3. -/
def thmA.Cited : Prop := KVTheorem3

end
end MBLean
