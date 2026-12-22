import MBLean.Claims
import MBLean.Basic

/-! Open questions section: Proposition 43 (B) and Corollary 44.

The key fact: a linear map sending every vector of a basis to a multiple of a basis vector has no
Jordan block of size `≥ 2` with a non-zero eigenvalue. -/

set_option linter.all false
namespace MBLean
open Matrix Function

/-- Some positive iterate of a self-map of a finite type is idempotent. -/
theorem exists_iterate_idem {α : Type*} [Fintype α] [DecidableEq α] (g : α → α) :
    ∃ p, 1 ≤ p ∧ g^[p] ∘ g^[p] = g^[p] := by
  classical
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card (α → α) + 1) => g^[k]) (by simp)
  have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  -- get `m < n` with `g^[m] = g^[n]`
  obtain ⟨m, n, hmn, hgn⟩ : ∃ m n : ℕ, m < n ∧ g^[m] = g^[n] := by
    rcases Nat.lt_or_gt_of_ne hab' with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  set d := n - m with hd
  have hd1 : 1 ≤ d := by omega
  have hmd : g^[m + d] = g^[m] := by rw [show m + d = n by omega]; exact hgn.symm
  have key : ∀ q, g^[m + q * d] = g^[m] := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show m + (q + 1) * d = q * d + (m + d) by ring, iterate_add, hmd, ← iterate_add,
        show q * d + m = m + q * d by ring, ih]
  refine ⟨(m + 1) * d, by nlinarith, ?_⟩
  have hle : m + 1 ≤ (m + 1) * d := Nat.le_mul_of_pos_right _ hd1
  calc g^[(m + 1) * d] ∘ g^[(m + 1) * d] = g^[(m + 1) * d + (m + 1) * d] := (iterate_add _ _ _).symm
    _ = g^[((m + 1) * d - m) + (m + (m + 1) * d)] := by congr 1; omega
    _ = g^[(m + 1) * d - m] ∘ g^[m + (m + 1) * d] := iterate_add _ _ _
    _ = g^[(m + 1) * d - m] ∘ g^[m] := by rw [key]
    _ = g^[(m + 1) * d - m + m] := (iterate_add _ _ _).symm
    _ = g^[(m + 1) * d] := by congr 1; omega


/-- Coordinates of a map sending `eⱼ` to `W j • e_{G j}`. -/
theorem apply_of_monomial {N : ℕ} (h : V N →ₗ[ℂ] V N) (W : Fin N → ℂ) (G : Fin N → Fin N)
    (hh : ∀ j, h (Pi.single j 1) = W j • Pi.single (G j) 1) (y : V N) (k : Fin N) :
    h y k = ∑ j, if G j = k then W j * y j else 0 := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (y j) : V N) = y j • Pi.single j 1 by
    funext i; by_cases h : i = j <;> simp [h]]
  rw [map_smul, hh]
  by_cases hk : G j = k
  · subst hk; simp; ring
  · simp [hk, Pi.single_apply, Ne.symm hk]

/-- An operator with `h eⱼ = W j • e_{G j}` and `G ∘ G = G` has no Jordan block with non-zero
eigenvalue. -/
theorem noJordan_idem {N : ℕ} (h : V N →ₗ[ℂ] V N) (W : Fin N → ℂ) (G : Fin N → Fin N)
    (hG : G ∘ G = G) (hh : ∀ j, h (Pi.single j 1) = W j • Pi.single (G j) 1) : NoJordan h := by
  have hG' : ∀ j, G (G j) = G j := fun j => congrFun hG j
  have hc := apply_of_monomial h W G hh
  -- non-fixed coordinates of an image vanish
  have hnf : ∀ w k, G k ≠ k → h w k = 0 := by
    intro w k hk
    rw [hc]; refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · exact absurd (by rw [← hj, hG']) hk
    · rfl
  -- fixed coordinates
  have hfx : ∀ w k, G k = k → (∀ j, G j ≠ j → w j = 0) → h w k = W k * w k := by
    intro w k hk hw
    rw [hc, Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hjk
      split_ifs with hj
      · rw [hw j (by rw [hj]; exact Ne.symm hjk)]; ring
      · rfl
    · simp
  intro l hl y hz
  set z := h y - l • y with hzdef
  -- step a: non-fixed coordinates of `z` and `y` vanish
  have hza : ∀ k, G k ≠ k → z k = 0 := by
    intro k hk
    have := congrFun hz k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hnf z k hk] at this
    have : l * z k = 0 := by linear_combination -this
    exact (mul_eq_zero.mp this).resolve_left hl
  have hya : ∀ k, G k ≠ k → y k = 0 := by
    intro k hk
    have := hza k hk
    simp only [hzdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hnf y k hk] at this
    have : l * y k = 0 := by linear_combination -this
    exact (mul_eq_zero.mp this).resolve_left hl
  funext k
  by_cases hk : G k = k
  · have h1 : z k = (W k - l) * y k := by
      simp only [hzdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfx y k hk hya]; ring
    have h2 := congrFun hz k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hfx z k hk hza] at h2
    have h3 : ((W k - l) * y k) * (W k - l) = 0 := by rw [← h1]; linear_combination h2
    have h4 : (W k - l) * y k = 0 := by
      have : ((W k - l) * y k) ^ 2 = 0 := by linear_combination y k * h3
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    show z k = 0
    rw [h1, h4]
  · exact hza k hk

/-- If a positive power of `f` has no Jordan block with non-zero eigenvalue, neither has `f`. -/
theorem noJordan_of_pow {N : ℕ} (f : V N →ₗ[ℂ] V N) (p : ℕ) (hp : 1 ≤ p)
    (h : NoJordan ⇑(f ^ p)) : NoJordan f := by
  intro l hl v hv
  set u := f v - l • v with hu
  have hfu : f u = l • u := by rw [← sub_eq_zero]; exact hv
  have hfv : f v = l • v + u := by rw [hu]; abel
  have iu : ∀ k : ℕ, (f ^ k) u = l ^ k • u := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hfu, smul_smul, pow_succ]
  have iv : ∀ k : ℕ, (f ^ k) v = l ^ k • v + ((k : ℂ) * l ^ (k - 1)) • u := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, map_smul, hfv, hfu]
      rcases k with _ | k
      · simp
      · simp only [smul_add, smul_smul, Nat.add_sub_cancel]
        rw [add_assoc, ← add_smul]
        congr 1
        push_cast; ring
  have hc : ((p : ℂ) * l ^ (p - 1)) • u = 0 := by
    have := h (l ^ p) (pow_ne_zero _ hl) v ?_
    · rw [iv p] at this; simpa using this
    · rw [iv p]
      simp only [add_sub_cancel_left, map_smul, iu p, smul_smul, mul_comm, sub_self]
  rcases smul_eq_zero.mp hc with h0 | h0
  · exfalso
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      exact this h1
    · exact pow_ne_zero _ hl h1
  · exact h0

/-- A map sending each standard basis vector to a multiple of a standard basis vector has no
Jordan block with non-zero eigenvalue. -/
theorem noJordan_monomial_std {N : ℕ} (f : V N →ₗ[ℂ] V N) (w : Fin N → ℂ) (g : Fin N → Fin N)
    (hf : ∀ j, f (Pi.single j 1) = w j • Pi.single (g j) 1) : NoJordan f := by
  have it : ∀ k : ℕ, ∃ W : Fin N → ℂ, ∀ j, (f ^ k) (Pi.single j 1) = W j • Pi.single (g^[k] j) 1 := by
    intro k; induction k with
    | zero => exact ⟨1, fun j => by simp⟩
    | succ k ih =>
      obtain ⟨W, hW⟩ := ih
      refine ⟨fun j => W j * w (g^[k] j), fun j => ?_⟩
      rw [pow_succ', Module.End.mul_apply, hW, map_smul, hf, smul_smul, iterate_succ_apply']
  obtain ⟨p, hp, hidem⟩ := exists_iterate_idem g
  obtain ⟨W, hW⟩ := it p
  exact noJordan_of_pow f p hp (noJordan_idem _ W _ hidem hW)

/-- The same for an arbitrary basis `b`. -/
theorem noJordan_monomial {N : ℕ} (f : V N →ₗ[ℂ] V N) (b : Fin N → V N)
    (hb : LinearIndependent ℂ b) (w : Fin N → ℂ) (g : Fin N → Fin N)
    (hf : ∀ j, f (b j) = w j • b (g j)) : NoJordan f := by
  classical
  let B := basisOfLinearIndependentOfCardEqFinrank' b hb (by simp)
  let E := B.equivFun
  have hB : ∀ j, B j = b j := fun j => by simp [B]
  have hE : ∀ j, E (b j) = Pi.single j 1 := by
    intro j; funext k
    rw [← hB j, Module.Basis.equivFun_self]
    by_cases h : j = k
    · subst h; simp
    · simp [h, Pi.single_apply, Ne.symm h]
  let f' : V N →ₗ[ℂ] V N := E.toLinearMap ∘ₗ f ∘ₗ E.symm.toLinearMap
  have hf' : ∀ j, f' (Pi.single j 1) = w j • Pi.single (g j) 1 := by
    intro j
    have : E.symm (Pi.single j 1) = b j := by rw [← hE j]; simp
    simp [f', this, hf, hE]
  have hJ := noJordan_monomial_std f' w g hf'
  intro l hl v hv
  have := hJ l hl (E v) (by
    have : f' (E v) = E (f v) := by simp [f']
    rw [this, ← map_smul, ← map_sub, show f' (E (f v - l • v)) = E (f (f v - l • v)) by simp [f'],
      ← map_smul, ← map_sub, hv, map_zero])
  have h2 : f' (E v) = E (f v) := by simp [f']
  rw [h2, ← map_smul, ← map_sub] at this
  exact E.injective (by rw [this, map_zero])

/-! ### The operators `T^{s,r}_x` are linear -/

theorem top_basis {N K : ℕ} {m : Fin K → ℕ} (c : SCT N K m) (s : Fin K) (r : Fin (m s))
    (b : Fin N → V N) (i j : Fin N) :
    Top c s r (b i) (b j) = mulm (c s) (fun r' => b (update (fun _ => i) r j r')) := by
  simp only [Top]
  congr 1; funext r'
  by_cases h : r' = r
  · subst h; simp
  · simp [update_of_ne h]

theorem prop_43b.proved : prop_43b.Claim := by
  intro N K m c b hb s r i
  have hex : ∀ j, ∃ k, ∃ t : ℂ, TopL c s r (b i) (b j) = t • b k := by
    intro j
    obtain ⟨k, t, h⟩ := hb.2 s (update (fun _ => i) r j)
    exact ⟨k, t, by simp only [TopL, LinearMap.coe_mk, AddHom.coe_mk]; rw [top_basis]; exact h⟩
  choose g w hgw using hex
  exact noJordan_monomial (TopL c s r (b i)) b hb.1 w g hgw

/-- A linearly independent family of `N` vectors in `ℂ^N` spans everything. -/
theorem span_top {N : ℕ} (b : Fin N → V N) (hb : LinearIndependent ℂ b) :
    Submodule.span ℂ (Set.range b) = ⊤ :=
  hb.span_eq_top_of_card_eq_finrank' (by simp)

theorem cor_44.proved : cor_44.Claim := by
  rintro N K m c ⟨U, hU, hS⟩ ⟨b, hb⟩
  apply hU
  rw [eq_top_iff, ← span_top b hb.1, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact hS (fun s r => prop_43b.proved N K m c b hb s r i)

/-! ### Binary version -/

def Lmul {N : ℕ} (c : SC N) (x : V N) : V N →ₗ[ℂ] V N where
  toFun := mul c x
  map_add' := mul_add_right c x
  map_smul' t y := mul_smul_right c t x y

def Rmul {N : ℕ} (c : SC N) (x : V N) : V N →ₗ[ℂ] V N where
  toFun := fun y => mul c y x
  map_add' y z := mul_add_left c y z x
  map_smul' t y := mul_smul_left c t y x

theorem noJordan_of_multBasis {N : ℕ} {c : SC N} {b : Fin N → V N} (hb : IsMultBasis c b)
    (i : Fin N) : NoJordan (mul c (b i)) ∧ NoJordan (fun y => mul c y (b i)) := by
  constructor
  · choose g w hgw using fun j => hb.2 i j
    exact noJordan_monomial (Lmul c (b i)) b hb.1 w g hgw
  · choose g w hgw using fun j => hb.2 j i
    exact noJordan_monomial (Rmul c (b i)) b hb.1 w g hgw

/-- Binary Corollary 44: if `S(A)` lies in a proper subspace, there is no multiplicative basis. -/
theorem noMB_of_SA2 {N : ℕ} (c : SC N) (U : Submodule ℂ (V N)) (hU : U ≠ ⊤)
    (hS : SA2 c ⊆ U) : ¬ HasMultBasis c := by
  rintro ⟨b, hb⟩
  apply hU
  rw [eq_top_iff, ← span_top b hb.1, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact hS (noJordan_of_multBasis hb i)

end MBLean
