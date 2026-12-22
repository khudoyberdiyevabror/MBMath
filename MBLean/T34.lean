import MBLean.T33
/-! # Proposition 41 (orbit formula) -/
set_option linter.all false
namespace MBLean
open Function
theorem li_two {n : ℕ} {f : Fin n → Fin n → ℂ} (hf : LinearIndependent ℂ f) {k κ : Fin n} {t α : ℂ}
    (h : t • f k = α • f κ) (ht : t ≠ 0) : k = κ ∧ α = t := by
  classical
  by_cases hk : k = κ
  · subst hk
    refine ⟨rfl, ?_⟩
    have h0 : (α - t) • f k = 0 := by rw [sub_smul, ← h, sub_self]
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact sub_eq_zero.mp h1
    · exact absurd h1 (hf.ne_zero k)
  · exfalso
    have := Fintype.linearIndependent_iff.mp hf (Pi.single k t - Pi.single κ α) (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp),
        Finset.sum_eq_single κ (fun j _ hj => by simp [hj]) (by simp)]
      simp [h])
    have := this k; simp [hk] at this; exact ht this

theorem lmul_iff {n : ℕ} {b : Fin n → Fin n → ℂ} (hb : LinearIndependent ℂ b) {i j κ : Fin n} {α : ℂ}
    (h : mul (Cn n) (b i) (b j) = α • b κ) (k : Fin n) : LMul (Cn n) b i j k ↔ α ≠ 0 ∧ k = κ := by
  constructor
  · rintro ⟨t, ht, e⟩
    rw [h] at e
    obtain ⟨h1, h2⟩ := li_two hb e.symm ht
    exact ⟨h2 ▸ ht, h1⟩
  · rintro ⟨hα, rfl⟩; exact ⟨α, hα, h⟩

theorem sameType_of {n : ℕ} {b b' : Fin n → Fin n → ℂ} (hb : LinearIndependent ℂ b)
    (hb' : LinearIndependent ℂ b') (κ : Fin n → Fin n → Fin n) (α β : Fin n → Fin n → ℂ)
    (h : ∀ i j, mul (Cn n) (b i) (b j) = α i j • b (κ i j))
    (h' : ∀ i j, mul (Cn n) (b' i) (b' j) = β i j • b' (κ i j)) (hz : ∀ i j, α i j = 0 ↔ β i j = 0) :
    SameType (Cn n) b b' := by
  refine ⟨Equiv.refl _, fun i j k => ⟨?_, ?_⟩⟩
  · simp only [Equiv.refl_apply]
    rw [lmul_iff hb (h i j), lmul_iff hb' (h' i j), Ne, Ne, hz]
  · simp only [Equiv.refl_apply]
    rw [h, h', smul_eq_zero, smul_eq_zero, hz]
    simp [hb.ne_zero, hb'.ne_zero]


/-! ## Proposition 41 (orbit formula) -/

/-- The lines of the basis `k ↦ b i (π k)` obtained by permuting coordinates. -/
def PhiL {n : ℕ} (b : Fin n → Fin n → ℂ) (π : Equiv.Perm (Fin n)) :
    Set (Submodule ℂ (Fin n → ℂ)) := Set.range (fun i => ℂ ∙ (fun k => b i (π k)))

def MapP {n : ℕ} (τ : Equiv.Perm (Fin n)) (L : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ) :=
  L.map (LinearMap.funLeft ℂ ℂ τ)

theorem mapP_inj {n : ℕ} (τ : Equiv.Perm (Fin n)) : Injective (MapP τ) :=
  Submodule.map_injective_of_injective (LinearMap.funLeft_injective_of_surjective _ _ _ τ.surjective)

theorem phiL_mul {n : ℕ} (b : Fin n → Fin n → ℂ) (π τ : Equiv.Perm (Fin n)) :
    PhiL b (π * τ) = MapP τ '' PhiL b π := by
  unfold PhiL; rw [← Set.range_comp]; congr 1; funext i
  simp only [comp_apply, MapP, Submodule.map_span, Set.image_singleton]; rfl

theorem phiL_fiber {n : ℕ} (b : Fin n → Fin n → ℂ) (h π : Equiv.Perm (Fin n)) :
    PhiL b (h * π) = PhiL b π ↔ PhiL b h = PhiL b 1 := by
  conv_lhs => rw [show PhiL b π = PhiL b (1 * π) by rw [one_mul]]
  rw [phiL_mul, phiL_mul]; exact (Set.image_injective.mpr (mapP_inj π)).eq_iff

/-- Orbit–stabilizer for coordinate permutations of a set of lines. -/
theorem orbit_stab {n : ℕ} (b : Fin n → Fin n → ℂ) :
    ({L | ∃ π : Equiv.Perm (Fin n), L = PhiL b π}.encard) *
      ({π : Equiv.Perm (Fin n) | PhiL b π = PhiL b 1}.encard) = (n.factorial : ℕ∞) := by
  classical
  have e1 : {L | ∃ π : Equiv.Perm (Fin n), L = PhiL b π} = ↑(Finset.univ.image (PhiL b)) := by
    ext L; simp [eq_comm]
  have e2 : {π : Equiv.Perm (Fin n) | PhiL b π = PhiL b 1} =
      ↑(Finset.univ.filter (fun π : Equiv.Perm (Fin n) => PhiL b π = PhiL b 1)) := by
    ext π; simp
  rw [e1, e2, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
  norm_cast
  have hc := Finset.card_eq_sum_card_image (PhiL b) (Finset.univ : Finset (Equiv.Perm (Fin n)))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hc
  rw [hc, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨π0, -, rfl⟩ := Finset.mem_image.mp hL
  refine Finset.card_nbij' (fun h => h * π0) (fun π => π * π0⁻¹) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hh ⊢
    exact (phiL_fiber b h π0).mpr hh
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
    rw [← phiL_fiber b _ π0, inv_mul_cancel_right]; exact hπ
  · intro π _; simp
  · intro h _; simp

/-- Permuting coordinates gives a multiplicative basis of the same type. -/
theorem perm_mb {n : ℕ} {b : Fin n → Fin n → ℂ} (hb : IsMultBasis (Cn n) b) (π : Equiv.Perm (Fin n)) :
    IsMultBasis (Cn n) (fun i k => b i (π k)) ∧ SameType (Cn n) b (fun i k => b i (π k)) := by
  choose κ α h using hb.2
  have li : LinearIndependent ℂ (fun i k => b i (π k)) := by
    have := hb.1.map' (LinearMap.funLeft ℂ ℂ π)
      (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective _ _ _ π.surjective))
    exact this
  have h' : ∀ i j, mul (Cn n) (fun k => b i (π k)) (fun k => b j (π k)) =
      α i j • (fun k => b (κ i j) (π k)) := by
    intro i j
    have := congrArg (fun v : Fin n → ℂ => fun k => v (π k)) (h i j)
    simp only [mul_Cn] at this ⊢
    funext k; have := congrFun this k; simpa using this
  refine ⟨⟨li, fun i j => ⟨κ i j, α i j, h' i j⟩⟩, ?_⟩
  exact sameType_of hb.1 li κ α α h h' (fun _ _ => Iff.rfl)

/-- The bases obtained from `b` by coordinate permutations have the type of `b`,
and there are `n!/|Aut_ℓ|` classes of them. -/
theorem orbit_formula {n : ℕ} {b : Fin n → Fin n → ℂ} (hb : IsMultBasis (Cn n) b) :
    {L | ∃ π : Equiv.Perm (Fin n), L = PhiL b π} ⊆
      {L ∈ MBLines (Cn n) | ∃ b', IsMultBasis (Cn n) b' ∧
        L = Set.range (fun i => ℂ ∙ b' i) ∧ SameType (Cn n) b b'} ∧
    ({L | ∃ π : Equiv.Perm (Fin n), L = PhiL b π}.encard) *
      ({π : Equiv.Perm (Fin n) | PhiL b π = PhiL b 1}.encard) = (n.factorial : ℕ∞) := by
  refine ⟨?_, orbit_stab b⟩
  rintro L ⟨π, rfl⟩
  obtain ⟨h1, h2⟩ := perm_mb hb π
  exact ⟨⟨_, h1, rfl⟩, _, h1, rfl, h2⟩

namespace Cex
/-- `b = {(1,1,1,1), (1,1,1,-1), e₁, e₂}`. -/
def bA (i k : Fin 4) : ℂ :=
  if i = 0 then 1 else if i = 1 then (if k = 3 then -1 else 1) else if k.val + 2 = i.val then 1 else 0
/-- `b' = {(1,1,1,1), (1,-1,1,-1), e₁, e₂}`. -/
def bB (i k : Fin 4) : ℂ :=
  if i = 0 then 1 else if i = 1 then (if k = 1 ∨ k = 3 then -1 else 1) else if k.val + 2 = i.val then 1 else 0
def κ (i j : Fin 4) : Fin 4 :=
  if i = 0 then j else if j = 0 then i else if i = 1 ∧ j = 1 then 0 else if i = 1 then j else i
def αA (i j : Fin 4) : ℂ := if 2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j then 0 else 1
def αB (i j : Fin 4) : ℂ :=
  if 2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j then 0 else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1 else 1

theorem prodA (i j : Fin 4) : mul (Cn 4) (bA i) (bA j) = αA i j • bA (κ i j) := by
  rw [mul_Cn]; funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [bA, αA, κ]
theorem prodB (i j : Fin 4) : mul (Cn 4) (bB i) (bB j) = αB i j • bB (κ i j) := by
  rw [mul_Cn]; funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [bB, αB, κ]
theorem hz (i j : Fin 4) : αA i j = 0 ↔ αB i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [αA, αB]

theorem detA : (Matrix.of bA).det ≠ 0 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, bA, Fin.succAbove]
  norm_num
theorem detB : (Matrix.of bB).det ≠ 0 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, bB, Fin.succAbove]
  norm_num

theorem liA : LinearIndependent ℂ bA := by
  have : LinearIndependent ℂ bA ↔ IsUnit (Matrix.of bA) := Matrix.linearIndependent_row_iff_isUnit
  rw [this, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact detA
theorem liB : LinearIndependent ℂ bB := by
  have : LinearIndependent ℂ bB ↔ IsUnit (Matrix.of bB) := Matrix.linearIndependent_row_iff_isUnit
  rw [this, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact detB
theorem mbA : IsMultBasis (Cn 4) bA := ⟨liA, fun i j => ⟨κ i j, αA i j, prodA i j⟩⟩
theorem mbB : IsMultBasis (Cn 4) bB := ⟨liB, fun i j => ⟨κ i j, αB i j, prodB i j⟩⟩
theorem same : SameType (Cn 4) bA bB := sameType_of liA liB κ αA αB prodA prodB hz

theorem bA1 (x : Fin 4) : bA 1 x = if x = 3 then -1 else 1 := by simp [bA]

/-- No coordinate permutation carries the lines of `b` to the lines of `b'`. -/
theorem not_orbit (π : Equiv.Perm (Fin 4)) : PhiL bA π ≠ Set.range (fun i => ℂ ∙ bB i) := by
  intro h
  have hm : (ℂ ∙ (fun k => bA 1 (π k))) ∈ Set.range (fun i => ℂ ∙ bB i) := h ▸ ⟨1, rfl⟩
  obtain ⟨j, hj⟩ := hm
  have hv : (fun k => bA 1 (π k)) ∈ ℂ ∙ bB j := by
    simp only at hj; rw [hj]; exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
  have e : ∀ k, c * bB j k = if π k = 3 then -1 else 1 := fun k => by
    have := congrFun hc k; simp only [Pi.smul_apply, smul_eq_mul] at this; rw [this, bA1]
  have pinj := π.injective
  fin_cases j
  · have e1 := e (π.symm 3); have e2 := e (π.symm 0)
    simp [bB] at e1 e2; rw [e2] at e1; norm_num at e1
  · have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    simp [bB] at e0 e1 e2 e3
    by_cases h1 : π 1 = 3
    · rw [if_pos h1] at e1
      have hc1 : c = 1 := by linear_combination -e1
      rw [hc1] at e3; split_ifs at e3 with h3
      · exact absurd (pinj (h1.trans h3.symm)) (by decide)
      · norm_num at e3
    · rw [if_neg h1] at e1
      have hc1 : c = -1 := by linear_combination -e1
      rw [hc1] at e0 e2
      by_cases h0 : π 0 = 3
      · by_cases h2 : π 2 = 3
        · exact absurd (pinj (h0.trans h2.symm)) (by decide)
        · rw [if_neg h2] at e2; norm_num at e2
      · rw [if_neg h0] at e0; norm_num at e0
  · have e1 := e 1; simp [bB] at e1; split_ifs at e1 <;> norm_num at e1
  · have e0 := e 0; simp [bB] at e0; split_ifs at e0 <;> norm_num at e0
end Cex

theorem prop_41c.proved : prop_41c.Claim := fun _ _ hb => orbit_formula hb
end MBLean
