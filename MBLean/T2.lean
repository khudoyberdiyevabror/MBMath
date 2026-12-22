import MBLean.T1
/-! Proposition 48. -/
set_option linter.all false
namespace MBLean
open Function

theorem mul_zero_left' {n : ℕ} (c : SC n) (y : Fin n → ℂ) : mul c 0 y = 0 := by
  funext k; simp [mul]
theorem mul_zero_right' {n : ℕ} (c : SC n) (x : Fin n → ℂ) : mul c x 0 = 0 := by
  funext k; simp [mul]

/-- If all products of vectors of a spanning set lie in `M`, all products do. -/
theorem mul_mem_of_span {n : ℕ} (c : SC n) (s : Set (Fin n → ℂ)) (M : Submodule ℂ (Fin n → ℂ))
    (hs : Submodule.span ℂ s = ⊤) (h : ∀ x ∈ s, ∀ y ∈ s, mul c x y ∈ M) (x y : Fin n → ℂ) :
    mul c x y ∈ M := by
  have hx : x ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
  have hy : y ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
  have h1 : ∀ x ∈ s, ∀ y, y ∈ Submodule.span ℂ s → mul c x y ∈ M := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => rw [mul_zero_right']; exact M.zero_mem
    | add y z _ _ hy hz => rw [mul_add_right]; exact M.add_mem hy hz
    | smul t y _ hy => rw [mul_smul_right]; exact M.smul_mem t hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact h1 x hx y hy
  | zero => rw [mul_zero_left']; exact M.zero_mem
  | add x z _ _ hx hz => rw [mul_add_left]; exact M.add_mem hx hz
  | smul t x _ hx => rw [mul_smul_left]; exact M.smul_mem t hx

/-- The span of all products, `A²`. -/
theorem sq_span_le_one {n : ℕ} (c : SC n)
    (h : Module.finrank ℂ (Submodule.span ℂ {w | ∃ x y, w = mul c x y}) ≤ 1) : HasMultBasis c := by
  set P := Submodule.span ℂ {w | ∃ x y, w = mul c x y}
  have hP : ∀ x y, mul c x y ∈ P := fun x y => Submodule.subset_span ⟨x, y, rfl⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [Submodule.finrank_eq_zero] at h0
    have hs : (fun i => (Pi.single i 1 : Fin n → ℂ)) = ⇑(Pi.basisFun ℂ (Fin n)) := by funext i; simp
    refine ⟨fun i => Pi.single i 1, hs ▸ (Pi.basisFun ℂ (Fin n)).linearIndependent, fun i j => ⟨i, 0, ?_⟩⟩
    have := hP (Pi.single i 1) (Pi.single j 1); rw [h0, Submodule.mem_bot] at this; rw [this, zero_smul]
  · obtain ⟨w, hw0, hwP⟩ := finrank_eq_one_iff'.mp h1
    have hw : ∃ w : Fin n → ℂ, w ≠ 0 ∧ P = ℂ ∙ w := by
      refine ⟨w, fun h => hw0 (Subtype.ext h), le_antisymm ?_ ?_⟩
      · intro v hv
        obtain ⟨t, ht⟩ := hwP ⟨v, hv⟩
        rw [Submodule.mem_span_singleton]; exact ⟨t, by simpa using congrArg Subtype.val ht⟩
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact w.2
    obtain ⟨w, hw0, hPw⟩ := hw
    have hli : LinearIndepOn ℂ id ({w} : Set (Fin n → ℂ)) := (linearIndepOn_singleton_iff ℂ).mpr hw0
    let B := Module.Basis.extend hli
    let e : Fin n ≃ (hli.extend (Set.subset_univ _)) := (B.indexEquiv (Pi.basisFun ℂ (Fin n))).symm
    have hwmem : w ∈ hli.extend (Set.subset_univ _) := Module.Basis.subset_extend hli rfl
    refine ⟨fun i => B (e i), B.linearIndependent.comp _ e.injective, fun i j => ?_⟩
    refine ⟨e.symm ⟨w, hwmem⟩, ?_⟩
    have := hP (B (e i)) (B (e j)); rw [hPw, Submodule.mem_span_singleton] at this
    obtain ⟨t, ht⟩ := this
    refine ⟨t, ?_⟩
    rw [← ht]; simp [B, Module.Basis.extend_apply_self]

/-- `a ↦ (a, 0)`. -/
def embL (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun a := Fin.snoc a 0
  map_add' a a' := by funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  map_smul' t a := by funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem last_mul_dsum {n : ℕ} (c : SC n) (x y : Fin (n + 1) → ℂ) :
    mul (dsum c D0) x y (Fin.last n) = 0 := by
  have : Fin.last n = Fin.natAdd n 0 := by ext; simp
  rw [this, mul_dsum_right, mul_D0]; rfl

theorem sqfull_case {n : ℕ} (c : SC n) (hsq : SqFull c) (u : Fin (n + 1) → Fin (n + 1) → ℂ)
    (hu : IsMultBasis (dsum c D0) u) : HasMultBasis c := by
  classical
  set B := dsum c D0
  let π : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := LinearMap.funLeft ℂ ℂ Fin.castSucc
  have hπemb : ∀ a, π (embL n a) = a := fun a => by funext k; simp [π, embL]
  have hembπ : ∀ z : Fin (n + 1) → ℂ, z (Fin.last n) = 0 → embL n (π z) = z := by
    intro z hz; funext j; refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [embL, hz]
    · simp [embL, π]
  have hF2 : ∀ x y, π (mul B (embL n x) (embL n y)) = mul c x y := by
    intro x y; funext k
    show mul B (embL n x) (embL n y) (Fin.castAdd 1 k) = _
    rw [mul_dsum_left]; congr 1 <;> funext i <;> simp [embL, snoc_castAdd]
  let S := Finset.univ.filter (fun k => u k (Fin.last n) = 0)
  let M := Submodule.span ℂ ((fun k : S => u k) '' Set.univ)
  have hF3 : ∀ i j, mul B (u i) (u j) ∈ M := by
    intro i j
    obtain ⟨k, t, h⟩ := hu.2 i j
    by_cases ht : t = 0
    · rw [h, ht, zero_smul]; exact M.zero_mem
    · have hk : u k (Fin.last n) = 0 := by
        have := last_mul_dsum c (u i) (u j); rw [h] at this; simpa [ht] using this
      rw [h]; exact M.smul_mem t (Submodule.subset_span ⟨⟨k, by simp [S, hk]⟩, trivial, rfl⟩)
  have hF5 : ∀ X Y, mul B X Y ∈ M := by
    apply mul_mem_of_span B (Set.range u) M (span_top u hu.1)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hF3 i j
  let a : S → Fin n → ℂ := fun k => π (u k)
  have hua : ∀ k : S, embL n (a k) = u k := fun k => hembπ _ (Finset.mem_filter.mp k.2).2
  have hali : LinearIndependent ℂ a := by
    apply LinearIndependent.of_comp (embL n)
    have : (embL n) ∘ a = fun k : S => u k := funext hua
    rw [this]; exact hu.1.comp _ Subtype.val_injective
  have haspan : Submodule.span ℂ (Set.range a) = ⊤ := by
    rw [eq_top_iff, ← hsq, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    rw [← hF2]
    have hm : mul B (embL n x) (embL n y) ∈ M := hF5 _ _
    have : Submodule.map π M = Submodule.span ℂ (Set.range a) := by
      rw [Submodule.map_span]; congr 1; ext z; simp [a]
    rw [← this]; exact Submodule.mem_map_of_mem hm
  have hcard : Fintype.card S = n := by
    apply le_antisymm
    · have := hali.fintype_card_le_finrank; simpa using this
    · have := finrank_range_le_card (R := ℂ) (b := a)
      rw [Set.finrank, haspan, finrank_top] at this; simpa using this
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => a (e i), hali.comp _ e.injective, fun i j => ?_⟩
  obtain ⟨k, t, h⟩ := hu.2 (e i) (e j)
  by_cases ht : t = 0
  · refine ⟨i, 0, ?_⟩
    rw [← hF2, hua, hua, h, ht, zero_smul, zero_smul, map_zero]
  · have hk : u k (Fin.last n) = 0 := by
      have := last_mul_dsum c (u (e i)) (u (e j)); rw [h] at this; simpa [ht] using this
    let k' : S := ⟨k, by simp [S, hk]⟩
    refine ⟨e.symm k', t, ?_⟩
    rw [← hF2, hua, hua, h, map_smul]
    simp [a, k']

theorem prop_48.proved : prop_48.Claim := by
  intro n c hc hB
  obtain ⟨u, hu⟩ := hB
  by_cases hsq : SqFull c
  · exact sqfull_case c hsq u hu
  · have hn : n ≤ 2 := hc.resolve_left hsq
    apply sq_span_le_one
    have hlt := Submodule.finrank_lt hsq
    simp at hlt; omega
end MBLean
