import MBLean.T11
/-! # Corollary 5: the list `𝓑`, explicit isomorphisms and non-isomorphisms of its rows. -/
set_option linter.all false
namespace MBLean
open Matrix

theorem tabIn_of_iso {c d : SC 2} (h : Iso c d) :
    ∃ p q r s : ℂ, p * s - q * r ≠ 0 ∧ TabIn d ![![p, q], ![r, s]] c := by
  obtain ⟨φ, hφ⟩ := h
  set U : Fin 2 → Fin 2 → ℂ := fun i => φ (Pi.single i 1)
  have hU : LinearIndependent ℂ U := by
    have := (Pi.basisFun ℂ (Fin 2)).linearIndependent.map' φ.toLinearMap φ.ker
    convert this using 1; funext i; simp [U]
  refine ⟨U 0 0, U 0 1, U 1 0, U 1 1, ?_, ?_⟩
  · have := det_ne_zero_of_li hU
    simpa [Matrix.det_fin_two] using this
  · have hU' : ![![U 0 0, U 0 1], ![U 1 0, U 1 1]] = U := by
      funext i k; fin_cases i <;> fin_cases k <;> rfl
    rw [hU']
    intro i j
    have := hφ (Pi.single i 1) (Pi.single j 1)
    rw [mul_single] at this
    simp only [U]
    rw [← this]
    conv_lhs => rw [show c i j = ∑ k, c i j k • (Pi.single k 1 : Fin 2 → ℂ) by
      funext m; simp [Fin.sum_univ_two, Pi.single_apply]]
    simp only [Fin.sum_univ_two]
    rw [map_add, map_smul, map_smul]

set_option hygiene false in
macro "niso" : tactic =>
  `(tactic| (intro h
             obtain ⟨p, q, r, s, hd, hT⟩ := tabIn_of_iso h
             have e00 := congrFun (hT 0 0) 0; have e01 := congrFun (hT 0 0) 1
             have e10 := congrFun (hT 0 1) 0; have e11 := congrFun (hT 0 1) 1
             have e20 := congrFun (hT 1 0) 0; have e21 := congrFun (hT 1 0) 1
             have e30 := congrFun (hT 1 1) 0; have e31 := congrFun (hT 1 1) 1
             simp [mul2_apply, row, rowB, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13,
               A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2, Fin.sum_univ_two]
               at e00 e01 e10 e11 e20 e21 e30 e31
             grind))


theorem iso_of_tabIn {c d : SC 2} (U : Fin 2 → Fin 2 → ℂ) (hU : LinearIndependent ℂ U)
    (hT : TabIn d U c) : Iso c d := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun k i => U i k
  have hM : ∀ i, M *ᵥ Pi.single i 1 = U i := by
    intro i; funext k; simp [M, Matrix.mulVec_single]
  have hd : M.det ≠ 0 := by
    have := det_ne_zero_of_li hU
    simpa [M, Matrix.det_fin_two, mul_comm] using this
  have hc : ∀ i j, M *ᵥ c i j = ∑ k, c i j k • U k := by
    intro i j
    rw [show c i j = ∑ k, c i j k • (Pi.single k 1 : Fin 2 → ℂ) by
      funext m; simp [Fin.sum_univ_two, Pi.single_apply]]
    simp only [Fin.sum_univ_two, Matrix.mulVec_add, Matrix.mulVec_smul, hM]
    simp
  refine iso_of_mat M hd fun x y => ?_
  have hx : ∀ z : Fin 2 → ℂ, z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 := by
    intro z; funext k; fin_cases k <;> simp
  rw [hx x, hx y]
  simp only [mul_add_left, mul_add_right, mul_smul_left, mul_smul_right, Matrix.mulVec_add,
    Matrix.mulVec_smul, hM, mul_single, hc]
  rw [hT 0 0, hT 0 1, hT 1 0, hT 1 1]

macro "isoT" U:term:max : tactic =>
  `(tactic| (refine iso_of_tabIn $U (li_of_det (by first | (norm_num [Complex.ext_iff]; done) | (simp; done) | (simp <;> (try field_simp) <;> grind))) ?_
             intro i j; funext l
             fin_cases i <;> fin_cases j <;> fin_cases l <;>
               simp [mul2_apply, row, rowB, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11,
                 A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2,
                 Fin.sum_univ_two] <;> (try field_simp) <;> (try grind)))


theorem row_to_B (k : Fin 25) (α β : ℂ) : ∃ r α' β', Iso (rowB r α' β') (row k α β) := by
  fin_cases k
  · exact ⟨0, 0, 0, Iso.refl _⟩
  · exact ⟨1, α, 0, Iso.refl _⟩
  · exact ⟨12, -1, 1, by isoT ![![1, 1], ![Complex.I, -Complex.I]]⟩
  · exact ⟨12, 1, -1, by isoT ![![1, 1], ![Complex.I, -Complex.I]]⟩
  · exact ⟨2, 0, 0, Iso.refl _⟩
  · exact ⟨0, 0, 0, by isoT ![![1, 0], ![-1, 1]]⟩
  · exact ⟨17, -1, -1, by isoT ![![-1, -Complex.I], ![-1, Complex.I]]⟩
  · rcases eq_or_ne α (-1) with rfl | hα
    · exact ⟨3, 0, 0, Iso.refl _⟩
    · have : 1 + α ≠ 0 := fun h => hα (by linear_combination h)
      exact ⟨1, α, 0, by isoT ![![1, 0], ![-1 / (1 + α), 1]]⟩
  · exact ⟨4, α, 0, Iso.refl _⟩
  · exact ⟨5, α, 0, Iso.refl _⟩
  · exact ⟨6, α, 0, Iso.refl _⟩
  · exact ⟨7, α, β, Iso.refl _⟩
  · exact ⟨8, α, 0, Iso.refl _⟩
  · exact ⟨9, α, 0, Iso.refl _⟩
  · rcases eq_or_ne α 0 with rfl | hα
    · refine ⟨9, 0, 0, ?_⟩
      have : rowB 9 0 0 = row 14 0 β := by
        funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [rowB, row, A14, A15, tab2]
      rw [this]; exact Iso.refl _
    · obtain ⟨s, hs, hs0⟩ := sqrt_ex (-α) (neg_ne_zero.mpr hα)
      exact ⟨10, s * (α - 1), 0, by isoT ![![0, 1], ![s, -s]]⟩
  · rcases eq_or_ne (α * β) 1 with hab | hab
    · rcases eq_or_ne α β with rfl | hne
      · have : (α - 1) * (α + 1) = 0 := by linear_combination hab
        rcases mul_eq_zero.mp this with h | h
        · obtain rfl : α = 1 := by linear_combination h
          exact ⟨7, 0, 0, by isoT ![![-1, 1], ![1, 0]]⟩
        · obtain rfl : α = -1 := by linear_combination h
          exact ⟨7, 0, 0, by isoT ![![1, 1], ![1, 0]]⟩
      · have hd : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        exact ⟨9, 0, 0, by isoT ![![-α / (β - α), 1 / (β - α)], ![1, 0]]⟩
    · obtain ⟨r, hr, hr0⟩ := sqrt_ex (1 - α * β) (sub_ne_zero.mpr (Ne.symm hab))
      exact ⟨10, r * (α - β), 0, by isoT ![![1, 0], ![-(r * β), r]]⟩
  · exact ⟨10, α, β, Iso.refl _⟩
  · exact ⟨11, α, β, Iso.refl _⟩
  · exact ⟨12, α, β, Iso.refl _⟩
  · exact ⟨13, α, β, Iso.refl _⟩
  · exact ⟨14, α, β, Iso.refl _⟩
  · exact ⟨15, α, β, Iso.refl _⟩
  · exact ⟨16, α, β, Iso.refl _⟩
  · exact ⟨17, α, β, Iso.refl _⟩
  · exact ⟨18, α, β, Iso.refl _⟩

theorem mb_std (c : SC 2) (h : ∀ i j, c i j 0 = 0 ∨ c i j 1 = 0) : IsMultBasis c (stdB 2) := by
  refine ⟨?_, fun i j => ?_⟩
  · have := (Pi.basisFun ℂ (Fin 2)).linearIndependent
    convert this using 1; funext i k; simp [stdB, Pi.single_apply]
  rw [stdB, stdB, mul_single]
  rcases h i j with h0 | h1
  · refine ⟨1, c i j 1, ?_⟩; funext k; fin_cases k <;> simp [stdB, h0]
  · refine ⟨0, c i j 0, ?_⟩; funext k; fin_cases k <;> simp [stdB, h1]

theorem li_resc_b {b : Fin 2 → Fin 2 → ℂ} (hb : LinearIndependent ℂ b) (σ : Equiv.Perm (Fin 2))
    (t : Fin 2 → ℂ) (ht : ∀ i, t i ≠ 0) : LinearIndependent ℂ (fun i => t i • b (σ i)) := by
  have := (hb.comp σ σ.injective).units_smul (fun i => Units.mk0 (t i) (ht i))
  convert this using 1; funext i; simp [Units.smul_def]

theorem iso_of_equivTo {c d : SC 2} {b : Fin 2 → Fin 2 → ℂ} (hb : LinearIndependent ℂ b)
    (h : EquivTo c b d) : Iso d c := by
  obtain ⟨σ, t, ht, hT⟩ := h
  exact iso_of_tabIn _ (li_resc_b hb σ t ht) hT

theorem cor5_1 (c : SC 2) (hc : HasMultBasis c) (hn : NonZeroAlg c) :
    ∃ r α β, Iso c (rowB r α β) := by
  obtain ⟨b, hb⟩ := hc
  obtain ⟨k, α, β, he⟩ := thm4_exist c b hb hn
  obtain ⟨r, α', β', hr⟩ := row_to_B k α β
  exact ⟨r, α', β', (hr.trans (iso_of_equivTo hb.1 he)).symm⟩

theorem cor5_2 (r : Fin 19) (α β : ℂ) : IsMultBasis (rowB r α β) (stdB 2) := by
  apply mb_std
  intro i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [rowB, A01, A02, A05, A08, A09, A10, A11, A12, A13, A14, A17, A18, A19, A20, A21, A22,
      A23, A24, A25, tab2]

set_option maxHeartbeats 0 in
theorem cor5_3 (r : Fin 19) : ∃ α β : ℂ, ∀ r', r' ≠ r → ∀ α' β' : ℂ,
    ¬ Iso (rowB r α β) (rowB r' α' β') := by
  fin_cases r
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨3, -2, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨2, 3, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso
  · refine ⟨3, -2, fun r' hr' α' β' => ?_⟩
    fin_cases r' <;> first | exact absurd rfl hr' | niso

theorem cor_5.proved : cor_5.Claim :=
  ⟨cor5_1, cor5_2, cor5_3, by decide, by decide, by decide⟩
end MBLean
