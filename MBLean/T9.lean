import MBLean.T8
/-! Theorem 27. -/
set_option linter.all false
namespace MBLean
open Function

/-- The frame `ψ₁, ψ₂, ψ₁ + ψ₂`. -/
def fr3 (ψ : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ)) : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ) :=
  ![ψ 0, ψ 1, ψ 0 + ψ 1]

theorem fr3_frame {ψ : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ψ) :
    FrameI (fr3 ψ) := by
  have hψ : ψ = ![ψ 0, ψ 1] := by funext i; fin_cases i <;> rfl
  rw [hψ, LinearIndependent.pair_iff] at h
  intro i j hij; rw [LinearIndependent.pair_iff]; intro s t hst
  fin_cases i <;> fin_cases j <;> simp [fr3] at hij hst ⊢
  · exact h s t hst
  · obtain ⟨h1, h2⟩ := h (s + t) t (by rw [← hst]; module); constructor <;> first | linear_combination h1 | linear_combination h2 | linear_combination h1 - h2 | linear_combination h2 - h1
  · obtain ⟨h1, h2⟩ := h t s (by rw [← hst]; module); constructor <;> first | linear_combination h1 | linear_combination h2 | linear_combination h1 - h2 | linear_combination h2 - h1
  · obtain ⟨h1, h2⟩ := h t (s + t) (by rw [← hst]; module); constructor <;> first | linear_combination h1 | linear_combination h2 | linear_combination h1 - h2 | linear_combination h2 - h1
  · obtain ⟨h1, h2⟩ := h (s + t) s (by rw [← hst]; module); constructor <;> first | linear_combination h1 | linear_combination h2 | linear_combination h1 - h2 | linear_combination h2 - h1
  · obtain ⟨h1, h2⟩ := h s (s + t) (by rw [← hst]; module); constructor <;> first | linear_combination h1 | linear_combination h2 | linear_combination h1 - h2 | linear_combination h2 - h1

theorem fr3_span {ψ : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ψ) :
    Submodule.span ℂ (Set.range (fr3 ψ)) = ⊤ := by
  have D := dualPair (fr3 ψ) 0 1 (fr3_frame h 0 1 (by decide))
  rw [eq_top_iff]; intro f _
  have : f = f D.vp • fr3 ψ 0 + f D.vq • fr3 ψ 1 := by
    refine LinearMap.ext fun w => ?_
    conv_lhs => rw [D.exp w]
    simp only [map_add, map_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply]; ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

theorem crit_binary (M : ℕ) (hM : M = 2) (c : SCm 2 M) :
    ∃ ψ : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ), LinearIndependent ℂ ψ ∧ ∃ κ, Crit c (fr3 ψ) κ := by
  subst hM
  obtain ⟨⟨ψ, hψ, κ, hκ⟩, -⟩ := cor_26.proved (fun a b k => c ![a, b] k)
  refine ⟨ψ, hψ, κ, ?_⟩
  have : (fun (i : Fin 2 → Fin 2) k => c ![i 0, i 1] k) = c := by
    funext i k; congr 1; funext r; fin_cases r <;> rfl
  rw [← this]; exact hκ

theorem crit_big (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (hφ : FrameI φ) (M : ℕ) (hM : 3 ≤ M)
    (c : SCm 2 M) : ∃ κ, Crit c φ κ := by
  obtain ⟨G, hd, hs⟩ := lem_22.proved φ hφ M hM
  exact ⟨_, crit_of_G φ c G hd hs⟩

theorem emb3_of_nbin (K : ℕ) (m : Fin K → ℕ) (hm : ∀ s, 2 ≤ m s) (hb : nbin m ≤ 1)
    (c : SCT 2 K m) : ∃ d : SCT 3 K m, HasMultBasisT d ∧ EmbedsT c d := by
  apply (lem_20.proved 2 3 K m hm c).mpr
  by_cases hex : ∃ s0, m s0 = 2
  · obtain ⟨s0, hs0⟩ := hex
    have huniq : ∀ s, s ≠ s0 → 3 ≤ m s := by
      intro s hs
      by_contra hlt
      have h2 : m s = 2 := by have := hm s; omega
      have : ({s, s0} : Finset (Fin K)) ⊆ Finset.univ.filter (fun s => m s = 2) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [h2, hs0]
      have := Finset.card_le_card this
      rw [Finset.card_pair hs] at this
      unfold nbin at hb; omega
    obtain ⟨ψ, hψ, κ0, hκ0⟩ := crit_binary (m s0) hs0 (c s0)
    have hk : ∀ s, ∃ κ, Crit (c s) (fr3 ψ) κ := by
      intro s
      by_cases h : s = s0
      · subst h; exact ⟨κ0, hκ0⟩
      · exact crit_big _ (fr3_frame hψ) _ (huniq s h) (c s)
    choose κ hκ using hk
    exact ⟨fr3 ψ, fr3_span hψ, κ, hκ⟩
  · push Not at hex
    have hk : ∀ s, ∃ κ, Crit (c s) phi3 κ := fun s =>
      crit_big _ phi3_frame _ (by have := hm s; have := hex s; omega) (c s)
    choose κ hκ using hk
    exact ⟨phi3, phi3_span, κ, hκ⟩

theorem embMB3 (c : SC 2) : EmbMB c 3 := by
  obtain ⟨-, d, ι, hd, hι, hhom, -⟩ := cor_26.proved c
  exact ⟨d, ⟨stdB 3, hd⟩, ι, hι, hhom⟩

theorem thm_27.proved : thm_27.Claim := by
  refine ⟨fun K m hK hm hb => ⟨emb3_of_nbin K m hm hb, ?_⟩, embMB3, ?_⟩
  · exact le_antisymm (Nat.sInf_le (emb3_of_nbin K m hm hb)) (lem_21.proved K m hK hm).2
  · refine le_antisymm (Nat.sInf_le embMB3) (le_csInf ⟨3, embMB3⟩ fun N hN => ?_)
    by_contra hlt
    obtain ⟨d, hd, φ, hφ, hhom⟩ := hN (KA1 1)
    have hle := LinearMap.finrank_le_finrank_of_injective hφ
    simp at hle
    have hN2 : N = 2 := by omega
    subst hN2
    exact KA1_noMB 1 (hasMB_of_embeds_same ⟨φ, hφ, hhom⟩ hd)
end MBLean
