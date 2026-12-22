import MBLean.S1b

/-! The remark on `E₄` after Example 47 of the paper (stated in Section 1 of `Claims`). -/

set_option linter.all false
namespace MBLean
open Matrix

theorem KE4_mul (u v : Fin 2 → ℂ) : mul KE4 u v = u 0 • v + v 1 • u := by
  funext k; fin_cases k <;> simp [mul2_apply, KE4, tab2, vecHead, vecTail] <;> ring

theorem pair_zero {u v : Fin 2 → ℂ} (h : LinearIndependent ℂ ![u, v]) {s t : ℂ}
    (hst : s • u + t • v = 0) : s = 0 ∧ t = 0 :=
  (LinearIndependent.pair_iff.mp h) s t hst

theorem KE4_noMB : ¬ HasMultBasis KE4 := by
  rintro ⟨b, hli, hb⟩
  have hb' : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
  set u := b 0; set v := b 1
  rw [hb'] at hli
  have hu : u ≠ 0 := hli.ne_zero 0
  have hv : v ≠ 0 := hli.ne_zero 1
  -- `uv` is parallel to `u` (then `u₀ = 0`) or to `v` (then `v₁ = 0`)
  have h1 : u 0 = 0 ∨ v 1 = 0 := by
    obtain ⟨k, t, hk⟩ := hb 0 1
    rw [KE4_mul] at hk
    fin_cases k
    · left; have := pair_zero hli (s := v 1 - t) (t := u 0) (by
        simp at hk; rw [sub_smul, ← hk]; abel)
      exact this.2
    · right; have := pair_zero hli (s := v 1) (t := u 0 - t) (by
        simp at hk; rw [sub_smul, ← hk]; abel)
      exact this.1
  -- `vu` is parallel to `u` (then `u₁ = 0`) or to `v` (then `v₀ = 0`)
  have h2 : u 1 = 0 ∨ v 0 = 0 := by
    obtain ⟨k, t, hk⟩ := hb 1 0
    rw [KE4_mul] at hk
    fin_cases k
    · left; have := pair_zero hli (s := v 0 - t) (t := u 1) (by
        simp at hk; rw [sub_smul, ← hk]; abel)
      exact this.2
    · right; have := pair_zero hli (s := v 0) (t := u 1 - t) (by
        simp at hk; rw [sub_smul, ← hk]; abel)
      exact this.1
  have hdep : ∀ s t : ℂ, s • u + t • v = 0 → s = 0 ∧ t = 0 := fun s t h => pair_zero hli h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hu (by funext k; fin_cases k <;> simp [h1, h2])
  · have := hdep (v 1) (-u 1) (by funext k; fin_cases k <;> simp [h1, h2] <;> ring)
    have hv1 : v 1 = 0 := this.1
    exact hv (by funext k; fin_cases k <;> simp [h2, hv1])
  · have := hdep (v 0) (-u 0) (by funext k; fin_cases k <;> simp [h1, h2] <;> ring)
    have hv0 : v 0 = 0 := this.1
    exact hv (by funext k; fin_cases k <;> simp [h1, hv0])
  · exact hv (by funext k; fin_cases k <;> simp [h1, h2])

theorem txt_E4.proved : txt_E4.Claim := by
  refine ⟨?_, KE4_noMB⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · refine ⟨⟨1, 2, ![1, 0], ![1, 1], by norm_num, li_of_det (by simp), ?_, ?_⟩,
      ⟨1, 2, ![0, 1], ![1, 1], by norm_num, li_of_det (by simp), ?_, ?_⟩⟩ <;>
    (rw [KE4_mul]; funext k; fin_cases k <;> simp <;> norm_num)
  · refine ⟨⟨1, 3, ![1, 0], ![1, 2], by norm_num, li_of_det (by simp), ?_, ?_⟩,
      ⟨2, 3, ![0, 1], ![1, 2], by norm_num, li_of_det (by norm_num), ?_, ?_⟩⟩ <;>
    (rw [KE4_mul]; funext k; fin_cases k <;> simp <;> norm_num)

end MBLean
