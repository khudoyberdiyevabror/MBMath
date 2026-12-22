import MBLean.Claims
import MBLean.Tools

/-! Section 1: Remark 3, Corollary 5 (a), (b), Proposition 16. -/

set_option linter.all false

namespace MBLean
open Matrix Polynomial

theorem rem_3.proved : rem_3.Claim := by
  intro n c hc
  refine ⟨fun b hb => ⟨hb, fun i j => ⟨i, 0, by rw [hc]; simp⟩⟩, fun d hd => ?_⟩
  exact ⟨LinearEquiv.refl ℂ _, fun x y => by simp [hc, hd]⟩

theorem rem_3.nonvacuous : ∃ (n : ℕ) (c : SC n) (_ : ∀ x y, mul c x y = 0), True :=
  ⟨1, fun _ _ _ => 0, fun x y => by funext k; simp [mul], trivial⟩

theorem cor_5a.proved : cor_5a.Claim := by
  refine ⟨?_, ?_, ?_, fun α β => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [A08, A09, A10, A11, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2]

/-! ### Corollary 5 (b) -/

theorem iso_A03 : Iso A03 (A19 (-1) 1) := by
  refine iso_of_mat !![1/2, 1/2; Complex.I/2, -Complex.I/2] ?_ (fun x y => ?_)
  · rw [det_two']; simp; ring_nf; simp
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A03, A19, vecHead, vecTail] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem iso_A04 : Iso A04 (A19 1 (-1)) := by
  refine iso_of_mat !![1/2, 1/2; Complex.I/2, -Complex.I/2] ?_ (fun x y => ?_)
  · rw [det_two']; simp; ring_nf; simp
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A04, A19, vecHead, vecTail] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem iso_A07 : Iso A07 (A24 (-1) (-1)) := by
  refine iso_of_mat !![-1/2, Complex.I/2; -1/2, -Complex.I/2] ?_ (fun x y => ?_)
  · rw [det_two']; simp; ring_nf; simp
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A07, A24, vecHead, vecTail] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem iso_A02_A08 (α : ℂ) (h : α ≠ -1) : Iso (A02 α) (A08 α) := by
  have h1 : 1 + α ≠ 0 := fun h' => h (by linear_combination h')
  refine iso_of_mat !![1, -1/(1+α); 0, 1] ?_ (fun x y => ?_)
  · rw [det_two']; simp
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A02, A08, vecHead, vecTail] <;>
      field_simp <;> ring

theorem iso_A01_A06 : Iso A01 A06 := by
  refine iso_of_mat !![1, -1; 0, 1] ?_ (fun x y => ?_)
  · rw [det_two']; simp
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A01, A06, vecHead, vecTail] <;>
      ring

theorem iso_A17_A16 (α β s : ℂ) (hs : s ^ 2 * (1 - α * β) = 1) :
    Iso (A17 (s * (α - β)) 0) (A16 α β) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  refine iso_of_mat !![1, -s*β; 0, s] ?_ (fun x y => ?_)
  · rw [det_two']; simpa using hs0
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A16, A17, vecHead, vecTail] <;>
      grind

theorem iso_A17_A15 (γ s : ℂ) (hs : s ^ 2 * γ = -1) :
    Iso (A17 (s * (γ - 1)) 0) (A15 γ) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  refine iso_of_mat !![0, s; 1, -s] ?_ (fun x y => ?_)
  · rw [det_two']; simpa using hs0
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A15, A17, vecHead, vecTail] <;>
      grind

theorem iso_A14_A16 (α β : ℂ) (h1 : α * β = 1) (h2 : α ≠ β) : Iso (A14 0) (A16 α β) := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr h2
  set b := -1 / (α - β) with hb
  have hb' : b * (α - β) = -1 := by rw [hb]; field_simp
  have hb0 : b ≠ 0 := by rintro h; rw [h] at hb'; simp at hb'
  refine iso_of_mat !![1 - b*β, 1; b, 0] ?_ (fun x y => ?_)
  · rw [det_two']; simpa using hb0
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A14, A16, vecHead, vecTail] <;>
      grind

theorem iso_A16_pm : Iso (A16 1 1) (A16 (-1) (-1)) := by
  refine iso_of_mat !![1, 0; 0, -1] ?_ (fun x y => ?_)
  · rw [det_two']; simp
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A16, vecHead, vecTail] <;> ring

theorem iso_A12_A16 : Iso (A12 0 0) (A16 (-1) (-1)) := by
  refine iso_of_mat !![1, 1; 1, 0] ?_ (fun x y => ?_)
  · rw [det_two']; simp
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, A12, A16, vecHead, vecTail] <;> ring

theorem cor_5b.proved : cor_5b.Claim := by
  refine ⟨iso_A03, iso_A04, iso_A07, fun α h => (iso_A02_A08 α h).symm, iso_A01_A06.symm,
    ?_, ?_, ?_, iso_A16_pm, iso_A12_A16.symm⟩
  · intro α β p h1 hp
    have h1' : 1 - α * β ≠ 0 := fun h => h1 (by linear_combination -h)
    refine ⟨?_, ?_⟩
    · by_cases hab : α = β
      · subst hab
        have hp0 : p = 0 := by simpa using hp
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 / (1 - α * α)) (n := 2) (by norm_num)
        have hs' : s ^ 2 * (1 - α * α) = 1 := by rw [hs]; exact one_div_mul_cancel h1'
        have := (iso_A17_A16 α α s hs').symm
        rw [sub_self, mul_zero] at this; rw [hp0]; exact this
      · have hab' : α - β ≠ 0 := sub_ne_zero.mpr hab
        have hs' : (p / (α - β)) ^ 2 * (1 - α * β) = 1 := by
          rw [div_pow, hp]; field_simp
        have := (iso_A17_A16 α β (p / (α - β)) hs').symm
        rwa [div_mul_cancel₀ _ hab'] at this
    · funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [A16, A17, tab2]
  · intro γ p hγ hp
    by_cases h1 : γ = 1
    · subst h1
      have hp0 : p = 0 := by simpa using hp
      have := (iso_A17_A15 1 Complex.I (by simp)).symm
      rw [sub_self, mul_zero] at this; rw [hp0]; exact this
    · have h1' : γ - 1 ≠ 0 := sub_ne_zero.mpr h1
      have hs' : (p / (γ - 1)) ^ 2 * γ = -1 := by
        rw [div_pow, hp]; field_simp; ring
      have := (iso_A17_A15 γ (p / (γ - 1)) hs').symm
      rwa [div_mul_cancel₀ _ h1'] at this
  · intro α β h1 h2
    refine ⟨(iso_A14_A16 α β h1 h2).symm, ?_⟩
    funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [A14, A15, tab2]

/-! ### Proposition 16 -/

/-- A degeneration along the polynomial curve of tables `C(t)`, when `C(t) ≅ c` for `t ≠ 0`
via the matrix `M t`. -/
theorem degen_of_curve {c d : SC 2} (C : Fin 2 → Fin 2 → Fin 2 → Polynomial ℂ)
    (M : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ t, t ≠ 0 → (M t).det ≠ 0)
    (hiso : ∀ t, t ≠ 0 → ∀ x y, M t *ᵥ mul (fun i j k => (C i j k).eval t) x y =
        mul c (M t *ᵥ x) (M t *ᵥ y))
    (h0 : ∀ i j k, (C i j k).eval 0 = d i j k) : Degenerates c d :=
  mem_zarClosure_of_curve C (fun t ht => (iso_of_mat (M t) (hM t ht) (hiso t ht)).symm) h0

theorem deg_KC (α : ℂ) : Degenerates (KC α 0) (KA1 α) := by
  refine degen_of_curve
    ![![![1, 1], ![Polynomial.C (1 - α) * X ^ 2, Polynomial.C α]],
      ![![Polynomial.C α * X ^ 2, Polynomial.C (1 - α)], ![0, X ^ 2]]]
    (fun t => !![t, 0; 1, t ^ 2]) (fun t ht => by rw [det_two']; simp [ht]) ?_ ?_
  · intro t ht x y
    funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, KC, vecHead, vecTail] <;> ring
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [KA1, tab2]

theorem deg_KD4 (α β : ℂ) : Degenerates (KD4 α β) (KA1 β) := by
  refine degen_of_curve
    ![![![1 + X, 1], ![Polynomial.C (α - 1) * X ^ 2, Polynomial.C β + Polynomial.C (α - 1) * X]],
      ![![-(Polynomial.C α * X ^ 2), Polynomial.C (1 - β) - Polynomial.C α * X], ![0, 0]]]
    (fun t => !![1, 0; t, -t ^ 2]) (fun t ht => by rw [det_two']; simp [ht]) ?_ ?_
  · intro t ht x y
    funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, KD4, vecHead, vecTail] <;> ring
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [KA1, tab2]

theorem deg_KA1 (α : ℂ) : Degenerates (KA1 α) KA3 := by
  refine degen_of_curve
    ![![![X, 1], ![0, Polynomial.C α * X]], ![![0, Polynomial.C (1 - α) * X], ![0, 0]]]
    (fun t => !![t, 0; 0, t ^ 2]) (fun t ht => by rw [det_two']; simp [ht]) ?_ ?_
  · intro t ht x y
    funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, KA1, vecHead, vecTail] <;> ring
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [KA3, tab2]

theorem KC_tab (α : ℂ) : KC α 0 = tabT ![![1, 0], ![0, 1]] ![![1, 1 - α], ![α, 1]] := by
  funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [KC, tab2, tabT]

theorem KA3_tab : KA3 = tabT ![![1, 0], ![0, 0]] ![![1, 0], ![0, 0]] := by
  funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [KA3, tab2, tabT]

theorem iso_KD4_00 : Iso (KD4 0 0) (A13 1) := by
  refine iso_of_mat !![0, 1; 1, 0] ?_ (fun x y => ?_)
  · rw [det_two']; simp
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, KD4, A13, vecHead, vecTail] <;> ring

theorem iso_KD4_11 : Iso (KD4 1 1) (A14 1) := by
  refine iso_of_mat !![0, 1; 1, 0] ?_ (fun x y => ?_)
  · rw [det_two']; simp
  · funext k; fin_cases k <;> simp [mulVec_two, mul2_apply, tab2, KD4, A14, vecHead, vecTail] <;> ring

theorem KC_MB (α : ℂ) : HasMultBasis (KC α 0) := ⟨_, KC_tab α ▸ tabT_std _ _⟩

theorem KA3_MB : HasMultBasis KA3 := ⟨_, KA3_tab ▸ tabT_std _ _⟩

theorem prop_16.proved : prop_16.Claim := by
  refine ⟨fun α => ⟨KC_tab α ▸ tabT_std _ _, KA1_noMB α, deg_KC α⟩, iso_KD4_00, deg_KD4 0 0,
    iso_KD4_11, deg_KD4 1 1, deg_KA1, KA3_MB, ?_, ?_,
    ⟨KC 0 0, KA1 0, KC_MB 0, deg_KC 0, KA1_noMB 0⟩,
    ⟨KA1 0, KA3, KA1_noMB 0, deg_KA1 0, KA3_MB⟩⟩
  · intro h
    have : KA1 0 ∈ ZarClosure {c : SC 2 | HasMultBasis c} :=
      zarClosure_mono (fun e he => HasMultBasis.of_iso he (KC_MB 0)) (deg_KC 0)
    exact KA1_noMB 0 (h this)
  · intro h
    have : KA3 ∈ ZarClosure {c : SC 2 | ¬ HasMultBasis c} :=
      zarClosure_mono (S := {e | Iso (KA1 0) e}) (T := {c : SC 2 | ¬ HasMultBasis c}) (fun e (he : Iso (KA1 0) e) hm => KA1_noMB 0 (HasMultBasis.of_iso he.symm hm))
        (deg_KA1 0)
    exact h this KA3_MB

end MBLean
