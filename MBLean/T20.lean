import MBLean.T13
import MBLean.Claims3
/-! # Theorem 14: the enumeration (explicit isomorphisms of Table 1 rows with Table 2). -/
set_option linter.all false
namespace MBLean
open Matrix

theorem isoKV_of {c : SC 2} {L : KVLabel} (hv : KVvalid L) (u v : Fin 2 → ℂ)
    (hd : u 0 * v 1 - u 1 * v 0 ≠ 0) (hT : TabIn c ![u, v] (KV L)) : IsoKV c L :=
  ⟨hv, (iso_of_tabIn ![u, v] (li_of_det hd) hT).symm⟩

set_option hygiene false in
macro "kvtab" : tactic =>
  `(tactic| (intro i j; funext l
             fin_cases i <;> fin_cases j <;> fin_cases l <;>
               simp [mul2_apply, KV, KA2, KA3, KA4, KB2, KB3, KC, KD1, KD2, KD3, KD4, KE1, KE2, KE3,
                 KE5, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13, A14, A15,
                 A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2, Fin.sum_univ_two, Complex.I_sq] <;>
               (try field_simp) <;> (try ring_nf) <;> (try (simp only [Complex.I_sq] at *; ring_nf)) <;> (try grind)))

macro "kv" u:term:max v:term:max : tactic =>
  `(tactic| (refine isoKV_of (by simp only [KVvalid] <;> grind) $u $v
               (by simp <;> (try field_simp) <;> grind) ?_; kvtab))

set_option maxHeartbeats 1000000

theorem e01 : IsoKV A01 (.B2 1) := by kv ![1, 0] ![0, 1]
theorem e06 : IsoKV A06 (.B2 1) := by kv ![1, 0] ![-1, 1]
theorem e02 (α : ℂ) (h : α ≠ -1) : IsoKV (A02 α) (.B2 (α / (1 + α))) := by
  have : 1 + α ≠ 0 := fun h' => h (by linear_combination h')
  kv ![1, 0] ![0, 1 / (1 + α)]
theorem e08 (α : ℂ) (h : α ≠ -1) : IsoKV (A08 α) (.B2 (α / (1 + α))) := by
  have : 1 + α ≠ 0 := fun h' => h (by linear_combination h')
  kv ![1, 0] ![-1 / (1 + α) ^ 2, 1 / (1 + α)]
theorem e02m : IsoKV (A02 (-1)) .B3 := by kv ![0, -1] ![1, 0]
theorem e03 : IsoKV A03 (.D1 0 (-1)) := by kv ![1, 1] ![1, 0]
theorem e19a : IsoKV (A19 (-1) 1) (.D1 0 (-1)) := by kv ![1, 0] ![1/2, Complex.I / 2]
theorem e04 : IsoKV A04 (.D1 1 1) := by kv ![1, 1] ![1, 0]
theorem e19b : IsoKV (A19 1 (-1)) (.D1 1 1) := by kv ![1, 0] ![1/2, Complex.I / 2]
theorem e05 : IsoKV A05 .A3 := by kv ![0, 1] ![1, 0]
theorem e07 : IsoKV A07 (.E3 1 1 (-1)) := by kv ![1, 1] ![1, -1]
theorem e22a : IsoKV (A22 (-1) (-1)) (.E3 1 1 (-1)) := by kv ![1, 0] ![0, 1]
theorem e24a : IsoKV (A24 (-1) (-1)) (.E3 1 1 (-1)) := by
  refine isoKV_of (by simp only [KVvalid]; norm_num) ![(-1 + Complex.I) / 2, (-1 - Complex.I) / 2]
    ![(-1 - Complex.I) / 2, (-1 + Complex.I) / 2] (by simp; norm_num [Complex.ext_iff]) ?_
  kvtab
theorem e08m : IsoKV (A08 (-1)) .A2 := by kv ![0, -1] ![1, 0]
theorem e09 (α γ : ℂ) (h0 : α ≠ 0) (h1 : α ≠ -1/4) (hγ : α * γ ^ 2 + (2 * α + 1) * γ + α = 0) :
    IsoKV (A09 α) (.E3 (-γ⁻¹) (-γ) γ) := by
  have hγ0 : γ ≠ 0 := by rintro rfl; apply h0; linear_combination hγ
  have hγ1 : γ ≠ 1 := by rintro rfl; apply h1; linear_combination hγ / 4
  refine isoKV_of ⟨hγ0, hγ1⟩ ![1 / α, 1 + 1 / γ] ![1 / α, γ + 1] ?_ ?_
  · simp; field_simp
    intro h
    rcases (by simpa using h : γ + 1 = 0 ∨ γ - 1 = 0) with h | h
    · have : γ = -1 := by linear_combination h
      subst this; ring_nf at hγ; simp at hγ
    · exact hγ1 (by linear_combination h)
  · kvtab
theorem e09m : IsoKV (A09 (-1/4)) (.D4 0 (-1)) := by kv ![-4, 2] ![-4, 0]
theorem e09z : IsoKV (A09 0) (.B2 0) := by kv ![1, 0] ![-1, 1]

theorem e10 (α γ : ℂ) (h4 : α ^ 2 ≠ -4) (hγ : γ ^ 2 + (α ^ 2 + 2) * γ + 1 = 0) :
    IsoKV (A10 α) (.E3 ((γ + 1) / γ) (γ + 1) γ) := by
  have hγ0 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have hγ1 : γ ≠ 1 := by rintro rfl; apply h4; linear_combination hγ
  by_cases hα : α = 0
  · subst hα
    have : γ = -1 := by
      have : (γ + 1) ^ 2 = 0 := by linear_combination hγ
      linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    subst this
    refine isoKV_of ⟨by norm_num, by norm_num⟩ ![1, 1] ![1, -1] (by simp; norm_num) ?_
    kvtab
  · have hγm : γ + 1 ≠ 0 := by
      intro h; have : γ = -1 := by linear_combination h
      subst this; apply hα; have : α ^ 2 = 0 := by linear_combination -hγ
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    refine isoKV_of ⟨hγ0, hγ1⟩ ![1, (γ + 1) / (α * γ)] ![1, (γ + 1) / α] ?_ ?_
    · simp; field_simp; intro h
      apply hγm; grind
    · kvtab
theorem e10m (α : ℂ) (h : α ^ 2 = -4) : IsoKV (A10 α) (.D4 1 2) := by kv ![1, -α / 2] ![1, 0]
theorem e10z : IsoKV (A10 0) (.E3 0 0 (-1)) := by
  refine isoKV_of ⟨by norm_num, by norm_num⟩ ![1, 1] ![1, -1] (by simp; norm_num) ?_
  kvtab
theorem e11 (α : ℂ) (h : α ≠ -1) : IsoKV (A11 α) (.E3 (α / (α + 1)) (α / (α + 1)) (-1)) := by
  have h1 : α + 1 ≠ 0 := fun h' => h (by linear_combination h')
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 / (α + 1)) two_pos
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact h1 (by simpa using hs.symm)
  have hs' : s ^ 2 * (α + 1) = 1 := by rw [hs]; field_simp
  refine isoKV_of ⟨by norm_num, by norm_num⟩ ![s ^ 2, s] ![s ^ 2, -s] (by simp; ring_nf; simp [hs0]) ?_
  kvtab
theorem e11m : IsoKV (A11 (-1)) (.A4 0) := by kv ![0, Complex.I] ![-1, 0]
theorem e12 (α β : ℂ) (h : α + β ≠ 1) : IsoKV (A12 α β) (.D2 β α) := by
  refine isoKV_of (by simp only [KVvalid]; rwa [add_comm]) ![0, 1] ![1, 0] (by simp) ?_; kvtab
theorem e12e (α : ℂ) : IsoKV (A12 α (1 - α)) (.E5 (1 - α)) := by kv ![0, 1] ![1, 1]
theorem e13 (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) : IsoKV (A13 α) (.E3 0 (1 - α) α) := by
  refine isoKV_of ⟨h0, h1⟩ ![1 - 1 / α, 1 / α] ![0, 1] ?_ ?_
  · simp; field_simp; intro h; exact h1 (by linear_combination h)
  · kvtab
theorem e13a : IsoKV (A13 1) (.D4 0 0) := by kv ![0, 1] ![1, 0]
theorem e13z : IsoKV (A13 0) (.D1 0 0) := by kv ![0, 1] ![1, 0]
theorem e14 (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) : IsoKV (A14 α) (.E3 1 α α) := by
  refine isoKV_of ⟨h0, h1⟩ ![1 - 1 / α, 1 / α] ![0, 1] ?_ ?_
  · simp; field_simp; intro h; exact h1 (by linear_combination h)
  · kvtab
theorem e14a : IsoKV (A14 1) (.D4 1 1) := by kv ![0, 1] ![1, 0]
theorem e14z : IsoKV (A14 0) (.D1 0 0) := by kv ![0, 1] ![-1, 1]
theorem e15 (α : ℂ) (h : α ≠ -1) : IsoKV (A15 α) (.D1 (1 / (1 + α)) 0) := by
  have : 1 + α ≠ 0 := fun h' => h (by linear_combination h')
  kv ![0, 1] ![1 / (1 + α), 0]
theorem e15m : IsoKV (A15 (-1)) (.D3 0 0) := by kv ![0, 1] ![-1, 0]

theorem e16 (α β a : ℂ) (h4 : (α + β) ^ 2 ≠ 4)
    (ha : (4 - (α + β) ^ 2) * a ^ 2 + ((α + β) ^ 2 - 4) * a + 1 - α * β = 0) :
    IsoKV (A16 α β) (.D1 a 0) := by
  by_cases hab : α = β
  · subst hab
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (α ^ 2 - 1) two_pos
    have hr0 : r ≠ 0 := by
      rintro rfl; apply h4; have : α ^ 2 = 1 := by simp at hr; linear_combination -hr
      linear_combination 4 * this
    have ha2 : (1 - α ^ 2) * (2 * a - 1) ^ 2 = 0 := by linear_combination ha
    have h1 : 1 - α ^ 2 ≠ 0 := by
      intro h; apply h4; linear_combination -4 * h
    have ha' : a = 1 / 2 := by
      have := (mul_eq_zero.mp ha2).resolve_left h1
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linear_combination this / 2
    subst ha'
    refine isoKV_of trivial ![1, 0] ![(r - α) / (2 * r), 1 / (2 * r)] (by simp [hr0]) ?_
    kvtab
  · have hab' : α - β ≠ 0 := sub_ne_zero.mpr hab
    have ha12 : 1 - 2 * a ≠ 0 := by
      intro h; have : a = 1 / 2 := by linear_combination -h / 2
      subst this; apply hab'; have : (α - β) ^ 2 = 0 := by linear_combination 4 * ha
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    refine isoKV_of trivial ![1, 0] ![a - β * (1 - 2 * a) / (α - β), (1 - 2 * a) / (α - β)]
      (by simp; exact ⟨ha12, hab'⟩) ?_
    kvtab
theorem e16d (α β : ℂ) (h4 : (α + β) ^ 2 = 4) (hab : α ≠ β) : IsoKV (A16 α β) (.D3 0 0) := by
  have hab' : α - β ≠ 0 := sub_ne_zero.mpr hab
  refine isoKV_of (by simp only [KVvalid]; norm_num) ![1, 0] ![-(α + β) / (α - β), 2 / (α - β)]
    (by simp [hab']) ?_
  kvtab
theorem e16a : IsoKV (A16 1 1) (.D2 0 0) := by kv ![1, 0] ![-1, 1]
theorem e16b : IsoKV (A16 (-1) (-1)) (.D2 0 0) := by kv ![1, 0] ![1, 1]
theorem e12z : IsoKV (A12 0 0) (.D2 0 0) := by kv ![0, 1] ![1, 0]
theorem e17 (α β t : ℂ) (h0 : β ≠ 0) (h1 : β ≠ 1) (h4 : α ^ 2 ≠ 4 * (1 - β))
    (ht : β ^ 2 * t ^ 2 + β * (α ^ 2 - 2) * t + 1 - α ^ 2 * β = 0) :
    IsoKV (A17 α β) (.E1 t 0 ((1 - β) / β) β) := by
  have hv : KVvalid (.E1 t 0 ((1 - β) / β) β) := by
    simp only [KVvalid, DΓ]
    refine ⟨?_, by simpa using h1, ?_⟩
    · field_simp; intro h; apply h1
      have : t = 1 := by grind
      subst this; have : (β - 1) ^ 2 = 0 := by linear_combination ht
      linear_combination (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
    · field_simp; intro h; apply h4
      have hbt : β * t - (2 * β - 1) = 0 := by field_simp at h; linear_combination h
      have hG : (β - 1) * (4 * (β - 1) + α ^ 2) = 0 := by
        linear_combination ht - (β * t + 2 * β - 1 + α ^ 2 - 2) * hbt
      have := (mul_eq_zero.mp hG).resolve_left (sub_ne_zero.mpr h1)
      linear_combination this
  by_cases hα : α = 0
  · subst hα
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (β - 1) two_pos
    have hr0 : r ≠ 0 := by rintro rfl; apply h1; simp at hr; linear_combination -hr
    have htb : t = 1 / β := by
      have : (β * t - 1) ^ 2 = 0 := by linear_combination ht
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      field_simp; linear_combination this
    subst htb
    refine isoKV_of hv ![1, 0] ![1 / β, r / β] (by simp [hr0, h0]) ?_
    kvtab
  · have hy : β * t - 1 ≠ 0 := by
      intro h
      have hG : α ^ 2 * (1 - β) = 0 := by linear_combination ht - (β * t + 1 + α ^ 2 - 2) * h
      rcases mul_eq_zero.mp hG with h2 | h2
      · exact hα (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)
      · exact h1 (by linear_combination -h2)
    refine isoKV_of hv ![1, 0] ![1 / β, (β * t - 1) / (α * β)] (by simp [hy, hα, h0]) ?_
    kvtab

theorem e17d (α β : ℂ) (h4 : α ^ 2 = 4 * (1 - β)) (h0 : β ≠ 0) (h1 : β ≠ 1) :
    IsoKV (A17 α β) (.E2 ((1 - β) / β) 0 β) := by
  have hα : α ≠ 0 := by rintro rfl; apply h1; linear_combination h4 / 4
  have h1' : β - 1 ≠ 0 := sub_ne_zero.mpr h1
  refine isoKV_of (by simpa [KVvalid] using h1) ![1, 0] ![1 / β, (2 * β - 2) / (α * β)] ?_ ?_
  · simp [hα, h0]; intro h; exact h1 (by linear_combination h / 2)
  · kvtab
theorem e17a (α : ℂ) (h : α ≠ 0) : IsoKV (A17 α 1) (.E2 0 0 (1 - α ^ 2)) := by
  refine isoKV_of (by simpa [KVvalid] using h) ![1, -α] ![1, 0] (by simpa using h) ?_; kvtab
theorem e17z : IsoKV (A17 0 1) (.C 0 0) := by kv ![0, 1] ![1, 0]
theorem e17o (α a : ℂ) (h4 : α ^ 2 ≠ 4) (ha : (4 - α ^ 2) * a ^ 2 + (α ^ 2 - 4) * a + 1 = 0) :
    IsoKV (A17 α 0) (.D1 a 0) := by
  have : A17 α 0 = A16 α 0 := by simp [A17, A16]
  rw [this]; exact e16 α 0 a (by simpa using h4) (by simpa using ha)
theorem e17p : IsoKV (A17 2 0) (.D3 0 0) := by
  have : A17 2 0 = A16 2 0 := by simp [A17, A16]
  rw [this]; exact e16d 2 0 (by norm_num) (by norm_num)
theorem e17m : IsoKV (A17 (-2) 0) (.D3 0 0) := by
  have : A17 (-2) 0 = A16 (-2) 0 := by simp [A17, A16]
  rw [this]; exact e16d (-2) 0 (by norm_num) (by norm_num)
theorem e18 (α β u : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) (h4 : β ^ 2 ≠ 4 * (1 - α))
    (hu : α ^ 2 * u ^ 2 + α * (β ^ 2 - 2) * u + 1 - α * β ^ 2 = 0) :
    IsoKV (A18 α β) (.E1 ((1 - α) / α) α u 0) := by
  have hv : KVvalid (.E1 ((1 - α) / α) α u 0) := by
    obtain ⟨⟨hD, -, hγ⟩, -⟩ := e17 β α u h0 h1 h4 (by linear_combination hu)
    simp only [KVvalid, DΓ] at hD hγ ⊢
    refine ⟨by convert hD using 1; ring, by simpa using h1, by rwa [add_comm]⟩
  by_cases hβ : β = 0
  · subst hβ
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (α - 1) two_pos
    have hr0 : r ≠ 0 := by rintro rfl; apply h1; simp at hr; linear_combination -hr
    have htb : u = 1 / α := by
      have : (α * u - 1) ^ 2 = 0 := by linear_combination hu
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      field_simp; linear_combination this
    subst htb
    refine isoKV_of hv ![1, 0] ![1 / α, r / α] (by simp [hr0, h0]) ?_
    kvtab
  · have hy : α * u - 1 ≠ 0 := by
      intro h
      have hG : β ^ 2 * (1 - α) = 0 := by linear_combination hu - (α * u + 1 + β ^ 2 - 2) * h
      rcases mul_eq_zero.mp hG with h2 | h2
      · exact hβ (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)
      · exact h1 (by linear_combination -h2)
    refine isoKV_of hv ![1, 0] ![1 / α, (α * u - 1) / (β * α)] (by simp [hy, hβ, h0]) ?_
    kvtab
theorem e18d (α β : ℂ) (h4 : β ^ 2 = 4 * (1 - α)) (h0 : α ≠ 0) (h1 : α ≠ 1) :
    IsoKV (A18 α β) (.E2 ((2 * α - 1) / α) α 0) := by
  have hβ : β ≠ 0 := by rintro rfl; apply h1; linear_combination h4 / 4
  refine isoKV_of (by simpa [KVvalid] using h1) ![1, 0] ![1 / α, (2 * α - 2) / (β * α)] ?_ ?_
  · simp [hβ, h0]; intro h; exact h1 (by linear_combination h / 2)
  · kvtab
theorem e18a (β : ℂ) (h : β ≠ 0) : IsoKV (A18 1 β) (.E2 1 (1 - β ^ 2) 0) := by
  refine isoKV_of (by simpa [KVvalid] using h) ![1, -β] ![1, 0] (by simpa using h) ?_; kvtab
theorem e18z : IsoKV (A18 1 0) (.C 1 0) := by kv ![0, 1] ![1, 0]
theorem e18o (β a : ℂ) (h4 : β ^ 2 ≠ 4) (ha : (4 - β ^ 2) * a ^ 2 + (β ^ 2 - 4) * a + 1 = 0) :
    IsoKV (A18 0 β) (.D1 a 0) := by
  have : A18 0 β = A16 0 β := by simp [A18, A16]
  rw [this]; exact e16 0 β a (by simpa using h4) (by simpa using ha)
theorem e18p : IsoKV (A18 0 2) (.D3 0 0) := by
  have : A18 0 2 = A16 0 2 := by simp [A18, A16]
  rw [this]; exact e16d 0 2 (by norm_num) (by norm_num)
theorem e18m : IsoKV (A18 0 (-2)) (.D3 0 0) := by
  have : A18 0 (-2) = A16 0 (-2) := by simp [A18, A16]
  rw [this]; exact e16d 0 (-2) (by norm_num) (by norm_num)
theorem e19 (α β : ℂ) (h0 : α + β ≠ 0) (h1 : α + β ≠ 1) :
    IsoKV (A19 α β) (.E1 ((1 - α) / (α + β)) α ((1 - β) / (α + β)) β) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (α + β - 1) two_pos
  have hr0 : r ≠ 0 := by rintro rfl; apply h1; simp at hr; linear_combination -hr
  have hv : KVvalid (.E1 ((1 - α) / (α + β)) α ((1 - β) / (α + β)) β) := by
    simp only [KVvalid, DΓ]
    refine ⟨?_, h1, ?_⟩
    · field_simp; intro h; apply h1; linear_combination -h
    · intro h; rw [← add_div, div_eq_one_iff_eq h0] at h; apply h1; linear_combination -h / 2
  refine isoKV_of hv ![1, 0] ![1 / (α + β), r / (α + β)] (by simp [hr0, h0]) ?_
  kvtab
theorem e19n (α : ℂ) : IsoKV (A19 α (-α)) (.D1 ((1 + α) / 2) α) := by
  kv ![1, 0] ![1 / 2, Complex.I / 2]
theorem e19c (α : ℂ) : IsoKV (A19 α (1 - α)) (.C α 0) := by kv ![0, 1] ![1, 0]
theorem e20 (α β : ℂ) (h : α + β ≠ 1) : IsoKV (A20 α β) (.E1 α 0 β 0) := by
  refine isoKV_of (by simp only [KVvalid, DΓ]; refine ⟨by norm_num, by norm_num, ?_⟩; rwa [add_comm])
    ![1, 0] ![0, 1] (by simp) ?_; kvtab
theorem e20e (α : ℂ) : IsoKV (A20 α (1 - α)) (.E2 (1 - α) 0 0) := by kv ![1, 0] ![0, 1]
theorem e21 (α β : ℂ) (h1 : α ≠ 1) (h2 : β ≠ 1) (h3 : α * β ≠ 1) : IsoKV (A21 α β) (.E1 α 0 0 β) := by
  have hv : KVvalid (.E1 α 0 0 β) := by
    simp only [KVvalid, DΓ]; refine ⟨?_, by simpa using h2, by simpa using h1⟩
    simpa [sub_eq_zero] using h3
  refine isoKV_of hv ![1, 0] ![0, 1] (by simp) ?_; kvtab
theorem e21b (β : ℂ) (h : β ≠ 1) : IsoKV (A21 1 β) (.E2 0 0 β) ∧ IsoKV (A21 β 1) (.E2 0 0 β) := by
  constructor
  · refine isoKV_of (by simpa [KVvalid] using h) ![1, 0] ![0, 1] (by simp) ?_; kvtab
  · refine isoKV_of (by simpa [KVvalid] using h) ![0, 1] ![1, 0] (by simp) ?_; kvtab
theorem e21c : IsoKV (A21 1 1) (.E5 0) := by kv ![1, 0] ![0, 1]
theorem e12c : IsoKV (A12 1 0) (.E5 0) := by kv ![0, 1] ![1, 1]
theorem e21d (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) : IsoKV (A21 α α⁻¹) (.E3 0 0 α) := by
  refine isoKV_of ⟨h0, h1⟩ ![1, 0] ![0, 1] (by simp) ?_; kvtab
theorem e22 (α β : ℂ) (h1 : α ≠ 1) (h2 : β ≠ 1) (h3 : α * β ≠ 1) : IsoKV (A22 α β) (.E1 0 α β 0) := by
  have hv : KVvalid (.E1 0 α β 0) := by
    simp only [KVvalid, DΓ]; refine ⟨?_, by simpa using h1, by simpa using h2⟩
    rw [mul_comm] at h3; simpa [sub_eq_zero] using h3
  refine isoKV_of hv ![1, 0] ![0, 1] (by simp) ?_; kvtab
theorem e22b (β : ℂ) (h : β ≠ 1) : IsoKV (A22 1 β) (.E2 1 β 0) ∧ IsoKV (A22 β 1) (.E2 1 β 0) := by
  constructor
  · refine isoKV_of (by simpa [KVvalid] using h) ![0, 1] ![1, 0] (by simp) ?_; kvtab
  · refine isoKV_of (by simpa [KVvalid] using h) ![1, 0] ![0, 1] (by simp) ?_; kvtab
theorem e22c : IsoKV (A22 1 1) (.E5 1) := by kv ![1, 0] ![0, 1]
theorem e12d : IsoKV (A12 0 1) (.E5 1) := by kv ![0, 1] ![1, 1]
theorem e22d (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) : IsoKV (A22 α α⁻¹) (.E3 1 1 α) := by
  refine isoKV_of ⟨h0, h1⟩ ![0, 1] ![1, 0] (by simp) ?_; kvtab
end MBLean
namespace MBLean
open Matrix

theorem isoKV_of' {c : SC 2} {L : KVLabel} (hv : KVvalid L) (u v : Fin 2 → ℂ)
    (hd : u 0 * v 1 - u 1 * v 0 ≠ 0) (hT : TabIn c ![u, v] (KV L)) : IsoKV c L :=
  ⟨hv, (iso_of_tabIn ![u, v] (li_of_det hd) hT).symm⟩

set_option maxHeartbeats 4000000 in
theorem e23 (α β x₁ x₂ : ℂ) (hσ : 4 * (α + β) ^ 3 ≠ 27) (hx : x₁ ≠ x₂)
    (e1 : x₁ ^ 3 + (α + β) * x₁ ^ 2 = 1) (e2 : x₂ ^ 3 + (α + β) * x₂ ^ 2 = 1) :
    IsoKV (A23 α β) (.E1 (α * x₂ ^ 2 - 1) (β * x₁ ^ 2 - 1) (β * x₂ ^ 2 - 1) (α * x₁ ^ 2 - 1)) := by
  set σ := α + β with hσdef
  have h12 : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + σ * (x₁ + x₂) = 0 := by
    have : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + σ * (x₁ + x₂)) = 0 := by
      linear_combination e1 - e2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hx)
  have hp : x₁ * x₂ * (-σ - x₁ - x₂) = 1 := by linear_combination e1 - x₁ * h12
  have hx1 : x₁ ≠ 0 := by rintro rfl; simp at e1
  have hx2 : x₂ ≠ 0 := by rintro rfl; simp at e2
  set x₃ := -σ - x₁ - x₂ with hx3def
  have hx3 : x₃ ^ 3 + σ * x₃ ^ 2 - 1 = 0 := by linear_combination x₃ * h12 + hp
  have hq : (x₁ * x₂) ^ 3 - σ * (x₁ * x₂) - 1 = 0 := by
    have hx30 : x₃ ≠ 0 := by intro h; rw [h] at hp; simp at hp
    have : ((x₁ * x₂) ^ 3 - σ * (x₁ * x₂) - 1) * x₃ ^ 3 = 0 := by
      linear_combination ((x₁ * x₂ * x₃) ^ 2 + x₁ * x₂ * x₃ + 1 - σ * x₃ ^ 2) * hp - hx3
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 hx30)
  have hD : (σ * x₂ ^ 2 - 2) * (σ * x₁ ^ 2 - 2) - 1 = (σ * (x₁ * x₂) + 1) * (3 - σ * (x₁ * x₂)) := by
    grind
  have hs3 : ∀ x : ℂ, x ^ 3 + σ * x ^ 2 = 1 → σ * x ^ 2 - 2 ≠ 1 := by
    intro x hx h
    apply hσ
    have h1 : x ^ 3 = -2 := by linear_combination hx - h
    have h2 : (σ * x ^ 2) ^ 3 = 27 := by rw [show σ * x ^ 2 = 3 by linear_combination h]; norm_num
    have h3 : (x ^ 3) ^ 2 = 4 := by rw [h1]; norm_num
    linear_combination h2 - σ ^ 3 * h3 + 0 * h1
  have hv : KVvalid (.E1 (α * x₂ ^ 2 - 1) (β * x₁ ^ 2 - 1) (β * x₂ ^ 2 - 1) (α * x₁ ^ 2 - 1)) := by
    simp only [KVvalid, DΓ]
    refine ⟨?_, ?_, ?_⟩
    · have : (α * x₂ ^ 2 - 1 + (β * x₂ ^ 2 - 1)) * (β * x₁ ^ 2 - 1 + (α * x₁ ^ 2 - 1)) - 1 =
          (σ * x₂ ^ 2 - 2) * (σ * x₁ ^ 2 - 2) - 1 := by rw [hσdef]; ring
      rw [this, hD]
      intro h0
      rcases mul_eq_zero.mp h0 with h | h
      · have : (x₁ * x₂) ^ 3 = 0 := by linear_combination hq + h
        have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this
        exact mul_ne_zero hx1 hx2 this
      · apply hσ
        have h4 : (x₁ * x₂) ^ 3 = 4 := by linear_combination hq - h
        have h5 : (σ * (x₁ * x₂)) ^ 3 = 27 := by
          rw [show σ * (x₁ * x₂) = 3 by linear_combination -h]; norm_num
        linear_combination h5 - σ ^ 3 * h4
    · have := hs3 x₁ e1; contrapose! this; rw [hσdef]; linear_combination this
    · have := hs3 x₂ e2; contrapose! this; rw [hσdef]; linear_combination this
  refine isoKV_of' hv ![x₁, x₁ ^ 2] ![x₂, x₂ ^ 2] ?_ ?_
  · simp
    have : x₁ * x₂ ^ 2 - x₁ ^ 2 * x₂ = x₁ * x₂ * (x₂ - x₁) := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero hx1 hx2) (sub_ne_zero.mpr (Ne.symm hx))
  · intro i j; funext l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [mul2_apply, KV, KE1, A23, tab2, Fin.sum_univ_two] <;> grind

set_option hygiene false in
macro "kvtab'" : tactic =>
  `(tactic| (intro i j; funext l
             fin_cases i <;> fin_cases j <;> fin_cases l <;>
               simp [mul2_apply, KV, KC, KD2, KE1, KE2, KE3, A12, A23, A24, A25, tab2,
                 Fin.sum_univ_two] <;>
               (try field_simp) <;> (try ring_nf) <;> (try grind)))

set_option maxHeartbeats 2000000 in
theorem e23d (α β : ℂ) (hσ : 4 * (α + β) ^ 3 = 27) :
    IsoKV (A23 α β) (.E2 (3 * β / (α + β) - 1) (3 * β / (4 * (α + β)) - 1)
      (3 * α / (4 * (α + β)) - 1)) := by
  have hσ0 : α + β ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  refine isoKV_of' ?_ ![(α + β) / 3, (α + β) ^ 2 / 9] ![-2 * (α + β) / 3, 4 * (α + β) ^ 2 / 9] ?_ ?_
  · simp only [KVvalid]
    have : 3 * β / (4 * (α + β)) - 1 + (3 * α / (4 * (α + β)) - 1) = -5 / 4 := by field_simp; ring
    rw [this]; norm_num
  · simp
    have : (α + β) / 3 * (4 * (α + β) ^ 2 / 9) - (α + β) ^ 2 / 9 * (-(2 * (α + β)) / 3) =
      2 * (α + β) ^ 3 / 9 := by ring
    rw [this]; simp [hσ0]
  · kvtab'

set_option maxHeartbeats 2000000 in
theorem e24s (α : ℂ) (h0 : α ≠ 0) (h3 : α ^ 3 ≠ 1) :
    IsoKV (A24 α α⁻¹) (.E3 1 1 (-1)) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq α two_pos
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact h0 hr.symm
  have hp : α * r + 1 ≠ 0 := by
    intro h; apply h3
    have : α * r = -1 := by linear_combination h
    have : (α * r) ^ 2 = 1 := by rw [this]; norm_num
    rw [mul_pow, hr] at this; linear_combination this
  have hm : α * r - 1 ≠ 0 := by
    intro h; apply h3
    have : α * r = 1 := by linear_combination h
    have : (α * r) ^ 2 = 1 := by rw [this]; norm_num
    rw [mul_pow, hr] at this; linear_combination this
  refine isoKV_of' ⟨by norm_num, by norm_num⟩ ![α / (α * r + 1), α / (r * (α * r + 1))]
    ![-α / (α * r - 1), α / (r * (α * r - 1))] ?_ ?_
  · simp; field_simp; ring_nf; simp [h0, hr0]
  · kvtab'

set_option maxHeartbeats 2000000 in
theorem e25s (α : ℂ) (h0 : α ≠ 0) (h3 : α ^ 3 ≠ 1) :
    IsoKV (A25 α α⁻¹) (.E3 0 0 (-1)) := by
  set a := α⁻¹ with ha
  have ha0 : a ≠ 0 := inv_ne_zero h0
  have h3' : a ^ 3 ≠ 1 := by rw [ha, inv_pow]; intro h; apply h3; rw [inv_eq_one] at h; exact h
  have hα : α = a⁻¹ := by rw [ha, inv_inv]
  rw [hα]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact ha0 hr.symm
  have hp : a * r + 1 ≠ 0 := by
    intro h; apply h3'
    have : a * r = -1 := by linear_combination h
    have : (a * r) ^ 2 = 1 := by rw [this]; norm_num
    rw [mul_pow, hr] at this; linear_combination this
  have hm : a * r - 1 ≠ 0 := by
    intro h; apply h3'
    have : a * r = 1 := by linear_combination h
    have : (a * r) ^ 2 = 1 := by rw [this]; norm_num
    rw [mul_pow, hr] at this; linear_combination this
  refine isoKV_of' ⟨by norm_num, by norm_num⟩ ![a / (a * r + 1), a / (r * (a * r + 1))]
    ![-a / (a * r - 1), a / (r * (a * r - 1))] ?_ ?_
  · simp; field_simp; ring_nf; simp [ha0, hr0]
  · kvtab'

set_option maxHeartbeats 2000000 in
theorem e24u (α : ℂ) (h3 : α ^ 3 = 1) :
    IsoKV (A24 α α⁻¹) (.D2 (-1) 0) ∧ IsoKV (A12 0 (-1)) (.D2 (-1) 0) ∧
    IsoKV (A25 α α⁻¹) (.D2 0 (-1)) ∧ IsoKV (A12 (-1) 0) (.D2 0 (-1)) := by
  have h0 : α ≠ 0 := by rintro rfl; norm_num at h3
  have hi : α⁻¹ = α ^ 2 := by field_simp; linear_combination -h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hi]
    refine isoKV_of' (by simp only [KVvalid]; norm_num) ![α / 2, α ^ 2 / 2] ![1, -α] ?_ ?_
    · simp; ring_nf; simp [h0]
    · kvtab'
  · refine isoKV_of' (by simp only [KVvalid]; norm_num) ![0, 1] ![1, 0] (by simp) ?_; kvtab'
  · rw [hi]
    refine isoKV_of' (by simp only [KVvalid]; norm_num) ![α ^ 2 / 2, α ^ 4 / 2] ![1, -α ^ 2] ?_ ?_
    · simp; ring_nf; simp [h0]
    · kvtab'
  · refine isoKV_of' (by simp only [KVvalid]; norm_num) ![0, 1] ![1, 0] (by simp) ?_; kvtab'

set_option maxHeartbeats 2000000 in
theorem e24c (α β : ℂ) (ha : α ^ 3 = -27) (hb : β ^ 3 = -27) (hab : α * β = 9) :
    IsoKV (A24 α β) (.C (-1) 0) ∧ IsoKV (A25 α β) (.C 2 0) := by
  have h0 : α ≠ 0 := by rintro rfl; norm_num at ha
  have hb0 : β ≠ 0 := by rintro rfl; norm_num at hb
  constructor
  · obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (α / 24) two_pos
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact h0 (by linear_combination -24 * hq)
    have hβ : β = 9 / α := by field_simp; linear_combination hab
    subst hβ
    refine isoKV_of' trivial ![3 * q / α, q] ![α / 6, 3 / (2 * α)] ?_ ?_
    · simp; field_simp; ring_nf
      intro h; apply hq0
      have : q * 108 = 0 := by linear_combination h + 2 * q * ha
      simpa using this
    · kvtab'
  · obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (β / 24) two_pos
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hb0 (by linear_combination -24 * hq)
    have hα : α = 9 / β := by field_simp; linear_combination hab
    subst hα
    refine isoKV_of' trivial ![3 * q / β, q] ![β / 6, 3 / (2 * β)] ?_ ?_
    · simp; field_simp; ring_nf
      intro h; apply hq0
      have : q * 108 = 0 := by linear_combination h + 2 * q * hb
      simpa using this
    · kvtab'
end MBLean
namespace MBLean
open Matrix

/-- trace of `x ↦ x g` and of `y ↦ f y` -/
def trR (c : SC 2) (g : Fin 2 → ℂ) : ℂ := mul c ![1, 0] g 0 + mul c ![0, 1] g 1
def trL (c : SC 2) (f : Fin 2 → ℂ) : ℂ := mul c f ![1, 0] 0 + mul c f ![0, 1] 1
def det2 (f g : Fin 2 → ℂ) : ℂ := f 0 * g 1 - f 1 * g 0

theorem mul_idem (c : SC 2) (f g : Fin 2 → ℂ) (hf : mul c f f = f) (hg : mul c g g = g)
    (hd : det2 f g ≠ 0) : mul c f g = (trR c g - 1) • f + (trL c f - 1) • g := by
  set v := mul c f g with hv
  have hR : det2 v g + det2 f (mul c g g) = trR c g * det2 f g := by
    simp only [hv, det2, trR, mul2_apply]; simp; ring
  have hL : det2 (mul c f f) g + det2 f v = trL c f * det2 f g := by
    simp only [hv, det2, trL, mul2_apply]; simp; ring
  rw [hg] at hR; rw [hf] at hL
  have hcr : ∀ k, v k * det2 f g = det2 v g * f k + det2 f v * g k := by
    intro k; fin_cases k <;> simp [det2] <;> ring
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply mul_right_cancel₀ hd
  rw [hcr k]; linear_combination f k * hR + g k * hL

theorem det2_ne_of_li {f g : Fin 2 → ℂ} (h : det2 f g ≠ 0) : f 0 * g 1 - f 1 * g 0 ≠ 0 := h

noncomputable def φ24 (α β t : ℂ) : ℂ := t * (α * t + β) / (1 + β * t) - 1
noncomputable def fv24 (β t : ℂ) : Fin 2 → ℂ := ![t / (1 + β * t), t ^ 2 / (1 + β * t)]

theorem idem24 (α β t : ℂ) (ht : t ^ 3 + α * t ^ 2 - β * t = 1) (h1 : 1 + β * t ≠ 0) :
    mul (A24 α β) (fv24 β t) (fv24 β t) = fv24 β t := by
  funext k; fin_cases k <;> simp [mul2_apply, fv24, A24, tab2] <;> field_simp <;> grind

theorem trR24 (α β t : ℂ) : trR (A24 α β) (fv24 β t) = φ24 α β t + 1 := by
  simp [trR, mul2_apply, fv24, φ24, A24, tab2]; ring
theorem trL24 (α β t : ℂ) : trL (A24 α β) (fv24 β t) = 0 := by
  simp [trL, mul2_apply, fv24, A24, tab2]
theorem idem25 (α β t : ℂ) (ht : t ^ 3 + β * t ^ 2 - α * t = 1) (h1 : 1 + α * t ≠ 0) :
    mul (A25 α β) (fv24 α t) (fv24 α t) = fv24 α t := by
  funext k; fin_cases k <;> simp [mul2_apply, fv24, A25, tab2] <;> field_simp <;> grind
theorem trL25 (α β t : ℂ) : trL (A25 α β) (fv24 α t) = φ24 β α t + 1 := by
  simp [trL, mul2_apply, fv24, φ24, A25, tab2]; ring
theorem trR25 (α β t : ℂ) : trR (A25 α β) (fv24 α t) = 0 := by
  simp [trR, mul2_apply, fv24, A25, tab2]

theorem det24 (β t s : ℂ) (h1t : 1 + β * t ≠ 0) (h1s : 1 + β * s ≠ 0) :
    det2 (fv24 β t) (fv24 β s) = t * s * (s - t) / ((1 + β * t) * (1 + β * s)) := by
  simp [det2, fv24]; field_simp

theorem tab_idem (c d : SC 2) (f g : Fin 2 → ℂ) (hf : mul c f f = f) (hg : mul c g g = g)
    (hd : det2 f g ≠ 0) (hd0 : d 0 0 = ![1, 0]) (hd3 : d 1 1 = ![0, 1])
    (hd1 : d 0 1 = ![trR c g - 1, trL c f - 1]) (hd2 : d 1 0 = ![trL c g - 1, trR c f - 1]) :
    TabIn c ![f, g] d := by
  have h1 := mul_idem c f g hf hg hd
  have h2 := mul_idem c g f hg hf (by simp only [det2] at hd ⊢; intro h; apply hd; linear_combination -h)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, hd0, hd1, hd2, hd3]
  · exact hf
  · rw [h1]
  · rw [h2]; abel
  · exact hg

set_option maxHeartbeats 4000000 in
theorem cub24 (α β t₁ t₂ t₃ : ℂ) (s1 : t₁ + t₂ + t₃ = -α) (s2 : t₁ * t₂ + t₁ * t₃ + t₂ * t₃ = -β)
    (s3 : t₁ * t₂ * t₃ = 1) (h1 : 1 + β * t₁ ≠ 0) (h2 : 1 + β * t₂ ≠ 0) (h3 : 1 + β * t₃ ≠ 0)
    (θ : ℂ) : (α * β - 1) * θ ^ 3 + (α ^ 3 + β ^ 3 + α * β - 3) * θ ^ 2 +
    (α ^ 2 * β ^ 2 + 2 * α * β - 3) * θ - (α * β - 1) ^ 2 =
    (α * β - 1) * ((θ - φ24 α β t₁) * (θ - φ24 α β t₂) * (θ - φ24 α β t₃)) := by
  have ht1 : t₁ ≠ 0 := by rintro rfl; simp at s3
  have ht2 : t₂ ≠ 0 := by rintro rfl; simp at s3
  have ht3 : t₃ = 1 / (t₁ * t₂) := by field_simp; linear_combination s3
  have hα : α = -(t₁ + t₂ + t₃) := by linear_combination s1
  have hβ : β = -(t₁ * t₂ + t₁ * t₃ + t₂ * t₃) := by linear_combination s2
  have hP : (1 + β * t₁) * (1 + β * t₂) * (1 + β * t₃) = 1 - α * β := by
    rw [hα, hβ]; linear_combination (-(t₁ * t₂ + t₁ * t₃ + t₂ * t₃)) ^ 3 * s3
  have hk : ∀ t, 1 + β * t ≠ 0 → θ - φ24 α β t = ((θ + 1) * (1 + β * t) - t * (α * t + β)) / (1 + β * t) := by
    intro t ht; have ht' : 1 + t * β ≠ 0 := by rwa [mul_comm]
    simp only [φ24]; rw [eq_div_iff ht]; field_simp; ring
  have hP0 : 1 - α * β ≠ 0 := by rw [← hP]; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have expand : (α * β - 1) * θ ^ 3 + (α ^ 3 + β ^ 3 + α * β - 3) * θ ^ 2 +
      (α ^ 2 * β ^ 2 + 2 * α * β - 3) * θ - (α * β - 1) ^ 2 =
      -(((θ + 1) * (1 + β * t₁) - t₁ * (α * t₁ + β)) * ((θ + 1) * (1 + β * t₂) - t₂ * (α * t₂ + β)) *
      ((θ + 1) * (1 + β * t₃) - t₃ * (α * t₃ + β))) := by
    rw [hα, hβ, ht3]; field_simp; ring
  rw [hk t₁ h1, hk t₂ h2, hk t₃ h3, expand, div_mul_div_comm, div_mul_div_comm, hP, mul_div_assoc',
    eq_div_iff hP0]
  ring

theorem roots24 (α β : ℂ) : ∃ t₁ t₂ t₃ : ℂ, t₁ + t₂ + t₃ = -α ∧
    t₁ * t₂ + t₁ * t₃ + t₂ * t₃ = -β ∧ t₁ * t₂ * t₃ = 1 := by
  open Polynomial in
  have hdeg : (X ^ 3 + C α * X ^ 2 - C β * X - 1 : ℂ[X]).natDegree = 3 := by compute_degree!
  obtain ⟨t₁, ht⟩ := Complex.exists_root (f := X ^ 3 + C α * X ^ 2 - C β * X - 1)
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; norm_num))
  have h1 : t₁ ^ 3 + α * t₁ ^ 2 - β * t₁ - 1 = 0 := by simpa [Polynomial.IsRoot] using ht
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((α + t₁) ^ 2 - 4 * (t₁ ^ 2 + α * t₁ - β)) two_pos
  refine ⟨t₁, (-(α + t₁) + r) / 2, (-(α + t₁) - r) / 2, by ring, ?_, ?_⟩
  · linear_combination -hr / 4
  · linear_combination -t₁ * hr / 4 + h1

theorem vieta_root (α β t₁ t₂ t₃ : ℂ) (s1 : t₁ + t₂ + t₃ = -α) (s2 : t₁ * t₂ + t₁ * t₃ + t₂ * t₃ = -β)
    (s3 : t₁ * t₂ * t₃ = 1) : t₁ ^ 3 + α * t₁ ^ 2 - β * t₁ = 1 := by
  have hα : α = -(t₁ + t₂ + t₃) := by linear_combination s1
  have hβ : β = -(t₁ * t₂ + t₁ * t₃ + t₂ * t₃) := by linear_combination s2
  rw [hα, hβ]; linear_combination s3

theorem delta24 (α β t₁ t₂ t₃ : ℂ) (s1 : t₁ + t₂ + t₃ = -α) (s2 : t₁ * t₂ + t₁ * t₃ + t₂ * t₃ = -β)
    (s3 : t₁ * t₂ * t₃ = 1) : Δ24 α β = ((t₁ - t₂) * (t₁ - t₃) * (t₂ - t₃)) ^ 2 := by
  have ht1 : t₁ ≠ 0 := by rintro rfl; simp at s3
  have ht2 : t₂ ≠ 0 := by rintro rfl; simp at s3
  have ht3 : t₃ = 1 / (t₁ * t₂) := by field_simp; linear_combination s3
  have hα : α = -(t₁ + t₂ + t₃) := by linear_combination s1
  have hβ : β = -(t₁ * t₂ + t₁ * t₃ + t₂ * t₃) := by linear_combination s2
  rw [hα, hβ, ht3]; simp only [Δ24]; field_simp; ring

theorem one_add24 (α β t : ℂ) (hab : α * β ≠ 1) (ht : t ^ 3 + α * t ^ 2 - β * t = 1) :
    1 + β * t ≠ 0 := by
  intro h
  have h2 : t ^ 2 * (t + α) = 0 := by linear_combination ht + h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have : t = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
    subst this; norm_num at ht
  · apply hab; have : t = -α := by linear_combination h3
    subst this; linear_combination -h

theorem dgam24 (α β t s u : ℂ) (s1 : t + s + u = -α) (s2 : t * s + t * u + s * u = -β)
    (s3 : t * s * u = 1) (h1 : 1 + β * t ≠ 0) (h2 : 1 + β * s ≠ 0) (h3 : 1 + β * u ≠ 0) :
    ((φ24 α β s - 1) * (φ24 α β t - 1) - 1) * (u * s * (s - u) / (1 + β * u)) =
    (φ24 α β s - 2) * (t * s * (s - t) / (1 + β * t)) := by
  have ht1 : t ≠ 0 := by rintro rfl; simp at s3
  have ht2 : s ≠ 0 := by rintro rfl; simp at s3
  have ht3 : u = 1 / (t * s) := by field_simp; linear_combination s3
  have hα : α = -(t + s + u) := by linear_combination s1
  have hβ : β = -(t * s + t * u + s * u) := by linear_combination s2
  have e1 : 1 + β * t = (-(s ^ 2 * t ^ 2) - t) / s := by rw [hβ, ht3]; field_simp; ring
  have e2 : 1 + β * s = (-s - s ^ 2 * t ^ 2) / t := by rw [hβ, ht3]; field_simp; ring
  have e3 : 1 + β * u = (-s - t) / (s ^ 2 * t ^ 2) := by rw [hβ, ht3]; field_simp; ring
  have k1 : -(s ^ 2 * t ^ 2) - t ≠ 0 := by intro h; apply h1; rw [e1, h, zero_div]
  have k2 : -s - s ^ 2 * t ^ 2 ≠ 0 := by intro h; apply h2; rw [e2, h, zero_div]
  have k3 : -s - t ≠ 0 := by intro h; apply h3; rw [e3, h, zero_div]
  have k1' : -1 - s ^ 2 * t ≠ 0 := by intro h; apply k1; linear_combination t * h
  have k2' : -1 - s * t ^ 2 ≠ 0 := by intro h; apply k2; linear_combination s * h
  have k1'' : 1 + s ^ 2 * t ≠ 0 := by intro h; apply k1'; linear_combination -h
  have k2'' : 1 + s * t ^ 2 ≠ 0 := by intro h; apply k2'; linear_combination -h
  simp only [φ24]
  rw [e1, e2, e3]
  subst hα hβ
  subst ht3
  have k4 : -(s ^ 2 * t) - 1 ≠ 0 := by intro h; apply k1'; linear_combination h
  field_simp
  ring

theorem match3 (a₁ a₂ a₃ b₁ b₂ b₃ : ℂ)
    (h : ∀ θ : ℂ, (θ - b₁) * (θ - b₂) * (θ - b₃) = (θ - a₁) * (θ - a₂) * (θ - a₃)) :
    (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₁ ∧ b₂ = a₃) ∨ (b₁ = a₂ ∧ b₂ = a₁) ∨ (b₁ = a₂ ∧ b₂ = a₃) ∨
    (b₁ = a₃ ∧ b₂ = a₁) ∨ (b₁ = a₃ ∧ b₂ = a₂) := by
  have h0 := h 0; have h1 := h 1; have hm := h (-1)
  have E1 : b₁ + b₂ + b₃ = a₁ + a₂ + a₃ := by linear_combination (h1 + hm) / (-2) + h0
  have E2 : b₁ * b₂ + b₁ * b₃ + b₂ * b₃ = a₁ * a₂ + a₁ * a₃ + a₂ * a₃ := by
    linear_combination (h1 - hm) / 2
  have E3 : b₁ * b₂ * b₃ = a₁ * a₂ * a₃ := by linear_combination -h0
  have hb := h b₁
  simp only [sub_self, zero_mul] at hb
  have r1 : (b₁ - a₁) * (b₁ - a₂) * (b₁ - a₃) = 0 := hb.symm
  have key : ∀ x y z : ℂ, b₁ = x → x + y + z = a₁ + a₂ + a₃ →
      x * y + x * z + y * z = a₁ * a₂ + a₁ * a₃ + a₂ * a₃ → (b₂ - y) * (b₂ - z) = 0 := by
    intro x y z hx hs hp
    subst hx
    have hyz : y + z = b₂ + b₃ := by linear_combination hs - E1
    have hyz' : y * z = b₂ * b₃ := by linear_combination hp - E2 - b₁ * hyz
    linear_combination -b₂ * hyz + hyz'
  rcases mul_eq_zero.mp r1 with r | r
  · rcases mul_eq_zero.mp r with r | r
    · have := key a₁ a₂ a₃ (by linear_combination r) (by ring) (by ring)
      rcases mul_eq_zero.mp this with q | q
      · exact Or.inl ⟨by linear_combination r, by linear_combination q⟩
      · exact Or.inr (Or.inl ⟨by linear_combination r, by linear_combination q⟩)
    · have := key a₂ a₁ a₃ (by linear_combination r) (by ring) (by ring)
      rcases mul_eq_zero.mp this with q | q
      · exact Or.inr (Or.inr (Or.inl ⟨by linear_combination r, by linear_combination q⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linear_combination r, by linear_combination q⟩)))
  · have := key a₃ a₁ a₂ (by linear_combination r) (by ring) (by ring)
    rcases mul_eq_zero.mp this with q | q
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linear_combination r, by linear_combination q⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linear_combination r, by linear_combination q⟩))))

def P24 (α β θ₁ θ₂ t s : ℂ) : Prop :=
  t ^ 3 + α * t ^ 2 - β * t = 1 ∧ s ^ 3 + α * s ^ 2 - β * s = 1 ∧ t ≠ s ∧ 1 + β * t ≠ 0 ∧
    1 + β * s ≠ 0 ∧ θ₁ = φ24 α β t ∧ θ₂ = φ24 α β s ∧ KVvalid (.E1 θ₂ (-1) (-1) θ₁)

theorem cub_two (α β : ℂ) : (α * β - 1) * 2 ^ 3 + (α ^ 3 + β ^ 3 + α * β - 3) * 2 ^ 2 +
    (α ^ 2 * β ^ 2 + 2 * α * β - 3) * 2 - (α * β - 1) ^ 2 = Δ24 α β := by simp only [Δ24]; ring

theorem triple24 (α β θ₁ θ₂ t s u : ℂ) (hab : α * β ≠ 1) (hΔ : Δ24 α β ≠ 0)
    (s1 : t + s + u = -α) (s2 : t * s + t * u + s * u = -β) (s3 : t * s * u = 1)
    (h1 : θ₁ = φ24 α β t) (h2 : θ₂ = φ24 α β s) : P24 α β θ₁ θ₂ t s := by
  have hd := delta24 α β t s u s1 s2 s3
  have hne : (t - s) * (t - u) * (s - u) ≠ 0 := by
    intro h; apply hΔ; rw [hd, h]; ring
  have hts : t ≠ s := fun h => hne (by rw [h]; ring)
  have ct := vieta_root α β t s u s1 s2 s3
  have cs := vieta_root α β s t u (by linear_combination s1) (by linear_combination s2)
    (by linear_combination s3)
  have cu := vieta_root α β u t s (by linear_combination s1) (by linear_combination s2)
    (by linear_combination s3)
  have ot := one_add24 α β t hab ct
  have os := one_add24 α β s hab cs
  have ou := one_add24 α β u hab cu
  have n2 : ∀ x y z, x + y + z = -α → x * y + x * z + y * z = -β → x * y * z = 1 →
      1 + β * x ≠ 0 → 1 + β * y ≠ 0 → 1 + β * z ≠ 0 → φ24 α β x ≠ 2 := by
    intro x y z v1 v2 v3 o1 o2 o3 h
    have := cub24 α β x y z v1 v2 v3 o1 o2 o3 (φ24 α β x)
    rw [sub_self, zero_mul, zero_mul, mul_zero, h, cub_two] at this
    exact hΔ this
  have nt := n2 t s u s1 s2 s3 ot os ou
  have ns := n2 s t u (by linear_combination s1) (by linear_combination s2)
    (by linear_combination s3) os ot ou
  have hD := dgam24 α β t s u s1 s2 s3 ot os ou
  refine ⟨ct, cs, hts, ot, os, h1, h2, ?_⟩
  simp only [KVvalid, DΓ]
  subst h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hDz : (φ24 α β s - 1) * (φ24 α β t - 1) - 1 = 0 := by linear_combination h0
    rw [hDz, zero_mul] at hD
    have ht0 : t ≠ 0 := by rintro rfl; simp at s3
    have hs0 : s ≠ 0 := by rintro rfl; simp at s3
    rcases mul_eq_zero.mp hD.symm with h | h
    · exact ns (by linear_combination h)
    · rw [div_eq_zero_iff] at h
      rcases h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact mul_ne_zero ht0 hs0 h
        · exact hts (by linear_combination -h)
      · exact ot h
  · intro h; exact nt (by linear_combination h)
  · intro h; exact ns (by linear_combination h)

theorem core24 (α β θ₁ θ₂ : ℂ) (hab : α * β ≠ 1) (hΔ : Δ24 α β ≠ 0) (hT : TwoRoots24 α β θ₁ θ₂) :
    ∃ t s, P24 α β θ₁ θ₂ t s := by
  obtain ⟨θ₃, hθ⟩ := hT
  obtain ⟨t₁, t₂, t₃, s1, s2, s3⟩ := roots24 α β
  have o1 := one_add24 α β t₁ hab (vieta_root α β t₁ t₂ t₃ s1 s2 s3)
  have o2 := one_add24 α β t₂ hab (vieta_root α β t₂ t₁ t₃ (by linear_combination s1)
    (by linear_combination s2) (by linear_combination s3))
  have o3 := one_add24 α β t₃ hab (vieta_root α β t₃ t₁ t₂ (by linear_combination s1)
    (by linear_combination s2) (by linear_combination s3))
  have hab' : α * β - 1 ≠ 0 := sub_ne_zero.mpr hab
  have hm := match3 (φ24 α β t₁) (φ24 α β t₂) (φ24 α β t₃) θ₁ θ₂ θ₃ (fun θ => by
    have := (hθ θ).symm.trans (cub24 α β t₁ t₂ t₃ s1 s2 s3 o1 o2 o3 θ)
    exact mul_left_cancel₀ hab' this)
  rcases hm with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨_, _, triple24 α β θ₁ θ₂ t₁ t₂ t₃ hab hΔ s1 s2 s3 a b⟩
  · exact ⟨_, _, triple24 α β θ₁ θ₂ t₁ t₃ t₂ hab hΔ (by linear_combination s1)
      (by linear_combination s2) (by linear_combination s3) a b⟩
  · exact ⟨_, _, triple24 α β θ₁ θ₂ t₂ t₁ t₃ hab hΔ (by linear_combination s1)
      (by linear_combination s2) (by linear_combination s3) a b⟩
  · exact ⟨_, _, triple24 α β θ₁ θ₂ t₂ t₃ t₁ hab hΔ (by linear_combination s1)
      (by linear_combination s2) (by linear_combination s3) a b⟩
  · exact ⟨_, _, triple24 α β θ₁ θ₂ t₃ t₁ t₂ hab hΔ (by linear_combination s1)
      (by linear_combination s2) (by linear_combination s3) a b⟩
  · exact ⟨_, _, triple24 α β θ₁ θ₂ t₃ t₂ t₁ hab hΔ (by linear_combination s1)
      (by linear_combination s2) (by linear_combination s3) a b⟩

theorem isoKV_of'' {c : SC 2} {L : KVLabel} (hv : KVvalid L) (u v : Fin 2 → ℂ)
    (hd : u 0 * v 1 - u 1 * v 0 ≠ 0) (hT : TabIn c ![u, v] (KV L)) : IsoKV c L :=
  ⟨hv, (iso_of_tabIn ![u, v] (li_of_det hd) hT).symm⟩

theorem e24g (α β θ₁ θ₂ : ℂ) (hab : α * β ≠ 1) (hΔ : Δ24 α β ≠ 0) (hT : TwoRoots24 α β θ₁ θ₂) :
    IsoKV (A24 α β) (.E1 θ₂ (-1) (-1) θ₁) ∧ IsoKV (A25 α β) (.E1 (-1) θ₁ θ₂ (-1)) := by
  constructor
  · obtain ⟨t, s, ct, cs, hts, ot, os, h1, h2, hv⟩ := core24 α β θ₁ θ₂ hab hΔ hT
    have ht0 : t ≠ 0 := by rintro rfl; norm_num at ct
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at cs
    have hd : det2 (fv24 β t) (fv24 β s) ≠ 0 := by
      rw [det24 β t s ot os]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero ht0 hs0) (sub_ne_zero.mpr (Ne.symm hts)))
        (mul_ne_zero ot os)
    refine isoKV_of'' hv _ _ hd (tab_idem _ _ _ _ (idem24 α β t ct ot) (idem24 α β s cs os) hd
      ?_ ?_ ?_ ?_)
    all_goals simp [KV, KE1, tab2, trR24, trL24, h1, h2]
  · have hT' : TwoRoots24 β α θ₁ θ₂ := by
      obtain ⟨θ₃, h⟩ := hT; exact ⟨θ₃, fun θ => by rw [mul_comm β α]; linear_combination h θ⟩
    have hΔ' : Δ24 β α ≠ 0 := by rwa [show Δ24 β α = Δ24 α β by simp only [Δ24]; ring]
    obtain ⟨t, s, ct, cs, hts, ot, os, h1, h2, hv⟩ :=
      core24 β α θ₁ θ₂ (by rwa [mul_comm]) hΔ' hT'
    have ht0 : t ≠ 0 := by rintro rfl; norm_num at ct
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at cs
    have hd : det2 (fv24 α t) (fv24 α s) ≠ 0 := by
      rw [det24 α t s ot os]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero ht0 hs0) (sub_ne_zero.mpr (Ne.symm hts)))
        (mul_ne_zero ot os)
    have hv' : KVvalid (.E1 (-1) θ₁ θ₂ (-1)) := by
      simp only [KVvalid, DΓ] at hv ⊢
      obtain ⟨a, b, c⟩ := hv
      exact ⟨by convert a using 1; ring, by convert b using 1; ring, by convert c using 1; ring⟩
    refine isoKV_of'' hv' _ _ hd (tab_idem _ _ _ _ (idem25 α β t ct ot) (idem25 α β s cs os) hd
      ?_ ?_ ?_ ?_)
    all_goals simp [KV, KE1, tab2, trR25, trL25, h1, h2]

def Q24 (α β d u : ℂ) : Prop :=
  d ^ 3 + α * d ^ 2 - β * d = 1 ∧ u ^ 3 + α * u ^ 2 - β * u = 1 ∧ u ≠ d ∧ 1 + β * d ≠ 0 ∧
    1 + β * u ≠ 0 ∧ φ24 α β d = 2 ∧ φ24 α β u = (α * β - 1) / 4

theorem dd24 (α β d u : ℂ) (hab : α * β ≠ 1) (h9 : α * β ≠ 9) (s1 : d + d + u = -α)
    (s2 : d * d + d * u + d * u = -β) (s3 : d * d * u = 1) : Q24 α β d u := by
  have cd := vieta_root α β d d u s1 s2 s3
  have cu := vieta_root α β u d d (by linear_combination s1) (by linear_combination s2)
    (by linear_combination s3)
  have od := one_add24 α β d hab cd
  have ou := one_add24 α β u hab cu
  have hud : u ≠ d := by
    rintro rfl; apply h9
    have hα : α = -(3 * u) := by linear_combination s1
    have hβ : β = -(3 * u ^ 2) := by linear_combination s2
    rw [hα, hβ]; linear_combination 9 * s3
  have hφd : φ24 α β d = 2 := by
    have : d * (α * d + β) = 3 * (1 + β * d) := by
      have hα : α = -(d + d + u) := by linear_combination s1
      have hβ : β = -(d * d + d * u + d * u) := by linear_combination s2
      rw [hα, hβ]; linear_combination 3 * s3
    simp only [φ24]; rw [this, mul_div_assoc, div_self od]; norm_num
  have hab' : α * β - 1 ≠ 0 := sub_ne_zero.mpr hab
  have hφu : φ24 α β u = (α * β - 1) / 4 := by
    have := cub24 α β d d u s1 s2 s3 od od ou 0
    rw [hφd] at this
    field_simp
    apply mul_left_cancel₀ hab'
    linear_combination this
  exact ⟨cd, cu, hud, od, ou, hφd, hφu⟩

theorem dbl24 (α β : ℂ) (hab : α * β ≠ 1) (h9 : α * β ≠ 9) (hΔ : Δ24 α β = 0) :
    ∃ d u, Q24 α β d u := by
  obtain ⟨t₁, t₂, t₃, s1, s2, s3⟩ := roots24 α β
  have hd := delta24 α β t₁ t₂ t₃ s1 s2 s3
  rw [hΔ] at hd
  have h0 : (t₁ - t₂) * (t₁ - t₃) * (t₂ - t₃) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd.symm
  rcases mul_eq_zero.mp h0 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have e : t₂ = t₁ := by linear_combination -h
      subst e
      exact ⟨_, _, dd24 α β t₂ t₃ hab h9 s1 s2 s3⟩
    · have e : t₃ = t₁ := by linear_combination -h
      subst e
      exact ⟨_, _, dd24 α β t₃ t₂ hab h9 (by linear_combination s1) (by linear_combination s2)
        (by linear_combination s3)⟩
  · have e : t₃ = t₂ := by linear_combination -h
    subst e
    exact ⟨_, _, dd24 α β t₃ t₁ hab h9 (by linear_combination s1) (by linear_combination s2)
      (by linear_combination s3)⟩

theorem e24d (α β : ℂ) (hΔ : Δ24 α β = 0) (hab : α * β ≠ 1) (h9 : α * β ≠ 9) :
    IsoKV (A24 α β) (.E2 (-1) (-1) ((α * β - 1) / 4)) ∧
    IsoKV (A25 α β) (.E2 2 ((α * β - 1) / 4) (-1)) := by
  have hv1 : (α * β - 1) / 4 + -1 ≠ 1 := by
    intro h; apply h9; linear_combination 4 * h
  constructor
  · obtain ⟨d, u, cd, cu, hud, od, ou, hφd, hφu⟩ := dbl24 α β hab h9 hΔ
    have hd0 : d ≠ 0 := by rintro rfl; norm_num at cd
    have hu0 : u ≠ 0 := by rintro rfl; norm_num at cu
    have hd : det2 (fv24 β u) (fv24 β d) ≠ 0 := by
      rw [det24 β u d ou od]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hu0 hd0) (sub_ne_zero.mpr (Ne.symm hud)))
        (mul_ne_zero ou od)
    refine isoKV_of'' (by simp only [KVvalid]; intro h; apply hv1; linear_combination h)
      _ _ hd (tab_idem _ _ _ _ (idem24 α β u cu ou) (idem24 α β d cd od) hd ?_ ?_ ?_ ?_)
    all_goals simp [KV, KE2, tab2, trR24, trL24, hφd, hφu]
    all_goals norm_num
  · have hΔ' : Δ24 β α = 0 := by rw [show Δ24 β α = Δ24 α β by simp only [Δ24]; ring]; exact hΔ
    obtain ⟨d, u, cd, cu, hud, od, ou, hφd, hφu⟩ :=
      dbl24 β α (by rwa [mul_comm]) (by rwa [mul_comm]) hΔ'
    have hd0 : d ≠ 0 := by rintro rfl; norm_num at cd
    have hu0 : u ≠ 0 := by rintro rfl; norm_num at cu
    have hd : det2 (fv24 α u) (fv24 α d) ≠ 0 := by
      rw [det24 α u d ou od]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hu0 hd0) (sub_ne_zero.mpr (Ne.symm hud)))
        (mul_ne_zero ou od)
    rw [mul_comm β α] at hφu
    refine isoKV_of'' (by simp only [KVvalid]; intro h; apply hv1; linear_combination h)
      _ _ hd (tab_idem _ _ _ _ (idem25 α β u cu ou) (idem25 α β d cd od) hd ?_ ?_ ?_ ?_)
    all_goals simp [KV, KE2, tab2, trR25, trL25, hφd, hφu]
    all_goals norm_num
end MBLean
namespace MBLean

theorem enum14 : Enum14 :=
  ⟨e01, e06, fun α h => ⟨e02 α h, e08 α h⟩, e02m, e03, e19a, e04, e19b, e05, e07, e22a, e24a, e08m,
   e09, e09m, e09z, e10, e10m, e10z, e11, e11m, e12, e12e, e13, e13a, e13z, e14, e14a, e14z,
   e15, e15m, e16, e16d, e16a, e16b, e12z, e17, e17d, e17a, e17z, e17o, e17p, e17m,
   e18, e18d, e18a, e18z, e18o, e18p, e18m, e19, e19n, e19c, e20, e20e, e21, e21b, e21c, e12c,
   e21d, e22, e22b, e22c, e12d, e22d, e23, e23d, e24g, fun α β h1 h2 h3 => e24d α β h1 h2 h3,
   e24c, fun α h0 h3 => ⟨e24s α h0 h3, e25s α h0 h3⟩, e24u⟩

theorem thm_14.conditional : thm_14.Cited → thm_14.Claim := fun h =>
  ⟨enum14, fun _ _ _ L L' h1 h2 => h.2 L L' h1.1 h2.1 (h1.2.symm.trans h2.2)⟩

end MBLean
