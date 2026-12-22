import MBLean.T32
import MBLean.T15
import MBLean.T9
import MBLean.T11
import MBLean.T13
import MBLean.T20
import MBLean.T21
import MBLean.T27
import MBLean.T1
/-! # Propositions 33 and 41, Theorem B (B), Theorem A (conditional). -/
set_option linter.all false
namespace MBLean

theorem prop_33.proved : prop_33.Claim := fun n hn => prop33_core n hn

/-- The lines of a multiplicative basis of `ℂⁿ` form a semigroup in which every element lies in a
subgroup: an idempotent line `e` with `i·e = i`, and an inverse line `k` with `i·k = e`. -/
theorem cn_struct {n : ℕ} (b : Fin n → Fin n → ℂ) (hb : IsMultBasis (Cn n) b) (i : Fin n) :
    ∃ e k, LMul (Cn n) b e e e ∧ LMul (Cn n) b i e i ∧ LMul (Cn n) b i k e := by
  classical
  obtain ⟨d, t, hd1, -, hr⟩ := mb_roots b hb i
  have hv : b i ≠ 0 := hb.1.ne_zero i
  obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hv
  have ht : t ≠ 0 := by rw [← hr r0 hr0]; exact pow_ne_zero _ hr0
  let ind : Fin n → ℂ := fun r => if b i r = 0 then 0 else 1
  have hpow : ∀ m, vpow (b i) (d * (m + 1)) = t ^ (m + 1) • ind := fun m => by
    funext r; by_cases h : b i r = 0
    · simp [vpow, ind, h, zero_pow (by positivity : d * (m + 1) ≠ 0)]
    · simp [vpow, ind, h, pow_mul, hr r h]
  have hne : ∀ m, vpow (b i) m ≠ 0 := fun m h0 => by
    have := congrFun h0 r0; simp [vpow] at this; exact hr0 this.1
  obtain ⟨e, s, hs⟩ := pow_on_line b hb i (d - 1)
  have hd' : d - 1 + 1 = d * (0 + 1) := by omega
  rw [hd', hpow 0, pow_one] at hs
  have s0 : s ≠ 0 := fun h0 => by
    have := hne (d * (0 + 1)); rw [hpow 0, pow_one, hs, h0, zero_smul] at this; exact this rfl
  have hbe : b e = (t / s) • ind := by
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, hs, smul_smul, inv_mul_cancel₀ s0, one_smul]
  have hts : t / s ≠ 0 := div_ne_zero ht s0
  obtain ⟨k, s2, hs2⟩ := pow_on_line b hb i (2 * d - 2)
  have hs2' : vpow (b i) (2 * d - 2 + 1) = s2 • b k := hs2
  have s20 : s2 ≠ 0 := fun h0 => hne _ (by rw [hs2', h0, zero_smul])
  refine ⟨e, k, ⟨t / s, hts, ?_⟩, ⟨t / s, hts, ?_⟩, ⟨s2⁻¹ * t ^ 2 * (s / t), ?_, ?_⟩⟩
  · rw [mul_Cn, hbe]; funext r; by_cases h : b i r = 0 <;> simp [ind, h]
  · rw [mul_Cn, hbe]; funext r; by_cases h : b i r = 0 <;> simp [ind, h]; ring
  · exact mul_ne_zero (mul_ne_zero (inv_ne_zero s20) (pow_ne_zero _ ht)) (div_ne_zero s0 ht)
  · have hk : b k = s2⁻¹ • vpow (b i) (2 * d - 2 + 1) := by
      rw [hs2', smul_smul, inv_mul_cancel₀ s20, one_smul]
    rw [mul_Cn, hk, hbe]; funext r
    by_cases h : b i r = 0
    · simp [ind, h, vpow]
    · have h2 : b i r * b i r ^ (2 * d - 2 + 1) = t ^ 2 := by
        rw [← pow_succ', show 2 * d - 2 + 1 + 1 = d * 2 by omega, pow_mul, hr r h]
      simp only [ind, h, if_false, Pi.smul_apply, smul_eq_mul, vpow]
      field_simp
      linear_combination h2

theorem cn_transport (n : ℕ) (d : SC n) (hd : IsMultBasis d (stdB n)) (φ : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hφ : ∀ x y, φ (mul d x y) = mul (Cn n) (φ x) (φ y)) :
    IsMultBasis (Cn n) (fun i => φ (stdB n i)) := by
  refine ⟨hd.1.map' φ.toLinearMap (LinearEquiv.ker φ), fun i j => ?_⟩
  obtain ⟨k, t, h⟩ := hd.2 i j
  exact ⟨k, t, by rw [← hφ, h, map_smul]⟩

theorem nmb_C2 : NMB (Cn 2) = 4 := by
  rw [← A20_Cn]
  exact (nmb_A20 0 0).trans (by rw [nmbVal19]; simp)

theorem prop_41a.proved : prop_41a.Claim := fun n b hb =>
  ⟨hb.2, fun i j => by rw [mul_Cn, mul_Cn]; funext k; ring, fun i => cn_struct b hb i⟩

theorem prop_41b.proved : prop_41b.Claim := cn_transport

theorem prop_41d.proved : prop_41d.Claim := ⟨rem_39.proved.2.2.2, nmb_C2, C3.nmb_C3⟩

theorem thmB_b.proved : thmB_b.Claim :=
  ⟨fun K m hK hm => ⟨fun h => (thm_27.proved.1 K m hK hm h).2, fun h => (thm_29.proved K m hm h).2.2.2⟩,
    thm_27.proved.2.2⟩

theorem thmA.conditional : thmA.Cited → thmA.Claim := fun h =>
  ⟨⟨thm_4.proved, cor_5.proved, by decide, by decide, by decide⟩,
    ⟨nmb_mem, nmb_values, nmb4_iff, by rw [A20_Cn]; exact Iso.refl _, nmb3_iff⟩,
    ⟨thm_14.conditional h, cor_15.conditional h⟩⟩
end MBLean
