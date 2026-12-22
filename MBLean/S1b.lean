import MBLean.Claims
import MBLean.Tools

/-! Section 1: Remark 7, Proposition 8 (listed bases), remark on `E₄`. -/

set_option linter.all false
set_option maxHeartbeats 1000000

namespace MBLean
open Matrix

theorem li_of_det {u v : Fin 2 → ℂ} (h : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    LinearIndependent ℂ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp at h0 h1
  constructor
  · have : s * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
    exact (mul_eq_zero.mp this).resolve_right h
  · have : t * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
    exact (mul_eq_zero.mp this).resolve_right h

theorem prop_of_det {w u : Fin 2 → ℂ} (hu : u ≠ 0) (h : w 0 * u 1 - w 1 * u 0 = 0) :
    ∃ t : ℂ, w = t • u := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1; apply hu; funext k; fin_cases k <;> simp [h0, h1]
    refine ⟨w 1 / u 1, ?_⟩
    funext k; fin_cases k
    · rw [h0] at h
      have : w 0 * u 1 = 0 := by linear_combination h
      simp [h0, (mul_eq_zero.mp this).resolve_right h1]
    · simp; field_simp
  · refine ⟨w 0 / u 0, ?_⟩
    funext k; fin_cases k
    · simp; field_simp
    · simp; field_simp; linear_combination -h

/-- A pair `u, v` with non-zero determinant is a multiplicative basis if each of the four
products is parallel to `u` or to `v`. -/
theorem mb2_of_det (c : SC 2) (u v : Fin 2 → ℂ) (hd : u 0 * v 1 - u 1 * v 0 ≠ 0)
    (h : ∀ w ∈ [mul c u u, mul c u v, mul c v u, mul c v v],
      w 0 * u 1 - w 1 * u 0 = 0 ∨ w 0 * v 1 - w 1 * v 0 = 0) :
    IsMultBasis c ![u, v] := by
  have hu : u ≠ 0 := by rintro rfl; simp at hd
  have hv : v ≠ 0 := by rintro rfl; simp at hd
  refine ⟨li_of_det hd, fun i j => ?_⟩
  have key : ∀ w ∈ [mul c u u, mul c u v, mul c v u, mul c v v], ∃ k, ∃ t : ℂ, w = t • ![u, v] k := by
    intro w hw
    rcases h w hw with h' | h'
    · obtain ⟨t, ht⟩ := prop_of_det hu h'; exact ⟨0, t, by simpa using ht⟩
    · obtain ⟨t, ht⟩ := prop_of_det hv h'; exact ⟨1, t, by simpa using ht⟩
  fin_cases i <;> fin_cases j <;> simpa using key _ (by simp)

macro "mb2" : tactic => `(tactic| (
  refine mb2_of_det _ _ _ ?_ ?_
  · first | (simp; done) | (simp; ring_nf; done) | (simp <;> ring_nf <;> simp_all <;> grind) | grind
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | (left; simp [mul2_apply, tab2, A19, A20, A23, vecHead, vecTail] <;> grind)
    | (right; simp [mul2_apply, tab2, A19, A20, A23, vecHead, vecTail] <;> grind)))


theorem p8_A19m (a b : ℂ) (h1 : a ^ 2 = -3) (h2 : a * b = 1) :
    IsMultBasis (A19 (-1) (-1)) ![![1, a], ![1, b]] := by
  refine mb2_of_det _ _ _ ?_ ?_
  · simp; intro h; have : (4:ℂ) = 0 := by first | linear_combination a*h - h2 + h1 | linear_combination -a*h - h2 + h1
    norm_num at this
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · left; simp [mul2_apply, tab2, A19, vecHead, vecTail]; linear_combination a * h1
    · right; simp [mul2_apply, tab2, A19, vecHead, vecTail]; linear_combination b * h1 + (b - a) * h2
    · right; simp [mul2_apply, tab2, A19, vecHead, vecTail]; linear_combination b * h1 + (b - a) * h2
    · left; simp [mul2_apply, tab2, A19, vecHead, vecTail]; linear_combination b * h1 + (b - a) * h2

theorem p8_A23w (ω : ℂ) (h : ω ^ 2 + ω + 1 = 0) :
    IsMultBasis (A23 0 0) ![![1, ω], ![1, -ω]] := by
  have h0 : ω ≠ 0 := by rintro rfl; simp at h
  refine mb2_of_det _ _ _ (by simp; intro h'; apply h0; first | linear_combination -h'/2 | linear_combination h'/2) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · left; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination (ω - 1) * h
  · right; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination (ω - 1) * h
  · right; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination (ω - 1) * h
  · left; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination (ω - 1) * h

theorem p8_A23w2 (ω : ℂ) (h : ω ^ 2 + ω + 1 = 0) :
    IsMultBasis (A23 0 0) ![![1, ω ^ 2], ![1, -ω ^ 2]] := by
  have h0 : ω ≠ 0 := by rintro rfl; simp at h
  have hd : (![![1, ω ^ 2], ![1, -ω ^ 2]] : Fin 2 → Fin 2 → ℂ) 0 0 * ![![1, ω ^ 2], ![1, -ω ^ 2]] 1 1 - ![![1, ω ^ 2], ![1, -ω ^ 2]] 0 1 * ![![1, ω ^ 2], ![1, -ω ^ 2]] 1 0 ≠ 0 := by
    simp; intro h'; apply h0
    have h2 : ω ^ 2 = 0 := by linear_combination -h' / 2
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp h2
  refine mb2_of_det _ _ _ hd ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · left; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination (ω - 1) * (ω ^ 3 + 1) * h
  · right; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination (ω - 1) * (ω ^ 3 + 1) * h
  · right; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination (ω - 1) * (ω ^ 3 + 1) * h
  · left; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination (ω - 1) * (ω ^ 3 + 1) * h

theorem p8_A20psi1 (ψ d : ℂ) (hd : d * (2 * ψ - 1) = -1) :
    IsMultBasis (A20 ψ ψ) ![![1, 0], ![1, d]] := by
  have h0 : d ≠ 0 := by rintro rfl; simp at hd
  refine mb2_of_det _ _ _ (by simp; exact h0) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · left; simp [mul2_apply, tab2, A20, vecHead, vecTail]
  · left; simp [mul2_apply, tab2, A20, vecHead, vecTail]
  · left; simp [mul2_apply, tab2, A20, vecHead, vecTail]
  · right; simp [mul2_apply, tab2, A20, vecHead, vecTail]; linear_combination d * hd

theorem p8_A20psi2 (ψ : ℂ) (h : ψ ^ 2 = ψ + 1) :
    IsMultBasis (A20 ψ ψ) ![![1, 1 - ψ], ![1, ψ - 2]] := by
  refine mb2_of_det _ _ _ ?_ ?_
  · simp; intro h'; have : ψ = 3/2 := by linear_combination h'/2
    subst this; norm_num at h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · right; simp [mul2_apply, tab2, A20, vecHead, vecTail]; linear_combination (3 - 2 * ψ) * h
  · right; simp [mul2_apply, tab2, A20, vecHead, vecTail]; ring
  · right; simp [mul2_apply, tab2, A20, vecHead, vecTail]; ring
  · left; simp [mul2_apply, tab2, A20, vecHead, vecTail]; linear_combination (3 - 2 * ψ) * h

theorem p8_A23z (ζ φ : ℂ) (hz : ζ ^ 3 = 1) (hf : φ ^ 2 + φ - 1 = 0) :
    IsMultBasis (A23 ζ ζ) ![![1, -ζ], ![1, φ * ζ]] := by
  have hz0 : ζ ≠ 0 := by rintro rfl; simp at hz
  have hf1 : φ + 1 ≠ 0 := by intro h'; have : φ = -1 := by linear_combination h'
                             subst this; norm_num at hf
  refine mb2_of_det _ _ _ ?_ ?_
  · have : φ * ζ + ζ ≠ 0 := by rw [show φ * ζ + ζ = ζ * (φ + 1) by ring]; exact mul_ne_zero hz0 hf1
    simpa using this
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · left; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination hz
  · left; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination hz
  · left; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination hz
  · right; simp [mul2_apply, tab2, A23, vecHead, vecTail]; linear_combination hz + ζ ^ 3 * (φ + 1) * hf

theorem prop_8a.proved : prop_8a.Claim := by
  refine ⟨⟨by mb2, by mb2, by mb2⟩, fun s hs => ⟨by mb2, ?_, ?_⟩,
    ⟨by mb2, by mb2, by mb2⟩, ⟨by mb2, by mb2, by mb2⟩,
    fun ω hω => ⟨by mb2, p8_A23w ω hω, p8_A23w2 ω hω⟩, fun ψ hψ => ⟨?_, p8_A20psi2 ψ hψ⟩,
    fun ζ φ hζ hφ => p8_A23z ζ φ hζ hφ⟩
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    refine p8_A19m _ _ ?_ ?_
    · rw [mul_pow, Complex.I_sq, hs]; ring
    · field_simp; rw [Complex.I_sq]; ring
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    refine p8_A19m _ _ ?_ ?_
    · rw [neg_sq, mul_pow, Complex.I_sq, hs]; ring
    · field_simp; rw [Complex.I_sq]; ring
  · have h2 : 2 * ψ - 1 ≠ 0 := by
      intro h; have : ψ = 1 / 2 := by linear_combination h / 2
      subst this; norm_num at hψ
    refine p8_A20psi1 ψ _ ?_
    field_simp

end MBLean
