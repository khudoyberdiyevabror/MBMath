import MBLean.S3
import MBLean.Tools

/-! Examples 11, 46 and 47. -/

set_option linter.all false
namespace MBLean
open Matrix Function

theorem noJordan_zero {N : ℕ} (f : V N → V N) (hf : ∀ y, f y = 0) : NoJordan f := by
  intro l hl v h
  funext k
  have e := congrFun h k
  simp only [hf, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at e ⊢
  have : l ^ 2 * v k = 0 := by linear_combination e
  rw [(mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hl)]; ring

/-- The proper subspace `{x | x 0 = 0}`. -/
def U0 (N : ℕ) [NeZero N] : Submodule ℂ (V N) := LinearMap.ker (LinearMap.proj 0)

theorem mem_U0 {N : ℕ} [NeZero N] (x : V N) : x ∈ U0 N ↔ x 0 = 0 := by simp [U0]

theorem U0_ne_top (N : ℕ) [NeZero N] : U0 N ≠ ⊤ := by
  intro h
  have : (Pi.single 0 1 : V N) ∈ U0 N := by rw [h]; trivial
  simp [mem_U0] at this

/-! ### Example 11 -/

theorem C11_mul (x y : V 3) : mul C11 x y = ![x 0 * y 0 + x 2 * y 2, x 0 * y 0 + x 0 * y 1, 0] := by
  funext k; fin_cases k <;> simp [mul, Fin.sum_univ_three, C11, vecHead, vecTail] <;> ring

theorem C11_quasi : HasQuasiMultBasis C11 := by
  let V' : Submodule ℂ (V 3) := LinearMap.ker (LinearMap.proj 2)
  let W : Submodule ℂ (V 3) := Submodule.span ℂ {Pi.single 2 1}
  have hV : ∀ v, v ∈ V' ↔ v 2 = 0 := fun v => by simp [V']
  have hW : ∀ w, w ∈ W ↔ ∃ t : ℂ, t • (Pi.single 2 1 : V 3) = w := fun w => by
    simp [W, Submodule.mem_span_singleton]
  refine ⟨V', W, 1, fun _ => Pi.single 2 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf, hV, hW] at hx
      obtain ⟨h2, t, rfl⟩ := hx
      simp at h2; simp [h2]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨x - x 2 • Pi.single 2 1, by rw [hV]; simp, x 2 • Pi.single 2 1, (hW _).mpr ⟨x 2, rfl⟩, by abel⟩
  · intro h
    have : (Pi.single 2 1 : V 3) ∈ W := Submodule.subset_span rfl
    rw [h, Submodule.mem_bot] at this
    simpa using congrFun this 2
  · rw [linearIndependent_unique_iff]; simp
  · simp [W, Set.range_const]
  · intro i j; right; rw [hV, C11_mul]; simp
  · intro i
    refine ⟨⟨0, fun v hv => ⟨0, ?_⟩⟩, ⟨0, fun v hv => ⟨0, ?_⟩⟩⟩ <;>
    · rw [hV] at hv; rw [C11_mul]; funext k; fin_cases k <;> simp [hv]
  · right; intro v _ w _; rw [hV, C11_mul]; simp

theorem C11_SA : SA2 C11 ⊆ U0 3 := by
  intro x hx
  rw [SetLike.mem_coe, mem_U0]
  by_contra h0
  have := hx.1 (x 0) h0 (Pi.single 0 1) (by
    simp only [C11_mul]; funext k; fin_cases k <;> simp [vecHead, vecTail] <;> ring)
  have h1 := congrFun this 1
  simp [C11_mul, vecHead, vecTail] at h1
  exact h0 h1

theorem ex_11.proved : ex_11.Claim :=
  ⟨C11_quasi, noMB_of_SA2 C11 (U0 3) (U0_ne_top 3) C11_SA⟩

/-! ### Example 46 -/

theorem KA1_one_mul (x y : V 2) : mul (KA1 1) x y = ![x 0 * y 0, x 0 * y 0 + x 0 * y 1] := by
  funext k; fin_cases k <;> simp [mul2_apply, KA1, tab2, vecHead, vecTail] <;> ring

theorem ex_46.proved : ex_46.Claim := by
  refine ⟨KA1_one_mul, ?_, KA1_noMB 1⟩
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hx
    by_contra h0
    have := hx.1 (x 0) h0 (Pi.single 0 1) (by
      simp only [KA1_one_mul]; funext k; fin_cases k <;> simp [vecHead, vecTail] <;> ring)
    have h1 := congrFun this 1
    simp [KA1_one_mul, vecHead, vecTail] at h1
    exact h0 h1
  · intro h0
    refine ⟨noJordan_zero _ fun y => by rw [KA1_one_mul]; funext k; fin_cases k <;> simp [h0], ?_⟩
    intro l hl v hv
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    simp [KA1_one_mul, h0, vecHead, vecTail] at e0 e1
    have hv0 : v 0 = 0 := e0.resolve_left hl
    have hv1 : v 1 = 0 := by
      have : l ^ 2 * v 1 = 0 := by rw [hv0] at e1; linear_combination e1
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hl)
    funext k; fin_cases k <;> simp [KA1_one_mul, h0, hv0, hv1]

/-! ### Example 47 -/

theorem C47_val (i : Fin 3 → Fin 2) (k : Fin 2) :
    C47 0 i k = ∏ r, (![![1, 0], ![1, 0], ![1, if k = 0 then 0 else 1]] r (i r) : ℂ) := by
  simp only [C47, KA1_one_mul, Fin.prod_univ_three]
  generalize i 0 = a; generalize i 1 = b; generalize i 2 = d
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases k <;> simp

theorem C47_mul (x : Fin 3 → Fin 2 → ℂ) :
    mulm (C47 0) x = ![x 0 0 * x 1 0 * x 2 0, x 0 0 * x 1 0 * (x 2 0 + x 2 1)] := by
  funext k
  simp only [mulm, C47_val, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r j => x r j * ![![1, 0], ![1, 0], ![1, if k = 0 then 0 else 1]] r j)]
  fin_cases k <;> simp [Fin.prod_univ_three, Fin.sum_univ_two]

theorem C47_SA : SA C47 = {x | x 0 = 0} := by
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hx
    by_contra h0
    have := hx 0 (2 : Fin 3) (x 0 ^ 2) (pow_ne_zero _ h0) (Pi.single 0 1) (by
      simp only [Top, C47_mul]; funext k; fin_cases k <;> simp [update_apply, vecHead, vecTail] <;> ring)
    have h1 := congrFun this 1
    simp [Top, C47_mul, update_apply, vecHead, vecTail] at h1
    exact h0 h1
  · intro h0 s r
    refine noJordan_zero _ fun y => ?_
    have hs : s = 0 := Subsingleton.elim _ _
    subst hs
    simp only [Top, C47_mul]
    fin_cases r <;> funext k <;> fin_cases k <;> simp [update_apply, h0]

theorem ex_47.proved : ex_47.Claim := by
  refine ⟨C47_mul, C47_SA, cor_44.proved 2 1 (fun _ => 3) C47 ⟨U0 2, U0_ne_top 2, ?_⟩⟩
  intro x hx
  rw [C47_SA] at hx
  exact (mem_U0 x).mpr hx

end MBLean
