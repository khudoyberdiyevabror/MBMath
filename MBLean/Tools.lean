import MBLean.Basic

/-! Tools: isomorphisms from matrices, degenerations along a polynomial curve, and the algebras
`KA1(α)` without multiplicative basis. -/

namespace MBLean
open Finset Matrix

/-- The linear automorphism given by an invertible matrix. -/
noncomputable def isoOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : M.det ≠ 0) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  @Matrix.toLinearEquiv' _ _ _ _ _ M (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr h))

@[simp] theorem isoOfMat_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : M.det ≠ 0)
    (x : Fin n → ℂ) : isoOfMat M h x = M *ᵥ x := rfl

/-- An isomorphism given by an invertible matrix `M` (columns: images of the basis vectors). -/
theorem iso_of_mat {n : ℕ} {c d : SC n} (M : Matrix (Fin n) (Fin n) ℂ) (h : M.det ≠ 0)
    (hm : ∀ x y, M *ᵥ mul c x y = mul d (M *ᵥ x) (M *ᵥ y)) : Iso c d :=
  ⟨isoOfMat M h, fun x y => by simpa using hm x y⟩

theorem mulVec_two (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) (k : Fin 2) :
    (M *ᵥ x) k = M k 0 * x 0 + M k 1 * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem det_two' (M : Matrix (Fin 2) (Fin 2) ℂ) : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

/-- Evaluating a polynomial substitution. -/
theorem eval_aeval_mv {σ : Type*} (f : σ → Polynomial ℂ) (P : MvPolynomial σ ℂ) (t : ℂ) :
    (MvPolynomial.aeval f P).eval t = MvPolynomial.eval (fun i => (f i).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- If a polynomial curve `t ↦ C(t)` of structure constants lies in `S` for every `t ≠ 0`, then
its value at `t = 0` lies in the Zariski closure of `S`. -/
theorem mem_zarClosure_of_curve {n : ℕ} {S : Set (SC n)} {d : SC n}
    (C : Fin n → Fin n → Fin n → Polynomial ℂ)
    (hS : ∀ t : ℂ, t ≠ 0 → (fun i j k => (C i j k).eval t) ∈ S)
    (h0 : ∀ i j k, (C i j k).eval 0 = d i j k) : d ∈ ZarClosure S := by
  intro P hP
  set q : Polynomial ℂ := MvPolynomial.aeval (fun p => C p.1 p.2.1 p.2.2) P with hqdef
  have hq : ∀ t, q.eval t = MvPolynomial.eval (pt (fun i j k => (C i j k).eval t)) P := by
    intro t; rw [hqdef, eval_aeval_mv]; rfl
  have hinf : {t | q.IsRoot t}.Infinite := by
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    show q.eval t = 0
    rw [hq]; exact hP _ (hS t ht)
  have := Polynomial.eq_zero_of_infinite_isRoot q hinf
  have h := hq 0
  rw [this, Polynomial.eval_zero] at h
  have : (fun i j k => (C i j k).eval 0) = d := by funext i j k; exact h0 i j k
  rw [this] at h; exact h.symm

theorem zarClosure_mono {n : ℕ} {S T : Set (SC n)} (h : S ⊆ T) : ZarClosure S ⊆ ZarClosure T :=
  fun _ hd P hP => hd P (fun c hc => hP c (h hc))

theorem subset_zarClosure {n : ℕ} (S : Set (SC n)) : S ⊆ ZarClosure S :=
  fun c hc _ hP => hP c hc

/-- `KA1(α)` has no multiplicative basis (only the squares of the basis vectors are used). -/
theorem KA1_noMB (α : ℂ) : ¬ HasMultBasis (KA1 α) := by
  rintro ⟨b, hli, hb⟩
  have hd := det_ne_zero_of_li hli
  obtain ⟨k, t, h⟩ := hb 0 0
  obtain ⟨k', t', h'⟩ := hb 1 1
  have e := det_zero_of_prop h
  have e' := det_zero_of_prop h'
  simp only [mul2_apply, KA1, tab2] at e e'
  simp at e e'
  fin_cases k <;> fin_cases k' <;> simp at e e'
  · -- uu ∥ u and vv ∥ u
    have hu : b 0 0 = 0 := by
      have : b 0 0 ^ 3 = 0 := by linear_combination -e
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    apply hd
    have : b 1 0 ^ 2 * b 0 1 = 0 := by rw [hu] at e'; linear_combination e'
    rcases mul_eq_zero.mp this with h1 | h1
    · rw [pow_eq_zero_iff (by norm_num)] at h1; rw [hu, h1]; ring
    · rw [hu, h1]; ring
  · -- uu ∥ u, vv ∥ v
    have hu : b 0 0 = 0 := by
      have : b 0 0 ^ 3 = 0 := by linear_combination -e
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have hv : b 1 0 = 0 := by
      have : b 1 0 ^ 3 = 0 := by linear_combination -e'
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    apply hd; rw [hu, hv]; ring
  · -- uu ∥ v, vv ∥ u
    have key : (b 0 0 * b 1 0) ^ 2 = 0 := by
      linear_combination (-(1:ℂ)/2) * (b 1 0 * e + b 0 0 * e')
    have h0 : b 0 0 * b 1 0 = 0 := pow_eq_zero_iff (by norm_num) |>.mp key
    apply hd
    rcases mul_eq_zero.mp h0 with hu | hv
    · have : b 1 0 ^ 2 * b 0 1 = 0 := by rw [hu] at e'; linear_combination e'
      rcases mul_eq_zero.mp this with h1 | h1
      · rw [pow_eq_zero_iff (by norm_num)] at h1; rw [hu, h1]; ring
      · rw [hu, h1]; ring
    · have : b 0 0 ^ 2 * b 1 1 = 0 := by rw [hv] at e; linear_combination e
      rcases mul_eq_zero.mp this with h1 | h1
      · rw [pow_eq_zero_iff (by norm_num)] at h1; rw [hv, h1]; ring
      · rw [hv, h1]; ring
  · -- uu ∥ v, vv ∥ v
    have hv : b 1 0 = 0 := by
      have : b 1 0 ^ 3 = 0 := by linear_combination -e'
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    apply hd
    have : b 0 0 ^ 2 * b 1 1 = 0 := by rw [hv] at e; linear_combination e
    rcases mul_eq_zero.mp this with h1 | h1
    · rw [pow_eq_zero_iff (by norm_num)] at h1; rw [hv, h1]; ring
    · rw [hv, h1]; ring

end MBLean
