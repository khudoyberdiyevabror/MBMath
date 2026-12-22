import MBLean.T7
/-! Corollary 26. -/
set_option linter.all false
namespace MBLean
open Function

/-- The forms `x*, y*, x* + y*`. -/
noncomputable def Φs : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ) :=
  let p : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ) := fun i => LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i
  ![p 0, p 1, p 0 + p 1]

theorem critL_of_embed (c : SC 2) (K : Fin 3 → Fin 3 → Fin 3) (L : Fin 3 → Fin 3 → ℂ)
    (M : Matrix (Fin 3) (Fin 2) ℂ)
    (h : ∀ x y, M.mulVec (mul c x y) = mul (tabT K L) (M.mulVec x) (M.mulVec y)) :
    CritL c (fun l => (LinearMap.proj l).comp M.mulVecLin) K := by
  intro l
  refine ⟨L, fun u v => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply, h, mul, tabT]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hk : K i j = l
  · subst hk; simp; ring
  · simp [hk, Ne.symm hk]

theorem MB_rows : (fun l => (LinearMap.proj l).comp (MB.mulVecLin)) = Φs := by
  funext l; refine LinearMap.ext fun w => ?_
  fin_cases l <;> simp [MB, Φs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem critL_BE (d : SC 2) (h : hypB d ∨ hypC d ∨ hypD d ∨ hypE d) : ∃ κ, CritL d Φs κ := by
  rcases h with h | h | h | h
  · exact ⟨_, MB_rows ▸ critL_of_embed d _ _ MB (lem24B d h).2.2⟩
  · exact ⟨_, MB_rows ▸ critL_of_embed d _ _ MB (lem24C d h).2.2⟩
  · exact ⟨_, MB_rows ▸ critL_of_embed d _ _ MB (lem24D d h).2.2⟩
  · exact ⟨_, MB_rows ▸ critL_of_embed d _ _ MB (lem24E d h).2.2⟩

@[simp] theorem Φs0 (w : Fin 2 → ℂ) : Φs 0 w = w 0 := rfl
@[simp] theorem Φs1 (w : Fin 2 → ℂ) : Φs 1 w = w 1 := rfl
@[simp] theorem Φs2 (w : Fin 2 → ℂ) : Φs 2 w = w 0 + w 1 := rfl

def κA : Fin 3 → Fin 3 → Fin 3 := ![![0, 0, 2], ![2, 1, 0], ![0, 2, 2]]

theorem critL_A (d : SC 2) (h : hypA d) : CritL d Φs κA := by
  obtain ⟨h1, h2, h3⟩ := h
  set lam := d 0 0 0; set al := d 0 1 0; set ga := d 1 0 0; set ep := d 1 1 0; set et := d 1 1 1
  intro l
  refine ⟨![![lam - ga + ep, al, al - ep - et], ![ga - (ep + et - al + lam), et, ep],
    ![ga - ep, al - lam, ep + et - al + lam]], fun u v => ?_⟩
  fin_cases l <;> simp [Fin.sum_univ_three, κA, mul_e, h1, h2, h3] <;> ring

def κF : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 0], ![1, 2, 2], ![2, 0, 2]]

theorem critL_F (d : SC 2) (h : hypF d) : CritL d Φs κF := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  intro l
  refine ⟨![![d 0 1 1 + d 1 0 1 + d 1 1 0, d 0 1 1, -d 1 1 0],
    ![d 1 0 1, d 1 1 0, -d 0 1 1], ![d 1 0 1, d 1 1 0, d 0 1 1]], fun u v => ?_⟩
  fin_cases l <;> simp [Fin.sum_univ_three, κF, mul_e, h1, h2, h3, h4, ← h5] <;> ring

theorem critL_op {c : SC 2} {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} {κ : Fin 3 → Fin 3 → Fin 3}
    (h : CritL (op c) Φ κ) : CritL c Φ (fun i j => κ j i) := by
  intro l
  obtain ⟨lam, hlam⟩ := h l
  refine ⟨fun i j => lam j i, fun u v => ?_⟩
  have := hlam v u
  rw [mul_op] at this
  rw [this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem critL_basis {c d : SC 2} {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : InBasis c d P)
    {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} {κ : Fin 3 → Fin 3 → Fin 3} (h : CritL d Φ κ) :
    CritL c (fun l => (Φ l).comp (P⁻¹).mulVecLin) κ := by
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hP.1
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP.1
  have key : ∀ x y, (P⁻¹).mulVec (mul c x y) = mul d ((P⁻¹).mulVec x) ((P⁻¹).mulVec y) := by
    intro x y
    have := hP.2 ((P⁻¹).mulVec x) ((P⁻¹).mulVec y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, Matrix.one_mulVec] at this
    rw [← this, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  intro l
  obtain ⟨lam, hlam⟩ := h l
  exact ⟨lam, fun u v => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, key, hlam]⟩

/-- Every two-dimensional algebra satisfies the criterion with forms `Φs ∘ Q`, `Q` invertible. -/
theorem critL_all (c : SC 2) : ∃ (Q : Matrix (Fin 2) (Fin 2) ℂ) (κ : Fin 3 → Fin 3 → Fin 3),
    IsUnit Q.det ∧ CritL c (fun l => (Φs l).comp Q.mulVecLin) κ := by
  have hd : ∀ d : SC 2, hyp6 d → ∃ κ, CritL d Φs κ := by
    intro d hd
    rcases hd with (h | h) | h
    · exact ⟨κA, critL_A d h⟩
    · exact critL_BE d h
    · exact ⟨κF, critL_F d h⟩
  obtain ⟨P, d, ⟨hP, h6⟩ | ⟨hP, h6⟩⟩ := goal25_all c
  · obtain ⟨κ, hκ⟩ := hd d h6
    exact ⟨P⁻¹, κ, by rw [Matrix.det_nonsing_inv]; exact hP.1.ringInverse, critL_basis hP hκ⟩
  · obtain ⟨κ, hκ⟩ := hd d h6
    exact ⟨P⁻¹, _, by rw [Matrix.det_nonsing_inv]; exact hP.1.ringInverse, critL_op (critL_basis hP hκ)⟩

theorem sum_fin2 {α : Type*} [AddCommMonoid α] {n : ℕ} (f : (Fin 2 → Fin n) → α) :
    ∑ i, f i = ∑ a, ∑ b, f ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => Fin n).symm.sum_comp f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg f ?_
  funext r; fin_cases r <;> rfl

theorem mulm_bin (c : SC 2) (u : Fin 2 → Fin 2 → ℂ) :
    mulm (fun i k => c (i 0) (i 1) k) u = mul c (u 0) (u 1) := by
  funext k
  rw [mulm_apply_eq, sum_fin2]
  simp [mul, Fin.prod_univ_two]

theorem crit_of_critL {c : SC 2} {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} {κ : Fin 3 → Fin 3 → Fin 3}
    (h : CritL c Φ κ) : Crit (m := 2) (fun i k => c (i 0) (i 1) k) Φ (fun i => κ (i 0) (i 1)) := by
  intro l
  obtain ⟨lam, hlam⟩ := h l
  refine ⟨fun i => lam (i 0) (i 1), fun u => ?_⟩
  rw [mulm_bin, hlam, sum_fin2]
  simp [tens, Fin.prod_univ_two]

theorem cor_26.proved : cor_26.Claim := by
  intro c
  obtain ⟨Q, κ, hQ, hc⟩ := critL_all c
  set Φ' : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ) := fun l => (Φs l).comp Q.mulVecLin with hΦ'
  have hinv : ∀ w, Q.mulVec ((Q⁻¹).mulVec w) = w := by
    intro w; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]
  have hl : ∀ w, (Q⁻¹).mulVec (Q.mulVec w) = w := by
    intro w; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec]
  have hev : ∀ l w, Φ' l ((Q⁻¹).mulVec w) = Φs l w := by
    intro l w; simp only [hΦ', LinearMap.comp_apply, Matrix.mulVecLin_apply, hinv]
  have hΦ : ![Φ' 0, Φ' 1, Φ' 0 + Φ' 1] = Φ' := by
    funext l; fin_cases l
    · rfl
    · rfl
    · refine LinearMap.ext fun w => ?_
      simp [hΦ']
  have hpair : ∀ i j, i ≠ j → LinearIndependent ℂ ![Φ' i, Φ' j] := by
    intro i j hij; rw [LinearIndependent.pair_iff]; intro s t hst
    have e0 := LinearMap.congr_fun hst ((Q⁻¹).mulVec ![1, 0])
    have e1 := LinearMap.congr_fun hst ((Q⁻¹).mulVec ![0, 1])
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hev, smul_eq_mul,
      LinearMap.zero_apply] at e0 e1
    fin_cases i <;> fin_cases j <;> simp at hij e0 e1 ⊢ <;> simp_all
  refine ⟨⟨![Φ' 0, Φ' 1], hpair 0 1 (by decide), fun i => κ (i 0) (i 1), ?_⟩, ?_⟩
  · show Crit (m := 2) _ ![Φ' 0, Φ' 1, Φ' 0 + Φ' 1] _
    rw [hΦ]; exact crit_of_critL hc
  · choose lam hlam using hc
    refine ⟨tabT κ (fun a b => lam (κ a b) a b), LinearMap.pi Φ', tabT_std _ _, ?_, ?_, ?_⟩
    · intro x y hxy
      have hQxy : Q.mulVec x = Q.mulVec y := by
        funext k
        have h0 := congrFun hxy 0; have h1 := congrFun hxy 1
        simp only [LinearMap.pi_apply, hΦ', LinearMap.comp_apply, Matrix.mulVecLin_apply, Φs0,
          Φs1] at h0 h1
        fin_cases k
        · exact h0
        · exact h1
      rw [← hl x, ← hl y, hQxy]
    · intro x y; funext l
      simp only [LinearMap.pi_apply]
      rw [hlam l x y]
      simp only [mul, tabT]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hk : κ a b = l
      · subst hk; simp; ring
      · simp [hk, Ne.symm hk]
    · intro i j hij
      simp only [LinearMap.proj_pi]; exact hpair i j hij
end MBLean
