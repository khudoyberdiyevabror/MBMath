import MBLean.T27
/-! # Proposition 33: parameter count for `N(n)`. -/
set_option linter.all false
namespace MBLean
open MvPolynomial

/-- A binary algebra as an algebra of type `(2)`. -/
def toT {n : ℕ} (c : SC n) : SCT n 1 (fun _ => 2) := fun _ a k => c (a 0) (a 1) k
def fromT {n : ℕ} (d : SCT n 1 (fun _ => 2)) : SC n := fun i j k => d 0 ![i, j] k

theorem mulm2 {n : ℕ} (e : SCm n 2) (u : Fin 2 → Fin n → ℂ) :
    mulm e u = mul (fun i j k => e ![i, j] k) (u 0) (u 1) := by
  funext k
  rw [mulm_apply_eq, sum_fin2fun]
  simp [mul, Fin.prod_univ_two]

theorem mul_toT {n : ℕ} (c : SC n) (u : Fin 2 → Fin n → ℂ) : mulm (toT c 0) u = mul c (u 0) (u 1) := by
  rw [mulm2]; rfl

theorem mul_fromT {n : ℕ} (d : SCT n 1 (fun _ => 2)) (x y : Fin n → ℂ) :
    mul (fromT d) x y = mulm (d 0) ![x, y] := by
  rw [mulm2]; rfl

theorem embMB_of_T {n N : ℕ} (c : SC n) (d : SCT N 1 (fun _ => 2)) (hd : HasMultBasisT d)
    (he : EmbedsT (toT c) d) : EmbMB c N := by
  obtain ⟨b, hli, hb⟩ := hd
  obtain ⟨φ, hφ, hhom⟩ := he
  refine ⟨fromT d, ⟨b, hli, fun i j => ?_⟩, φ, hφ, fun x y => ?_⟩
  · obtain ⟨k, t, h⟩ := hb 0 ![i, j]
    refine ⟨k, t, ?_⟩
    rw [mul_fromT, ← h]
    congr 1; funext r; fin_cases r <;> rfl
  · have := hhom 0 ![x, y]
    rw [mul_toT] at this
    rw [mul_fromT]
    simpa using this.trans (by congr 1; funext r; fin_cases r <;> rfl)

theorem embMB_sq {n : ℕ} (c : SC n) : EmbMB c (n ^ 2) := by
  obtain ⟨d, hd, he⟩ := thm_17.proved n 1 (fun _ => 2) (fun _ => le_rfl) (toT c)
  exact embMB_of_T c d hd he

theorem Nn_le (n : ℕ) : Nn n ≤ n ^ 2 := Nat.sInf_le fun c => embMB_sq c

theorem Nn_mem (n : ℕ) (c : SC n) : EmbMB c (Nn n) :=
  Nat.sInf_mem (s := {N | ∀ c : SC n, EmbMB c N}) ⟨n ^ 2, fun c => embMB_sq c⟩ c

/-- The product as a bilinear map. -/
def mulL {N : ℕ} (d : SC N) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
  LinearMap.mk₂ ℂ (mul d)
    (fun x x' y => by funext k; simp [mul, add_mul, Finset.sum_add_distrib])
    (fun a x y => by funext k; simp [mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun x y y' => by funext k; simp [mul, mul_add, add_mul, Finset.sum_add_distrib])
    (fun a x y => by funext k; simp [mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem mul_sum_sum {N : ℕ} (d : SC N) {ι : Type*} [Fintype ι] (α β : ι → ℂ) (b : ι → Fin N → ℂ) :
    mul d (∑ a, α a • b a) (∑ a, β a • b a) = ∑ a, ∑ a', (α a * β a') • mul d (b a) (b a') := by
  show mulL d (∑ a, α a • b a) (∑ a, β a • b a) = ∑ a, ∑ a', (α a * β a') • mulL d (b a) (b a')
  rw [map_sum (mulL d), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [map_smul, smul_smul]

/-- The data of an embedding into an algebra with a multiplicative basis, in coordinates. -/
theorem emb_data {n N : ℕ} (c : SC n) (h : EmbMB c N) :
    ∃ (σ : Fin N → Fin N → Fin N) (lam : Fin N → Fin N → ℂ) (Φ : Fin N → Fin n → ℂ),
      (∀ x y r, ∑ j, Φ r j * mul c x y j =
        ∑ a, ∑ a', if σ a a' = r then lam a a' * ((∑ j, Φ a j * x j) * (∑ j, Φ a' j * y j)) else 0) ∧
      (∀ x : Fin n → ℂ, (∀ r, ∑ j, Φ r j * x j = 0) → x = 0) ∧
      (∀ a, (∀ j, Φ a j = 0) ∨ ∃ j0, Φ a j0 = 1) := by
  classical
  obtain ⟨d, ⟨b, hli, hb⟩, φ0, hφ, hhom⟩ := h
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · refine ⟨fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
      fun _ _ r => isEmptyElim r, fun x _ => hφ (Subsingleton.elim _ _), fun a => isEmptyElim a⟩
  choose σ t hσ using hb
  let Bs := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hBs : ∀ a, Bs a = b a := fun a => by simp [Bs]
  let Ψ : Fin N → Fin n → ℂ := fun a j => Bs.repr (φ0 (Pi.single j 1)) a
  have hΨ : ∀ x a, Bs.repr (φ0 x) a = ∑ j, Ψ a j * x j := by
    intro x a
    have hx : x = ∑ j, x j • (Pi.single j 1 : Fin n → ℂ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, Ψ, mul_comm]
  let s : Fin N → ℂ := fun a => if h : ∃ j, Ψ a j ≠ 0 then Ψ a h.choose else 1
  have hs : ∀ a, s a ≠ 0 := fun a => by
    by_cases h : ∃ j, Ψ a j ≠ 0
    · simp only [s, dif_pos h]; exact h.choose_spec
    · simp only [s, dif_neg h]; exact one_ne_zero
  have hdiv : ∀ a (x : Fin n → ℂ), ∑ j, Ψ a j / s a * x j = (∑ j, Ψ a j * x j) / s a := by
    intro a x; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨σ, fun a a' => t a a' * s a * s a' / s (σ a a'), fun a j => Ψ a j / s a, ?_, ?_, ?_⟩
  · intro x y r
    have hcoord : ∀ z, φ0 z = ∑ a, Bs.repr (φ0 z) a • b a := fun z => by
      conv_lhs => rw [← Bs.sum_repr (φ0 z)]
      simp [hBs]
    have h1 : ∀ α β : Fin N → ℂ, Bs.repr (mul d (∑ a, α a • b a) (∑ a, β a • b a)) r =
        ∑ a, ∑ a', if σ a a' = r then α a * β a' * t a a' else 0 := by
      intro α β
      rw [mul_sum_sum]
      simp only [hσ, smul_smul]
      simp only [← hBs, map_sum, map_smul, Module.Basis.repr_self,
        Finset.sum_apply', Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      split_ifs with h1 h2 h2 <;> first | (exfalso; exact h2 h1.symm) | (exfalso; exact h1 h2.symm) | simp
    rw [hdiv, ← hΨ, hhom]
    conv_lhs => rw [hcoord x, hcoord y]
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a' _ => ?_
    split_ifs with hr
    · beta_reduce
      rw [hdiv, hdiv, ← hΨ, ← hΨ, hr]
      have hsa := hs a; have hsa' := hs a'; have hsr := hs r
      field_simp
    · simp
  · intro x hx
    apply hφ
    rw [map_zero]
    apply Bs.repr.injective
    ext a
    have := hx a
    rw [map_zero, Finsupp.zero_apply, hΨ]
    rw [hdiv, div_eq_zero_iff] at this
    exact this.resolve_right (hs a)
  · intro a
    by_cases h : ∃ j, Ψ a j ≠ 0
    · right
      refine ⟨h.choose, ?_⟩
      simp only [s, dif_pos h]
      exact div_self h.choose_spec
    · left
      push Not at h
      intro j; simp [h j]

theorem rows_minor {n N : ℕ} (Φ : Fin N → Fin n → ℂ)
    (h : ∀ x : Fin n → ℂ, (∀ r, ∑ j, Φ r j * x j = 0) → x = 0) :
    ∃ ρ : Fin n → Fin N, (Matrix.of fun i j => Φ (ρ i) j).det ≠ 0 := by
  classical
  have hexp : ∀ w : Fin n → ℂ, w = ∑ j, w j • (Pi.single j 1 : Fin n → ℂ) := fun w => by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have hspan : Submodule.span ℂ (Set.range Φ) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    apply hf0
    have hx : (fun j => f (Pi.single j 1)) = 0 := by
      apply h
      intro r
      have h0 : f (Φ r) = 0 := by
        have hmem : f (Φ r) ∈ (Submodule.span ℂ (Set.range Φ)).map f :=
          ⟨Φ r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩
        rw [hf] at hmem; simpa using hmem
      rw [← h0]
      conv_rhs => rw [hexp (Φ r)]
      simp [map_sum, map_smul]
    ext w
    simpa using congrFun hx w
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ Φ
  rw [hspan] at hsp
  haveI : Finite κ := Finite.of_injective a ha
  haveI := Fintype.ofFinite κ
  let B := Module.Basis.mk hli (by rw [hsp])
  have hcard : Fintype.card κ = n := by
    have := Module.finrank_eq_card_basis B; simpa using this.symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hli' : LinearIndependent ℂ (fun i => Φ (a (e.symm i))) := hli.comp e.symm e.symm.injective
  have : IsUnit (Matrix.of fun i j => Φ (a (e.symm i)) j) := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]; exact hli'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero

theorem det_map_evalG {σ : Type*} {m : ℕ} (p : σ → ℂ) (G : Matrix (Fin m) (Fin m) (MvPolynomial σ ℂ)) :
    MvPolynomial.eval p G.det = (G.map (MvPolynomial.eval p)).det := by
  rw [RingHom.map_det]; rfl

theorem adj_map_evalG {σ : Type*} {m : ℕ} (p : σ → ℂ) (G : Matrix (Fin m) (Fin m) (MvPolynomial σ ℂ))
    (i j : Fin m) : MvPolynomial.eval p (G.adjugate i j) = (G.map (MvPolynomial.eval p)).adjugate i j := by
  have := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval p) G) i) j
  simpa [RingHom.mapMatrix_apply] using this

section P33
variable (n' N : ℕ)
abbrev Par33 := (Fin N × Fin N) ⊕ (Fin N × Fin n')
abbrev Ch33 := (Fin N → Fin N → Fin N) × (Fin N → Option (Fin (n' + 1))) × (Fin (n' + 1) → Fin N)

noncomputable def PhiP (pv : Fin N → Option (Fin (n' + 1))) (a : Fin N) (j : Fin (n' + 1)) :
    MvPolynomial (Par33 n' N) ℂ :=
  match pv a with
  | none => 0
  | some j0 => (if j = j0 then 1 else 0) +
      ∑ i : Fin n', if j0.succAbove i = j then X (Sum.inr (a, i)) else 0

noncomputable def FP (J : Ch33 n' N) : Matrix (Fin (n' + 1)) (Fin (n' + 1)) (MvPolynomial (Par33 n' N) ℂ) :=
  Matrix.of fun i j => PhiP n' N J.2.1 (J.2.2 i) j

noncomputable def PP (J : Ch33 n' N) (r : Fin N) (j l : Fin (n' + 1)) : MvPolynomial (Par33 n' N) ℂ :=
  ∑ a, ∑ a', if J.1 a a' = r then X (Sum.inl (a, a')) * (PhiP n' N J.2.1 a j * PhiP n' N J.2.1 a' l) else 0

noncomputable def Num33 (J : Ch33 n' N) (q : Fin (n' + 1) × Fin (n' + 1) × Fin (n' + 1)) :
    MvPolynomial (Par33 n' N) ℂ :=
  ∑ i, (FP n' N J).adjugate q.2.2 i * PP n' N J (J.2.2 i) q.1 q.2.1

noncomputable def Den33 (J : Ch33 n' N) : MvPolynomial (Par33 n' N) ℂ := (FP n' N J).det

open Matrix in
theorem charts33 (hN : ∀ c : SC (n' + 1), EmbMB c N) :
    ∀ x ∈ (Set.univ : Set (Fin (n' + 1) × Fin (n' + 1) × Fin (n' + 1) → ℂ)), ∃ (J : Ch33 n' N)
      (p : Par33 n' N → ℂ), eval p (Den33 n' N J) ≠ 0 ∧
        x = fun q => eval p (Num33 n' N J q) / eval p (Den33 n' N J) := by
  classical
  intro x _
  let c : SC (n' + 1) := fun i j k => x (i, j, k)
  obtain ⟨σ, lam, Φ, hrel, hinj, hnorm⟩ := emb_data c (hN c)
  obtain ⟨ρ, hρ⟩ := rows_minor Φ hinj
  let pv : Fin N → Option (Fin (n' + 1)) := fun a => if h : ∃ j0, Φ a j0 = 1 then some h.choose else none
  let p : Par33 n' N → ℂ := Sum.elim (fun q => lam q.1 q.2)
    (fun q => match pv q.1 with | none => 0 | some j0 => Φ q.1 (j0.succAbove q.2))
  have hPhi : ∀ a j, eval p (PhiP n' N pv a j) = Φ a j := by
    intro a j
    by_cases h : ∃ j0, Φ a j0 = 1
    · have hpa : pv a = some h.choose := by simp only [pv, dif_pos h]
      have h1 := h.choose_spec
      set j0 := h.choose
      have hp : ∀ i, p (Sum.inr (a, i)) = Φ a (j0.succAbove i) := fun i => by
        simp only [p, Sum.elim_inr, hpa]
      simp only [PhiP, hpa, map_add, map_sum]
      by_cases hj : j = j0
      · subst hj
        rw [Finset.sum_eq_zero (fun i _ => by simp [Fin.succAbove_ne])]
        simp [h1]
      · obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hj
        rw [Finset.sum_eq_single i0]
        · simp [hj, hi0, hp]
        · intro i _ hi
          have : j0.succAbove i ≠ j := fun e => hi (Fin.succAbove_right_injective (e.trans hi0.symm))
          simp [this]
        · simp
    · have hpa : pv a = none := by simp only [pv, dif_neg h]
      have hz : ∀ j, Φ a j = 0 := by
        rcases hnorm a with hz | hz
        · exact hz
        · exact absurd hz h
      simp [PhiP, hpa, hz j]
  let F : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℂ := Matrix.of fun i j => Φ (ρ i) j
  have hFP : (FP n' N (σ, pv, ρ)).map (eval p) = F := by
    ext i j; simp [FP, F, hPhi]
  have hden : eval p (Den33 n' N (σ, pv, ρ)) = F.det := by
    rw [Den33, det_map_evalG, hFP]
  refine ⟨(σ, pv, ρ), p, by rw [hden]; exact hρ, ?_⟩
  funext ⟨j, l, k⟩
  rw [hden]
  simp only [Num33, map_sum, map_mul, adj_map_evalG, hFP]
  -- the product of basis vectors
  let P : Fin (n' + 1) → ℂ := fun i =>
    ∑ a, ∑ a', if σ a a' = ρ i then lam a a' * (Φ a j * Φ a' l) else 0
  have hPP : ∀ i, eval p (PP n' N (σ, pv, ρ) (ρ i) j l) = P i := by
    intro i
    simp only [PP, map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    split_ifs <;> simp [hPhi, p]
  simp only [hPP]
  let w : Fin (n' + 1) → ℂ := fun k => c j l k
  have hw : F *ᵥ w = P := by
    funext i
    have := hrel (Pi.single j 1) (Pi.single l 1) (ρ i)
    rw [mul_single] at this
    simp only [Matrix.mulVec, dotProduct, F, Matrix.of_apply, w, P]
    rw [this]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    simp [Pi.single_apply]
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.mpr hρ
  have hw' : w = F⁻¹ *ᵥ P := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hFu, Matrix.one_mulVec]
  have hinv : F⁻¹ = F.det⁻¹ • F.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have := congrFun hw' k
  simp only [w, hinv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
  show c j l k = _
  rw [this, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]; ring
end P33

theorem zdim_univ_ge {ι : Type*} [Fintype ι] : (Fintype.card ι : ℕ∞) ≤ zdim (Set.univ : Set (ι → ℂ)) := by
  let e := Fintype.equivFin ι
  refine zdim_ge_of_dense (fun a => X (e.symm a)) 1 one_ne_zero fun y _ => ⟨y ∘ e, trivial, fun a => ?_⟩
  simp

theorem Nn_cube (n : ℕ) (hn : 1 ≤ n) : n ^ 3 ≤ Nn n ^ 2 + (n - 1) * Nn n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set N := Nn (n' + 1)
  have hz := zdim_le_of_charts' (Num33 n' N) (Den33 n' N) (charts33 n' N (Nn_mem _))
  have hge := zdim_univ_ge (ι := Fin (n' + 1) × Fin (n' + 1) × Fin (n' + 1))
  have h := hge.trans hz
  have hc : Fintype.card (Par33 n' N) = N * N + N * n' := by simp [Par33, Fintype.card_sum]
  rw [hc] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have h' : (n' + 1) * ((n' + 1) * (n' + 1)) ≤ N * N + N * n' := by exact_mod_cast h
  simp only [Nat.add_sub_cancel]
  nlinarith [h']

theorem real_bound (n N : ℕ) (hn : 1 ≤ n) (h : n ^ 3 ≤ N ^ 2 + (n - 1) * N) :
    (n : ℝ) ^ ((3 : ℝ) / 2) - ((n : ℝ) - 1) / 2 ≤ N := by
  have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  have hR : (n : ℝ) ^ 3 ≤ (N : ℝ) ^ 2 + ((n : ℝ) - 1) * N := by
    rw [← hn']; exact_mod_cast h
  have hx : 0 ≤ (N : ℝ) + ((n : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have ha : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsq : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (N : ℝ) + ((n : ℝ) - 1) / 2 := by
    rw [← pow_le_pow_iff_left₀ ha hx (by norm_num : (2 : ℕ) ≠ 0), hsq]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  linarith

theorem prop33_core (n : ℕ) (hn : 1 ≤ n) :
    n ^ 3 ≤ Nn n ^ 2 + (n - 1) * Nn n ∧
      (n : ℝ) ^ ((3 : ℝ) / 2) - ((n : ℝ) - 1) / 2 ≤ Nn n ∧ Nn n ≤ n ^ 2 :=
  ⟨Nn_cube n hn, real_bound n _ hn (Nn_cube n hn), Nn_le n⟩
end MBLean
