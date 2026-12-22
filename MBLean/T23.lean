import MBLean.T22
/-! # Lemma 28: dimension bounds for the spaces L(Φ, κ). -/
set_option linter.all false
namespace MBLean
open Matrix Module

abbrev BF := Fin 2 → Fin 2 → ℂ

def e2 (a : Fin 2) : Fin 2 → ℂ := Pi.single a 1

theorem dual_eval (f : Module.Dual ℂ (Fin 2 → ℂ)) (x : Fin 2 → ℂ) :
    f x = x 0 * f (e2 0) + x 1 * f (e2 1) := by
  have : x = x 0 • e2 0 + x 1 • e2 1 := by funext i; fin_cases i <;> simp [e2]
  conv_lhs => rw [this]
  simp

theorem dual_ext (f g : Module.Dual ℂ (Fin 2 → ℂ)) (h0 : f (e2 0) = g (e2 0)) (h1 : f (e2 1) = g (e2 1)) :
    f = g := by
  exact LinearMap.ext fun x => by rw [dual_eval f x, dual_eval g x, h0, h1]

theorem det_ne {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g]) :
    f (e2 0) * g (e2 1) - f (e2 1) * g (e2 0) ≠ 0 := by
  intro hd
  rw [LinearIndependent.pair_iff] at h
  have h1 := h (g (e2 1)) (-f (e2 1)) (dual_ext _ _ (by simp; linear_combination hd) (by simp; ring))
  have h2 := h (g (e2 0)) (-f (e2 0)) (dual_ext _ _ (by simp; ring) (by simp; linear_combination -hd))
  have hf : f = 0 := dual_ext _ _ (by simpa using h2.2) (by simpa using h1.2)
  have := h 1 0 (by simp [hf])
  exact one_ne_zero this.1

theorem joint_inj {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g])
    (x : Fin 2 → ℂ) (hf : f x = 0) (hg : g x = 0) : x = 0 := by
  have hd := det_ne h
  rw [dual_eval] at hf hg
  have h0 : x 0 = 0 := by
    have : x 0 * (f (e2 0) * g (e2 1) - f (e2 1) * g (e2 0)) = 0 := by
      linear_combination g (e2 1) * hf - f (e2 1) * hg
    exact (mul_eq_zero.mp this).resolve_right hd
  have h1 : x 1 = 0 := by
    have : x 1 * (f (e2 0) * g (e2 1) - f (e2 1) * g (e2 0)) = 0 := by
      linear_combination f (e2 0) * hg - g (e2 0) * hf
    exact (mul_eq_zero.mp this).resolve_right hd
  funext i; fin_cases i <;> simp [h0, h1]

/-- `Ψ = φ ∘ μ` as a bilinear form, in coordinates. -/
def PsiL (f : Module.Dual ℂ (Fin 2 → ℂ)) : SC 2 →ₗ[ℂ] BF where
  toFun d := fun a b => f (d a b)
  map_add' d d' := by funext a b; simp
  map_smul' t d := by funext a b; simp

theorem PsiL_comb (f g : Module.Dual ℂ (Fin 2 → ℂ)) (s t : ℂ) (d : SC 2) :
    PsiL (s • f + t • g) d = s • PsiL f d + t • PsiL g d := by
  funext a b; simp [PsiL]

theorem PsiL_smul (c : ℂ) (f : Module.Dual ℂ (Fin 2 → ℂ)) (d : SC 2) :
    PsiL (c • f) d = c • PsiL f d := by
  funext a b; simp [PsiL]

theorem psi_inj {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g]) (d : SC 2)
    (hf : PsiL f d = 0) (hg : PsiL g d = 0) : d = 0 := by
  funext a b
  exact joint_inj h _ (congrFun (congrFun hf a) b) (congrFun (congrFun hg a) b)

/-- `φ ⊗ ψ` in coordinates. -/
def Tt (f g : Module.Dual ℂ (Fin 2 → ℂ)) : BF := fun a b => f (e2 a) * g (e2 b)

def Sl (κ : Fin 3 → Fin 3 → Fin 3) (l : Fin 3) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun p => κ p.1 p.2 = l

noncomputable def WL (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : Fin 3 → Fin 3 → Fin 3) (l : Fin 3) :
    Submodule ℂ BF :=
  Submodule.span ℂ ↑((Sl κ l).image fun p => Tt (Φ p.1) (Φ p.2))

theorem Tt_mem (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : Fin 3 → Fin 3 → Fin 3) (i j : Fin 3) :
    Tt (Φ i) (Φ j) ∈ WL Φ κ (κ i j) :=
  Submodule.subset_span (by simp [Sl]; exact ⟨i, j, rfl, rfl⟩)

theorem crit_mem {d : SC 2} {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} {κ : Fin 3 → Fin 3 → Fin 3}
    (hd : CritL d Φ κ) (l : Fin 3) : PsiL (Φ l) d ∈ WL Φ κ l := by
  obtain ⟨lam, hl⟩ := hd l
  have : PsiL (Φ l) d = ∑ i, ∑ j, if κ i j = l then lam i j • Tt (Φ i) (Φ j) else 0 := by
    funext a b
    have := hl (e2 a) (e2 b)
    have hm : mul d (e2 a) (e2 b) = d a b := by
      rw [e2, e2, mul_single]
    rw [hm] at this
    simp only [PsiL, LinearMap.coe_mk, AddHom.coe_mk, this, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Tt]
  rw [this]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs with h
  · exact Submodule.smul_mem _ _ (h ▸ Tt_mem Φ κ i j)
  · exact Submodule.zero_mem _

noncomputable def Lbig (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : Fin 3 → Fin 3 → Fin 3) :
    Submodule ℂ (SC 2) :=
  ⨅ l, (WL Φ κ l).comap (PsiL (Φ l))

theorem mem_Lbig {Φ κ} {d : SC 2} : d ∈ Lbig Φ κ ↔ ∀ l, PsiL (Φ l) d ∈ WL Φ κ l := by
  simp [Lbig]

theorem L_le (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : Fin 3 → Fin 3 → Fin 3) :
    finrank ℂ (Lspace Φ κ) ≤ finrank ℂ (Lbig Φ κ) :=
  Submodule.finrank_mono fun d hd => mem_Lbig.mpr fun l => crit_mem hd l

theorem w_le (Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : Fin 3 → Fin 3 → Fin 3) (l : Fin 3) :
    finrank ℂ (WL Φ κ l) ≤ (Sl κ l).card :=
  (finrank_span_finset_le_card _).trans Finset.card_image_le

theorem sum9 (κ : Fin 3 → Fin 3 → Fin 3) : (Sl κ 0).card + (Sl κ 1).card + (Sl κ 2).card = 9 := by
  have := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin 3 × Fin 3 => κ p.1 p.2)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fin.sum_univ_three] at this
  simp only [Sl]; omega

/-- The four tensors `φᵢ ⊗ φⱼ` of a basis of the dual are linearly independent. -/
theorem tens_li {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g]) :
    LinearIndependent ℂ ![Tt f f, Tt f g, Tt g f, Tt g g] := by
  have hd := det_ne h
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have E : ∀ a b, c 0 * (f (e2 a) * f (e2 b)) + c 1 * (f (e2 a) * g (e2 b)) +
      c 2 * (g (e2 a) * f (e2 b)) + c 3 * (g (e2 a) * g (e2 b)) = 0 := fun a b => by
    have := congrFun (congrFun hc a) b
    simpa [Fin.sum_univ_four, Tt] using this
  have E00 := E 0 0; have E01 := E 0 1; have E10 := E 1 0; have E11 := E 1 1
  set f0 := f (e2 0); set f1 := f (e2 1); set g0 := g (e2 0); set g1 := g (e2 1)
  have hd2 : (f0 * g1 - f1 * g0) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  intro i
  fin_cases i
  · have : c 0 * (f0 * g1 - f1 * g0) ^ 2 = 0 := by
      linear_combination g1 * g1 * E00 - g1 * g0 * E01 - g0 * g1 * E10 + g0 * g0 * E11
    exact (mul_eq_zero.mp this).resolve_right hd2
  · have : c 1 * (f0 * g1 - f1 * g0) ^ 2 = 0 := by
      linear_combination -(g1 * f1) * E00 + g1 * f0 * E01 + g0 * f1 * E10 - g0 * f0 * E11
    exact (mul_eq_zero.mp this).resolve_right hd2
  · have : c 2 * (f0 * g1 - f1 * g0) ^ 2 = 0 := by
      linear_combination -(f1 * g1) * E00 + f1 * g0 * E01 + f0 * g1 * E10 - f0 * g0 * E11
    exact (mul_eq_zero.mp this).resolve_right hd2
  · have : c 3 * (f0 * g1 - f1 * g0) ^ 2 = 0 := by
      linear_combination f1 * f1 * E00 - f1 * f0 * E01 - f0 * f1 * E10 + f0 * f0 * E11
    exact (mul_eq_zero.mp this).resolve_right hd2

theorem pair_core {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} {κ : Fin 3 → Fin 3 → Fin 3} {p q : Fin 3}
    (hpq : LinearIndependent ℂ ![Φ p, Φ q]) :
    ∃ K : Submodule ℂ (SC 2), K ≤ Lbig Φ κ ∧ (∀ d ∈ K, PsiL (Φ q) d = 0) ∧
      finrank ℂ (Lbig Φ κ) ≤ finrank ℂ (WL Φ κ q) + finrank ℂ K ∧
      finrank ℂ (K.map (PsiL (Φ p))) = finrank ℂ K ∧ K.map (PsiL (Φ p)) ≤ WL Φ κ p := by
  set L := Lbig Φ κ
  let f := (PsiL (Φ q)).domRestrict L
  refine ⟨(LinearMap.ker f).map L.subtype, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact x.2
  · rintro _ ⟨x, hx, rfl⟩; simpa [f] using hx
  · have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : finrank ℂ (LinearMap.range f) ≤ finrank ℂ (WL Φ κ q) := by
      have : LinearMap.range f ≤ WL Φ κ q := by
        rintro _ ⟨x, rfl⟩; exact (mem_Lbig.mp x.2) q
      exact Submodule.finrank_mono this
    rw [Submodule.finrank_map_subtype_eq]; omega
  · have hinj : Function.Injective ((PsiL (Φ p)).domRestrict ((LinearMap.ker f).map L.subtype)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨_, ⟨x, hx, rfl⟩⟩ hz
      have hz' : PsiL (Φ p) x = 0 := by simpa using hz
      have hq : PsiL (Φ q) x = 0 := by simpa [f] using hx
      have := psi_inj hpq x hz' hq
      ext1; simpa using this
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]
  · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact (mem_Lbig.mp x.2) p

theorem pair_bound {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} {κ : Fin 3 → Fin 3 → Fin 3} {p q : Fin 3}
    (hpq : LinearIndependent ℂ ![Φ p, Φ q]) :
    finrank ℂ (Lbig Φ κ) ≤ finrank ℂ (WL Φ κ p) + finrank ℂ (WL Φ κ q) := by
  obtain ⟨K, -, -, h1, h2, h3⟩ := pair_core (κ := κ) hpq
  have := Submodule.finrank_mono h3
  omega

theorem span2 {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g])
    (r : Module.Dual ℂ (Fin 2 → ℂ)) : ∃ a b : ℂ, r = a • f + b • g := by
  have hd := det_ne h
  refine ⟨(r (e2 0) * g (e2 1) - r (e2 1) * g (e2 0)) / (f (e2 0) * g (e2 1) - f (e2 1) * g (e2 0)),
    (f (e2 0) * r (e2 1) - f (e2 1) * r (e2 0)) / (f (e2 0) * g (e2 1) - f (e2 1) * g (e2 0)),
    dual_ext _ _ ?_ ?_⟩ <;>
  · have hd' : g (e2 1) * f (e2 0) - g (e2 0) * f (e2 1) ≠ 0 := by
      intro h0; apply hd; linear_combination h0
    simp; field_simp; ring

theorem coef_ne {f g r : Module.Dual ℂ (Fin 2 → ℂ)} {a b : ℂ} (hr : r = a • f + b • g)
    (h : LinearIndependent ℂ ![r, g]) : a ≠ 0 := by
  rintro rfl
  rw [LinearIndependent.pair_iff] at h
  have := h 1 (-b) (by rw [hr]; simp)
  exact one_ne_zero this.1

theorem step_le {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} {κ : Fin 3 → Fin 3 → Fin 3} {p q r : Fin 3}
    (hpq : LinearIndependent ℂ ![Φ p, Φ q]) {a b : ℂ} (ha : a ≠ 0) (hr : Φ r = a • Φ p + b • Φ q)
    (h6 : 6 ≤ finrank ℂ (Lbig Φ κ)) (hwq : finrank ℂ (WL Φ κ q) ≤ 3)
    (hwp : finrank ℂ (WL Φ κ p) ≤ 3) : WL Φ κ p ≤ WL Φ κ r := by
  obtain ⟨K, hKL, hKq, h1, h2, h3⟩ := pair_core (κ := κ) hpq
  have heq : K.map (PsiL (Φ p)) = WL Φ κ p := Submodule.eq_of_le_of_finrank_le h3 (by omega)
  intro x hx
  rw [← heq] at hx
  obtain ⟨d, hdK, rfl⟩ := hx
  have hm := (mem_Lbig.mp (hKL hdK)) r
  rw [hr, PsiL_comb, hKq d hdK, smul_zero, add_zero] at hm
  have := Submodule.smul_mem _ a⁻¹ hm
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this

theorem typeI {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} (κ : Fin 3 → Fin 3 → Fin 3) (hI : FrameI Φ) :
    finrank ℂ (Lbig Φ κ) ≤ 5 := by
  by_contra hc
  have h6 : 6 ≤ finrank ℂ (Lbig Φ κ) := by omega
  have l01 := hI 0 1 (by decide); have l10 := hI 1 0 (by decide)
  have l02 := hI 0 2 (by decide); have l12 := hI 1 2 (by decide)
  have l21 := hI 2 1 (by decide); have l20 := hI 2 0 (by decide)
  have b01 := pair_bound (κ := κ) l01; have b02 := pair_bound (κ := κ) l02
  have b12 := pair_bound (κ := κ) l12
  have w0 := w_le Φ κ 0; have w1 := w_le Φ κ 1; have w2 := w_le Φ κ 2; have s := sum9 κ
  obtain ⟨a, b, hr⟩ := span2 l01 (Φ 2)
  obtain ⟨a', b', hr'⟩ := span2 l10 (Φ 2)
  have le0 := step_le l01 (coef_ne hr l21) hr h6 (by omega) (by omega)
  have le1 := step_le l10 (coef_ne hr' l20) hr' h6 (by omega) (by omega)
  have e0 : WL Φ κ 0 = WL Φ κ 2 := Submodule.eq_of_le_of_finrank_le le0 (by omega)
  have e1 : WL Φ κ 1 = WL Φ κ 2 := Submodule.eq_of_le_of_finrank_le le1 (by omega)
  have hall : ∀ i j, Tt (Φ i) (Φ j) ∈ WL Φ κ 2 := fun i j => by
    have := Tt_mem Φ κ i j
    generalize κ i j = l at this
    fin_cases l
    · rwa [← e0]
    · rwa [← e1]
    · exact this
  have hsp : Submodule.span ℂ (Set.range ![Tt (Φ 0) (Φ 0), Tt (Φ 0) (Φ 1), Tt (Φ 1) (Φ 0),
      Tt (Φ 1) (Φ 1)]) ≤ WL Φ κ 2 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> exact hall _ _
  have h4 := Submodule.finrank_mono hsp
  rw [finrank_span_eq_card (tens_li l01)] at h4
  simp at h4; omega

/-! ### Coordinates in the tensor basis -/

theorem Tt_smul (s t : ℂ) (f g : Module.Dual ℂ (Fin 2 → ℂ)) : Tt (s • f) (t • g) = (s * t) • Tt f g := by
  funext a b; simp [Tt]; ring

theorem Tt_zero_left (g : Module.Dual ℂ (Fin 2 → ℂ)) : Tt 0 g = 0 := by funext a b; simp [Tt]
theorem Tt_zero_right (f : Module.Dual ℂ (Fin 2 → ℂ)) : Tt f 0 = 0 := by funext a b; simp [Tt]

def Bv (f g : Module.Dual ℂ (Fin 2 → ℂ)) (t : Fin 2 × Fin 2) : BF := Tt (![f, g] t.1) (![f, g] t.2)

theorem Bv_li {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g]) :
    LinearIndependent ℂ (Bv f g) := by
  have hd := det_ne h
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have E : ∀ a b, c (0, 0) * (f (e2 a) * f (e2 b)) + c (0, 1) * (f (e2 a) * g (e2 b)) +
      c (1, 0) * (g (e2 a) * f (e2 b)) + c (1, 1) * (g (e2 a) * g (e2 b)) = 0 := fun a b => by
    have := congrFun (congrFun hc a) b
    simp only [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, Bv, Tt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Pi.zero_apply] at this
    linear_combination this
  have E00 := E 0 0; have E01 := E 0 1; have E10 := E 1 0; have E11 := E 1 1
  set f0 := f (e2 0); set f1 := f (e2 1); set g0 := g (e2 0); set g1 := g (e2 1)
  have hd2 : (f0 * g1 - f1 * g0) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  rintro ⟨x, y⟩
  fin_cases x <;> fin_cases y
  · have : c (0, 0) * (f0 * g1 - f1 * g0) ^ 2 = 0 := by
      linear_combination g1 * g1 * E00 - g1 * g0 * E01 - g0 * g1 * E10 + g0 * g0 * E11
    exact (mul_eq_zero.mp this).resolve_right hd2
  · have : c (0, 1) * (f0 * g1 - f1 * g0) ^ 2 = 0 := by
      linear_combination -(g1 * f1) * E00 + g1 * f0 * E01 + g0 * f1 * E10 - g0 * f0 * E11
    exact (mul_eq_zero.mp this).resolve_right hd2
  · have : c (1, 0) * (f0 * g1 - f1 * g0) ^ 2 = 0 := by
      linear_combination -(f1 * g1) * E00 + f1 * g0 * E01 + f0 * g1 * E10 - f0 * g0 * E11
    exact (mul_eq_zero.mp this).resolve_right hd2
  · have : c (1, 1) * (f0 * g1 - f1 * g0) ^ 2 = 0 := by
      linear_combination f1 * f1 * E00 - f1 * f0 * E01 - f0 * f1 * E10 + f0 * f0 * E11
    exact (mul_eq_zero.mp this).resolve_right hd2

noncomputable def Bbasis {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g]) :
    Basis (Fin 2 × Fin 2) ℂ BF :=
  basisOfLinearIndependentOfCardEqFinrank (Bv_li h) (by simp [BF, Module.finrank_pi_fintype])

theorem Bbasis_apply {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g]) (t) :
    Bbasis h t = Bv f g t := by simp [Bbasis]

theorem crd_Bv {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g]) (s t) :
    (Bbasis h).coord t (Bv f g s) = if s = t then 1 else 0 := by
  rw [← Bbasis_apply h, Basis.coord_apply, Basis.repr_self]
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst, Finsupp.single_apply, Ne.symm hst]

theorem eq_zero_of_crd {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : LinearIndependent ℂ ![f, g]) (x : BF)
    (hx : ∀ t, (Bbasis h).coord t x = 0) : x = 0 := by
  apply (Bbasis h).repr.injective
  ext t; simpa using hx t

theorem fib_le (k : Fin 3) (t : Fin 2 × Fin 2) (ht : t ≠ (0, 0)) :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      ((if p.1 = k then (1 : Fin 2) else 0), (if p.2 = k then (1 : Fin 2) else 0)) = t).card ≤ 2 := by
  revert k t; decide

theorem cover3 : ∀ i j k a : Fin 3, i ≠ j → j ≠ k → i ≠ k → a = i ∨ a = j ∨ a = k := by decide

theorem typeII {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} (κ : Fin 3 → Fin 3 → Fin 3) (hII : FrameII Φ) :
    finrank ℂ (Lbig Φ κ) ≤ 5 := by
  obtain ⟨i, j, k, hij, hjk, hik, hi0, hj0, hdep, hli⟩ := hII
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ Φ j = c • Φ i := by
    rw [LinearIndependent.pair_iff] at hdep
    push Not at hdep
    obtain ⟨s, t, hst, hne⟩ := hdep
    have ht : t ≠ 0 := by
      intro ht; subst ht
      have hs : s ≠ 0 := fun hs => hne hs rfl
      simp at hst; exact hi0 (hst.resolve_left hs)
    have hj : Φ j = (-s / t) • Φ i := by
      have h2 : t • Φ j = (-s) • Φ i := by
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hst
      calc Φ j = t⁻¹ • (t • Φ j) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = (-s / t) • Φ i := by rw [h2, smul_smul, div_eq_inv_mul]
    exact ⟨-s / t, fun h0 => hj0 (by rw [hj, h0, zero_smul]), hj⟩
  set typ : Fin 3 → Fin 2 := fun a => if a = k then 1 else 0
  set cf : Fin 3 → ℂ := fun a => if a = j then c else 1
  have hΦ : ∀ a, Φ a = cf a • ![Φ i, Φ k] (typ a) := by
    intro a
    rcases cover3 i j k a hij hjk hik with rfl | rfl | rfl
    · simp [typ, cf, hik, hij]
    · simp [typ, cf, hjk, hc]
    · simp [typ, cf, hjk.symm]
  have hT : ∀ a b, Tt (Φ a) (Φ b) = (cf a * cf b) • Bv (Φ i) (Φ k) (typ a, typ b) := by
    intro a b; rw [hΦ a, hΦ b, Tt_smul]; rfl
  let TyS : Fin 3 → Finset (Fin 2 × Fin 2) := fun l => (Sl κ l).image fun p => (typ p.1, typ p.2)
  have van : ∀ l x, x ∈ WL Φ κ l → ∀ t, t ∉ TyS l → (Bbasis hli).coord t x = 0 := by
    intro l x hx t ht
    induction hx using Submodule.span_induction with
    | mem y hy =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      rw [hT, map_smul, crd_Bv]
      have : (typ p.1, typ p.2) ≠ t := fun h => ht (Finset.mem_image.mpr ⟨p, hp, h⟩)
      simp [this]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [map_smul, hy, smul_zero]
  set A := TyS i ∩ TyS j
  set B := TyS k
  let ρ : SC 2 →ₗ[ℂ] (A → ℂ) × (B → ℂ) :=
    LinearMap.prod (LinearMap.pi fun t : A => ((Bbasis hli).coord t.1).comp (PsiL (Φ i)))
      (LinearMap.pi fun t : B => ((Bbasis hli).coord t.1).comp (PsiL (Φ k)))
  have hinj : Function.Injective (ρ.domRestrict (Lbig Φ κ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨d, hd⟩ hz
    have hz' : ρ d = 0 := by simpa using hz
    have hA : ∀ t : A, (Bbasis hli).coord t.1 (PsiL (Φ i) d) = 0 := fun t =>
      congrFun (congrArg Prod.fst hz') t
    have hB : ∀ t : B, (Bbasis hli).coord t.1 (PsiL (Φ k) d) = 0 := fun t =>
      congrFun (congrArg Prod.snd hz') t
    have hm := mem_Lbig.mp hd
    have hpi : PsiL (Φ i) d = 0 := by
      apply eq_zero_of_crd hli
      intro t
      by_cases hti : t ∈ TyS i
      · by_cases htj : t ∈ TyS j
        · exact hA ⟨t, Finset.mem_inter.mpr ⟨hti, htj⟩⟩
        · have := van j _ (hm j) t htj
          rw [hc, PsiL_smul, map_smul] at this
          simpa [hc0] using this
      · exact van i _ (hm i) t hti
    have hpk : PsiL (Φ k) d = 0 := by
      apply eq_zero_of_crd hli
      intro t
      by_cases htk : t ∈ TyS k
      · exact hB ⟨t, htk⟩
      · exact van k _ (hm k) t htk
    ext1; simpa using psi_inj hli d hpi hpk
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
  have hcomb : A.card + B.card ≤ 5 := by
    have hAB : A ∩ B ⊆ {(0, 0)} := by
      intro t ht
      rw [Finset.mem_singleton]
      by_contra hne
      simp only [A, B, TyS, Finset.mem_inter, Finset.mem_image, Sl, Finset.mem_filter,
        Finset.mem_univ, true_and] at ht
      obtain ⟨⟨⟨p, hp, hpt⟩, ⟨q, hq, hqt⟩⟩, ⟨r, hr, hrt⟩⟩ := ht
      have hF := fib_le k t hne
      have hsub : ({p, q, r} : Finset (Fin 3 × Fin 3)) ⊆ Finset.univ.filter fun p : Fin 3 × Fin 3 =>
          ((if p.1 = k then (1 : Fin 2) else 0), (if p.2 = k then (1 : Fin 2) else 0)) = t := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simpa
      have hpq : p ≠ q := by rintro rfl; exact hij (hp.symm.trans hq)
      have hpr : p ≠ r := by rintro rfl; exact hik (hp.symm.trans hr)
      have hqr : q ≠ r := by rintro rfl; exact hjk (hq.symm.trans hr)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
        Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton] at this
      omega
    have h1 := Finset.card_union_add_card_inter A B
    have h2 : (A ∪ B).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
    have h3 := Finset.card_le_card hAB
    simp at h3; omega
  omega

theorem typ_inj : ∀ i j k a a' : Fin 3, i ≠ j → j ≠ k → i ≠ k → a ≠ k → a' ≠ k →
    (if a = j then (1 : Fin 2) else 0) = (if a' = j then (1 : Fin 2) else 0) → a = a' := by decide

theorem typeIII {Φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} (κ : Fin 3 → Fin 3 → Fin 3) (hIII : FrameIII Φ) :
    finrank ℂ (Lbig Φ κ) ≤ 4 := by
  obtain ⟨i, j, k, hij, hjk, hik, hk0, hli⟩ := hIII
  set typ : Fin 3 → Fin 2 := fun a => if a = j then 1 else 0
  have hΦ : ∀ a, a ≠ k → Φ a = ![Φ i, Φ j] (typ a) := by
    intro a ha
    rcases cover3 i j k a hij hjk hik with rfl | rfl | rfl
    · simp [typ, hij]
    · simp [typ]
    · exact absurd rfl ha
  let TyS : Fin 3 → Finset (Fin 2 × Fin 2) := fun l =>
    ((Sl κ l).filter fun p => p.1 ≠ k ∧ p.2 ≠ k).image fun p => (typ p.1, typ p.2)
  have van : ∀ l x, x ∈ WL Φ κ l → ∀ t, t ∉ TyS l → (Bbasis hli).coord t x = 0 := by
    intro l x hx t ht
    induction hx using Submodule.span_induction with
    | mem y hy =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      by_cases hpk : p.1 ≠ k ∧ p.2 ≠ k
      · rw [hΦ p.1 hpk.1, hΦ p.2 hpk.2]
        change (Bbasis hli).coord t (Bv (Φ i) (Φ j) (typ p.1, typ p.2)) = 0
        rw [crd_Bv]
        have : (typ p.1, typ p.2) ≠ t := fun h =>
          ht (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpk⟩, h⟩)
        simp [this]
      · rw [not_and_or, not_not, not_not] at hpk
        rcases hpk with h | h
        · rw [h, hk0, Tt_zero_left, map_zero]
        · rw [h, hk0, Tt_zero_right, map_zero]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [map_smul, hy, smul_zero]
  set A := TyS i
  set B := TyS j
  let ρ : SC 2 →ₗ[ℂ] (A → ℂ) × (B → ℂ) :=
    LinearMap.prod (LinearMap.pi fun t : A => ((Bbasis hli).coord t.1).comp (PsiL (Φ i)))
      (LinearMap.pi fun t : B => ((Bbasis hli).coord t.1).comp (PsiL (Φ j)))
  have hinj : Function.Injective (ρ.domRestrict (Lbig Φ κ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨d, hd⟩ hz
    have hz' : ρ d = 0 := by simpa using hz
    have hA : ∀ t : A, (Bbasis hli).coord t.1 (PsiL (Φ i) d) = 0 := fun t =>
      congrFun (congrArg Prod.fst hz') t
    have hB : ∀ t : B, (Bbasis hli).coord t.1 (PsiL (Φ j) d) = 0 := fun t =>
      congrFun (congrArg Prod.snd hz') t
    have hm := mem_Lbig.mp hd
    have hpi : PsiL (Φ i) d = 0 := by
      apply eq_zero_of_crd hli
      intro t
      by_cases hti : t ∈ TyS i
      · exact hA ⟨t, hti⟩
      · exact van i _ (hm i) t hti
    have hpj : PsiL (Φ j) d = 0 := by
      apply eq_zero_of_crd hli
      intro t
      by_cases htj : t ∈ TyS j
      · exact hB ⟨t, htj⟩
      · exact van j _ (hm j) t htj
    ext1; simpa using psi_inj hli d hpi hpj
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    simp only [A, B, TyS, Finset.mem_image, Finset.mem_filter, Sl, Finset.mem_univ, true_and] at htA htB
    obtain ⟨p, ⟨hp, hp1, hp2⟩, hpt⟩ := htA
    obtain ⟨q, ⟨hq, hq1, hq2⟩, hqt⟩ := htB
    rw [← hqt, Prod.mk.injEq] at hpt
    have e1 := typ_inj i j k p.1 q.1 hij hjk hik hp1 hq1 hpt.1
    have e2 := typ_inj i j k p.2 q.2 hij hjk hik hp2 hq2 hpt.2
    apply hij
    rw [← hp, ← hq, e1, e2]
  have h1 := Finset.card_union_of_disjoint hdisj
  have h2 : (A ∪ B).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
  omega

/-- Lemma 28. -/
theorem lem_28.proved : lem_28.Claim := by
  intro Φ κ
  refine ⟨fun h => (L_le Φ κ).trans ?_, fun h => (L_le Φ κ).trans (typeIII κ h)⟩
  rcases h with h | h
  · exact typeI κ h
  · exact typeII κ h
end MBLean
