import MBLean.T35k
import MBLean.T35c
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.NumberTheory.Real.Irrational
/-! # Proposition 41: `N(ℂ⁴) = 444`. Every multiplicative basis of `ℂ⁴` has, after rescaling, codes in the list `V`; the kernel search of `T35k` and the checks of `T35c` then give exactly 444 classes. -/
set_option linter.all false
namespace MBLean
namespace C4

theorem cm_facts : ∀ a < 13, ∀ b < 13, cm a b < 13 ∧ cm a b = cm b a ∧ zp (cm a b) = zm (zp a) (zp b) := by
  decide +kernel
theorem cm_assoc' : ∀ a < 13, ∀ b < 13, ∀ c < 13, cm (cm a b) c = cm a (cm b c) := by decide +kernel
theorem unit_facts : ∀ a < 13, cm 1 a = a ∧ (1 ≤ a → cm (inv a) a = 1 ∧ 1 ≤ inv a ∧ inv a < 13) ∧
    (c1 a = 0 ↔ a = 0) ∧ c1 a < 13 ∧ (1 ≤ a → ∀ b < 13, (cm a b = 0 ↔ b = 0)) := by decide +kernel
theorem zp_inj : ∀ a < 13, ∀ b < 13, zp a = zp b → a = b := by decide +kernel
theorem c1_le (a : ℕ) : c1 a ≤ a := by unfold c1; split_ifs with h <;> simp_all; omega

def cd (x : Code) : Fin 4 → ℕ := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
def Bd (x : Code) : Prop := ∀ r, cd x r < 13

theorem code_ext {x y : Code} (h : ∀ r, cd x r = cd y r) : x = y := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨a', b', c', d'⟩ := y
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp [cd] at h0 h1 h2 h3; simp [h0, h1, h2, h3]
theorem cd_vm (u v : Code) (r : Fin 4) : cd (vm u v) r = cm (cd u r) (cd v r) := by fin_cases r <;> rfl
theorem cd_sc (t : ℕ) (u : Code) (r : Fin 4) : cd (sc t u) r = cm t (cd u r) := by fin_cases r <;> rfl
theorem cd_ind (u : Code) (r : Fin 4) : cd (ind u) r = c1 (cd u r) := by fin_cases r <;> rfl
theorem isZ_iff (w : Code) : isZ w = true ↔ ∀ r, cd w r = 0 := by
  obtain ⟨a, b, c, d⟩ := w
  simp only [isZ, beq_iff_eq, Prod.mk.injEq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [cd, and_assoc]
theorem bd_vm {u v : Code} (hu : Bd u) (hv : Bd v) : Bd (vm u v) := fun r => by
  rw [cd_vm]; exact (cm_facts _ (hu r) _ (hv r)).1
theorem bd_ind {u : Code} (hu : Bd u) : Bd (ind u) := fun r => by
  rw [cd_ind]; exact (unit_facts _ (hu r)).2.2.2.1

theorem piv_eq (u : Code) : piv u = if cd u 0 ≠ 0 then cd u 0 else if cd u 1 ≠ 0 then cd u 1 else
    if cd u 2 ≠ 0 then cd u 2 else cd u 3 := by
  obtain ⟨a, b, c, d⟩ := u
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [piv, cd, ha, hb, hc]

theorem piv_sc {t : ℕ} (ht1 : 1 ≤ t) (ht : t < 13) {u : Code} (hu : Bd u) :
    piv (sc t u) = cm t (piv u) := by
  have z : ∀ r, (cm t (cd u r) ≠ 0) ↔ (cd u r ≠ 0) := fun r =>
    not_congr ((unit_facts t ht).2.2.2.2 ht1 _ (hu r))
  rw [piv_eq, piv_eq]; simp only [cd_sc, z]; split_ifs <;> rfl
theorem piv_ind (u : Code) (hu : Bd u) : piv (ind u) = c1 (piv u) := by
  have z : ∀ r, (c1 (cd u r) ≠ 0) ↔ (cd u r ≠ 0) := fun r => not_congr (unit_facts _ (hu r)).2.2.1
  rw [piv_eq, piv_eq]; simp only [cd_ind, z]; split_ifs <;> rfl
theorem piv_lt {u : Code} (hu : Bd u) : piv u < 13 := by
  rw [piv_eq]; split_ifs <;> exact hu _
theorem piv_pos {u : Code} (hz : isZ u = false) : 1 ≤ piv u := by
  rw [piv_eq]
  have : ¬ ∀ r, cd u r = 0 := by rw [← isZ_iff, hz]; simp
  split_ifs with h0 h1 h2 <;> try omega
  push Not at h0 h1 h2
  rcases Nat.eq_zero_or_pos (cd u 3) with h3 | h3
  · exact absurd (fun r => by fin_cases r <;> assumption) this
  · exact h3

theorem cm_one_r {t : ℕ} (ht : t < 13) : cm t 1 = t := by
  rw [(cm_facts t ht 1 (by norm_num)).2.1]; exact (unit_facts t ht).1

theorem nrm_sc {g : Code} (hg : Bd g) (hn : isNorm g = true) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < 13) :
    nrm (sc t g) = g := by
  have hp : piv g = 1 := by simpa [isNorm] using hn
  obtain ⟨hi1, hi2, hi3⟩ := (unit_facts t ht).2.1 ht1
  unfold nrm; rw [piv_sc ht1 ht hg, hp, cm_one_r ht]
  refine code_ext fun r => ?_
  rw [cd_sc, cd_sc, ← cm_assoc' _ hi3 _ ht _ (hg r), hi1]; exact (unit_facts _ (hg r)).1

theorem sc_nrm {w : Code} (hw : Bd w) (hz : isZ w = false) : sc (piv w) (nrm w) = w := by
  have h1 := piv_pos hz; have h2 := piv_lt hw
  obtain ⟨hi1, hi2, hi3⟩ := (unit_facts _ h2).2.1 h1
  refine code_ext fun r => ?_
  unfold nrm; rw [cd_sc, cd_sc, ← cm_assoc' _ h2 _ hi3 _ (hw r), (cm_facts _ h2 _ hi3).2.1, hi1]
  exact (unit_facts _ (hw r)).1

theorem nrm_self {g : Code} (hg : Bd g) (hn : isNorm g = true) : nrm g = g := by
  have : sc 1 g = g := code_ext fun r => by rw [cd_sc]; exact (unit_facts _ (hg r)).1
  conv_lhs => rw [← this]
  exact nrm_sc hg hn le_rfl (by norm_num)

/-! ## `ζ = e^{iπ/6}` -/
noncomputable def ζ : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩
theorem s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem ζ2 : ζ ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
  apply Complex.ext <;> simp [ζ, pow_two] <;> nlinarith [s3]
theorem ζ3 : ζ ^ 3 = ⟨0, 1⟩ := by
  rw [pow_succ, ζ2]; apply Complex.ext <;> simp [ζ] <;> nlinarith [s3]
theorem ζ4 : ζ ^ 4 = ζ ^ 2 - 1 := by
  rw [show ζ ^ 4 = ζ ^ 2 * ζ ^ 2 by ring, ζ2]; apply Complex.ext <;> simp <;> nlinarith [s3]

noncomputable def ev (x : Z) : ℂ := (x.1 : ℂ) + (x.2.1 : ℂ) * ζ + (x.2.2.1 : ℂ) * ζ ^ 2 + (x.2.2.2 : ℂ) * ζ ^ 3
theorem ev_zm (x y : Z) : ev (zm x y) = ev x * ev y := by
  obtain ⟨a0, a1, a2, a3⟩ := x; obtain ⟨b0, b1, b2, b3⟩ := y
  simp only [ev, zm]; push_cast
  linear_combination (-((a1 * b3 + a2 * b2 + a3 * b1 : ℂ) + (a2 * b3 + a3 * b2 : ℂ) * ζ +
    (a3 * b3 : ℂ) * (ζ ^ 2 + 1))) * ζ4
theorem ev_za (x y : Z) : ev (za x y) = ev x + ev y := by simp only [ev, za]; push_cast; ring
theorem ev_zn (x : Z) : ev (zn x) = - ev x := by simp only [ev, zn]; push_cast; ring

theorem irr3 {p q : ℤ} (h : (p : ℝ) + (q : ℝ) * Real.sqrt 3 = 0) : q = 0 ∧ p = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hirr : Irrational (Real.sqrt ((3 : ℕ) : ℝ)) := Nat.Prime.irrational_sqrt Nat.prime_three
    apply hirr.ne_rat (-(p : ℚ) / q)
    push_cast
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    field_simp; linarith
  refine ⟨hq, ?_⟩; rw [hq] at h; simpa using h

theorem ev_eq_zero (x : Z) : ev x = 0 ↔ x = (0, 0, 0, 0) := by
  constructor
  · intro h
    obtain ⟨a0, a1, a2, a3⟩ := x
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [ev, ζ2, ζ3] at hre him
    simp [ζ] at hre him
    have e1 : ((2 * a0 + a2 : ℤ) : ℝ) + ((a1 : ℤ) : ℝ) * Real.sqrt 3 = 0 := by push_cast; linarith
    obtain ⟨h1, h02⟩ := irr3 e1
    have e2 : ((a1 + 2 * a3 : ℤ) : ℝ) + ((a2 : ℤ) : ℝ) * Real.sqrt 3 = 0 := by push_cast; linarith
    obtain ⟨h2, h13⟩ := irr3 e2
    simp only [Prod.mk.injEq]; omega
  · rintro rfl; simp [ev]
theorem ev_inj {x y : Z} (h : ev x = ev y) : x = y := by
  have : ev (za x (zn y)) = 0 := by rw [ev_za, ev_zn, h]; ring
  rw [ev_eq_zero] at this
  obtain ⟨a0, a1, a2, a3⟩ := x; obtain ⟨b0, b1, b2, b3⟩ := y
  simp only [za, zn, Prod.mk.injEq] at this ⊢; omega

noncomputable def zc (k : ℕ) : ℂ := ev (zp k)
theorem zc_inj {a b : ℕ} (ha : a < 13) (hb : b < 13) (h : zc a = zc b) : a = b := zp_inj a ha b hb (ev_inj h)
theorem zc_cm {a b : ℕ} (ha : a < 13) (hb : b < 13) : zc (cm a b) = zc a * zc b := by
  rw [zc, (cm_facts a ha b hb).2.2, ev_zm]; rfl
theorem zc_zero : zc 0 = 0 := by simp [zc, zp, ev]
theorem zc_one : zc 1 = 1 := by simp [zc, zp, ev]

theorem root4 (z : ℂ) (h : z ^ 4 = 1) : ∃ k ∈ S4, k ≠ 0 ∧ z = zc k := by
  have hf : (z - zc 1) * (z - zc 7) * ((z - zc 4) * (z - zc 10)) = 0 := by
    simp only [zc, zp, ev]; push_cast
    linear_combination h + (1 - z ^ 2) * (ζ ^ 2 + 1) * ζ4
  simp only [mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (h | h) | (h | h)
  exacts [⟨1, by decide, by decide, h⟩, ⟨7, by decide, by decide, h⟩, ⟨4, by decide, by decide, h⟩,
    ⟨10, by decide, by decide, h⟩]
theorem root3 (z : ℂ) (h : z ^ 3 = 1) : ∃ k ∈ S3, k ≠ 0 ∧ z = zc k := by
  have hf : (z - zc 1) * ((z - zc 5) * (z - zc 9)) = 0 := by
    simp only [zc, zp, ev]; push_cast
    linear_combination h - (z - 1) * ζ4
  simp only [mul_eq_zero, sub_eq_zero] at hf
  rcases hf with h | h | h
  exacts [⟨1, by decide, by decide, h⟩, ⟨5, by decide, by decide, h⟩, ⟨9, by decide, by decide, h⟩]

noncomputable def vecC (x : Code) : Fin 4 → ℂ := fun r => zc (cd x r)

theorem vecC_mul {u v : Code} (hu : Bd u) (hv : Bd v) : mul (Cn 4) (vecC u) (vecC v) = vecC (vm u v) := by
  rw [mul_Cn]; funext r; simp only [vecC, cd_vm, zc_cm (hu r) (hv r)]

theorem pivot {g : Code} (hn : isNorm g = true) : ∃ r, cd g r = 1 := by
  have hp : piv g = 1 := by simpa [isNorm] using hn
  rw [piv_eq] at hp
  split_ifs at hp
  exacts [⟨0, hp⟩, ⟨1, hp⟩, ⟨2, hp⟩, ⟨3, hp⟩]

theorem prop_iff0 {w g : Code} (hw : Bd w) (hg : Bd g) (hn : isNorm g = true) :
    (∃ t : ℂ, vecC w = t • vecC g) ↔ (isZ w = true ∨ ∃ m < 12, sc (m + 1) g = w) := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases t0 : t = 0
    · left; rw [isZ_iff]; intro r
      have := congrFun ht r; simp [vecC, t0] at this
      exact zc_inj (hw r) (by norm_num) (this.trans zc_zero.symm)
    · right
      obtain ⟨p, hp⟩ := pivot hn
      have hpw := congrFun ht p
      simp only [vecC, Pi.smul_apply, smul_eq_mul, hp, zc_one, mul_one] at hpw
      have hne : cd w p ≠ 0 := fun h0 => t0 (by rw [← hpw, h0, zc_zero])
      refine ⟨cd w p - 1, by have := hw p; omega, code_ext fun r => ?_⟩
      have hr := congrFun ht r
      simp only [vecC, Pi.smul_apply, smul_eq_mul] at hr
      rw [cd_sc]
      have e : cd w p - 1 + 1 = cd w p := by omega
      rw [e]
      apply zc_inj (cm_facts _ (hw p) _ (hg r)).1 (hw r)
      rw [zc_cm (hw p) (hg r), hpw, hr]
  · rintro (h | ⟨m, hm, h⟩)
    · refine ⟨0, ?_⟩; rw [isZ_iff] at h; funext r; simp [vecC, h r, zc_zero]
    · refine ⟨zc (m + 1), ?_⟩; funext r
      simp only [vecC, Pi.smul_apply, smul_eq_mul, ← h, cd_sc]
      exact zc_cm (by omega) (hg r)

theorem prop_iff {w g : Code} (hw : Bd w) (hg : Bd g) (hn : isNorm g = true) :
    (∃ t : ℂ, vecC w = t • vecC g) ↔ (isZ w = true ∨ nrm w = g) := by
  rw [prop_iff0 hw hg hn]
  constructor
  · rintro (h | ⟨m, hm, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (nrm_sc hg hn (by omega) (by omega))
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hz : isZ w = true
      · exact Or.inl hz
      · rw [Bool.not_eq_true] at hz
        right
        refine ⟨piv w - 1, by have := piv_lt hw; omega, ?_⟩
        have e : piv w - 1 + 1 = piv w := by have := piv_pos hz; omega
        rw [e, ← h]; exact sc_nrm hw hz

theorem det_vecC (x y z w : Code) :
    (Matrix.of ![vecC x, vecC y, vecC z, vecC w]).det = ev (det4 x y z w) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  simp only [det4, det3z, ev_za, ev_zm, ev_zn]
  simp [vecC, cd, zc, Fin.succAbove, Matrix.submatrix]
  ring

theorem li_iff (x y z w : Code) :
    LinearIndependent ℂ ![vecC x, vecC y, vecC z, vecC w] ↔ det4 x y z w ≠ (0, 0, 0, 0) := by
  have : LinearIndependent ℂ ![vecC x, vecC y, vecC z, vecC w] ↔
      IsUnit (Matrix.of ![vecC x, vecC y, vecC z, vecC w]) := Matrix.linearIndependent_row_iff_isUnit
  rw [this, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_vecC, Ne, ev_eq_zero]

theorem inT_iff (p x y z w : Code) : inT p [x, y, z, w] = true ↔
    isZ p = true ∨ ∃ k : Fin 4, nrm p = ![x, y, z, w] k := by
  simp only [inT, Bool.or_eq_true, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  simp [or_assoc]

theorem mem4 {e x y z w : Code} (h : e ∈ [x, y, z, w]) : ∃ i : Fin 4, ![x, y, z, w] i = e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem closed_iff (x y z w : Code) : closedN [x, y, z, w] = true ↔
    ∀ i j : Fin 4, inT (vm (![x, y, z, w] i) (![x, y, z, w] j)) [x, y, z, w] = true := by
  simp only [closedN, prods, List.all_eq_true, List.mem_flatMap, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h i j
    exact h _ _ (by fin_cases i <;> simp) _ (by fin_cases j <;> simp) rfl
  · rintro h _ e he f hf rfl
    obtain ⟨i, rfl⟩ := mem4 he
    obtain ⟨j, rfl⟩ := mem4 hf
    exact h i j

theorem mb_iff_valid (X : Fin 4 → Code) (hB : ∀ a, Bd (X a)) (hN : ∀ a, isNorm (X a) = true)
    (b : Fin 4 → Fin 4 → ℂ) (s : Fin 4 → ℂ) (hs : ∀ a, s a ≠ 0) (hb : ∀ a, b a = s a • vecC (X a)) :
    IsMultBasis (Cn 4) b ↔ valid4 (X 0) (X 1) (X 2) (X 3) = true := by
  have hX : X = ![X 0, X 1, X 2, X 3] := by funext a; fin_cases a <;> rfl
  have hV : (fun a => vecC (X a)) = ![vecC (X 0), vecC (X 1), vecC (X 2), vecC (X 3)] := by
    funext a; fin_cases a <;> rfl
  have hLI : LinearIndependent ℂ b ↔ det4 (X 0) (X 1) (X 2) (X 3) ≠ (0, 0, 0, 0) := by
    rw [← li_iff, ← hV]
    have hb' : b = fun a => (Units.mk0 (s a) (hs a)) • vecC (X a) := funext fun a => by rw [hb]; rfl
    rw [hb']
    constructor
    · intro h
      have := h.units_smul (fun a => (Units.mk0 (s a) (hs a))⁻¹)
      convert this using 1; funext a; simp only [Pi.smul_apply']; rw [smul_smul, inv_mul_cancel, one_smul]
    · intro h; exact h.units_smul _
  have hmul : ∀ i j, mul (Cn 4) (b i) (b j) = (s i * s j) • vecC (vm (X i) (X j)) := by
    intro i j; rw [hb, hb, mul_smul_l, mul_smul_r, vecC_mul (hB i) (hB j), smul_smul]
  have hcl : (∀ i j, ∃ k, ∃ t : ℂ, mul (Cn 4) (b i) (b j) = t • b k) ↔
      closedN [X 0, X 1, X 2, X 3] = true := by
    rw [closed_iff, ← hX]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [inT_iff, ← hX]
    simp only [hmul]
    constructor
    · rintro ⟨k, t, ht⟩
      rw [hb k, smul_smul] at ht
      have hV' : vecC (vm (X i) (X j)) = ((s i * s j)⁻¹ * (t * s k)) • vecC (X k) := by
        rw [mul_smul, ← ht, smul_smul, inv_mul_cancel₀ (mul_ne_zero (hs i) (hs j)), one_smul]
      rcases (prop_iff (bd_vm (hB i) (hB j)) (hB k) (hN k)).mp ⟨_, hV'⟩ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨k, h⟩
    · rintro (h | ⟨k, h⟩)
      · obtain ⟨t, ht⟩ := (prop_iff (bd_vm (hB i) (hB j)) (hB 0) (hN 0)).mpr (Or.inl h)
        refine ⟨0, (s i * s j) * t / s 0, ?_⟩
        rw [ht, hb 0, smul_smul, smul_smul]; congr 1; field_simp [hs 0]
      · obtain ⟨t, ht⟩ := (prop_iff (bd_vm (hB i) (hB j)) (hB k) (hN k)).mpr (Or.inr h)
        refine ⟨k, (s i * s j) * t / s k, ?_⟩
        rw [ht, hb k, smul_smul, smul_smul]; congr 1; field_simp [hs k]
  unfold IsMultBasis
  rw [hLI, hcl, valid4, Bool.and_eq_true, bne_iff_ne, and_comm]

theorem KV4 : (S4.all fun a => S4.all fun b => S4.all fun c => S4.all fun d =>
    !isNorm (a, b, c, d) || V.contains (a, b, c, d)) = true := by decide +kernel
theorem KV3 : (S3.all fun a => S3.all fun b => S3.all fun c => S3.all fun d =>
    !isNorm (a, b, c, d) || V.contains (a, b, c, d)) = true := by decide +kernel
theorem KVb : (V.all fun x => isNorm x && decide (x.1 < 13) && decide (x.2.1 < 13) && decide (x.2.2.1 < 13) &&
    decide (x.2.2.2 < 13)) = true := by decide +kernel

theorem V_bd {x : Code} (hx : x ∈ V) : Bd x ∧ isNorm x = true := by
  have := List.all_eq_true.mp KVb x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := this
  exact ⟨fun r => by fin_cases r <;> simpa [cd], h0⟩

theorem S_lt {S : List ℕ} (hS : S = S4 ∨ S = S3) : ∀ k ∈ S, k < 13 := by rcases hS with rfl | rfl <;> decide
theorem S_zero {S : List ℕ} (hS : S = S4 ∨ S = S3) : 0 ∈ S := by rcases hS with rfl | rfl <;> decide

theorem mem_V_of {S : List ℕ} (hS : S = S4 ∨ S = S3) {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hn : isNorm (a, b, c, d) = true) : (a, b, c, d) ∈ V := by
  have key : (S.all fun a => S.all fun b => S.all fun c => S.all fun d =>
      !isNorm (a, b, c, d) || V.contains (a, b, c, d)) = true := by rcases hS with rfl | rfl; exacts [KV4, KV3]
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp key a ha) b hb)
    c hc) d hd
  rw [hn, Bool.not_true, Bool.false_or] at this
  exact List.contains_iff_mem.mp this

theorem cd_mk (k : Fin 4 → ℕ) (r : Fin 4) : cd (k 0, k 1, k 2, k 3) r = k r := by fin_cases r <;> rfl

theorem piv_of {x : Code} (p : Fin 4) (hz : ∀ r : Fin 4, r.val < p.val → cd x r = 0) (h1 : cd x p = 1) :
    piv x = 1 := by
  rw [piv_eq]
  rcases p with ⟨p, hp⟩
  interval_cases p
  · have : cd x 0 = 1 := h1; simp [this]
  · have a0 := hz 0 (by simp); have : cd x 1 = 1 := h1; simp [a0, this]
  · have a0 := hz 0 (by simp); have a1 := hz 1 (by simp); have : cd x 2 = 1 := h1; simp [a0, a1, this]
  · have a0 := hz 0 (by simp); have a1 := hz 1 (by simp); have a2 := hz 2 (by simp)
    have : cd x 3 = 1 := h1; simp [a0, a1, a2, this]

theorem coords (b : Fin 4 → Fin 4 → ℂ) (hb : IsMultBasis (Cn 4) b) (a : Fin 4) :
    ∃ S : List ℕ, (S = S4 ∨ S = S3) ∧ ∀ p : Fin 4, b a p ≠ 0 → ∀ r, ∃ k ∈ S, b a r = b a p * zc k := by
  obtain ⟨d, t, hd1, hd4, hr⟩ := mb_roots b hb a
  refine ⟨if d = 3 then S3 else S4, by split_ifs <;> simp, fun p hp r => ?_⟩
  have hS : (if d = 3 then S3 else S4) = S4 ∨ (if d = 3 then S3 else S4) = S3 := by split_ifs <;> simp
  by_cases h0 : b a r = 0
  · exact ⟨0, S_zero hS, by rw [h0, zc_zero, mul_zero]⟩
  have ht : t ≠ 0 := by rw [← hr p hp]; exact pow_ne_zero _ hp
  have hz : (b a r / b a p) ^ d = 1 := by rw [div_pow, hr r h0, hr p hp, div_self ht]
  have fin : ∀ z : ℂ, z = b a r / b a p → ∀ k, z = zc k → b a r = b a p * zc k := by
    rintro z rfl k hk; rw [← hk]; field_simp
  by_cases d3 : d = 3
  · subst d3
    obtain ⟨k, hk, -, hzk⟩ := root3 _ hz
    exact ⟨k, by simpa using hk, fin _ rfl k hzk⟩
  · have h4 : (b a r / b a p) ^ 4 = 1 := by
      interval_cases d
      · rw [show 4 = 1 * 4 by rfl, pow_mul, hz, one_pow]
      · rw [show 4 = 2 * 2 by rfl, pow_mul, hz, one_pow]
      · exact absurd rfl d3
      · exact hz
    obtain ⟨k, hk, -, hzk⟩ := root4 _ h4
    exact ⟨k, by simpa [d3] using hk, fin _ rfl k hzk⟩

theorem code_of_mb (b : Fin 4 → Fin 4 → ℂ) (hb : IsMultBasis (Cn 4) b) (a : Fin 4) :
    ∃ x ∈ V, ∃ s : ℂ, s ≠ 0 ∧ b a = s • vecC x := by
  obtain ⟨S, hS, hc⟩ := coords b hb a
  have hv : b a ≠ 0 := hb.1.ne_zero a
  have build : ∀ p : Fin 4, b a p ≠ 0 → (∀ r : Fin 4, r.val < p.val → b a r = 0) → ∃ x ∈ V, ∃ s : ℂ, s ≠ 0 ∧ b a = s • vecC x := by
    intro p hp hlt
    choose k hk he using hc p hp
    have hk13 : ∀ r, k r < 13 := fun r => S_lt hS _ (hk r)
    have kz : ∀ r : Fin 4, r.val < p.val → k r = 0 := fun r hr => by
      have := he r; rw [hlt r hr] at this
      exact zc_inj (hk13 r) (by norm_num) ((mul_eq_zero.mp this.symm).resolve_left hp ▸ zc_zero.symm)
    have k1 : k p = 1 := by
      have := he p
      have h1 : zc (k p) = zc 1 := by
        rw [zc_one]; apply mul_left_cancel₀ hp; rw [mul_one]; exact this.symm
      exact zc_inj (hk13 p) (by norm_num) h1
    refine ⟨(k 0, k 1, k 2, k 3), mem_V_of hS (hk 0) (hk 1) (hk 2) (hk 3) ?_, b a p, hp, ?_⟩
    · have : piv (k 0, k 1, k 2, k 3) = 1 := piv_of p (fun r hr => by rw [cd_mk]; exact kz r hr) (by rw [cd_mk]; exact k1)
      simp [isNorm, this]
    · funext r; rw [he r]; fin_cases r <;> rfl
  by_cases h0 : b a 0 ≠ 0
  · exact build 0 h0 (fun r hr => absurd hr (by simp))
  push Not at h0
  by_cases h1 : b a 1 ≠ 0
  · exact build 1 h1 (fun r hr => by fin_cases r <;> simp_all)
  push Not at h1
  by_cases h2 : b a 2 ≠ 0
  · exact build 2 h2 (fun r hr => by fin_cases r <;> simp_all)
  push Not at h2
  have h3 : b a 3 ≠ 0 := fun h3 => hv (funext fun r => by fin_cases r <;> simp [h0, h1, h2, h3])
  exact build 3 h3 (fun r hr => by fin_cases r <;> simp_all)

theorem ind_mem (b : Fin 4 → Fin 4 → ℂ) (hb : IsMultBasis (Cn 4) b) (X : Fin 4 → Code)
    (hB : ∀ a, Bd (X a)) (hN : ∀ a, isNorm (X a) = true) (s : Fin 4 → ℂ) (hs : ∀ a, s a ≠ 0)
    (hbX : ∀ a, b a = s a • vecC (X a)) (a : Fin 4) : ∃ k, ind (X a) = X k := by
  obtain ⟨d, t, hd1, hd4, hr⟩ := mb_roots b hb a
  obtain ⟨k, s', hk⟩ := pow_on_line b hb a (d - 1)
  rw [show d - 1 + 1 = d by omega] at hk
  have hz : ∀ r, b a r = 0 ↔ cd (X a) r = 0 := fun r => by
    rw [hbX]; simp only [Pi.smul_apply, smul_eq_mul, vecC, mul_eq_zero, hs a, false_or]
    exact ⟨fun h => zc_inj (hB a r) (by norm_num) (h.trans zc_zero.symm), fun h => by rw [h, zc_zero]⟩
  have hpow : vpow (b a) d = t • vecC (ind (X a)) := by
    funext r
    simp only [vpow, Pi.smul_apply, smul_eq_mul, vecC, cd_ind]
    by_cases h0 : cd (X a) r = 0
    · rw [(hz r).mpr h0, h0]; simp [c1, zc_zero]; omega
    · rw [hr r (fun h => h0 ((hz r).mp h))]; simp [c1, h0, zc_one]
  obtain ⟨p, hp⟩ := pivot (hN a)
  have hbp : b a p ≠ 0 := fun h => by rw [(hz p).mp h] at hp; exact absurd hp (by norm_num)
  have ht : t ≠ 0 := by rw [← hr p hbp]; exact pow_ne_zero _ hbp
  have hv : vecC (ind (X a)) = (t⁻¹ * (s' * s k)) • vecC (X k) := by
    rw [mul_smul, ← smul_smul, ← hbX, ← hk, hpow, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hnI : isNorm (ind (X a)) = true := by
    have : piv (X a) = 1 := by simpa [isNorm] using hN a
    simp [isNorm, piv_ind _ (hB a), this, c1]
  rcases (prop_iff (bd_ind (hB a)) (hB k) (hN k)).mp ⟨_, hv⟩ with h | h
  · rw [isZ_iff] at h; have := h p; rw [cd_ind, hp] at this; simp [c1] at this
  · exact ⟨k, (nrm_self (bd_ind (hB a)) hnI).symm.trans h⟩

noncomputable def lineOf (x : Code) : Submodule ℂ (Fin 4 → ℂ) := ℂ ∙ vecC x
noncomputable def lineSet (T : Code × Code × Code × Code) : Set (Submodule ℂ (Fin 4 → ℂ)) :=
  {lineOf T.1, lineOf T.2.1, lineOf T.2.2.1, lineOf T.2.2.2}

theorem isZ_false {x : Code} (hn : isNorm x = true) : isZ x = false := by
  by_contra h; rw [Bool.not_eq_false, isZ_iff] at h
  have hp : piv x = 1 := by simpa [isNorm] using hn
  rw [piv_eq] at hp; simp [h] at hp

theorem lineOf_inj {x y : Code} (hx : x ∈ V) (hy : y ∈ V) (h : lineOf x = lineOf y) : x = y := by
  have hm : vecC x ∈ ℂ ∙ vecC y := by rw [← lineOf, ← h]; exact Submodule.mem_span_singleton_self _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨bx, nx⟩ := V_bd hx; obtain ⟨by', ny⟩ := V_bd hy
  rcases (prop_iff bx by' ny).mp ⟨t, ht.symm⟩ with hz | he
  · rw [isZ_false nx] at hz; exact absurd hz (by decide)
  · rw [← he, nrm_self bx nx]

theorem key_inj {x y : Code} (hx : Bd x) (hy : Bd y) (h : key x = key y) : x = y := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨a', b', c', d'⟩ := y
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  have h0' := hy 0; have h1' := hy 1; have h2' := hy 2; have h3' := hy 3
  simp [cd] at h0 h1 h2 h3 h0' h1' h2' h3'
  simp only [key] at h
  simp only [Prod.mk.injEq]; omega

theorem key_ind_le (x : Code) : key (ind x) ≤ key x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [key, ind]
  have := c1_le a; have := c1_le b; have := c1_le c; have := c1_le d; omega

theorem det4_row {x y z w : Code} (h : x = y ∨ y = z ∨ z = w) : det4 x y z w = (0, 0, 0, 0) := by
  rw [← ev_eq_zero, ← det_vecC]
  rcases h with rfl | rfl | rfl
  · exact Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl

theorem lvl_of (Y : Fin 4 → Code) (hY : StrictMono (fun i => key (Y i)))
    (hcl : ∀ i j, isZ (vm (Y i) (Y j)) = true ∨ ∃ k, nrm (vm (Y i) (Y j)) = Y k)
    (hind : ∀ i, ∃ j, j ≤ i ∧ ind (Y i) = Y j) (m : Fin 4) (T : List Code)
    (hT : ∀ e, e ∈ T ↔ ∃ i, i ≤ m ∧ Y i = e) : lvl T (Y m) = true := by
  unfold lvl; rw [Bool.and_eq_true]; constructor
  · obtain ⟨j, hj, he⟩ := hind m
    rw [List.contains_iff_mem, hT]; exact ⟨j, hj, he.symm⟩
  · unfold okAll; rw [List.all_eq_true]
    intro p hp
    simp only [prods, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨e, he, f, hf, rfl⟩ := hp
    obtain ⟨i, -, rfl⟩ := (hT e).mp he
    obtain ⟨j, -, rfl⟩ := (hT f).mp hf
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    rcases hcl i j with h | ⟨k, hk⟩
    · exact Or.inl (Or.inl h)
    · rw [hk]
      by_cases hkm : k ≤ m
      · exact Or.inl (Or.inr ((hT _).mpr ⟨k, hkm, rfl⟩))
      · exact Or.inr (hY (not_le.mp hkm))

theorem hT2 (Y : Fin 4 → Code) : ∀ e, e ∈ [Y 0, Y 1] ↔ ∃ i, i ≤ (1 : Fin 4) ∧ Y i = e := by
  intro e; constructor
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl); exacts [⟨0, by decide, rfl⟩, ⟨1, le_rfl, rfl⟩]
  · rintro ⟨i, hi, rfl⟩; fin_cases i <;> first | (simp; done) | exact absurd hi (by decide)
theorem hT3 (Y : Fin 4 → Code) : ∀ e, e ∈ [Y 0, Y 1, Y 2] ↔ ∃ i, i ≤ (2 : Fin 4) ∧ Y i = e := by
  intro e; constructor
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl); exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, le_rfl, rfl⟩]
  · rintro ⟨i, hi, rfl⟩; fin_cases i <;> first | (simp; done) | exact absurd hi (by decide)
theorem hT4 (Y : Fin 4 → Code) : ∀ e, e ∈ [Y 0, Y 1, Y 2, Y 3] ↔ ∃ i, i ≤ (3 : Fin 4) ∧ Y i = e := by
  intro e; constructor
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, le_rfl, rfl⟩]
  · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp

theorem mbl_fwd (b : Fin 4 → Fin 4 → ℂ) (hb : IsMultBasis (Cn 4) b) :
    ∃ T ∈ VL4, Set.range (fun i => ℂ ∙ b i) = lineSet T := by
  choose X hX s hs hbX using code_of_mb b hb
  have hB : ∀ a, Bd (X a) := fun a => (V_bd (hX a)).1
  have hN : ∀ a, isNorm (X a) = true := fun a => (V_bd (hX a)).2
  set σ := Tuple.sort (fun a => key (X a))
  have hmono : Monotone ((fun a => key (X a)) ∘ σ) := Tuple.monotone_sort _
  set Y : Fin 4 → Code := fun i => X (σ i) with hYdef
  have hb' : IsMultBasis (Cn 4) (b ∘ σ) := ⟨hb.1.comp σ σ.injective, fun i j => by
    obtain ⟨k, t, h⟩ := hb.2 (σ i) (σ j); exact ⟨σ.symm k, t, by simpa using h⟩⟩
  have hv : valid4 (Y 0) (Y 1) (Y 2) (Y 3) = true :=
    (mb_iff_valid Y (fun a => hB _) (fun a => hN _) (b ∘ σ) (s ∘ σ) (fun a => hs _)
      (fun a => by simp [hbX, Y])).mp hb'
  have hv' := hv; rw [valid4, Bool.and_eq_true, bne_iff_ne] at hv'
  obtain ⟨hcN, hd⟩ := hv'
  have l01 : key (Y 0) < key (Y 1) := by
    refine lt_of_le_of_ne (hmono (show (0 : Fin 4) ≤ 1 by decide)) fun e => hd ?_
    exact det4_row (Or.inl (key_inj (hB _) (hB _) e))
  have l12 : key (Y 1) < key (Y 2) := by
    refine lt_of_le_of_ne (hmono (show (1 : Fin 4) ≤ 2 by decide)) fun e => hd ?_
    exact det4_row (Or.inr (Or.inl (key_inj (hB _) (hB _) e)))
  have l23 : key (Y 2) < key (Y 3) := by
    refine lt_of_le_of_ne (hmono (show (2 : Fin 4) ≤ 3 by decide)) fun e => hd ?_
    exact det4_row (Or.inr (Or.inr (key_inj (hB _) (hB _) e)))
  have hY : StrictMono (fun i => key (Y i)) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i; exacts [l01, l12, l23]
  have hind : ∀ i, ∃ j, j ≤ i ∧ ind (Y i) = Y j := by
    intro i
    obtain ⟨k, hk⟩ := ind_mem b hb X hB hN s hs hbX (σ i)
    refine ⟨σ.symm k, ?_, by simp [Y, hk]⟩
    by_contra hlt; push Not at hlt
    have h1 := hY hlt
    have h2 := key_ind_le (Y i)
    simp only [Y, Equiv.apply_symm_apply] at h1 h2
    rw [hk] at h2; omega
  have hcl : ∀ i j, isZ (vm (Y i) (Y j)) = true ∨ ∃ k, nrm (vm (Y i) (Y j)) = Y k := by
    intro i j
    have hYv : ![Y 0, Y 1, Y 2, Y 3] = Y := by funext a; fin_cases a <;> rfl
    have := (closed_iff _ _ _ _).mp hcN i j
    rw [inT_iff, hYv] at this; exact this
  have hY0 : Y 0 ∈ xs := by
    obtain ⟨j, hj, he⟩ := hind 0
    rw [Fin.le_zero_iff] at hj; subst hj
    exact List.mem_filter.mpr ⟨hX _, by simp [he]⟩
  have habove : ∀ i j : Fin 4, i < j → Y j ∈ above (Y i) := fun i j hij =>
    List.mem_filter.mpr ⟨hX _, decide_eq_true (hY hij)⟩
  have h2 := List.all_eq_true.mp K2a (Y 0) hY0
  have h2' := List.all_eq_true.mp h2 (Y 1) (habove 0 1 (by decide))
  rw [lvl_of Y hY hcl hind 1 _ (hT2 Y), Bool.not_true, Bool.false_or] at h2'
  have hP : P3 (Y 0) (Y 1) = true := List.all_eq_true.mp K2b _ (List.contains_iff_mem.mp h2')
  have h3 := List.all_eq_true.mp hP (Y 2) (habove 1 2 (by decide))
  rw [lvl_of Y hY hcl hind 2 _ (hT3 Y), Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 (Y 3) (habove 2 3 (by decide))
  have hi4 := lvl_of Y hY hcl hind 3 _ (hT4 Y)
  rw [lvl, Bool.and_eq_true] at hi4
  rw [hi4.1, hv, Bool.and_true, Bool.not_true, Bool.false_or] at h4
  refine ⟨(Y 0, Y 1, Y 2, Y 3), List.contains_iff_mem.mp h4, ?_⟩
  have hl : ∀ a, ℂ ∙ b a = lineOf (X a) := fun a => by
    rw [hbX, lineOf, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (hs a))]
  rw [← σ.surjective.range_comp]
  ext M; simp only [Set.mem_range, Function.comp, hl, Fin.exists_fin_succ, lineSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  simp [Y, eq_comm, or_assoc]

theorem f3_of {T : Code × Code × Code × Code} (hT : T ∈ VL4) :
    valid4 T.1 T.2.1 T.2.2.1 T.2.2.2 = true ∧ T.1 ∈ V ∧ T.2.1 ∈ V ∧ T.2.2.1 ∈ V ∧ T.2.2.2 ∈ V ∧
      key T.1 < key T.2.1 ∧ key T.2.1 < key T.2.2.1 ∧ key T.2.2.1 < key T.2.2.2 := by
  have := List.all_eq_true.mp K3 T hT
  simp only [f3, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem mbl_eq : MBLines (Cn 4) = lineSet '' {T | T ∈ VL4} := by
  ext L; constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨T, hT, he⟩ := mbl_fwd b hb
    exact ⟨T, hT, he.symm⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hv, m1, m2, m3, m4, -⟩ := f3_of hT
    set X : Fin 4 → Code := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
    have hXV : ∀ a, X a ∈ V := fun a => by fin_cases a <;> assumption
    refine ⟨fun a => vecC (X a), (mb_iff_valid X (fun a => (V_bd (hXV a)).1) (fun a => (V_bd (hXV a)).2) _
      (fun _ => 1) (fun _ => one_ne_zero) fun a => by simp).mpr hv, ?_⟩
    ext M; simp only [lineSet, lineOf, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Fin.exists_fin_succ]
    simp [X, eq_comm, or_assoc]

theorem nmb_C4 : NMB (Cn 4) = 444 := by
  classical
  have hinj : Set.InjOn lineSet {T | T ∈ VL4} := by
    intro T hT T' hT' h
    obtain ⟨-, a1, a2, a3, a4, o1, o2, o3⟩ := f3_of hT
    obtain ⟨-, b1, b2, b3, b4, p1, p2, p3⟩ := f3_of hT'
    have mem : ∀ x ∈ V, ∀ U : Code × Code × Code × Code, U.1 ∈ V → U.2.1 ∈ V → U.2.2.1 ∈ V →
        U.2.2.2 ∈ V → lineOf x ∈ lineSet U →
        key x = key U.1 ∨ key x = key U.2.1 ∨ key x = key U.2.2.1 ∨ key x = key U.2.2.2 := by
      intro x hx U u1 u2 u3 u4 hm
      simp only [lineSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with e | e | e | e
      · exact Or.inl (by rw [lineOf_inj hx u1 e])
      · exact Or.inr (Or.inl (by rw [lineOf_inj hx u2 e]))
      · exact Or.inr (Or.inr (Or.inl (by rw [lineOf_inj hx u3 e])))
      · exact Or.inr (Or.inr (Or.inr (by rw [lineOf_inj hx u4 e])))
    have f1 := mem _ a1 T' b1 b2 b3 b4 (h ▸ by simp [lineSet])
    have f2 := mem _ a2 T' b1 b2 b3 b4 (h ▸ by simp [lineSet])
    have f3' := mem _ a3 T' b1 b2 b3 b4 (h ▸ by simp [lineSet])
    have f4 := mem _ a4 T' b1 b2 b3 b4 (h ▸ by simp [lineSet])
    have g1 := mem _ b1 T a1 a2 a3 a4 (h.symm ▸ by simp [lineSet])
    have g2 := mem _ b2 T a1 a2 a3 a4 (h.symm ▸ by simp [lineSet])
    have g3 := mem _ b3 T a1 a2 a3 a4 (h.symm ▸ by simp [lineSet])
    have g4 := mem _ b4 T a1 a2 a3 a4 (h.symm ▸ by simp [lineSet])
    have e1 : key T.1 = key T'.1 := by
      rcases f1 with h | h | h | h <;> rcases g1 with h' | h' | h' | h' <;> omega
    have e2 : key T.2.1 = key T'.2.1 := by
      rcases f2 with h | h | h | h <;> rcases g2 with h' | h' | h' | h' <;> omega
    have e3 : key T.2.2.1 = key T'.2.2.1 := by
      rcases f3' with h | h | h | h <;> rcases g3 with h' | h' | h' | h' <;> omega
    have e4 : key T.2.2.2 = key T'.2.2.2 := by
      rcases f4 with h | h | h | h <;> rcases g4 with h' | h' | h' | h' <;> omega
    obtain ⟨x1, x2, x3, x4⟩ := T; obtain ⟨y1, y2, y3, y4⟩ := T'
    simp only [Prod.mk.injEq]
    exact ⟨key_inj (V_bd a1).1 (V_bd b1).1 e1, key_inj (V_bd a2).1 (V_bd b2).1 e2,
      key_inj (V_bd a3).1 (V_bd b3).1 e3, key_inj (V_bd a4).1 (V_bd b4).1 e4⟩
  have hnd : VL4.Nodup := by
    have hp := List.isChain_iff_pairwise.mp K4
    exact hp.imp (fun h e => by rw [e] at h; exact lt_irrefl _ h)
  rw [NMB, mbl_eq, hinj.encard_image]
  have : {T | T ∈ VL4} = (VL4.toFinset : Set (Code × Code × Code × Code)) := by ext; simp
  rw [this, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnd, K5]; rfl
end C4

theorem prop_41e.proved : prop_41e.Claim := C4.nmb_C4
end MBLean
