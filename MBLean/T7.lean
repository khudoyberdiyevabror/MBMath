import MBLean.T6
import MBLean.S2
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! Lemma 25. -/
set_option linter.all false
namespace MBLean
open Function Polynomial

theorem quad_noroot (A B E : ℂ) (h : ∀ s : ℂ, A * s ^ 2 + B * s + E ≠ 0) : A = 0 ∧ B = 0 ∧ E ≠ 0 := by
  by_cases hA : A = 0
  · subst hA
    by_cases hB : B = 0
    · subst hB; exact ⟨rfl, rfl, by simpa using h 0⟩
    · exact absurd (by field_simp; ring) (h (-E / B))
  · obtain ⟨z, hz⟩ := Complex.exists_root (f := C A * X ^ 2 + C B * X + C E)
      (by rw [degree_quadratic hA]; norm_num)
    exact absurd (by simpa using hz) (h z)

theorem cubic_noroot (A B C' E : ℂ) (h : ∀ s : ℂ, A * s ^ 3 + B * s ^ 2 + C' * s + E ≠ 0) :
    A = 0 ∧ B = 0 ∧ C' = 0 := by
  by_cases hA : A = 0
  · subst hA
    have := quad_noroot B C' E (fun s => by simpa using h s)
    exact ⟨rfl, this.1, this.2.1⟩
  · obtain ⟨z, hz⟩ := Complex.exists_root (f := C A * X ^ 3 + C B * X ^ 2 + C C' * X + C E)
      (by rw [degree_cubic hA]; norm_num)
    exact absurd (by simpa using hz) (h z)

def D2 (x y : Fin 2 → ℂ) : ℂ := x 0 * y 1 - x 1 * y 0

/-- Coordinates of `w` in the basis `x, y`. -/
noncomputable def co (x y w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(w 0 * y 1 - w 1 * y 0) / D2 x y, (x 0 * w 1 - x 1 * w 0) / D2 x y]

theorem decomp {x y : Fin 2 → ℂ} (hD : D2 x y ≠ 0) (w : Fin 2 → ℂ) :
    w = co x y w 0 • x + co x y w 1 • y := by
  funext k; fin_cases k <;> simp [co] <;> field_simp <;> simp [D2] <;> ring

theorem co_lin {x y : Fin 2 → ℂ} (hD : D2 x y ≠ 0) (s t : ℂ) :
    co x y (s • x + t • y) = ![s, t] := by
  funext k; fin_cases k <;> simp [co] <;> field_simp <;> simp [D2] <;> ring

/-- The table of `c` in the basis `x, y`. -/
noncomputable def tabOf (c : SC 2) (x y : Fin 2 → ℂ) : SC 2 :=
  fun i j => co x y (mul c (![x, y] i) (![x, y] j))

def Mxy (x y : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![x 0, y 0], ![x 1, y 1]]

theorem Mxy_mulVec (x y u : Fin 2 → ℂ) : (Mxy x y).mulVec u = u 0 • x + u 1 • y := by
  funext k; fin_cases k <;> simp [Mxy, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem inBasis_tabOf (c : SC 2) {x y : Fin 2 → ℂ} (hD : D2 x y ≠ 0) :
    InBasis c (tabOf c x y) (Mxy x y) := by
  refine ⟨?_, fun u v => ?_⟩
  · rw [isUnit_iff_ne_zero]; simp only [Mxy, Matrix.det_fin_two, Matrix.of_apply]; simp; intro h; apply hD; simp only [D2]; linear_combination h
  · rw [Mxy_mulVec, Mxy_mulVec, Mxy_mulVec]
    simp only [mul_add_left, mul_add_right, mul_smul_left, mul_smul_right]
    have h : ∀ i j, mul c (![x, y] i) (![x, y] j) = tabOf c x y i j 0 • x + tabOf c x y i j 1 • y :=
      fun i j => decomp hD _
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
    rw [h00, h01, h10, h11]
    funext k; simp only [mul2_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem inBasis_trans {c d e : SC 2} {P Q : Matrix (Fin 2) (Fin 2) ℂ} (h1 : InBasis c d P)
    (h2 : InBasis d e Q) : InBasis c e (P * Q) := by
  refine ⟨by rw [Matrix.det_mul]; exact h1.1.mul h2.1, fun u v => ?_⟩
  rw [← Matrix.mulVec_mulVec, h2.2, h1.2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem inBasis_op {c d : SC 2} {P : Matrix (Fin 2) (Fin 2) ℂ} (h : InBasis c d P) :
    InBasis (op c) (op d) P :=
  ⟨h.1, fun u v => by rw [mul_op, mul_op]; exact h.2 v u⟩

theorem hasMB_of_inBasis {c d : SC 2} {P : Matrix (Fin 2) (Fin 2) ℂ} (h : InBasis c d P)
    (hd : HasMultBasis d) : HasMultBasis c := by
  obtain ⟨b, hb⟩ := hd
  have hinj : Injective P.mulVecLin := by
    intro u v huv
    have := congrArg (P⁻¹).mulVec huv
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at this
    rwa [Matrix.nonsing_inv_mul _ h.1, Matrix.one_mulVec, Matrix.one_mulVec] at this
  refine ⟨fun i => P.mulVec (b i), hb.1.map' P.mulVecLin (LinearMap.ker_eq_bot.mpr hinj),
    fun i j => ?_⟩
  obtain ⟨k, t, hk⟩ := hb.2 i j
  exact ⟨k, t, by rw [← h.2, hk, Matrix.mulVec_smul]⟩

def hyp5 (d : SC 2) : Prop := hypA d ∨ hypB d ∨ hypC d ∨ hypD d ∨ hypE d

/-- Case (f) of the proof of Corollary 26: `x² = λx`, `xy = by`, `yx = (λ-b)y`, `y² = εx`. -/
def hypF (d : SC 2) : Prop :=
  d 0 0 1 = 0 ∧ d 0 1 0 = 0 ∧ d 1 0 0 = 0 ∧ d 1 1 1 = 0 ∧ d 0 1 1 + d 1 0 1 = d 0 0 0

def hyp6 (d : SC 2) : Prop := hyp5 d ∨ hypF d

/-- The conclusion of the proof of Lemma 25, keeping the shape of the multiplicative basis. -/
def Goal25 (c : SC 2) : Prop :=
  ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (d : SC 2), (InBasis c d P ∧ hyp6 d) ∨ (InBasis (op c) d P ∧ hyp6 d)

theorem inBasis_one (c : SC 2) : InBasis c c 1 := ⟨by simp, fun u v => by simp⟩

theorem goal_of_inBasis {c d : SC 2} {P : Matrix (Fin 2) (Fin 2) ℂ} (h : InBasis c d P)
    (hd : Goal25 d) : Goal25 c := by
  rcases hd with ⟨Q, e, ⟨hQ, he⟩ | ⟨hQ, he⟩⟩
  · exact ⟨P * Q, e, Or.inl ⟨inBasis_trans h hQ, he⟩⟩
  · exact ⟨P * Q, e, Or.inr ⟨inBasis_trans (inBasis_op h) hQ, he⟩⟩

theorem goal_op {c : SC 2} (h : Goal25 (op c)) : Goal25 c := by
  have hop : op (op c) = c := rfl
  rcases h with ⟨Q, e, ⟨hQ, he⟩ | ⟨hQ, he⟩⟩
  · exact ⟨Q, e, Or.inr ⟨hQ, he⟩⟩
  · exact ⟨Q, e, Or.inl ⟨hop ▸ hQ, he⟩⟩

theorem mul_e (d : SC 2) (u v : Fin 2 → ℂ) (k : Fin 2) :
    mul d u v k = u 0 * v 0 * d 0 0 k + u 0 * v 1 * d 0 1 k + u 1 * v 0 * d 1 0 k + u 1 * v 1 * d 1 1 k :=
  by rw [mul2_apply]; ring

theorem g_hyp {d : SC 2} (h : hyp5 d) : Goal25 d := ⟨1, d, Or.inl ⟨inBasis_one d, Or.inl h⟩⟩

theorem g_F {d : SC 2} (h : hypF d) : Goal25 d := ⟨1, d, Or.inl ⟨inBasis_one d, Or.inr h⟩⟩

theorem g_tab (d : SC 2) (x y : Fin 2 → ℂ) (hD : D2 x y ≠ 0) (h : Goal25 (tabOf d x y)) :
    Goal25 d :=
  goal_of_inBasis (inBasis_tabOf d hD) h

theorem op_apply (d : SC 2) (i j k : Fin 2) : op d i j k = d j i k := rfl

theorem mb_of_zeros (d : SC 2) (h1 : d 0 0 1 = 0) (h2 : d 0 1 0 = 0) (h3 : d 1 0 0 = 0)
    (h4 : d 1 1 1 = 0) : HasMultBasis d := by
  have : d = tabT ![![0, 1], ![1, 0]] ![![d 0 0 0, d 0 1 1], ![d 1 0 1, d 1 1 0]] := by
    funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tabT, h1, h2, h3, h4]
  rw [this]; exact ⟨_, tabT_std _ _⟩

/-- Two special lines of the same type: hypothesis (B). -/
theorem lemS (d : SC 2) (h1 : d 0 0 1 = 0) (h2 : d 1 1 0 = 0) (h3 : d 0 0 0 = 0 ↔ d 1 1 1 = 0) :
    Goal25 d := by
  by_cases h0 : d 0 0 0 = 0
  · exact g_hyp (Or.inr (Or.inl ⟨h1, h2, by rw [h0, h3.mp h0]⟩))
  · have h1' : d 1 1 1 ≠ 0 := fun h => h0 (h3.mpr h)
    refine g_tab d ![(d 0 0 0)⁻¹, 0] ![0, (d 1 1 1)⁻¹] (by simp [D2, h0, h1'])
      (g_hyp (Or.inr (Or.inl ?_)))
    refine ⟨?_, ?_, ?_⟩ <;> simp [tabOf, co, D2, mul_e, h1, h2] <;> field_simp

theorem lemC1a (d : SC 2) (h1 : d 0 0 1 = 0) (h2 : d 1 1 0 = 0) (h3 : d 1 1 1 = 0)
    (h0 : d 0 0 0 ≠ 0) (ha : d 0 1 0 ≠ 0) : Goal25 d := by
  refine g_tab d ![d 0 1 0 / d 0 0 0, 0] ![0, 1] (by simp [D2, h0, ha])
    (g_hyp (Or.inr (Or.inr (Or.inl ?_))))
  refine ⟨?_, ?_, ?_⟩ <;> simp [tabOf, co, D2, mul_e, h1, h2, h3] <;> field_simp <;> ring

/-- Case 1 of the proof: an idempotent-type line and a nil line. -/
theorem lemC1 (d : SC 2) (h1 : d 0 0 1 = 0) (h2 : d 1 1 0 = 0) (h3 : d 1 1 1 = 0)
    (h0 : d 0 0 0 ≠ 0) : Goal25 d := by
  by_cases ha : d 0 1 0 = 0
  · by_cases hc : d 1 0 0 = 0
    · refine g_tab d ![0, 1] ![1, 0] (by simp [D2]) (g_hyp (Or.inl ?_))
      refine ⟨?_, ?_, ?_⟩ <;> simp [tabOf, co, D2, mul_e, h1, h2, h3, ha, hc]
    · exact goal_op (lemC1a (op d) h1 h2 h3 h0 hc)
  · exact lemC1a d h1 h2 h3 h0 ha

theorem lemD (d : SC 2) (h1 : d 0 0 1 = 0) (hA : d 0 1 1 + d 1 0 1 = d 0 0 0)
    (hB : d 1 1 1 = d 0 1 0 + d 1 0 0) (κ : ℂ) (hκ : κ * d 0 0 0 = -(d 0 1 0 + d 1 0 0))
    (ha : d 0 1 0 + κ * d 1 0 1 ≠ 0) (hb : d 0 1 1 ≠ 0) : Goal25 d := by
  obtain ⟨m, hm⟩ : ∃ m, m * (d 0 1 0 + κ * d 1 0 1) = -d 0 1 1 :=
    ⟨-d 0 1 1 / (d 0 1 0 + κ * d 1 0 1), by field_simp⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hb hm
  refine g_tab d ![1, 0] ![m * κ, m] (by simp [D2, hm0]) (g_hyp (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
  refine ⟨?_, ?_, ?_⟩ <;> simp [tabOf, co, D2, mul_e, h1] <;> field_simp
  · left; linear_combination m ^ 2 * (κ * hA + hB + hκ)
  · linear_combination hm - m * κ * hA

theorem lemMB2 (d : SC 2) (h1 : d 0 0 1 = 0) (hA : d 0 1 1 + d 1 0 1 = d 0 0 0)
    (hB : d 1 1 1 = d 0 1 0 + d 1 0 0) (κ : ℂ) (hκ : κ * d 0 0 0 = -(d 0 1 0 + d 1 0 0))
    (ha : d 0 1 0 + κ * d 1 0 1 = 0) : Goal25 d := by
  refine g_tab d ![1, 0] ![κ, 1] (by simp [D2]) (g_F ⟨?_, ?_, ?_, ?_, ?_⟩) <;>
    simp [tabOf, co, D2, mul_e, h1]
  · linear_combination ha - κ * hA
  · linear_combination hκ - ha
  · linear_combination κ * hA + hB + hκ
  · linear_combination hA

theorem lemE (d : SC 2) (h1 : d 0 0 1 = 0) (hA : d 0 1 1 + d 1 0 1 = 0)
    (hB : d 1 1 1 = d 0 1 0 + d 1 0 0) (he : d 1 1 0 ≠ 0) (hb : d 0 1 1 ≠ 0) (h0 : d 0 0 0 = 0) :
    Goal25 d := by
  obtain ⟨κ, hκ⟩ : ∃ κ, (d 1 0 0 + d 0 1 1 * κ) * (d 0 1 0 - d 0 1 1 * κ) + d 0 1 1 * d 1 1 0 = 0 := by
    by_contra hno; push Not at hno
    have := quad_noroot (-(d 0 1 1) ^ 2) (d 0 1 1 * (d 0 1 0 - d 1 0 0))
      (d 1 0 0 * d 0 1 0 + d 0 1 1 * d 1 1 0) (fun s => by
        have := hno s; intro h; apply this; linear_combination h)
    exact hb (by simpa using this.1)
  have hc : d 1 0 0 + d 0 1 1 * κ ≠ 0 := by
    intro h; rw [h, zero_mul, zero_add] at hκ; exact mul_ne_zero hb he hκ
  obtain ⟨m, hm⟩ : ∃ m, m * d 1 1 0 = d 1 0 0 + d 0 1 1 * κ := ⟨_, div_mul_cancel₀ _ he⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hc hm.symm
  refine g_tab d ![1, 0] ![m * κ, m] (by simp [D2, hm0]) (g_hyp (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [tabOf, co, D2, mul_e, h1, h0] <;> field_simp
  · rcases mul_eq_zero.mp (show (d 0 1 1 + m * (d 0 1 0 - d 0 1 1 * κ)) * d 1 1 0 = 0 by
      linear_combination hκ + (d 0 1 0 - d 0 1 1 * κ) * hm) with h | h
    · linear_combination h
    · exact absurd h he
  · linear_combination hm + (κ - m * κ ^ 2) * hA - m * κ * hB

/-- Case 2 of the proof: a single special line. -/
theorem lemCase2 (d : SC 2) (h1 : d 0 0 1 = 0) (hA : d 0 1 1 + d 1 0 1 = d 0 0 0)
    (hB : d 1 1 1 = d 0 1 0 + d 1 0 0) (he : d 1 1 0 ≠ 0) : Goal25 d := by
  by_cases h0 : d 0 0 0 = 0
  · by_cases hb : d 0 1 1 = 0
    · exact g_hyp (Or.inl ⟨h1, hb, by linear_combination hA - hb + h0⟩)
    · exact lemE d h1 (by rw [hA, h0]) hB he hb h0
  · set κ := -(d 0 1 0 + d 1 0 0) / d 0 0 0 with hκdef
    have hκ : κ * d 0 0 0 = -(d 0 1 0 + d 1 0 0) := by rw [hκdef]; field_simp
    by_cases ha : d 0 1 0 + κ * d 1 0 1 = 0
    · exact lemMB2 d h1 hA hB κ hκ ha
    · by_cases hb : d 0 1 1 = 0
      · have hdd : d 1 0 1 = d 0 0 0 := by rw [← hA, hb, zero_add]
        refine goal_op (lemD (op d) h1 (by simp only [op_apply]; linear_combination hA)
          (by simp only [op_apply]; linear_combination hB) κ
          (by simp only [op_apply]; linear_combination hκ) ?_ (by simp only [op_apply]; rwa [hdd]))
        simp only [op_apply, hb, mul_zero, add_zero]
        intro hc; apply ha; rw [hdd]; linear_combination hκ - hc
      · exact lemD d h1 hA hB κ hκ ha hb

/-- `Q ≡ 0`: every line is special. -/
theorem lemQ0 (d : SC 2) (h1 : d 0 0 1 = 0) (hA : d 0 1 1 + d 1 0 1 = d 0 0 0)
    (hB : d 1 1 1 = d 0 1 0 + d 1 0 0) (he : d 1 1 0 = 0) : Goal25 d := by
  by_cases h0 : d 0 0 0 = 0
  · by_cases hac : d 0 1 0 + d 1 0 0 = 0
    · exact lemS d h1 he ⟨fun _ => by rw [hB, hac], fun _ => h0⟩
    · refine g_tab d ![0, 1] ![1, 1] (by simp [D2]) (lemS _ ?_ ?_ ?_) <;>
        simp [tabOf, co, D2, mul_e, h1, he, h0]
      · linear_combination -hB - hA - h0
      · rw [hB]; constructor <;> intro h <;> exact absurd (by first | linear_combination h | linear_combination -h) hac
  · obtain ⟨κ, hκ⟩ : ∃ κ, d 0 0 0 * κ + d 0 1 0 + d 1 0 0 = 1 :=
      ⟨(1 - d 0 1 0 - d 1 0 0) / d 0 0 0, by field_simp; ring⟩
    refine g_tab d ![1, 0] ![κ, 1] (by simp [D2]) (lemS _ ?_ ?_ ?_) <;>
      simp [tabOf, co, D2, mul_e, h1, he, h0]
    · linear_combination -κ ^ 2 * hA - κ * hB
    · intro h; exact one_ne_zero (by linear_combination h - hκ - κ * hA - hB : (1 : ℂ) = 0)

/-- Two independent special lines (after the basis change `x = e₀`, `y = e₁` is special). -/
theorem lemTwo (d : SC 2) (h1 : d 0 0 1 = 0) (h2 : d 1 1 0 = 0) : Goal25 d := by
  by_cases h3 : d 0 0 0 = 0 ↔ d 1 1 1 = 0
  · exact lemS d h1 h2 h3
  · by_cases h0 : d 0 0 0 = 0
    · have h4 : d 1 1 1 ≠ 0 := fun h => h3 ⟨fun _ => h, fun _ => h0⟩
      refine g_tab d ![0, 1] ![1, 0] (by simp [D2]) (lemC1 _ ?_ ?_ ?_ ?_) <;>
        simp [tabOf, co, D2, mul_e, h1, h2, h0, h4]
    · have h4 : d 1 1 1 = 0 := by by_contra h; exact h3 ⟨fun h' => absurd h' h0, fun h' => absurd h' h⟩
      exact lemC1 d h1 h2 h4 h0

/-- The table after the first special line has been made the first basis vector. -/
theorem step1 (d : SC 2) (h1 : d 0 0 1 = 0) : Goal25 d := by
  by_cases hAB : d 0 1 1 + d 1 0 1 - d 0 0 0 = 0 ∧ d 1 1 1 - d 0 1 0 - d 1 0 0 = 0
  · have hA : d 0 1 1 + d 1 0 1 = d 0 0 0 := by linear_combination hAB.1
    have hB : d 1 1 1 = d 0 1 0 + d 1 0 0 := by linear_combination hAB.2
    by_cases he : d 1 1 0 = 0
    · exact lemQ0 d h1 hA hB he
    · exact lemCase2 d h1 hA hB he
  · obtain ⟨s, hs⟩ : ∃ s, (d 0 1 1 + d 1 0 1 - d 0 0 0) * s ^ 2 + (d 1 1 1 - d 0 1 0 - d 1 0 0) * s
        + (-d 1 1 0) = 0 := by
      by_contra hno; push Not at hno
      have := quad_noroot _ _ _ hno
      exact hAB ⟨this.1, this.2.1⟩
    refine g_tab d ![1, 0] ![s, 1] (by simp [D2]) (lemTwo _ ?_ ?_) <;>
      simp [tabOf, co, D2, mul_e, h1]
    linear_combination -hs

theorem goal25_all (c : SC 2) : Goal25 c := by
  by_cases h1 : c 0 0 1 = 0
  · exact step1 c h1
  · obtain ⟨s, hs⟩ : ∃ s, c 0 0 1 * s ^ 3 + (c 0 1 1 + c 1 0 1 - c 0 0 0) * s ^ 2 +
        (c 1 1 1 - c 0 1 0 - c 1 0 0) * s + (-c 1 1 0) = 0 := by
      by_contra hno; push Not at hno
      exact h1 (cubic_noroot _ _ _ _ hno).1
    refine g_tab c ![s, 1] ![1, 0] (by simp [D2]) (step1 _ ?_)
    simp [tabOf, co, D2, mul_e]
    linear_combination hs

theorem lem_25.proved : lem_25.Claim := by
  intro c
  obtain ⟨P, d, ⟨hP, hd⟩ | ⟨hP, hd⟩⟩ := goal25_all c
  · rcases hd with hd | hd
    · exact Or.inr ⟨P, d, Or.inl ⟨hP, hd⟩⟩
    · exact Or.inl (hasMB_of_inBasis hP (mb_of_zeros d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1))
  · rcases hd with hd | hd
    · exact Or.inr ⟨P, d, Or.inr ⟨hP, hd⟩⟩
    · obtain ⟨b, hb⟩ := hasMB_of_inBasis hP (mb_of_zeros d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1)
      exact Or.inl ⟨b, hb.1, fun i j => by
        obtain ⟨k, t, h⟩ := hb.2 j i; exact ⟨k, t, by rw [← h, mul_op]⟩⟩
end MBLean
