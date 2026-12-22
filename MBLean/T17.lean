import MBLean.T15
/-! # Remark 7: the two-dimensional associative algebras. -/
set_option linter.all false
namespace MBLean
open Matrix

theorem assoc_eqs {c : SC 2} (h : IsAssoc c) (i j k l : Fin 2) :
    mul c (mul c (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1) l =
    mul c (Pi.single i 1) (mul c (Pi.single j 1) (Pi.single k 1)) l := by rw [h]

set_option hygiene false in
macro "aeqs" k:term:max : tactic => `(tactic| (
  have E := fun i j k' l => assoc_eqs (c := row $k α β) h i j k' l
  have E1 := E 0 0 0 0; have E2 := E 0 0 0 1; have E3 := E 0 0 1 0; have E4 := E 0 0 1 1
  have E5 := E 0 1 0 0; have E6 := E 0 1 0 1; have E7 := E 0 1 1 0; have E8 := E 0 1 1 1
  have E9 := E 1 0 0 0; have E10 := E 1 0 0 1; have E11 := E 1 0 1 0; have E12 := E 1 0 1 1
  have E13 := E 1 1 0 0; have E14 := E 1 1 0 1; have E15 := E 1 1 1 0; have E16 := E 1 1 1 1
  clear E
  simp [mul2_apply, row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13,
    A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2, Pi.single_apply] at E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16))


theorem assoc6_assoc (i : Fin 6) : IsAssoc (assoc6 i) := by
  fin_cases i <;> intro x y z <;> funext l <;> fin_cases l <;>
    simp [assoc6, mul2_apply, A05, A12, A20, tab2] <;> ring

set_option maxHeartbeats 0 in
theorem assoc6_niso : ∀ i j, i ≠ j → ¬ Iso (assoc6 i) (assoc6 j) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    (simp only [assoc6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Fin.isValue] <;> niso)

theorem iso_A21_11 : Iso (A21 1 1) (A12 1 0) := by isoT ![![1, 1], ![0, 1]]
theorem iso_A22_11 : Iso (A22 1 1) (A12 0 1) := by isoT ![![1, 1], ![0, 1]]
theorem iso_A16_11 : Iso (A12 0 0) (A16 1 1) := by isoT ![![-1, 1], ![1, 0]]
theorem iso_A16_mm : Iso (A12 0 0) (A16 (-1) (-1)) := by isoT ![![1, 1], ![1, 0]]

theorem tab_eq (c d : SC 2) (h : ∀ i j k, c i j k = d i j k) : Iso c d := by
  have : c = d := by funext i j k; exact h i j k
  subst this; exact Iso.refl _

set_option maxHeartbeats 0 in
theorem rows_assoc (k : Fin 25) (α β : ℂ) (h : IsAssoc (row k α β)) : ∃ i, Iso (row k α β) (assoc6 i) := by
  fin_cases k <;> aeqs _ <;> try (exfalso; grind)
  · exact ⟨0, Iso.refl _⟩
  · -- A12
    have ha : α = 0 ∨ α = 1 := by grind
    have hb : β = 0 ∨ β = 1 := by grind
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨1, Iso.refl _⟩
    · exact ⟨2, Iso.refl _⟩
    · exact ⟨3, Iso.refl _⟩
    · exact ⟨4, Iso.refl _⟩
  · -- A16
    have : (α = 1 ∧ β = 1) ∨ (α = -1 ∧ β = -1) := by grind
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, iso_A16_11.symm⟩
    · exact ⟨1, iso_A16_mm.symm⟩
  · -- A19
    obtain ⟨rfl, rfl⟩ : α = 1 ∧ β = 1 := by grind
    exact ⟨5, iso_A20_A19.symm⟩
  · -- A20
    have : (α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 1) := by grind
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨5, Iso.refl _⟩
    · exact ⟨5, iso_A20_A20.symm⟩
  · -- A21
    have : (α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 1) := by grind
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨5, tab_eq _ _ (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [row, assoc6, A21, A20, tab2])⟩
    · exact ⟨3, iso_A21_11⟩
  · -- A22
    have : (α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 1) := by grind
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨5, tab_eq _ _ (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [row, assoc6, A22, A20, tab2])⟩
    · exact ⟨2, iso_A22_11⟩

/-- the table of an associative algebra in a basis `x, x²` with `x³ = a x + b x²` -/
def tabXY (a b : ℂ) : SC 2 := tab2 ![0, 1] ![a, b] ![a, b] ![a * b, a + b ^ 2]

set_option maxHeartbeats 4000000 in
theorem xy_cls (a b : ℂ) : ∃ i, Iso (tabXY a b) (assoc6 i) := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      exact ⟨0, by simp only [assoc6, tabXY, Matrix.cons_val_zero]; isoT ![![0, 1], ![1, 0]]⟩
    · exact ⟨1, by
        simp only [assoc6, tabXY, Matrix.cons_val_one, Matrix.head_cons]
        isoT ![![1, b], ![0, b ^ 2]]⟩
  · by_cases hd : b ^ 2 + 4 * a = 0
    · have hb : b ≠ 0 := by rintro rfl; apply ha; linear_combination hd / 4
      have hr : b / 2 ≠ 0 := by simpa using hb
      have ha' : a = -(b / 2) ^ 2 := by linear_combination hd / 4
      subst ha'
      exact ⟨4, by
        simp only [assoc6, tabXY, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Fin.isValue]
        isoT ![![1, b / 2], ![2 * (b / 2), (b / 2) ^ 2]]⟩
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 + 4 * a) (by norm_num : 0 < 2)
      have hs0 : s ≠ 0 := by rintro rfl; exact hd (by simpa using hs.symm)
      set r1 := (b + s) / 2 with hr1
      set r2 := (b - s) / 2 with hr2
      have hsum : r1 + r2 = b := by rw [hr1, hr2]; ring
      have hprod : r1 * r2 = -a := by rw [hr1, hr2]; linear_combination -hs / 4
      have h12 : r1 - r2 ≠ 0 := by rw [hr1, hr2]; ring_nf; simpa using hs0
      have h1 : r1 ≠ 0 := by intro h; apply ha; rw [h] at hprod; linear_combination hprod
      have h2 : r2 ≠ 0 := by intro h; apply ha; rw [h] at hprod; linear_combination hprod
      have hb : b = r1 + r2 := hsum.symm
      have ha' : a = -(r1 * r2) := by linear_combination hprod
      clear_value r1 r2
      subst hb ha'
      have hdet : r1 * r2 ^ 2 - r2 * r1 ^ 2 ≠ 0 := by
        have : r1 * r2 ^ 2 - r2 * r1 ^ 2 = r1 * r2 * (r2 - r1) := by ring
        rw [this]; exact mul_ne_zero (mul_ne_zero h1 h2) (by intro h; apply h12; linear_combination -h)
      exact ⟨5, by
        simp only [assoc6, tabXY, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Fin.isValue]
        refine iso_of_tabIn ![![r1, r2], ![r1 ^ 2, r2 ^ 2]] (li_of_det (by simpa using hdet)) ?_
        intro i j; funext l
        fin_cases i <;> fin_cases j <;> fin_cases l <;>
          simp [mul2_apply, A20, tab2, Fin.sum_univ_two] <;> ring⟩

theorem span2v (x y v : Fin 2 → ℂ) (h : D2' x y ≠ 0) :
    v = (D2' v y / D2' x y) • x + (D2' x v / D2' x y) • y := by
  have h' : y 1 * x 0 - y 0 * x 1 ≠ 0 := by intro e; apply h; simp only [D2']; linear_combination e
  funext k; fin_cases k <;> simp [D2'] <;> field_simp <;> ring

theorem caseI {c : SC 2} (hc : IsAssoc c) (x : Fin 2 → ℂ) (hx : D2' x (mul c x x) ≠ 0) :
    ∃ a b, Iso (tabXY a b) c := by
  obtain ⟨y, hy⟩ : ∃ y, y = mul c x x := ⟨_, rfl⟩
  rw [← hy] at hx
  obtain ⟨a, b, hxy⟩ : ∃ a b : ℂ, mul c x y = a • x + b • y := ⟨_, _, span2v x y _ hx⟩
  have hyx : mul c y x = mul c x y := by rw [hy]; exact hc x x x
  have hyy : mul c y y = (a * b) • x + (a + b ^ 2) • y := by
    have : mul c y y = mul c x (mul c x y) := by rw [hy]; exact hc x x (mul c x x)
    rw [this, hxy, mul_add_right, mul_smul_right, mul_smul_right, ← hy, hxy]
    funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨a, b, iso_of_tabIn ![x, y] (li_of_det (by simpa [D2'] using hx)) ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tabXY, tab2, Fin.sum_univ_two]
  · exact hy.symm
  · exact hxy
  · rw [hyx, hxy]
  · rw [hyy]

def tabL (p q : ℂ) : SC 2 := tab2 ![p, 0] ![0, p] ![q, 0] ![0, q]
def tabR (p q : ℂ) : SC 2 := tab2 ![p, 0] ![q, 0] ![0, p] ![0, q]

set_option maxHeartbeats 4000000 in
theorem L_cls (p q : ℂ) : (p = 0 ∧ q = 0) ∨ Iso (tabL p q) (A12 0 1) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hp : p = 0
    · exact Or.inl ⟨hp, rfl⟩
    · right; unfold tabL; isoT ![![0, p], ![1, 0]]
  · right; unfold tabL; isoT ![![1, p], ![0, q]]

set_option maxHeartbeats 4000000 in
theorem R_cls (p q : ℂ) : (p = 0 ∧ q = 0) ∨ Iso (tabR p q) (A12 1 0) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hp : p = 0
    · exact Or.inl ⟨hp, rfl⟩
    · right; unfold tabR; isoT ![![0, p], ![1, 0]]
  · right; unfold tabR; isoT ![![1, p], ![0, q]]
theorem caseII_form (c : SC 2) (hc : IsAssoc c) (hD : ∀ x, D2' x (mul c x x) = 0) :
    (c 0 0 1 = 0 ∧ c 1 1 0 = 0 ∧ c 0 1 0 = 0 ∧ c 0 1 1 = c 0 0 0 ∧ c 1 0 0 = c 1 1 1 ∧ c 1 0 1 = 0) ∨
    (c 0 0 1 = 0 ∧ c 1 1 0 = 0 ∧ c 0 1 0 = c 1 1 1 ∧ c 0 1 1 = 0 ∧ c 1 0 0 = 0 ∧ c 1 0 1 = c 0 0 0) := by
  have d1 := hD ![1, 0]; have d2 := hD ![0, 1]; have d3 := hD ![1, 1]; have d4 := hD ![1, -1]
  have A := fun x y z k => congrFun (hc x y z) k
  have a1 := A ![1,0] ![1,0] ![0,1] 0; have a2 := A ![1,0] ![1,0] ![0,1] 1
  have a3 := A ![1,0] ![0,1] ![1,0] 0; have a4 := A ![1,0] ![0,1] ![1,0] 1
  have a5 := A ![0,1] ![1,0] ![1,0] 0; have a6 := A ![0,1] ![1,0] ![1,0] 1
  have a7 := A ![1,0] ![0,1] ![0,1] 0; have a8 := A ![1,0] ![0,1] ![0,1] 1
  have a9 := A ![0,1] ![1,0] ![0,1] 0; have a10 := A ![0,1] ![1,0] ![0,1] 1
  have a11 := A ![0,1] ![0,1] ![1,0] 0; have a12 := A ![0,1] ![0,1] ![1,0] 1
  have a13 := A ![1,0] ![1,0] ![1,0] 0; have a14 := A ![1,0] ![1,0] ![1,0] 1
  have a15 := A ![0,1] ![0,1] ![0,1] 0; have a16 := A ![0,1] ![0,1] ![0,1] 1
  clear A hD hc
  simp [D2', mul2_apply] at *
  grind

theorem eq_tabL (c : SC 2) (h : c 0 0 1 = 0 ∧ c 1 1 0 = 0 ∧ c 0 1 0 = 0 ∧ c 0 1 1 = c 0 0 0 ∧
    c 1 0 0 = c 1 1 1 ∧ c 1 0 1 = 0) : c = tabL (c 0 0 0) (c 1 1 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tabL, tab2, *]

theorem eq_tabR (c : SC 2) (h : c 0 0 1 = 0 ∧ c 1 1 0 = 0 ∧ c 0 1 0 = c 1 1 1 ∧ c 0 1 1 = 0 ∧
    c 1 0 0 = 0 ∧ c 1 0 1 = c 0 0 0) : c = tabR (c 0 0 0) (c 1 1 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tabR, tab2, *]

theorem assoc_cls (c : SC 2) (hc : IsAssoc c) : (∀ x y, mul c x y = 0) ∨ ∃ i, Iso c (assoc6 i) := by
  by_cases h : ∃ x, D2' x (mul c x x) ≠ 0
  · obtain ⟨x, hx⟩ := h
    obtain ⟨a, b, h1⟩ := caseI hc x hx
    obtain ⟨i, h2⟩ := xy_cls a b
    exact Or.inr ⟨i, h1.symm.trans h2⟩
  · push_neg at h
    rcases caseII_form c hc h with hL | hR
    · rw [eq_tabL c hL]
      rcases L_cls (c 0 0 0) (c 1 1 1) with ⟨h0, h1⟩ | hi
      · left; rw [h0, h1]; intro x y; funext k; fin_cases k <;> simp [mul2_apply, tabL, tab2]
      · exact Or.inr ⟨2, hi⟩
    · rw [eq_tabR c hR]
      rcases R_cls (c 0 0 0) (c 1 1 1) with ⟨h0, h1⟩ | hi
      · left; rw [h0, h1]; intro x y; funext k; fin_cases k <;> simp [mul2_apply, tabR, tab2]
      · exact Or.inr ⟨3, hi⟩

theorem rem_7d.proved : rem_7d.Claim := ⟨assoc6_assoc, assoc6_niso, rows_assoc, assoc_cls⟩
end MBLean
