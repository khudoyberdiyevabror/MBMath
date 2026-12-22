import MBLean.T15
/-! # Theorem 9: strictly and almost strictly multiplicative bases. -/
set_option linter.all false
namespace MBLean
open Matrix

def ev : Option (Fin 2) → Fin 2 → ℂ
  | none => 0
  | some k => Pi.single k 1

def tabQ (a b c d : Option (Fin 2)) : SC 2 := tab2 (ev a) (ev b) (ev c) (ev d)

theorem ev_none : ev none = ![0, 0] := by funext k; fin_cases k <;> rfl
theorem ev_s0 : ev (some 0) = ![1, 0] := by funext k; fin_cases k <;> rfl
theorem ev_s1 : ev (some 1) = ![0, 1] := by funext k; fin_cases k <;> rfl

/-- carry a strict basis back along an isomorphism -/
theorem strict_of_iso {c d : SC 2} (h : Iso c d) {b} (hb : IsStrictMB d b) :
    ∃ b', IsStrictMB c b' := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun i => φ.symm (b i), hb.1.map' φ.symm.toLinearMap (LinearEquiv.ker _), fun i j => ?_⟩
  obtain ⟨k, hk⟩ := hb.2 i j
  refine ⟨k, φ.injective ?_⟩
  simp only [hφ, LinearEquiv.apply_symm_apply, hk]

theorem almost_of_iso {c d : SC 2} (h : Iso c d) {b} (hb : IsAlmostStrictMB d b) :
    ∃ b', IsAlmostStrictMB c b' := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun i => φ.symm (b i), hb.1.map' φ.symm.toLinearMap (LinearEquiv.ker _), fun i j => ?_⟩
  rcases hb.2 i j with h0 | ⟨k, hk⟩
  · left; apply φ.injective; simp only [hφ, LinearEquiv.apply_symm_apply, h0, map_zero]
  · right; refine ⟨k, φ.injective ?_⟩
    simp only [hφ, LinearEquiv.apply_symm_apply, hk]

theorem sum_ev (b : Fin 2 → Fin 2 → ℂ) (o : Option (Fin 2)) :
    ∑ k, ev o k • b k = (match o with | none => 0 | some k => b k) := by
  cases o with
  | none => simp [ev]
  | some k => simp [ev, Pi.single_apply]

theorem tabQ_apply (a b c d : Option (Fin 2)) (i j : Fin 2) :
    tabQ a b c d i j = ev (![![a, b], ![c, d]] i j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem red_almost {c : SC 2} {b} (hb : IsAlmostStrictMB c b) :
    ∃ a b' c' d', Iso (tabQ a b' c' d') c := by
  classical
  have key : ∀ i j, ∃ o : Option (Fin 2), mul c (b i) (b j) = (match o with | none => 0 | some k => b k) := by
    intro i j
    rcases hb.2 i j with h | ⟨k, hk⟩
    · exact ⟨none, h⟩
    · exact ⟨some k, hk⟩
  choose F hF using key
  refine ⟨F 0 0, F 0 1, F 1 0, F 1 1, iso_of_tabIn b hb.1 ?_⟩
  intro i j
  rw [hF i j]
  simp only [tabQ_apply]
  rw [sum_ev]
  fin_cases i <;> fin_cases j <;> rfl

theorem red_strict {c : SC 2} {b} (hb : IsStrictMB c b) :
    ∃ a b' c' d' : Fin 2, Iso (tabQ (some a) (some b') (some c') (some d')) c := by
  classical
  choose F hF using hb.2
  refine ⟨F 0 0, F 0 1, F 1 0, F 1 1, iso_of_tabIn b hb.1 ?_⟩
  intro i j
  rw [hF i j]
  simp only [tabQ_apply]
  rw [sum_ev]
  fin_cases i <;> fin_cases j <;> rfl

theorem std_li : LinearIndependent ℂ (stdB 2) := by
  have := (Pi.basisFun ℂ (Fin 2)).linearIndependent
  convert this using 1; funext i k; simp [stdB, Pi.single_apply]

macro "isoQ" U:term:max : tactic =>
  `(tactic| (simp only [tabQ, ev_none, ev_s0, ev_s1, strict9, almost22, Matrix.cons_val_zero,
               Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
             isoT $U))

theorem opt_cases (o : Option (Fin 2)) : o = none ∨ o = some 0 ∨ o = some 1 := by
  rcases o with _ | k
  · exact Or.inl rfl
  · fin_cases k
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

set_option maxHeartbeats 0 in
theorem cls81 (a b c d : Option (Fin 2)) :
    (a = none ∧ b = none ∧ c = none ∧ d = none) ∨ (∃ i, Iso (tabQ a b c d) (strict9 i)) ∨
      (∃ i, Iso (tabQ a b c d) (almost22 i)) := by
  rcases opt_cases a with rfl | rfl | rfl <;> rcases opt_cases b with rfl | rfl | rfl <;>
  rcases opt_cases c with rfl | rfl | rfl <;> rcases opt_cases d with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨5, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inl ⟨0, by isoQ ![![1, -1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨0, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨0, by isoQ ![![1, 0], ![1, 1]]⟩)
  · exact Or.inr (Or.inl ⟨5, by isoQ ![![1, -1], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨1, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨6, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨12, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨1, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨1, by isoQ ![![1, 0], ![1, 1]]⟩)
  · exact Or.inr (Or.inl ⟨4, by isoQ ![![1, -1], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨2, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨2, by isoQ ![![1, 0], ![1/2, 1]]⟩)
  · exact Or.inr (Or.inr ⟨11, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨3, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨7, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨13, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨0, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨8, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨12, by isoQ ![![-1, 1], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨4, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨9, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨14, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨2, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨10, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨15, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inl ⟨0, by isoQ ![![1, 0], ![1, -1]]⟩)
  · exact Or.inr (Or.inr ⟨15, by isoQ ![![0, 1], ![Complex.I, -Complex.I]]⟩)
  · exact Or.inr (Or.inl ⟨3, by isoQ ![![1, 0], ![-1, 1]]⟩)
  · exact Or.inr (Or.inr ⟨12, by isoQ ![![0, 1], ![-1, 1]]⟩)
  · exact Or.inr (Or.inr ⟨16, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inl ⟨2, by isoQ ![![1, -1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨4, by isoQ ![![0, 1], ![1, -1]]⟩)
  · exact Or.inr (Or.inr ⟨17, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inl ⟨1, by isoQ ![![1, 0], ![1, -1]]⟩)
  · exact Or.inr (Or.inr ⟨12, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨16, by isoQ ![![1, 0], ![1, -1]]⟩)
  · exact Or.inr (Or.inl ⟨1, by isoQ ![![1, -1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨15, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨0, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inl ⟨3, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨13, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨1, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inl ⟨4, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨5, by isoQ ![![0, 1], ![1, -1]]⟩)
  · exact Or.inr (Or.inr ⟨18, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inl ⟨2, by isoQ ![![1, 0], ![1, -1]]⟩)
  · exact Or.inr (Or.inr ⟨14, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨2, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inl ⟨5, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨11, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨3, by isoQ ![![0, 1], ![2, -1]]⟩)
  · exact Or.inr (Or.inl ⟨3, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨5, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨19, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨15, by isoQ ![![Complex.I, -Complex.I], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨8, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨20, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨18, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨1, by isoQ ![![1, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨21, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨16, by isoQ ![![1, -1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨6, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨21, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨17, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨10, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨6, by isoQ ![![1, 0], ![0, 1]]⟩)
  · exact Or.inr (Or.inl ⟨3, by isoQ ![![2, -1], ![0, 1]]⟩)
  · exact Or.inr (Or.inr ⟨7, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨7, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨1, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨0, by isoQ ![![1, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨20, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨16, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨9, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨8, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨2, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inr ⟨2, by isoQ ![![1, 1], ![2, 0]]⟩)
  · exact Or.inr (Or.inl ⟨6, by isoQ ![![0, 1], ![1, 0]]⟩)
  · exact Or.inr (Or.inl ⟨0, by isoQ ![![0, 1], ![1, 0]]⟩)

theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

set_option maxHeartbeats 0 in
theorem cls16 (a b c d : Fin 2) : ∃ i, Iso (tabQ (some a) (some b) (some c) (some d)) (strict9 i) := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
  rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl
  · exact ⟨0, by isoQ ![![1, 0], ![0, 1]]⟩
  · exact ⟨3, by isoQ ![![1, 0], ![0, 1]]⟩
  · exact ⟨1, by isoQ ![![1, 0], ![0, 1]]⟩
  · exact ⟨4, by isoQ ![![0, 1], ![1, 0]]⟩
  · exact ⟨2, by isoQ ![![1, 0], ![0, 1]]⟩
  · exact ⟨5, by isoQ ![![0, 1], ![1, 0]]⟩
  · exact ⟨3, by isoQ ![![0, 1], ![2, -1]]⟩
  · exact ⟨3, by isoQ ![![0, 1], ![1, 0]]⟩
  · exact ⟨6, by isoQ ![![1, 0], ![0, 1]]⟩
  · exact ⟨3, by isoQ ![![2, -1], ![0, 1]]⟩
  · exact ⟨7, by isoQ ![![0, 1], ![1, 0]]⟩
  · exact ⟨1, by isoQ ![![0, 1], ![1, 0]]⟩
  · exact ⟨8, by isoQ ![![0, 1], ![1, 0]]⟩
  · exact ⟨2, by isoQ ![![0, 1], ![1, 0]]⟩
  · exact ⟨6, by isoQ ![![0, 1], ![1, 0]]⟩
  · exact ⟨0, by isoQ ![![0, 1], ![1, 0]]⟩

theorem stdB_eq (k : Fin 2) : stdB 2 k = Pi.single k 1 := rfl

set_option maxHeartbeats 4000000 in
theorem strict_std (i : Fin 9) : IsStrictMB (strict9 i) (stdB 2) := by
  refine ⟨std_li, fun a b => ?_⟩
  simp only [stdB_eq, mul_single]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
  fin_cases i <;>
  first
    | (refine ⟨0, ?_⟩; funext l; fin_cases l <;> simp [strict9, A16, A17, A18, A20, A21, A22, A23, A24, A25, tab2]; done)
    | (refine ⟨1, ?_⟩; funext l; fin_cases l <;> simp [strict9, A16, A17, A18, A20, A21, A22, A23, A24, A25, tab2]; done)

set_option maxHeartbeats 4000000 in
theorem almost_std (i : Fin 22) : IsAlmostStrictMB (almost22 i) (stdB 2) := by
  refine ⟨std_li, fun a b => ?_⟩
  simp only [stdB_eq, mul_single]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
  fin_cases i <;>
  first
    | (refine Or.inl ?_; funext l; fin_cases l <;> simp [almost22, A01, A02, A03, A04, A05, A07, A09, A10,
        A11, A12, A13, A14, A15, A16, A17, A18, A23, tab2]; done)
    | (refine Or.inr ⟨0, ?_⟩; funext l; fin_cases l <;> simp [almost22, A01, A02, A03, A04, A05, A07, A09,
        A10, A11, A12, A13, A14, A15, A16, A17, A18, A23, tab2]; done)
    | (refine Or.inr ⟨1, ?_⟩; funext l; fin_cases l <;> simp [almost22, A01, A02, A03, A04, A05, A07, A09,
        A10, A11, A12, A13, A14, A15, A16, A17, A18, A23, tab2]; done)

theorem zero_of_iso {c d : SC 2} (h : Iso d c) (hd : ∀ x y, mul d x y = 0) : ∀ x y, mul c x y = 0 := by
  obtain ⟨φ, hφ⟩ := h
  intro x y
  have := hφ (φ.symm x) (φ.symm y)
  simp only [LinearEquiv.apply_symm_apply, hd, map_zero] at this
  exact this.symm

theorem tabQ_zero : ∀ x y, mul (tabQ none none none none) x y = 0 := by
  intro x y; funext k; fin_cases k <;> simp [mul2_apply, tabQ, ev_none, tab2]

theorem strict_iff (c : SC 2) : (∃ b, IsStrictMB c b) ↔ ∃ i, Iso c (strict9 i) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, b', c', d', h1⟩ := red_strict hb
    obtain ⟨i, h2⟩ := cls16 a b' c' d'
    exact ⟨i, h1.symm.trans h2⟩
  · rintro ⟨i, h⟩
    exact strict_of_iso h (strict_std i)

theorem thm9_of (hS : ∀ i j, i ≠ j → ¬ Iso (strict9 i) (strict9 j))
    (hA : ∀ i j, i ≠ j → ¬ Iso (almost22 i) (almost22 j))
    (hC : ∀ i j, ¬ Iso (almost22 i) (strict9 j)) : thm_9.Claim := by
  refine ⟨strict_iff, hS, fun c hc => ⟨?_, ?_⟩, hA, ?_⟩
  · rintro ⟨hns, b, hb⟩
    obtain ⟨a, b', c', d', h1⟩ := red_almost hb
    rcases cls81 a b' c' d' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨i, h2⟩ | ⟨i, h2⟩
    · obtain ⟨x, y, hxy⟩ := hc
      exact absurd (zero_of_iso h1 tabQ_zero x y) hxy
    · exact absurd ((strict_iff c).2 ⟨i, h1.symm.trans h2⟩) hns
    · exact ⟨i, h1.symm.trans h2⟩
  · rintro ⟨i, h⟩
    refine ⟨fun hs => ?_, almost_of_iso h (almost_std i)⟩
    obtain ⟨j, hj⟩ := (strict_iff c).1 hs
    exact hC i j (h.symm.trans hj)
  · exact ⟨stdB 2, std_li, fun i j => Or.inl (by funext k; simp [mul])⟩
macro "nisoL" : tactic =>
  `(tactic| (simp only [strict9, almost22, Fin.mk_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
               Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Fin.isValue] <;> niso))
set_option maxHeartbeats 0 in
theorem strict9_niso : ∀ i j, i ≠ j → ¬ Iso (strict9 i) (strict9 j) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | nisoL

set_option maxHeartbeats 0 in
theorem almost22_niso : ∀ i j, i ≠ j → ¬ Iso (almost22 i) (almost22 j) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | nisoL

set_option maxHeartbeats 0 in
theorem cross_niso : ∀ i j, ¬ Iso (almost22 i) (strict9 j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> nisoL

theorem thm_9.proved : thm_9.Claim := thm9_of strict9_niso almost22_niso cross_niso
end MBLean
