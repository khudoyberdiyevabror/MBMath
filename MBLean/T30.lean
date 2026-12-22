import MBLean.T29
/-! # Proposition 37: dimension of the algebras with a multiplicative basis. -/
set_option linter.all false
namespace MBLean
open MvPolynomial

theorem mul_smul_l {n : ℕ} (c : SC n) (t : ℂ) (x y : Fin n → ℂ) : mul c (t • x) y = t • mul c x y := by
  show mulL c (t • x) y = t • mulL c x y; simp
theorem mul_smul_r {n : ℕ} (c : SC n) (t : ℂ) (x y : Fin n → ℂ) : mul c x (t • y) = t • mul c x y := by
  show mulL c x (t • y) = t • mulL c x y; simp

/-- Normalize a multiplicative basis: each vector has a coordinate equal to `1`. -/
theorem mb_norm {n : ℕ} (c : SC n) (h : HasMultBasis c) :
    ∃ (b : Fin n → Fin n → ℂ) (piv : Fin n → Fin n), IsMultBasis c b ∧ ∀ a, b a (piv a) = 1 := by
  classical
  obtain ⟨b, hli, hb⟩ := h
  have hne : ∀ a, ∃ r, b a r ≠ 0 := fun a => by
    by_contra h0; push Not at h0
    exact hli.ne_zero a (funext h0)
  choose piv hpiv using hne
  let s : Fin n → ℂ := fun a => b a (piv a)
  refine ⟨fun a => (s a)⁻¹ • b a, piv, ⟨?_, fun i j => ?_⟩, fun a => ?_⟩
  · exact hli.units_smul (fun a => Units.mk0 (s a)⁻¹ (inv_ne_zero (hpiv a)))
  · obtain ⟨k, t, hk⟩ := hb i j
    refine ⟨k, (s i)⁻¹ * (s j)⁻¹ * t * s k, ?_⟩
    rw [mul_smul_l, mul_smul_r, hk, smul_smul, smul_smul, smul_smul]
    congr 1
    have h1 : s i ≠ 0 := hpiv i
    have h2 : s j ≠ 0 := hpiv j
    have h3 : s k ≠ 0 := hpiv k
    field_simp
  · simp [s, hpiv a]

/-- Coordinates of a structure in a multiplicative basis. -/
theorem sc_of_mb {n : ℕ} (c : SC n) (b : Fin n → Fin n → ℂ) (hli : LinearIndependent ℂ b)
    (k : Fin n → Fin n → Fin n) (lam : Fin n → Fin n → ℂ)
    (hk : ∀ a a', mul c (b a) (b a') = lam a a' • b (k a a')) (i j l : Fin n) :
    c i j l = (∑ a, ∑ a', (Matrix.of fun r a => b a r).adjugate a i *
        (Matrix.of fun r a => b a r).adjugate a' j * lam a a' * b (k a a') l) /
      (Matrix.of fun r a => b a r).det ^ 2 := by
  classical
  set G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r a => b a r
  have hG : IsUnit G := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    convert hli using 1
    ext a r; rfl
  have hd : G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det G).mp hG).ne_zero
  have hinv : G⁻¹ = G.det⁻¹ • G.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hv : ∀ v : Fin n → ℂ, G.mulVec v = ∑ a, v a • b a := fun v => by
    funext r; simp [Matrix.mulVec, dotProduct, G, Finset.sum_apply, mul_comm]
  have he : ∀ i, (Pi.single i 1 : Fin n → ℂ) = ∑ a, G⁻¹ a i • b a := by
    intro i
    have hcol : (fun a => G⁻¹ a i) = G⁻¹.mulVec (Pi.single i 1) := by
      funext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hv, hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).mp hG),
      Matrix.one_mulVec]
  have hc : c i j l = mul c (Pi.single i 1) (Pi.single j 1) l := by rw [mul_single]
  rw [hc, he i, he j, mul_sum_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hk, hinv, Matrix.smul_apply]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a' _ => ?_
  field_simp

section P37
variable (n' : ℕ) (Q : Type) [Fintype Q] (lamE : Fin (n' + 1) → Fin (n' + 1) → MvPolynomial Q ℂ)

abbrev Par37 := (Fin (n' + 1) × Fin n') ⊕ Q
abbrev Ch37 := (Fin (n' + 1) → Fin (n' + 1)) × (Fin (n' + 1) → Fin (n' + 1) → Fin (n' + 1))

noncomputable def GP37 (piv : Fin (n' + 1) → Fin (n' + 1)) :
    Matrix (Fin (n' + 1)) (Fin (n' + 1)) (MvPolynomial (Par37 n' Q) ℂ) :=
  Matrix.of fun r a => (if r = piv a then 1 else 0) +
    ∑ i : Fin n', if (piv a).succAbove i = r then X (Sum.inl (a, i)) else 0

noncomputable def Num37 (J : Ch37 n') (q : Fin (n' + 1) × Fin (n' + 1) × Fin (n' + 1)) :
    MvPolynomial (Par37 n' Q) ℂ :=
  ∑ a, ∑ a', (GP37 n' Q J.1).adjugate a q.1 * (GP37 n' Q J.1).adjugate a' q.2.1 *
    rename Sum.inr (lamE a a') * GP37 n' Q J.1 q.2.2 (J.2 a a')

noncomputable def Den37 (J : Ch37 n') : MvPolynomial (Par37 n' Q) ℂ := (GP37 n' Q J.1).det ^ 2

theorem charts37 (S : Set (Fin (n' + 1) × Fin (n' + 1) × Fin (n' + 1) → ℂ))
    (hS : ∀ x ∈ S, ∃ (c : SC (n' + 1)) (b : Fin (n' + 1) → Fin (n' + 1) → ℂ) (piv : Fin (n' + 1) → Fin (n' + 1))
      (k : Fin (n' + 1) → Fin (n' + 1) → Fin (n' + 1)) (lam : Fin (n' + 1) → Fin (n' + 1) → ℂ) (q : Q → ℂ),
      x = pt c ∧ LinearIndependent ℂ b ∧ (∀ a, b a (piv a) = 1) ∧
      (∀ a a', mul c (b a) (b a') = lam a a' • b (k a a')) ∧ ∀ a a', lam a a' = eval q (lamE a a')) :
    ∀ x ∈ S, ∃ (J : Ch37 n') (p : Par37 n' Q → ℂ), eval p (Den37 n' Q J) ≠ 0 ∧
      x = fun i => eval p (Num37 n' Q lamE J i) / eval p (Den37 n' Q J) := by
  classical
  intro x hx
  obtain ⟨c, b, piv, k, lam, q, rfl, hli, hpiv, hk, hlam⟩ := hS x hx
  let p : Par37 n' Q → ℂ := Sum.elim (fun ai => b ai.1 ((piv ai.1).succAbove ai.2)) q
  let G : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℂ := Matrix.of fun r a => b a r
  have hGP : (GP37 n' Q piv).map (eval p) = G := by
    ext r a
    simp only [Matrix.map_apply, GP37, Matrix.of_apply, map_add, map_sum, G]
    by_cases hr : r = piv a
    · subst hr
      rw [Finset.sum_eq_zero (fun i _ => by simp [Fin.succAbove_ne])]
      simp [hpiv a]
    · obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hr
      rw [Finset.sum_eq_single i0]
      · simp [hr, hi0, p]
      · intro i _ hi
        have : (piv a).succAbove i ≠ r := fun e => hi (Fin.succAbove_right_injective (e.trans hi0.symm))
        simp [this]
      · simp
  have hG : IsUnit G := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    convert hli using 1
    ext a r; rfl
  have hd : G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det G).mp hG).ne_zero
  have hden : eval p (Den37 n' Q (piv, k)) = G.det ^ 2 := by
    rw [Den37, map_pow, det_map_evalG, hGP]
  refine ⟨(piv, k), p, by rw [hden]; exact pow_ne_zero _ hd, ?_⟩
  funext ⟨i, j, l⟩
  rw [hden]
  simp only [Num37, map_sum, map_mul, adj_map_evalG, hGP, eval_rename]
  have hq : p ∘ Sum.inr = q := rfl
  rw [hq]
  have hGe : ∀ r a, eval p (GP37 n' Q piv r a) = b a r := fun r a => by
    have := congrFun (congrFun hGP r) a
    simpa [G] using this
  simp only [hGe, ← hlam]
  exact sc_of_mb c b hli k lam hk i j l
end P37

abbrev Qc (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}
abbrev Qa (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

noncomputable def lamG (n : ℕ) : Fin n → Fin n → MvPolynomial (Fin n × Fin n) ℂ := fun a a' => X (a, a')
noncomputable def lamC (n : ℕ) : Fin n → Fin n → MvPolynomial (Qc n) ℂ :=
  fun a a' => X ⟨(min a a', max a a'), min_le_max⟩
noncomputable def lamA (n : ℕ) : Fin n → Fin n → MvPolynomial (Qa n) ℂ := fun a a' =>
  if h : a < a' then X ⟨(a, a'), h⟩ else if h' : a' < a then - X ⟨(a', a), h'⟩ else 0

theorem dataG (n' : ℕ) : ∀ x ∈ MBset (n' + 1) (fun _ => True), ∃ (c : SC (n' + 1))
    (b : Fin (n' + 1) → Fin (n' + 1) → ℂ) (piv : Fin (n' + 1) → Fin (n' + 1))
    (k : Fin (n' + 1) → Fin (n' + 1) → Fin (n' + 1)) (lam : Fin (n' + 1) → Fin (n' + 1) → ℂ) (q : _ → ℂ),
    x = pt c ∧ LinearIndependent ℂ b ∧ (∀ a, b a (piv a) = 1) ∧
    (∀ a a', mul c (b a) (b a') = lam a a' • b (k a a')) ∧ ∀ a a', lam a a' = eval q (lamG _ a a') := by
  rintro _ ⟨c, rfl, -, hmb⟩
  obtain ⟨b, piv, ⟨hli, hb⟩, hpiv⟩ := mb_norm c hmb
  choose k lam hk using hb
  exact ⟨c, b, piv, k, lam, fun q => lam q.1 q.2, rfl, hli, hpiv, hk, fun a a' => by simp [lamG]⟩

theorem dataC (n' : ℕ) : ∀ x ∈ MBset (n' + 1) IsComm, ∃ (c : SC (n' + 1))
    (b : Fin (n' + 1) → Fin (n' + 1) → ℂ) (piv : Fin (n' + 1) → Fin (n' + 1))
    (k : Fin (n' + 1) → Fin (n' + 1) → Fin (n' + 1)) (lam : Fin (n' + 1) → Fin (n' + 1) → ℂ) (q : _ → ℂ),
    x = pt c ∧ LinearIndependent ℂ b ∧ (∀ a, b a (piv a) = 1) ∧
    (∀ a a', mul c (b a) (b a') = lam a a' • b (k a a')) ∧ ∀ a a', lam a a' = eval q (lamC _ a a') := by
  rintro _ ⟨c, rfl, hcomm, hmb⟩
  obtain ⟨b, piv, ⟨hli, hb⟩, hpiv⟩ := mb_norm c hmb
  choose k0 lam0 hk0 using hb
  refine ⟨c, b, piv, fun a a' => k0 (min a a') (max a a'), fun a a' => lam0 (min a a') (max a a'),
    fun q => lam0 q.1.1 q.1.2, rfl, hli, hpiv, fun a a' => ?_, fun a a' => by simp [lamC]⟩
  rcases le_total a a' with h | h
  · simp only [min_eq_left h, max_eq_right h]; exact hk0 a a'
  · rw [hcomm]; simp only [min_eq_right h, max_eq_left h]; exact hk0 a' a

theorem dataA (n' : ℕ) : ∀ x ∈ MBset (n' + 1) IsAnticomm, ∃ (c : SC (n' + 1))
    (b : Fin (n' + 1) → Fin (n' + 1) → ℂ) (piv : Fin (n' + 1) → Fin (n' + 1))
    (k : Fin (n' + 1) → Fin (n' + 1) → Fin (n' + 1)) (lam : Fin (n' + 1) → Fin (n' + 1) → ℂ) (q : _ → ℂ),
    x = pt c ∧ LinearIndependent ℂ b ∧ (∀ a, b a (piv a) = 1) ∧
    (∀ a a', mul c (b a) (b a') = lam a a' • b (k a a')) ∧ ∀ a a', lam a a' = eval q (lamA _ a a') := by
  rintro _ ⟨c, rfl, hanti, hmb⟩
  obtain ⟨b, piv, ⟨hli, hb⟩, hpiv⟩ := mb_norm c hmb
  choose k0 lam0 hk0 using hb
  refine ⟨c, b, piv, fun a a' => k0 (min a a') (max a a'),
    fun a a' => if a < a' then lam0 a a' else if a' < a then -lam0 a' a else 0,
    fun q => lam0 q.1.1 q.1.2, rfl, hli, hpiv, fun a a' => ?_, fun a a' => ?_⟩
  · rcases lt_trichotomy a a' with h | rfl | h
    · simp only [if_pos h, min_eq_left h.le, max_eq_right h.le]; exact hk0 a a'
    · have h0 : mul c (b a) (b a) = 0 := self_eq_neg.mp (hanti (b a) (b a))
      simp [h0]
    · rw [hanti, hk0 a' a]
      simp only [if_neg (not_lt.mpr h.le), if_pos h, min_eq_right h.le, max_eq_left h.le, neg_smul]
  · unfold lamA
    rcases lt_trichotomy a a' with h | rfl | h
    · simp [h]
    · simp
    · simp [h, not_lt.mpr h.le]

theorem card_lt_split (n : ℕ) : Fintype.card (Qa n) * 2 + n = n * n ∧
    Fintype.card (Qc n) = Fintype.card (Qa n) + n := by
  have hA : Fintype.card (Qa n) = ∑ p : Fin n × Fin n, if p.1 < p.2 then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have hC : Fintype.card (Qc n) = ∑ p : Fin n × Fin n, if p.1 ≤ p.2 then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have hE : (∑ p : Fin n × Fin n, if p.1 = p.2 then 1 else 0) = n := by
    rw [Fintype.sum_prod_type]; simp
  have hB : (∑ p : Fin n × Fin n, if p.2 < p.1 then 1 else 0) = ∑ p : Fin n × Fin n, if p.1 < p.2 then 1 else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  have hT : ∀ p : Fin n × Fin n, (if p.1 < p.2 then 1 else 0) + (if p.1 = p.2 then 1 else 0) +
      (if p.2 < p.1 then 1 else 0) = 1 := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hL : ∀ p : Fin n × Fin n, (if p.1 ≤ p.2 then 1 else 0) = (if p.1 < p.2 then 1 else 0) + (if p.1 = p.2 then 1 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.ne', not_le.mpr h, not_lt.mpr h.le]
  constructor
  · have : ∑ p : Fin n × Fin n, ((if p.1 < p.2 then 1 else 0) + (if p.1 = p.2 then 1 else 0) +
        (if p.2 < p.1 then 1 else 0)) = n * n := by
      simp only [hT]; simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hE, hB, ← hA] at this
    omega
  · rw [hC, hA, Finset.sum_congr rfl fun p _ => hL p, Finset.sum_add_distrib, hE]

theorem zdim_fin0 (S : Set (Fin 0 × Fin 0 × Fin 0 → ℂ)) : zdim S ≤ 0 := by
  have := zdim_le_of_charts (S := S) (m := 0) (n := 1) (fun _ _ => 0) (fun _ => 1)
    fun s _ => ⟨0, fun i => i.elim0, by simp, funext fun i => i.1.elim0⟩
  simpa using this

theorem zdim37 (n' : ℕ) (Q : Type) [Fintype Q] (lamE : Fin (n' + 1) → Fin (n' + 1) → MvPolynomial Q ℂ)
    (S : Set (Fin (n' + 1) × Fin (n' + 1) × Fin (n' + 1) → ℂ))
    (hS : ∀ x ∈ S, ∃ (c : SC (n' + 1)) (b : Fin (n' + 1) → Fin (n' + 1) → ℂ) (piv : Fin (n' + 1) → Fin (n' + 1))
      (k : Fin (n' + 1) → Fin (n' + 1) → Fin (n' + 1)) (lam : Fin (n' + 1) → Fin (n' + 1) → ℂ) (q : Q → ℂ),
      x = pt c ∧ LinearIndependent ℂ b ∧ (∀ a, b a (piv a) = 1) ∧
      (∀ a a', mul c (b a) (b a') = lam a a' • b (k a a')) ∧ ∀ a a', lam a a' = eval q (lamE a a')) :
    zdim S ≤ (((n' + 1) * n' + Fintype.card Q : ℕ) : ℕ∞) := by
  have := zdim_le_of_charts' (Num37 n' Q lamE) (Den37 n' Q) (charts37 n' Q lamE S hS)
  simpa [Par37, Fintype.card_sum] using this

/-- Generic non-membership through a coordinate projection. -/
theorem generic_proj {ι ι' J P : Type*} [Fintype ι'] [Fintype J] [Fintype P] (f : ι' → ι)
    (S T : Set (ι → ℂ)) (N : J → ι → MvPolynomial P ℂ) (D : J → MvPolynomial P ℂ)
    (hS : ∀ s ∈ S, ∃ j p, eval p (D j) ≠ 0 ∧ s = fun i => eval p (N j i) / eval p (D j))
    (hm : Fintype.card P < Fintype.card ι') (hT : ∀ y : ι' → ℂ, ∃ x ∈ T, x ∘ f = y) :
    GenericNot S T := by
  obtain ⟨P', ⟨y, -, hy⟩, hP'⟩ := generic_of_charts' (S := {y | ∃ x ∈ S, y = x ∘ f}) hm
    (fun j i' => N j (f i')) D (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨j, p, h1, h2⟩ := hS x hx
      exact ⟨j, p, h1, by rw [h2]; rfl⟩)
  obtain ⟨x, hxT, hxy⟩ := hT y
  refine ⟨rename f P', ⟨x, hxT, ?_⟩, fun x' hx' => ?_⟩
  · rw [eval_rename, hxy]; exact hy
  · rw [eval_rename]; exact hP' _ ⟨x', hx', rfl⟩

theorem mul_symm_of {n : ℕ} (c : SC n) (s : ℂ) (h : ∀ i j l, c j i l = s * c i j l) (x y : Fin n → ℂ) :
    mul c y x = s • mul c x y := by
  funext l
  simp only [mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

theorem prop_37.proved : prop_37.Claim := by
  intro n
  rcases n with _ | n'
  · refine ⟨(zdim_fin0 _).trans (zero_le), (zdim_fin0 _).trans (zero_le),
      (zdim_fin0 _).trans (zero_le), fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  obtain ⟨hA, hC⟩ := card_lt_split (n' + 1)
  set A := Fintype.card (Qa (n' + 1))
  have hX : (n' + 1) * (n' + 1) = n' * n' + 2 * n' + 1 := by ring
  have hX2 : (n' + 1) * n' = n' * n' + n' := by ring
  have hX3 : (n' + 1) ^ 2 = n' * n' + 2 * n' + 1 := by ring
  have hgen := zdim37 n' _ (lamG _) _ (dataG n')
  have hcom := zdim37 n' _ (lamC _) _ (dataC n')
  have hant := zdim37 n' _ (lamA _) _ (dataA n')
  simp only [Fintype.card_prod, Fintype.card_fin] at hgen
  refine ⟨hgen.trans ?_, hcom.trans ?_, hant.trans ?_, fun h2 => ⟨?_, ?_⟩, fun h4 => ?_⟩
  · exact_mod_cast (by omega : (n' + 1) * n' + (n' + 1) * (n' + 1) ≤ 2 * (n' + 1) ^ 2 - (n' + 1))
  · rw [hC]
    have : (n' + 1) * n' + (A + (n' + 1)) ≤ (3 * (n' + 1) ^ 2 - (n' + 1)) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    exact_mod_cast this
  · have : (n' + 1) * n' + A ≤ 3 * (n' + 1) * (n' + 1 - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : 3 * (n' + 1) * (n' + 1 - 1) = 3 * (n' * n') + 3 * n' := by simp; ring
      omega
    exact_mod_cast this
  · -- generic algebra
    refine generic_proj id _ _ _ _ (charts37 n' _ (lamG _) _ (dataG n')) ?_ fun y =>
      ⟨y, ⟨fun i j k => y (i, j, k), rfl, trivial⟩, rfl⟩
    simp only [Par37, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : 1 ≤ n' := by omega
    nlinarith
  · -- generic commutative algebra
    refine generic_proj (fun q : Qc (n' + 1) × Fin (n' + 1) => (q.1.1.1, q.1.1.2, q.2)) _ _ _ _
      (charts37 n' _ (lamC _) _ (dataC n')) ?_ fun y => ?_
    · simp only [Par37, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      rw [hC]
      have : 1 ≤ n' := by omega
      have hA1 : 1 ≤ A := by nlinarith
      nlinarith
    · let c : SC (n' + 1) := fun i j l => y (⟨(min i j, max i j), min_le_max⟩, l)
      refine ⟨pt c, ⟨c, rfl, fun x z => ?_⟩, ?_⟩
      · rw [mul_symm_of c 1 (fun i j l => by simp [c, min_comm, max_comm])]; simp
      · funext ⟨⟨⟨i, j⟩, hij⟩, l⟩
        simp [pt, c, min_eq_left hij, max_eq_right hij]
  · -- generic anticommutative algebra
    refine generic_proj (fun q : Qa (n' + 1) × Fin (n' + 1) => (q.1.1.1, q.1.1.2, q.2)) _ _ _ _
      (charts37 n' _ (lamA _) _ (dataA n')) ?_ fun y => ?_
    · simp only [Par37, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have : 3 ≤ n' := by omega
      nlinarith
    · let c : SC (n' + 1) := fun i j l =>
        if h : i < j then y (⟨(i, j), h⟩, l) else if h' : j < i then -y (⟨(j, i), h'⟩, l) else 0
      have hc : ∀ i j l, c j i l = -1 * c i j l := by
        intro i j l
        rcases lt_trichotomy i j with h | rfl | h
        · simp [c, h, not_lt.mpr h.le]
        · simp [c]
        · simp [c, h, not_lt.mpr h.le]
      refine ⟨pt c, ⟨c, rfl, fun x z => ?_⟩, ?_⟩
      · rw [mul_symm_of c (-1) hc z x]; simp
      · funext ⟨⟨⟨i, j⟩, hij⟩, l⟩
        simp [pt, c, hij]
end MBLean
