import MBLean.S4
import MBLean.Claims3
/-! # Example 13 and Proposition 10: quasi-multiplicative bases. -/
set_option linter.all false
namespace MBLean
open Matrix

theorem L13_mul (a w : Fin 3 → ℂ) :
    mul L13 a w = ![0, a 0 * (w 1 + w 2) - w 0 * (a 1 + a 2), a 0 * w 2 - w 0 * a 2] := by
  funext k; fin_cases k <;> simp [mul, Fin.sum_univ_three, L13] <;> ring

def det3 (a b c : Fin 3 → ℂ) : ℂ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

set_option maxHeartbeats 0 in
theorem core2 (v e1 e2 : Fin 3 → ℂ) (t1 t2 s : ℂ) (hd : det3 v e1 e2 ≠ 0)
    (h1 : mul L13 v e1 = t1 • e1 ∨ mul L13 v e1 = t1 • e2)
    (h2 : mul L13 v e2 = t2 • e1 ∨ mul L13 v e2 = t2 • e2)
    (h3 : mul L13 e1 e2 = s • e1 ∨ mul L13 e1 e2 = s • e2 ∨ mul L13 e1 e2 = s • v) : False := by
  simp only [L13_mul, funext_iff, Fin.forall_fin_succ, Pi.smul_apply, smul_eq_mul, det3] at *
  simp at *
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals first | grind | ((try casesm* (_ ∧ _), (_ ∨ _)) <;> first | grind | (trace_state; sorry))

set_option maxHeartbeats 0 in
theorem core1 (v1 v2 e : Fin 3 → ℂ) (t1 t2 s a b : ℂ) (hd : det3 v1 v2 e ≠ 0)
    (h1 : mul L13 e v1 = t1 • e) (h2 : mul L13 e v2 = t2 • e)
    (h3 : mul L13 v1 v2 = s • e ∨ mul L13 v1 v2 = a • v1 + b • v2) : False := by
  simp only [L13_mul, funext_iff, Fin.forall_fin_succ, Pi.smul_apply, Pi.add_apply, smul_eq_mul, det3] at *
  simp at *
  rcases h3 with h3 | h3
  all_goals first | grind | ((try casesm* (_ ∧ _), (_ ∨ _)) <;> first | grind | (trace_state; sorry))

theorem det3_of_li (u : Fin 3 → Fin 3 → ℂ) (h : LinearIndependent ℂ u) : det3 (u 0) (u 1) (u 2) ≠ 0 := by
  have hu : IsUnit (Matrix.of u) := Matrix.linearIndependent_row_iff_isUnit.mp h
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three] at hu
  intro h0; apply hu; simp only [det3] at h0; simp only [Matrix.of_apply]; linear_combination h0

theorem L13_anti (a w : Fin 3 → ℂ) : mul L13 a w = -mul L13 w a := by
  rw [L13_mul, L13_mul]; funext k; fin_cases k <;> simp <;> ring

theorem L13_SA : SA2 L13 ⊆ U0 3 := by
  intro x hx
  rw [SetLike.mem_coe, mem_U0]
  by_contra h0
  have := hx.1 (x 0) h0 (Pi.single 2 1) (by
    simp only [L13_mul]; funext k; fin_cases k <;> simp [Pi.single_apply, vecHead, vecTail] <;> ring)
  have h1 := congrFun this 1
  simp [L13_mul, Pi.single_apply] at h1
  exact h0 h1

theorem L13_noMB : ¬ HasMultBasis L13 := noMB_of_SA2 L13 (U0 3) (U0_ne_top 3) L13_SA

/-- three vectors, `p` of them in `V` and the rest in `W`, complementary -/
theorem li_split {V W : Submodule ℂ (Fin 3 → ℂ)} (hc : IsCompl V W) (u : Fin 3 → Fin 3 → ℂ)
    (S : Finset (Fin 3)) (hV : ∀ i ∈ S, u i ∈ V) (hW : ∀ i ∉ S, u i ∈ W)
    (hliV : LinearIndependent ℂ (fun i : S => u i))
    (hliW : LinearIndependent ℂ (fun i : (Sᶜ : Finset (Fin 3)) => u i)) : LinearIndependent ℂ u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsplit : ∑ i ∈ S, g i • u i = -∑ i ∈ Sᶜ, g i • u i := by
    rw [eq_neg_iff_add_eq_zero, Finset.sum_add_sum_compl]; exact hg
  have hmV : ∑ i ∈ S, g i • u i ∈ V := V.sum_mem fun i hi => V.smul_mem _ (hV i hi)
  have hmW : ∑ i ∈ S, g i • u i ∈ W := by
    rw [hsplit]; exact W.neg_mem (W.sum_mem fun i hi => W.smul_mem _ (hW i (Finset.mem_compl.mp hi)))
  have h0 : ∑ i ∈ S, g i • u i = 0 := by
    have := hc.disjoint; rw [Submodule.disjoint_def] at this; exact this _ hmV hmW
  have h0' : ∑ i ∈ Sᶜ, g i • u i = 0 := by rw [← neg_eq_zero, ← hsplit, h0]
  intro i
  by_cases hi : i ∈ S
  · rw [Fintype.linearIndependent_iff] at hliV
    exact hliV (fun j => g j) (by rw [← h0, ← Finset.sum_coe_sort S]) ⟨i, hi⟩
  · rw [Fintype.linearIndependent_iff] at hliW
    exact hliW (fun j => g j) (by rw [← h0', ← Finset.sum_coe_sort Sᶜ]) ⟨i, Finset.mem_compl.mpr hi⟩

theorem li3_VVW {V W : Submodule ℂ (Fin 3 → ℂ)} (hc : IsCompl V W) {a b c : Fin 3 → ℂ}
    (ha : a ∈ V) (hb : b ∈ V) (hc' : c ∈ W) (hab : LinearIndependent ℂ ![a, b]) (hc0 : c ≠ 0) :
    LinearIndependent ℂ ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have hmV : g 0 • a + g 1 • b ∈ V := V.add_mem (V.smul_mem _ ha) (V.smul_mem _ hb)
  have hmW : g 0 • a + g 1 • b ∈ W := by
    have : g 0 • a + g 1 • b = -(g 2 • c) := by rw [eq_neg_iff_add_eq_zero]; exact hg
    rw [this]; exact W.neg_mem (W.smul_mem _ hc')
  have h0 : g 0 • a + g 1 • b = 0 := by
    have := hc.disjoint; rw [Submodule.disjoint_def] at this; exact this _ hmV hmW
  have h2 : g 2 • c = 0 := by rw [h0, zero_add] at hg; exact hg
  have hg2 : g 2 = 0 := (smul_eq_zero.mp h2).resolve_right hc0
  obtain ⟨hg0, hg1⟩ := LinearIndependent.pair_iff.mp hab (g 0) (g 1) h0
  intro i; fin_cases i <;> assumption

theorem li3_VWW {V W : Submodule ℂ (Fin 3 → ℂ)} (hc : IsCompl V W) {a b c : Fin 3 → ℂ}
    (ha : a ∈ V) (hb : b ∈ W) (hc' : c ∈ W) (ha0 : a ≠ 0) (hbc : LinearIndependent ℂ ![b, c]) :
    LinearIndependent ℂ ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have hmW : g 0 • a ∈ W := by
    have : g 0 • a = -(g 1 • b + g 2 • c) := by rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hg
    rw [this]; exact W.neg_mem (W.add_mem (W.smul_mem _ hb) (W.smul_mem _ hc'))
  have h0 : g 0 • a = 0 := by
    have := hc.disjoint; rw [Submodule.disjoint_def] at this; exact this _ (V.smul_mem _ ha) hmW
  have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right ha0
  rw [h0, zero_add] at hg
  obtain ⟨hg1, hg2⟩ := LinearIndependent.pair_iff.mp hbc (g 1) (g 2) hg
  intro i; fin_cases i <;> assumption

theorem L13_noQ : ¬ HasQuasiMultBasis L13 := by
  rintro ⟨V, W, m, e, hc, hW0, hli, hspan, c1, c2, c3⟩
  have hdim := Submodule.finrank_add_eq_of_isCompl hc
  rw [Module.finrank_fin_fun] at hdim
  have hWm : Module.finrank ℂ W = m := by rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by
    have : m ≠ 0 := by
      rintro rfl; apply hW0; rw [← hspan]; simp
    have : m ≤ 3 := by omega
    omega
  rcases hm with rfl | rfl | rfl
  · -- `W` is a line
    have hV2 : Module.finrank ℂ V = 2 := by omega
    let bV := Module.finBasisOfFinrankEq ℂ V hV2
    have hab : LinearIndependent ℂ ![(bV 0 : Fin 3 → ℂ), (bV 1 : Fin 3 → ℂ)] := by
      have := bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
      convert this using 1; funext i; fin_cases i <;> rfl
    have he0 : e 0 ≠ 0 := hli.ne_zero 0
    have heW : e 0 ∈ W := by rw [← hspan]; exact Submodule.subset_span ⟨0, rfl⟩
    have hli3 := li3_VVW hc (bV 0).2 (bV 1).2 heW hab he0
    have hd := det3_of_li _ hli3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hd
    obtain ⟨⟨j, hj⟩, -⟩ := c2 0
    obtain ⟨t1, h1⟩ := hj _ (bV 0).2
    obtain ⟨t2, h2⟩ := hj _ (bV 1).2
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst hj0
    rcases c3 with ⟨k, hk⟩ | hVV
    · obtain ⟨s, hs⟩ := hk _ (bV 0).2 _ (bV 1).2
      have hk0 : k = 0 := Subsingleton.elim _ _
      subst hk0
      exact core1 _ _ _ t1 t2 s 0 0 hd h1 h2 (Or.inl hs)
    · have hmem := hVV _ (bV 0).2 _ (bV 1).2
      have hrep := bV.sum_repr ⟨_, hmem⟩
      rw [Fin.sum_univ_two] at hrep
      have := congrArg Subtype.val hrep
      simp only [Submodule.coe_add, Submodule.coe_smul] at this
      exact core1 _ _ _ t1 t2 0 _ _ hd h1 h2 (Or.inr this.symm)
  · -- `W` is a plane, `V` a line
    have hV1 : Module.finrank ℂ V = 1 := by omega
    let bV := Module.finBasisOfFinrankEq ℂ V hV1
    have hv0 : (bV 0 : Fin 3 → ℂ) ≠ 0 := by
      intro h; exact bV.ne_zero 0 (Subtype.ext h)
    have he : LinearIndependent ℂ ![e 0, e 1] := by convert hli using 1; funext i; fin_cases i <;> rfl
    have heW : ∀ i, e i ∈ W := fun i => by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    have hli3 := li3_VWW hc (bV 0).2 (heW 0) (heW 1) hv0 he
    have hd := det3_of_li _ hli3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hd
    have hside : ∀ i : Fin 2, ∃ t : ℂ, mul L13 (bV 0) (e i) = t • e 0 ∨ mul L13 (bV 0) (e i) = t • e 1 := by
      intro i
      obtain ⟨⟨j, hj⟩, -⟩ := c2 i
      obtain ⟨t, ht⟩ := hj _ (bV 0).2
      refine ⟨-t, ?_⟩
      rw [L13_anti, ht]
      fin_cases j
      · left; simp [neg_smul]
      · right; simp [neg_smul]
    obtain ⟨t1, h1⟩ := hside 0
    obtain ⟨t2, h2⟩ := hside 1
    have h3 : ∃ s : ℂ, mul L13 (e 0) (e 1) = s • e 0 ∨ mul L13 (e 0) (e 1) = s • e 1 ∨
        mul L13 (e 0) (e 1) = s • (bV 0 : Fin 3 → ℂ) := by
      rcases c1 0 1 with ⟨k, s, hs⟩ | hmem
      · refine ⟨s, ?_⟩; fin_cases k
        · exact Or.inl hs
        · exact Or.inr (Or.inl hs)
      · have hrep := bV.sum_repr ⟨_, hmem⟩
        rw [Fin.sum_univ_one] at hrep
        have := congrArg Subtype.val hrep
        simp only [Submodule.coe_smul] at this
        exact ⟨_, Or.inr (Or.inr this.symm)⟩
    obtain ⟨s, h3⟩ := h3
    exact core2 _ _ _ t1 t2 s hd h1 h2 h3
  · -- `V = 0`: a multiplicative basis
    have hV0 : V = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply L13_noMB
    refine ⟨e, hli, fun i j => ?_⟩
    rcases c1 i j with h | h
    · exact h
    · rw [hV0, Submodule.mem_bot] at h
      exact ⟨0, 0, by rw [h, zero_smul]⟩

theorem ex_13.proved : ex_13.Claim := by
  refine ⟨L13_anti, fun x y z => ?_, L13_noQ⟩
  simp only [L13_mul]; funext k; fin_cases k <;> simp <;> ring

theorem quasi_of_mb (c : SC 2) (h : HasMultBasis c) : HasQuasiMultBasis c := by
  obtain ⟨b, hli, hm⟩ := h
  refine ⟨⊥, ⊤, 2, b, isCompl_bot_top, ?_, hli, ?_, fun i j => Or.inl (hm i j), fun i => ⟨⟨i, ?_⟩, ⟨i, ?_⟩⟩,
    Or.inr ?_⟩
  · intro h
    have : (Pi.single 0 1 : Fin 2 → ℂ) ∈ (⊤ : Submodule ℂ (Fin 2 → ℂ)) := trivial
    rw [h, Submodule.mem_bot] at this
    have := congrFun this 0; simp at this
  · exact hli.span_eq_top_of_card_eq_finrank' (by simp)
  · intro v hv; rw [Submodule.mem_bot] at hv; subst hv
    exact ⟨0, by funext k; simp [mul]⟩
  · intro v hv; rw [Submodule.mem_bot] at hv; subst hv
    exact ⟨0, by funext k; simp [mul]⟩
  · intro v hv w _; rw [Submodule.mem_bot] at hv ⊢; subst hv; funext k; simp [mul]

theorem mb_of_quasi (c : SC 2) (h : HasQuasiMultBasis c) : HasMultBasis c := by
  obtain ⟨V, W, m, e, hc, hW0, hli, hspan, c1, c2, c3⟩ := h
  have hdim := Submodule.finrank_add_eq_of_isCompl hc
  rw [Module.finrank_fin_fun] at hdim
  have hWm : Module.finrank ℂ W = m := by rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hm : m = 1 ∨ m = 2 := by
    have : m ≠ 0 := by rintro rfl; apply hW0; rw [← hspan]; simp
    omega
  rcases hm with rfl | rfl
  · have hV1 : Module.finrank ℂ V = 1 := by omega
    let bV := Module.finBasisOfFinrankEq ℂ V hV1
    set v : Fin 2 → ℂ := ((bV 0 : V) : Fin 2 → ℂ) with hvdef
    have hv : v ∈ V := (bV 0).2
    have hv0 : v ≠ 0 := by intro h; exact bV.ne_zero 0 (Subtype.ext h)
    have he0 : e 0 ≠ 0 := hli.ne_zero 0
    have heW : e 0 ∈ W := by rw [← hspan]; exact Submodule.subset_span ⟨0, rfl⟩
    have hrepV : ∀ x ∈ V, ∃ s : ℂ, x = s • v := by
      intro x hx
      have hrep := bV.sum_repr ⟨x, hx⟩
      rw [Fin.sum_univ_one] at hrep
      exact ⟨_, (congrArg Subtype.val hrep).symm⟩
    refine ⟨![e 0, v], ?_, fun i j => ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t hst
      have hmW : s • e 0 ∈ W := W.smul_mem _ heW
      have hmV : s • e 0 ∈ V := by
        have : s • e 0 = -(t • v) := by rw [eq_neg_iff_add_eq_zero]; exact hst
        rw [this]; exact V.neg_mem (V.smul_mem _ hv)
      have h0 : s • e 0 = 0 := by
        have := hc.disjoint; rw [Submodule.disjoint_def] at this; exact this _ hmV hmW
      have hs : s = 0 := (smul_eq_zero.mp h0).resolve_right he0
      rw [h0, zero_add] at hst
      exact ⟨hs, (smul_eq_zero.mp hst).resolve_right hv0⟩
    · fin_cases i <;> fin_cases j
      · rcases c1 0 0 with ⟨k, t, ht⟩ | hmem
        · have : k = 0 := Subsingleton.elim _ _
          subst this; exact ⟨0, t, ht⟩
        · obtain ⟨s, hs⟩ := hrepV _ hmem; exact ⟨1, s, hs⟩
      · obtain ⟨⟨j, hj⟩, -⟩ := c2 0
        obtain ⟨t, ht⟩ := hj v hv
        have : j = 0 := Subsingleton.elim _ _
        subst this; exact ⟨0, t, ht⟩
      · obtain ⟨-, ⟨j, hj⟩⟩ := c2 0
        obtain ⟨t, ht⟩ := hj v hv
        have : j = 0 := Subsingleton.elim _ _
        subst this; exact ⟨0, t, ht⟩
      · rcases c3 with ⟨k, hk⟩ | hVV
        · obtain ⟨t, ht⟩ := hk v hv v hv
          have : k = 0 := Subsingleton.elim _ _
          subst this; exact ⟨0, t, ht⟩
        · obtain ⟨s, hs⟩ := hrepV _ (hVV v hv v hv); exact ⟨1, s, hs⟩
  · have hV0 : V = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    refine ⟨e, hli, fun i j => ?_⟩
    rcases c1 i j with h | h
    · exact h
    · rw [hV0, Submodule.mem_bot] at h
      exact ⟨0, 0, by rw [h, zero_smul]⟩

theorem prop_10.proved : prop_10.Claim := fun c => ⟨mb_of_quasi c, quasi_of_mb c⟩
end MBLean
