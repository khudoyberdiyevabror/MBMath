import MBLean.T31
/-! # Proposition 38: finite values of N(A) are bounded. -/
set_option linter.all false
namespace MBLean
open MvPolynomial

/-- Specialize all variables but the last one. -/
noncomputable def spec1 {ι : Type*} (x : ι → ℂ) (P : MvPolynomial (ι ⊕ Unit) ℂ) : Polynomial ℂ :=
  aeval (Sum.elim (fun i => Polynomial.C (x i)) (fun _ => Polynomial.X)) P

theorem spec1_eval {ι : Type*} (x : ι → ℂ) (P : MvPolynomial (ι ⊕ Unit) ℂ) (y : ℂ) :
    (spec1 x P).eval y = eval (Sum.elim x (fun _ => y)) P := by
  unfold spec1
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => cases v <;> simp [hp]

theorem spec1_deg {ι : Type*} (x : ι → ℂ) (P : MvPolynomial (ι ⊕ Unit) ℂ) :
    (spec1 x P).natDegree ≤ P.totalDegree := by
  classical
  unfold spec1
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun v _ => Polynomial.natDegree_pow_le).trans ?_
  have : ∀ v : ι ⊕ Unit, (Sum.elim (fun i => (Polynomial.C (x i) : Polynomial ℂ)) (fun _ : Unit => (Polynomial.X : Polynomial ℂ)) v).natDegree ≤ 1 := by
    intro v; cases v <;> simp
  calc ∑ v ∈ m.support, m v * (Sum.elim (fun i => Polynomial.C (x i)) (fun _ => Polynomial.X) v).natDegree
      ≤ ∑ v ∈ m.support, m v := Finset.sum_le_sum fun v _ => by
        have := this v; nlinarith
    _ = m.degree := rfl
    _ ≤ P.totalDegree := le_totalDegree hm

/-- A fibre of a one-variable family is finite of bounded size or cofinite of bounded co-size. -/
def FibBd {ι : Type*} (S : Set (ι ⊕ Unit → ℂ)) : Prop :=
  ∃ D : ℕ, ∀ x : ι → ℂ, ({y : ℂ | Sum.elim x (fun _ => y) ∈ S}.Finite ∧
      {y : ℂ | Sum.elim x (fun _ => y) ∈ S}.ncard ≤ D) ∨
    ({y : ℂ | Sum.elim x (fun _ => y) ∈ S}ᶜ.Finite ∧ {y : ℂ | Sum.elim x (fun _ => y) ∈ S}ᶜ.ncard ≤ D)

theorem fibBd_closed {ι : Type*} [Finite ι] (T : Set (MvPolynomial (ι ⊕ Unit) ℂ)) :
    FibBd {z | ∀ P ∈ T, eval z P = 0} := by
  classical
  obtain ⟨G, hG⟩ := (isNoetherianRing_iff.mp inferInstance).noetherian (Ideal.span T)
  have hzero : ∀ z, (∀ P ∈ T, eval z P = 0) ↔ ∀ P ∈ G, eval z P = 0 := by
    intro z
    have key : ∀ (U : Set (MvPolynomial (ι ⊕ Unit) ℂ)), (∀ P ∈ U, eval z P = 0) ↔
        ∀ P ∈ Ideal.span U, eval z P = 0 := by
      intro U; constructor
      · intro h P hP
        refine Submodule.span_induction (fun p hp => h p hp) (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
          (fun a b _ hb => by simp [hb]) hP
      · intro h P hP; exact h P (Ideal.subset_span hP)
    rw [key T, ← show Ideal.span (G : Set (MvPolynomial (ι ⊕ Unit) ℂ)) = Ideal.span T from hG, ← key (G : Set _)]
    simp only [Finset.mem_coe]
  refine ⟨G.sup totalDegree, fun x => ?_⟩
  by_cases h : ∃ P ∈ G, spec1 x P ≠ 0
  · obtain ⟨P, hP, hne⟩ := h
    left
    have hsub : {y : ℂ | Sum.elim x (fun _ => y) ∈ {z | ∀ P ∈ T, eval z P = 0}} ⊆ (spec1 x P).roots.toFinset := by
      intro y hy
      simp only [Set.mem_setOf_eq, hzero] at hy
      simp [Polynomial.mem_roots hne, spec1_eval, hy P hP]
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    calc _ ≤ ((spec1 x P).roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (spec1 x P).roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card (spec1 x P).roots := Multiset.toFinset_card_le _
      _ ≤ (spec1 x P).natDegree := Polynomial.card_roots' _
      _ ≤ P.totalDegree := spec1_deg x P
      _ ≤ G.sup totalDegree := Finset.le_sup hP
  · push Not at h
    right
    have : {y : ℂ | Sum.elim x (fun _ => y) ∈ {z | ∀ P ∈ T, eval z P = 0}}ᶜ = ∅ := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, hzero, Set.mem_empty_iff_false, iff_false, not_not]
      intro P hP; rw [← spec1_eval, h P hP]; simp
    rw [this]; simp

theorem fibBd_of_constr {ι : Type*} [Finite ι] {S : Set (ι ⊕ Unit → ℂ)} (hS : IsConstr S) : FibBd S := by
  induction hS with
  | closed T => exact fibBd_closed T
  | @compl S1 _ ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨D, fun x => ?_⟩
    have hc : {y : ℂ | Sum.elim x (fun _ => y) ∈ S1ᶜ} = {y : ℂ | Sum.elim x (fun _ => y) ∈ S1}ᶜ := rfl
    rw [hc, compl_compl]
    exact (hD x).symm
  | union _ _ ih ih' =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨D', hD'⟩ := ih'
    refine ⟨D + D', fun x => ?_⟩
    have hu : ∀ (A B : Set (ι ⊕ Unit → ℂ)), {y : ℂ | Sum.elim x (fun _ => y) ∈ A ∪ B} =
        {y : ℂ | Sum.elim x (fun _ => y) ∈ A} ∪ {y : ℂ | Sum.elim x (fun _ => y) ∈ B} := fun A B => rfl
    rw [hu]
    rcases hD x with h | h <;> rcases hD' x with h' | h'
    · left; exact ⟨h.1.union h'.1, (Set.ncard_union_le _ _).trans (Nat.add_le_add h.2 h'.2)⟩
    · right; rw [Set.compl_union]
      exact ⟨h'.1.subset Set.inter_subset_right,
        (Set.ncard_le_ncard Set.inter_subset_right h'.1).trans (h'.2.trans (Nat.le_add_left _ _))⟩
    · right; rw [Set.compl_union]
      exact ⟨h.1.subset Set.inter_subset_left,
        (Set.ncard_le_ncard Set.inter_subset_left h.1).trans (h.2.trans (Nat.le_add_right _ _))⟩
    · right; rw [Set.compl_union]
      exact ⟨h.1.subset Set.inter_subset_left,
        (Set.ncard_le_ncard Set.inter_subset_left h.1).trans (h.2.trans (Nat.le_add_right _ _))⟩

theorem constr_comp {ι κ : Type*} (g : κ → ι) {S : Set (κ → ℂ)} (hS : IsConstr S) :
    IsConstr {z : ι → ℂ | z ∘ g ∈ S} := by
  induction hS with
  | closed T =>
    have : {z : ι → ℂ | z ∘ g ∈ {x | ∀ P ∈ T, eval x P = 0}} = {z | ∀ P ∈ rename g '' T, eval z P = 0} := by
      ext z; simp [eval_rename]
    rw [this]; exact IsConstr.closed _
  | compl _ ih => exact ih.compl
  | union _ _ ih ih' => exact ih.union ih'

/-- Finite fibres of a constructible family are uniformly bounded. -/
theorem fib_bound : ∀ (k : ℕ) {ι : Type} [Fintype ι] {Z : Set (ι ⊕ Fin k → ℂ)}, IsConstr Z →
    ∃ D : ℕ, ∀ x : ι → ℂ, {y | Sum.elim x y ∈ Z}.Finite → {y | Sum.elim x y ∈ Z}.ncard ≤ D := by
  intro k
  induction k with
  | zero =>
    intro ι _ Z _
    refine ⟨1, fun x _ => ?_⟩
    calc _ ≤ (Set.univ : Set (Fin 0 → ℂ)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = 1 := by rw [Set.ncard_univ, Nat.card_unique]
  | succ k ih =>
    intro ι _ Z hZ
    classical
    let h : ι ⊕ Fin (k + 1) → (ι ⊕ Fin k) ⊕ Unit := Sum.elim (fun i => Sum.inl (Sum.inl i))
      (fun j => Fin.lastCases (Sum.inr ()) (fun j' => Sum.inl (Sum.inr j')) j)
    let Z1 : Set ((ι ⊕ Fin k) ⊕ Unit → ℂ) := {w | w ∘ h ∈ Z}
    have hZ1 : IsConstr Z1 := constr_comp h hZ
    obtain ⟨D1, hD1⟩ := fibBd_of_constr hZ1
    let Z2 : Set (ι ⊕ Fin k → ℂ) := {u | ∃ y : Unit → ℂ, Sum.elim u y ∈ Z1}
    have hZ2 : IsConstr Z2 := proj_constr hZ1
    obtain ⟨D2, hD2⟩ := ih hZ2
    refine ⟨D2 * D1, fun x hF => ?_⟩
    set F := {y | Sum.elim x y ∈ Z} with hFdef
    have hcomp : ∀ (y' : Fin k → ℂ) (t : ℂ),
        Sum.elim (Sum.elim x y') (fun _ => t) ∘ h = Sum.elim x (Fin.snoc y' t) := by
      intro y' t; funext v
      rcases v with i | j
      · rfl
      · induction j using Fin.lastCases with
        | last => simp [h]
        | cast j' => simp [h]
    have hP : ∀ y', Sum.elim x y' ∈ Z2 ↔ ∃ t, Fin.snoc y' t ∈ F := by
      intro y'; constructor
      · rintro ⟨yy, hyy⟩; refine ⟨yy (), ?_⟩
        show Sum.elim x (Fin.snoc y' (yy ())) ∈ Z
        rw [← hcomp]
        have : (fun _ : Unit => yy ()) = yy := funext fun u => rfl
        rw [this]; exact hyy
      · rintro ⟨t, ht⟩; refine ⟨fun _ => t, ?_⟩; show _ ∘ h ∈ Z; rw [hcomp]; exact ht
    have hPeq : {y' | Sum.elim x y' ∈ Z2} = Fin.init '' F := by
      ext y'; rw [Set.mem_setOf_eq, hP]; constructor
      · rintro ⟨t, ht⟩; exact ⟨_, ht, Fin.init_snoc _ _⟩
      · rintro ⟨y, hyF, rfl⟩; exact ⟨y (Fin.last k), by rw [Fin.snoc_init_self]; exact hyF⟩
    have hPfin : {y' | Sum.elim x y' ∈ Z2}.Finite := by rw [hPeq]; exact hF.image _
    have hPcard := hD2 x hPfin
    have hQ : ∀ y', {t : ℂ | Sum.elim (Sum.elim x y') (fun _ => t) ∈ Z1}.Finite ∧
        {t : ℂ | Sum.elim (Sum.elim x y') (fun _ => t) ∈ Z1}.ncard ≤ D1 := by
      intro y'
      have hfin : {t : ℂ | Sum.elim (Sum.elim x y') (fun _ => t) ∈ Z1}.Finite := by
        refine (hF.preimage (f := fun t => Fin.snoc y' t) ?_).subset ?_
        · intro a _ b _ e; simpa using congrFun e (Fin.last k)
        · intro t ht; show Sum.elim x _ ∈ Z; rw [← hcomp]; exact ht
      rcases hD1 (Sum.elim x y') with h1 | h1
      · exact ⟨hfin, h1.2⟩
      · exact absurd (hfin.union h1.1) (by rw [Set.union_compl_self]; exact Set.infinite_univ)
    calc F.ncard = hF.toFinset.card := Set.ncard_eq_toFinset_card F hF
      _ = ∑ y' ∈ hF.toFinset.image Fin.init, (hF.toFinset.filter (fun y => Fin.init y = y')).card :=
          Finset.card_eq_sum_card_image _ _
      _ ≤ ∑ y' ∈ hF.toFinset.image Fin.init, D1 := Finset.sum_le_sum fun y' _ => by
          refine le_trans ?_ ((Set.ncard_eq_toFinset_card _ (hQ y').1).symm.le.trans (hQ y').2)
          refine Finset.card_le_card_of_injOn (fun y => y (Fin.last k)) ?_ ?_
          · intro y hy
            simp only [Finset.mem_coe, Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, Set.Finite.mem_toFinset] at hy
            try simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
            show _ ∘ h ∈ Z
            rw [hcomp, ← hy.2, Fin.snoc_init_self]; exact hy.1
          · intro a ha b hb e
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
            rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, ha.2, hb.2]
            simp only at e; rw [e]
      _ = (hF.toFinset.image Fin.init).card * D1 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D2 * D1 := by
          refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) hPcard)
          rw [← Set.ncard_coe_finset, Finset.coe_image, Set.Finite.coe_toFinset, hPeq]

/-! ## Normalized bases -/

/-- The first non-zero coordinate is `1`. -/
def Nz {n : ℕ} (v : Fin n → ℂ) : Prop := ∃ p, (∀ q < p, v q = 0) ∧ v p = 1

theorem nz_unique {n : ℕ} {v w : Fin n → ℂ} (hv : Nz v) (hw : Nz w) (h : ℂ ∙ v = ℂ ∙ w) : v = w := by
  obtain ⟨p, hp0, hp1⟩ := hv
  obtain ⟨p', hp0', hp1'⟩ := hw
  have hm : v ∈ ℂ ∙ w := by rw [← h]; exact Submodule.mem_span_singleton_self _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  rcases lt_trichotomy p p' with hl | rfl | hl
  · have := congrFun ht p; simp [hp0' p hl, hp1] at this
  · have := congrFun ht p; simp [hp1, hp1'] at this; rw [← ht, this, one_smul]
  · have := congrFun ht p'; simp [hp0 p' hl, hp1'] at this
    rw [this, zero_smul] at ht; have := congrFun ht p; simp [hp1] at this

theorem nz_exists {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0) : ∃ w, Nz w ∧ ∃ s : ℂ, s ≠ 0 ∧ v = s • w := by
  classical
  have hne : (Finset.univ.filter fun q => v q ≠ 0).Nonempty := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hv; exact ⟨r, by simpa using hr⟩
  set p := (Finset.univ.filter fun q => v q ≠ 0).min' hne
  have hp : v p ≠ 0 := by simpa using Finset.min'_mem _ hne
  refine ⟨(v p)⁻¹ • v, ⟨p, fun q hq => ?_, by simp [hp]⟩, v p, hp, by rw [smul_smul, mul_inv_cancel₀ hp, one_smul]⟩
  by_contra h
  have hq0 : v q ≠ 0 := fun h0 => h (by simp [h0])
  have := Finset.min'_le (Finset.univ.filter fun q => v q ≠ 0) q (by simpa using hq0)
  exact absurd hq (not_lt.mpr this)

theorem mb_rescale' {n : ℕ} (c : SC n) {b b' : Fin n → Fin n → ℂ} (s : Fin n → ℂ) (hs : ∀ a, s a ≠ 0)
    (h : ∀ a, b a = s a • b' a) (hb : IsMultBasis c b) : IsMultBasis c b' := by
  have hb' : b' = fun a => (Units.mk0 (s a) (hs a))⁻¹ • b a := funext fun a => by
    rw [h]; simp [Units.smul_def, smul_smul, hs a]
  refine ⟨by rw [hb']; exact hb.1.units_smul _, fun i j => ?_⟩
  obtain ⟨k, t, hk⟩ := hb.2 i j
  refine ⟨k, (s i * s j)⁻¹ * t * s k, ?_⟩
  have e : mul c (b i) (b j) = (s i * s j) • mul c (b' i) (b' j) := by
    rw [h, h, mul_smul_l, mul_smul_r, smul_smul]
  rw [e, h k, smul_smul] at hk
  calc mul c (b' i) (b' j) = (s i * s j)⁻¹ • ((s i * s j) • mul c (b' i) (b' j)) := by
        rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (hs i) (hs j)), one_smul]
    _ = _ := by rw [hk, smul_smul]; ring_nf

/-- Normalized multiplicative bases. -/
def NF {n : ℕ} (c : SC n) : Set (Fin n → Fin n → ℂ) := {B | (∀ i, Nz (B i)) ∧ IsMultBasis c B}

theorem mblines_eq {n : ℕ} (c : SC n) :
    MBLines c = (fun B => Set.range fun i => ℂ ∙ B i) '' NF c := by
  ext L; constructor
  · rintro ⟨b, hb, rfl⟩
    choose w hw s hs hbw using fun a => nz_exists (hb.1.ne_zero a)
    refine ⟨w, ⟨hw, mb_rescale' c s hs hbw hb⟩, ?_⟩
    refine congrArg Set.range (funext fun i => ?_)
    rw [hbw, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (hs i))]
  · rintro ⟨B, hB, rfl⟩; exact ⟨B, hB.2, rfl⟩

theorem NF_finite {n : ℕ} (c : SC n) (h : NMB c ≠ ⊤) : (NF c).Finite := by
  have hL : (MBLines c).Finite := Set.encard_ne_top_iff.mp h
  have hsub : NF c ⊆ ⋃ L ∈ MBLines c, Set.pi Set.univ (fun _ => {v : Fin n → ℂ | Nz v ∧ ℂ ∙ v ∈ L}) := by
    intro B hB
    have hm : (Set.range fun i => ℂ ∙ B i) ∈ MBLines c := by rw [mblines_eq]; exact ⟨B, hB, rfl⟩
    exact Set.mem_biUnion hm (fun i _ => ⟨hB.1 i, ⟨i, rfl⟩⟩)
  refine (hL.biUnion fun L hLm => ?_).subset hsub
  refine Set.Finite.pi fun _ => ?_
  obtain ⟨b, -, rfl⟩ := hLm
  refine Set.Finite.of_finite_image (f := fun v => ℂ ∙ v) ?_ ?_
  · exact (Set.finite_range _).subset (by rintro _ ⟨v, ⟨-, hv⟩, rfl⟩; exact hv)
  · intro v hv w hw e; exact nz_unique hv.1 hw.1 e

theorem nmb_le_NF {n : ℕ} (c : SC n) : NMB c ≤ (NF c).encard := by
  rw [NMB, mblines_eq]; exact Set.encard_image_le _ _

theorem IsConstr.iInter' {ι α : Type*} [Fintype α] (f : α → Set (ι → ℂ)) (h : ∀ a, IsConstr (f a)) :
    IsConstr (⋂ a, f a) := by
  have : (⋂ a, f a) = (⋃ a, (f a)ᶜ)ᶜ := by simp
  rw [this]; exact (IsConstr.iUnion _ fun a => (h a).compl).compl

theorem par_iff2 {n : ℕ} {u w : Fin n → ℂ} (hw : w ≠ 0) :
    (∃ t : ℂ, u = t • w) ↔ ∀ a b, u a * w b - u b * w a = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ a b; simp; ring
  · intro h
    obtain ⟨b0, hb0⟩ := Function.ne_iff.mp hw
    refine ⟨u b0 / w b0, funext fun a => ?_⟩
    have := h a b0
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hb0]
    linear_combination this

section fam
variable (n : ℕ)
abbrev ιs := Fin n × Fin n × Fin n
def toB (y : Fin (n * n) → ℂ) : Fin n → Fin n → ℂ := fun i r => y (finProdFinEquiv (i, r))
def cOf (x : ιs n → ℂ) : SC n := fun a b l => x (a, b, l)
def Zfam : Set (ιs n ⊕ Fin (n * n) → ℂ) := {z | toB n (z ∘ Sum.inr) ∈ NF (cOf n (z ∘ Sum.inl))}

noncomputable def Bp (i r : Fin n) : MvPolynomial (ιs n ⊕ Fin (n * n)) ℂ := X (Sum.inr (finProdFinEquiv (i, r)))
noncomputable def Cp (a b l : Fin n) : MvPolynomial (ιs n ⊕ Fin (n * n)) ℂ := X (Sum.inl (a, b, l))
noncomputable def mulp (i j l : Fin n) : MvPolynomial (ιs n ⊕ Fin (n * n)) ℂ :=
  ∑ a, ∑ b, Bp n i a * Bp n j b * Cp n a b l

theorem eval_Bp (z) (i r : Fin n) : eval z (Bp n i r) = toB n (z ∘ Sum.inr) i r := by simp [Bp, toB]
theorem eval_mulp (z) (i j l : Fin n) : eval z (mulp n i j l) =
    mul (cOf n (z ∘ Sum.inl)) (toB n (z ∘ Sum.inr) i) (toB n (z ∘ Sum.inr) j) l := by
  simp [mulp, Bp, Cp, mul, toB, cOf]

theorem zfam_constr : IsConstr (Zfam n) := by
  classical
  set B := fun z : ιs n ⊕ Fin (n * n) → ℂ => toB n (z ∘ Sum.inr)
  have hN : IsConstr {z : ιs n ⊕ Fin (n * n) → ℂ | ∀ i, Nz (B z i)} := by
    have : {z : ιs n ⊕ Fin (n * n) → ℂ | ∀ i, Nz (B z i)} = ⋂ i, ⋃ p : Fin n,
        {z | ∀ P ∈ Set.range (fun q : {q : Fin n // q < p} => Bp n i q) ∪ {Bp n i p - 1}, eval z P = 0} := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Nz]
      refine forall_congr' fun i => exists_congr fun p => ?_
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, forall_eq_or_imp]
      constructor
      · rintro ⟨h0, h1⟩ P (⟨q, rfl⟩ | rfl)
        · rw [eval_Bp]; exact h0 q q.2
        · simp [eval_Bp, h1, B]
      · intro h
        refine ⟨fun q hq => ?_, ?_⟩
        · have := h _ (Or.inl ⟨⟨q, hq⟩, rfl⟩); rwa [eval_Bp] at this
        · have := h _ (Or.inr rfl); simp [eval_Bp] at this; exact sub_eq_zero.mp this
    rw [this]; exact IsConstr.iInter' _ fun i => IsConstr.iUnion _ fun p => IsConstr.closed _
  have hD : IsConstr {z : ιs n ⊕ Fin (n * n) → ℂ | (Matrix.of (B z)).det ≠ 0} := by
    have : {z : ιs n ⊕ Fin (n * n) → ℂ | (Matrix.of (B z)).det ≠ 0} =
        {z | ∀ P ∈ ({(Matrix.of fun i r => Bp n i r).det} : Set (MvPolynomial _ ℂ)), eval z P = 0}ᶜ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff, forall_eq]
      rw [RingHom.map_det]
      have : (eval z).mapMatrix (Matrix.of fun i r => Bp n i r) = Matrix.of (B z) := by
        ext i r; simp [eval_Bp, B]
      rw [this]
    rw [this]; exact (IsConstr.closed _).compl
  have hC : IsConstr {z : ιs n ⊕ Fin (n * n) → ℂ | ∀ i j, ∃ k, ∀ a b,
      mul (cOf n (z ∘ Sum.inl)) (B z i) (B z j) a * B z k b -
        mul (cOf n (z ∘ Sum.inl)) (B z i) (B z j) b * B z k a = 0} := by
    have : {z : ιs n ⊕ Fin (n * n) → ℂ | ∀ i j, ∃ k, ∀ a b,
        mul (cOf n (z ∘ Sum.inl)) (B z i) (B z j) a * B z k b -
          mul (cOf n (z ∘ Sum.inl)) (B z i) (B z j) b * B z k a = 0} =
        ⋂ i, ⋂ j, ⋃ k, {z | ∀ P ∈ Set.range (fun ab : Fin n × Fin n =>
          mulp n i j ab.1 * Bp n k ab.2 - mulp n i j ab.2 * Bp n k ab.1), eval z P = 0} := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_range,
        forall_exists_index, forall_apply_eq_imp_iff, Prod.forall]
      simp [eval_mulp, eval_Bp, B]
    rw [this]
    exact IsConstr.iInter' _ fun i => IsConstr.iInter' _ fun j => IsConstr.iUnion _ fun k => IsConstr.closed _
  have heq : Zfam n = {z | ∀ i, Nz (B z i)} ∩ {z | (Matrix.of (B z)).det ≠ 0} ∩
      {z | ∀ i j, ∃ k, ∀ a b, mul (cOf n (z ∘ Sum.inl)) (B z i) (B z j) a * B z k b -
        mul (cOf n (z ∘ Sum.inl)) (B z i) (B z j) b * B z k a = 0} := by
    ext z
    simp only [Zfam, NF, IsMultBasis, Set.mem_setOf_eq, Set.mem_inter_iff]
    have hli : LinearIndependent ℂ (B z) ↔ (Matrix.of (B z)).det ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
      exact Matrix.linearIndependent_row_iff_isUnit
    change ((∀ i, Nz (B z i)) ∧ LinearIndependent ℂ (B z) ∧ _) ↔ _
    rw [hli]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun i j => ?_⟩
      obtain ⟨k, hk⟩ := h3 i j
      exact ⟨k, (par_iff2 ((hli.mpr h2).ne_zero k)).mp hk⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun i j => ?_⟩
      obtain ⟨k, hk⟩ := h3 i j
      exact ⟨k, (par_iff2 ((hli.mpr h2).ne_zero k)).mpr hk⟩
  rw [heq]; exact (hN.inter hD).inter hC
end fam

theorem cOf_pt {n : ℕ} (c : SC n) : cOf n (pt c) = c := rfl

theorem toB_bij (n : ℕ) : Function.Bijective (toB n) := by
  refine ⟨fun y y' h => funext fun m => ?_, fun B => ⟨fun m => B (finProdFinEquiv.symm m).1
    (finProdFinEquiv.symm m).2, funext fun i => funext fun r => by simp [toB]⟩⟩
  have := congrFun (congrFun h (finProdFinEquiv.symm m).1) (finProdFinEquiv.symm m).2
  simp only [toB, Prod.mk.eta, Equiv.apply_symm_apply] at this
  exact this

theorem nmb_bounded (n : ℕ) : ∃ D : ℕ, ∀ c : SC n, NMB c ≠ ⊤ → NMB c ≤ D := by
  obtain ⟨D, hD⟩ := fib_bound (n * n) (zfam_constr n)
  refine ⟨D, fun c hc => ?_⟩
  have hfib : {y | Sum.elim (pt c) y ∈ Zfam n} = toB n ⁻¹' NF c := by
    ext y; simp [Zfam, cOf_pt, Function.comp_def]
  have hfin := NF_finite c hc
  have hF : {y | Sum.elim (pt c) y ∈ Zfam n}.Finite := by
    rw [hfib]; exact hfin.preimage (toB_bij n).1.injOn
  have hc1 := hD (pt c) hF
  rw [hfib] at hc1
  have himg : toB n '' (toB n ⁻¹' NF c) = NF c := Set.image_preimage_eq _ (toB_bij n).2
  have hcard : (toB n ⁻¹' NF c).ncard = (NF c).ncard := by
    conv_rhs => rw [← himg]
    rw [Set.ncard_image_of_injective _ (toB_bij n).1]
  calc NMB c ≤ (NF c).encard := nmb_le_NF c
    _ = ((NF c).ncard : ℕ∞) := (Set.Finite.cast_ncard_eq hfin).symm
    _ ≤ D := by rw [← hcard]; exact_mod_cast hc1

theorem nmb_Cn_finite (n : ℕ) : NMB (Cn n) ≠ ⊤ := by
  classical
  set R : Set ℂ := {0} ∪ ((Polynomial.nthRoots n.factorial (1 : ℂ)).toFinset : Set ℂ)
  have hR : R.Finite := (Set.finite_singleton 0).union (Finset.finite_toSet _)
  have hsub : NF (Cn n) ⊆ Set.pi Set.univ (fun _ => Set.pi Set.univ fun _ => R) := by
    intro B hB i _ r _
    obtain ⟨p, -, hp⟩ := hB.1 i
    obtain ⟨d, t, hd1, hdn, hr⟩ := mb_roots B hB.2 i
    by_cases h0 : B i r = 0
    · exact Or.inl h0
    · right
      have ht : t = 1 := by rw [← hr p (by rw [hp]; exact one_ne_zero), hp, one_pow]
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hd1 hdn
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_nthRoots (Nat.factorial_pos n), hm, pow_mul, hr r h0, ht, one_pow]
  have hfin : (NF (Cn n)).Finite := ((Set.Finite.pi fun _ => Set.Finite.pi fun _ => hR)).subset hsub
  rw [NMB, mblines_eq, Set.encard_ne_top_iff]
  exact hfin.image _

theorem prop_38.proved : prop_38.Claim := by
  intro n
  obtain ⟨D, hD⟩ := nmb_bounded n
  refine ⟨⟨D, hD⟩, ?_, le_iSup₂_of_le (Cn n) (nmb_Cn_finite n) le_rfl⟩
  exact lt_of_le_of_lt (iSup₂_le fun c h => hD c h) (ENat.coe_lt_top D)
end MBLean
