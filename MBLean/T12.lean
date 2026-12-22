import MBLean.T11
/-! # Proposition 8: the multiplicative bases of a two-dimensional algebra through lines, and the
number of bases of the rows `A01`–`A08`, `A15`, `A16`, `A20`. -/
set_option linter.all false
namespace MBLean

/-- Representative vectors of the lines of `ℂ²`: `(1,z)` and `(0,1)`. -/
def vecOf : Option ℂ → Fin 2 → ℂ
  | none => ![0, 1]
  | some z => ![1, z]

def lineOf (p : Option ℂ) : Submodule ℂ (Fin 2 → ℂ) := ℂ ∙ vecOf p

/-- `D(w,u) = w₀u₁ - w₁u₀`. -/
def D2' (w u : Fin 2 → ℂ) : ℂ := w 0 * u 1 - w 1 * u 0

theorem vecOf_ne (p : Option ℂ) : vecOf p ≠ 0 := by
  cases p <;> intro h <;> have := congrFun h 0 <;> have := congrFun h 1 <;> simp_all [vecOf]

theorem par_iff {w u : Fin 2 → ℂ} (hu : u ≠ 0) : (∃ t : ℂ, w = t • u) ↔ D2' w u = 0 := by
  constructor
  · rintro ⟨t, rfl⟩; simp [D2']; ring
  · intro h
    simp only [D2'] at h
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro h1; apply hu; funext k; fin_cases k <;> simp [h0, h1]
      refine ⟨w 1 / u 1, ?_⟩
      funext k; fin_cases k
      · simp [h0]; rw [h0] at h; simpa [h1] using h
      · simp; field_simp
    · refine ⟨w 0 / u 0, ?_⟩
      funext k; fin_cases k
      · simp; field_simp
      · simp; field_simp; linear_combination -h

theorem line_rep (w : Fin 2 → ℂ) (hw : w ≠ 0) : ∃ p : Option ℂ, ∃ t : ℂ, t ≠ 0 ∧ w = t • vecOf p := by
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by intro h1; apply hw; funext k; fin_cases k <;> simp [h0, h1]
    refine ⟨none, w 1, h1, ?_⟩; funext k; fin_cases k <;> simp [vecOf, h0]
  · refine ⟨some (w 1 / w 0), w 0, h0, ?_⟩; funext k; fin_cases k <;> simp [vecOf]; field_simp

theorem lineOf_inj {p q : Option ℂ} (h : lineOf p = lineOf q) : p = q := by
  have : vecOf q ∈ lineOf p := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp this
  have e0 := congrFun ht 0; have e1 := congrFun ht 1
  cases p <;> cases q <;> simp [vecOf] at e0 e1 ⊢
  all_goals first | (subst e0; simpa using e1) | (subst e0; simpa using e1.symm) | grind

theorem lineOf_smul (p : Option ℂ) {t : ℂ} (ht : t ≠ 0) : ℂ ∙ (t • vecOf p) = lineOf p :=
  Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht) _

/-- The multiplicativity condition for a pair of vectors. -/
def GoodV (c : SC 2) (u v : Fin 2 → ℂ) : Prop :=
  ∀ i j : Fin 2, D2' (mul c (![u, v] i) (![u, v] j)) u * D2' (mul c (![u, v] i) (![u, v] j)) v = 0

theorem mb_iff (c : SC 2) (u v : Fin 2 → ℂ) :
    IsMultBasis c ![u, v] ↔ D2' u v ≠ 0 ∧ GoodV c u v := by
  constructor
  · rintro ⟨hli, hm⟩
    have hd := det_ne_zero_of_li hli
    have hu : u ≠ 0 := fun h => hd (by simp [h])
    have hv : v ≠ 0 := fun h => hd (by simp [h])
    refine ⟨by simpa [D2'] using hd, fun i j => ?_⟩
    obtain ⟨k, t, ht⟩ := hm i j
    fin_cases k
    · have : D2' (mul c (![u, v] i) (![u, v] j)) u = 0 := (par_iff hu).mp ⟨t, ht⟩
      rw [this, zero_mul]
    · have : D2' (mul c (![u, v] i) (![u, v] j)) v = 0 := (par_iff hv).mp ⟨t, ht⟩
      rw [this, mul_zero]
  · rintro ⟨hd, hg⟩
    have hu : u ≠ 0 := fun h => hd (by simp [h, D2'])
    have hv : v ≠ 0 := fun h => hd (by simp [h, D2'])
    refine ⟨li_of_det (by simpa [D2'] using hd), fun i j => ?_⟩
    rcases mul_eq_zero.mp (hg i j) with h | h
    · obtain ⟨t, ht⟩ := (par_iff hu).mpr h; exact ⟨0, t, ht⟩
    · obtain ⟨t, ht⟩ := (par_iff hv).mpr h; exact ⟨1, t, ht⟩

theorem mb_rescale {c : SC 2} {b b' : Fin 2 → Fin 2 → ℂ} (hb : IsMultBasis c b) (t : Fin 2 → ℂ)
    (ht : ∀ i, t i ≠ 0) (h : ∀ i, b i = t i • b' i) : IsMultBasis c b' := by
  obtain ⟨hli, hm⟩ := hb
  have hbi : ∀ i, b' i = (t i)⁻¹ • b i := by
    intro i; rw [h i, smul_smul, inv_mul_cancel₀ (ht i), one_smul]
  have hb' : b' = fun i => (t i)⁻¹ • b i := funext hbi
  refine ⟨?_, fun i j => ?_⟩
  · rw [hb']
    exact hli.units_smul (fun i => Units.mk0 ((t i)⁻¹) (inv_ne_zero (ht i)))
  · obtain ⟨k, s, hs⟩ := hm i j
    refine ⟨k, (t i)⁻¹ * (t j)⁻¹ * s * t k, ?_⟩
    rw [hbi i, hbi j, mul_smul_left, mul_smul_right, hs, h k]
    simp only [smul_smul]; congr 1; ring

/-- The sets of lines of multiplicative bases, through representative vectors. -/
theorem mbLines_eq (c : SC 2) : MBLines c =
    {L | ∃ p q : Option ℂ, p ≠ q ∧ GoodV c (vecOf p) (vecOf q) ∧ L = {lineOf p, lineOf q}} := by
  ext L; constructor
  · rintro ⟨b, hb, rfl⟩
    have hd := det_ne_zero_of_li hb.1
    have h0 : b 0 ≠ 0 := fun h => hd (by simp [h])
    have h1 : b 1 ≠ 0 := fun h => hd (by simp [h])
    obtain ⟨p, s, hs, hp⟩ := line_rep _ h0
    obtain ⟨q, t, ht, hq⟩ := line_rep _ h1
    have hb' : IsMultBasis c ![vecOf p, vecOf q] :=
      mb_rescale hb ![s, t] (by intro i; fin_cases i <;> simpa) (by intro i; fin_cases i <;> simpa)
    obtain ⟨hd', hg⟩ := (mb_iff c _ _).mp hb'
    refine ⟨p, q, ?_, hg, ?_⟩
    · rintro rfl; exact hd' (by simp [D2']; ring)
    · ext M; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i
        · left; simp [hp, lineOf_smul p hs]
        · right; simp [hq, lineOf_smul q ht]
      · rintro (rfl | rfl)
        · exact ⟨0, by simp [hp, lineOf_smul p hs]⟩
        · exact ⟨1, by simp [hq, lineOf_smul q ht]⟩
  · rintro ⟨p, q, hpq, hg, rfl⟩
    have hd : D2' (vecOf p) (vecOf q) ≠ 0 := by
      intro h; apply hpq
      cases p <;> cases q <;> simp_all [D2', vecOf] <;> grind
    refine ⟨![vecOf p, vecOf q], (mb_iff c _ _).mpr ⟨hd, hg⟩, ?_⟩
    ext M; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · left; rfl
      · right; rfl

theorem goodV_iff (c : SC 2) (u v : Fin 2 → ℂ) : GoodV c u v ↔
    D2' (mul c u u) u * D2' (mul c u u) v = 0 ∧ D2' (mul c u v) u * D2' (mul c u v) v = 0 ∧
    D2' (mul c v u) u * D2' (mul c v u) v = 0 ∧ D2' (mul c v v) u * D2' (mul c v v) v = 0 := by
  simp only [GoodV, Fin.forall_fin_two]; simp [and_assoc]

theorem goodV_comm (c : SC 2) (u v : Fin 2 → ℂ) : GoodV c u v ↔ GoodV c v u := by
  rw [goodV_iff, goodV_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by rw [mul_comm]; exact h4, by rw [mul_comm]; exact h3, by rw [mul_comm]; exact h2,
      by rw [mul_comm]; exact h1⟩

/-- An infinite set of lines, each in some multiplicative basis, gives `N = ∞`. -/
theorem nmb_top (c : SC 2) (S : Set (Option ℂ)) (hS : S.Infinite)
    (h : ∀ p ∈ S, ∃ q, p ≠ q ∧ GoodV c (vecOf p) (vecOf q)) : NMB c = ⊤ := by
  rw [NMB, Set.encard_eq_top_iff]
  intro hfin
  apply hS
  have hU : (⋃₀ MBLines c).Finite := by
    refine hfin.sUnion fun L hL => ?_
    rw [mbLines_eq] at hL
    obtain ⟨p, q, -, -, rfl⟩ := hL
    exact Set.toFinite _
  refine (hU.preimage (f := lineOf) (fun p _ q _ h => lineOf_inj h)).subset fun p hp => ?_
  obtain ⟨q, hpq, hg⟩ := h p hp
  refine ⟨{lineOf p, lineOf q}, ?_, by simp⟩
  rw [mbLines_eq]; exact ⟨p, q, hpq, hg, rfl⟩

theorem pair_lines_eq {p q p' q' : Option ℂ} :
    ({lineOf p, lineOf q} : Set (Submodule ℂ (Fin 2 → ℂ))) = {lineOf p', lineOf q'} ↔
      (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  rw [Set.pair_eq_pair_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨lineOf_inj h1, lineOf_inj h2⟩
    · exact Or.inr ⟨lineOf_inj h1, lineOf_inj h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- The multiplicative bases are exactly the listed pairs. -/
theorem mbLines_list (c : SC 2) (L : List (Option ℂ × Option ℂ))
    (hgood : ∀ x ∈ L, x.1 ≠ x.2 ∧ GoodV c (vecOf x.1) (vecOf x.2))
    (hcomp : ∀ p q, p ≠ q → GoodV c (vecOf p) (vecOf q) →
      ∃ x ∈ L, (p = x.1 ∧ q = x.2) ∨ (p = x.2 ∧ q = x.1)) :
    MBLines c = {s | ∃ x ∈ L, s = {lineOf x.1, lineOf x.2}} := by
  rw [mbLines_eq]; ext s; constructor
  · rintro ⟨p, q, hpq, hg, rfl⟩
    obtain ⟨x, hx, h⟩ := hcomp p q hpq hg
    exact ⟨x, hx, pair_lines_eq.mpr h⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, x.2, (hgood x hx).1, (hgood x hx).2, rfl⟩

/-- Counting the listed pairs when they are pairwise different. -/
theorem nmb_list (c : SC 2) (L : List (Option ℂ × Option ℂ))
    (hgood : ∀ x ∈ L, x.1 ≠ x.2 ∧ GoodV c (vecOf x.1) (vecOf x.2))
    (hcomp : ∀ p q, p ≠ q → GoodV c (vecOf p) (vecOf q) →
      ∃ x ∈ L, (p = x.1 ∧ q = x.2) ∨ (p = x.2 ∧ q = x.1))
    (hnd : L.Pairwise fun x y => ¬ ((x.1 = y.1 ∧ x.2 = y.2) ∨ (x.1 = y.2 ∧ x.2 = y.1))) :
    NMB c = L.length := by
  rw [NMB, mbLines_list c L hgood hcomp]
  have : {s | ∃ x ∈ L, s = ({lineOf x.1, lineOf x.2} : Set (Submodule ℂ (Fin 2 → ℂ)))} =
      (L.map fun x => ({lineOf x.1, lineOf x.2} : Set (Submodule ℂ (Fin 2 → ℂ)))).toFinset := by
    ext s; simp [eq_comm]
  rw [this, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup]
  · simp
  · rw [List.Nodup, List.pairwise_map]
    exact hnd.imp fun h e => h (pair_lines_eq.mp e)

macro "rowsimp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [goodV_iff, D2', vecOf, mul2_apply, row, A01, A02, A03, A04, A05, A06, A07, A08,
      A09, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2,
      Fin.sum_univ_two] $[$loc]?)

/-- Completeness of a list of bases, by solving the equations in each of the 16 branches. -/
macro "solveRow" : tactic =>
  `(tactic| (intro p q hpq hg
             rcases p with _ | a <;> rcases q with _ | b
             · exact absurd rfl hpq
             · rw [goodV_comm] at hg
               rowsimp at hg
               simp
               (try casesm* (_ ∧ _), (_ ∨ _)) <;> grind
             · rowsimp at hg
               simp
               (try casesm* (_ ∧ _), (_ ∨ _)) <;> grind
             · have hab : a ≠ b := fun h => hpq (by rw [h])
               rowsimp at hg
               simp
               (try casesm* (_ ∧ _), (_ ∨ _)) <;> grind))

macro "goodL" : tactic =>
  `(tactic| (rw [← List.forall_iff_forall_mem]; simp only [List.Forall]
             repeat' apply And.intro
             all_goals first
               | (simp; done) | (norm_num; done)
               | (rowsimp <;> (try field_simp) <;> grind)
               | grind))

macro "ndL" : tactic => `(tactic| (simp [List.pairwise_cons] <;> grind))

theorem nmbVal19 (α β : ℂ) : nmbVal 19 α β =
    if (α, β) = (0, 0) ∨ (α, β) = (1, 1) then 4 else if α = β ∧ α ^ 2 = α + 1 then 3
    else if α + β ≠ 1 ∨ (α, β) = (1, 0) ∨ (α, β) = (0, 1) then 2 else 1 := by
  unfold nmbVal
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]

macro "nmbL" L:term : tactic =>
  `(tactic| (rw [nmb_list _ $L (by goodL) (by solveRow) (by ndL)]; rfl))

set_option maxHeartbeats 0 in
theorem nmb_A20 (α β : ℂ) : NMB (row 19 α β) = nmbVal 19 α β := by
  rw [nmbVal19]
  split_ifs with h0 h1 h2
  · rcases h0 with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · nmbL [(some 0, none), (some 0, some 1), (some 1, none), (some 1, some (-1))]
    · nmbL [(some 0, none), (some 0, some (-1)), (some (-1), none), (some (-1/2), none)]
  · obtain ⟨rfl, hψ⟩ := h1
    have : 2 * α - 1 ≠ 0 := by intro h; grind
    nmbL [(some 0, none), (some 0, some (-1 / (2 * α - 1))), (some (1 - α), some (α - 2))]
  · by_cases hs : α + β = 1
    · have h3 : (α, β) = (1, 0) ∨ (α, β) = (0, 1) := by tauto
      rcases h3 with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · nmbL [(some 0, none), (some (-1), none)]
      · nmbL [(some 0, none), (some (-1), none)]
    · have : 1 - α - β ≠ 0 := by intro h; apply hs; linear_combination -h
      nmbL [(some 0, none), (some 0, some (1 / (1 - α - β)))]
  · nmbL [(some 0, none)]

theorem nmb_top' (c : SC 2) (T : Set ℂ) (hT : T.Infinite) (q : ℂ → Option ℂ)
    (h : ∀ t ∈ T, some t ≠ q t ∧ GoodV c (vecOf (some t)) (vecOf (q t))) : NMB c = ⊤ :=
  nmb_top c (some '' T) (hT.image (Option.some_injective _).injOn)
    (by rintro _ ⟨t, ht, rfl⟩; exact ⟨q t, h t ht⟩)

theorem inf_avoid (F : Finset ℂ) : {t : ℂ | t ∉ F}.Infinite :=
  F.finite_toSet.infinite_compl

macro "nmbInf" T:term:max q:term:max : tactic =>
  `(tactic| (refine nmb_top' _ $T ?_ $q ?_
             · first
                 | exact Set.infinite_univ
                 | exact inf_avoid {0}
                 | exact (inf_avoid {0, 1, -1}).mono (by intro t ht; simp at ht ⊢; tauto)
             · intro t ht
               simp at ht
               refine ⟨by first | (simp; done) | (simp; grind) | grind, ?_⟩
               rowsimp <;> (try field_simp) <;> grind))

theorem nmbVal_top (k : Fin 25) (hk : k ∈ ({0, 1, 4, 5, 6, 7, 14, 15} : Finset (Fin 25))) (α β : ℂ) :
    nmbVal k α β = ⊤ := by
  unfold nmbVal; rw [if_pos hk]

set_option maxHeartbeats 0 in
theorem nmb_rows_top (k : Fin 25) (hk : k ∈ ({0, 1, 4, 5, 6, 7, 14, 15} : Finset (Fin 25)))
    (α β : ℂ) : NMB (row k α β) = nmbVal k α β := by
  rw [nmbVal_top k hk]
  fin_cases k <;> simp at hk
  · nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
  · nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
  · nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
  · nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
  · nmbInf {t | t ∉ ({0, 1, -1} : Finset ℂ)} (fun t => some (1 / t))
  · nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
  · nmbInf Set.univ (fun _ => none)
  · nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)

theorem nmbVal23 (k : Fin 25) (hk : k = 2 ∨ k = 3) (α β : ℂ) : nmbVal k α β = 2 := by
  unfold nmbVal
  rw [if_neg (by rcases hk with rfl | rfl <;> decide), if_pos hk]

set_option maxHeartbeats 0 in
theorem nmb_A03 (α β : ℂ) : NMB (row 2 α β) = nmbVal 2 α β := by
  rw [nmbVal23 2 (Or.inl rfl)]; nmbL [(some 0, none), (some 1, some (-1))]

set_option maxHeartbeats 0 in
theorem nmb_A04 (α β : ℂ) : NMB (row 3 α β) = nmbVal 3 α β := by
  rw [nmbVal23 3 (Or.inr rfl)]; nmbL [(some 0, none), (some 1, some (-1))]
end MBLean
