import MBLean.T13
import MBLean.T14
/-! # Proposition 8: values of `N(A)`, all multiplicative bases, and the classification for `N = 3, 4`. -/
set_option linter.all false
namespace MBLean
open Matrix

theorem mbLines_le {n : ℕ} {c d : SC n} (h : Iso c d) : NMB c ≤ NMB d := by
  obtain ⟨φ, hφ⟩ := h
  have hinj : Function.Injective (Submodule.map φ.toLinearMap) :=
    Submodule.map_injective_of_injective φ.injective
  apply Set.encard_le_encard_of_injOn (f := fun L => Submodule.map φ.toLinearMap '' L)
  · rintro L ⟨b, hb, rfl⟩
    refine ⟨fun i => φ (b i), ⟨hb.1.map' φ.toLinearMap (LinearEquiv.ker φ), fun i j => ?_⟩, ?_⟩
    · obtain ⟨k, t, ht⟩ := hb.2 i j
      exact ⟨k, t, by rw [← hφ, ht, map_smul]⟩
    · show Submodule.map _ '' _ = _
      rw [← Set.range_comp]; congr 1; funext i
      simp [Submodule.map_span]
  · intro L1 _ L2 _ he; exact hinj.image_injective he
theorem nmb_iso {c d : SC 2} (h : Iso c d) : NMB c = NMB d :=
  le_antisymm (mbLines_le h) (mbLines_le h.symm)

theorem nmb_zero (c : SC 2) (h : ∀ x y, mul c x y = 0) : NMB c = ⊤ := by
  refine nmb_top' c Set.univ Set.infinite_univ (fun _ => none) fun t _ => ⟨by simp, ?_⟩
  rw [goodV_iff]; simp [h, D2']

theorem nmb_noMB (c : SC 2) (h : ¬ HasMultBasis c) : NMB c = 0 := by
  rw [NMB, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro L ⟨b, hb, -⟩; exact h ⟨b, hb⟩

theorem ite_mem2 {S : Set ℕ∞} {p : Prop} [Decidable p] {a b : ℕ∞} (ha : a ∈ S) (hb : b ∈ S) :
    (if p then a else b) ∈ S := by split <;> assumption

theorem nmbVal_mem (k : Fin 25) (α β : ℂ) : nmbVal k α β ∈ ({0, 1, 2, 3, 4, ⊤} : Set ℕ∞) := by
  unfold nmbVal
  repeat' apply ite_mem2
  all_goals simp

theorem iso_row_of_mb (c : SC 2) (hm : HasMultBasis c) (hn : NonZeroAlg c) :
    ∃ k α β, Iso c (row k α β) := by
  obtain ⟨b, hb⟩ := hm
  obtain ⟨k, α, β, he⟩ := thm4_exist c b hb hn
  exact ⟨k, α, β, (iso_of_equivTo hb.1 he).symm⟩

theorem nmb_mem (c : SC 2) : NMB c ∈ ({0, 1, 2, 3, 4, ⊤} : Set ℕ∞) := by
  by_cases hm : HasMultBasis c
  · by_cases hn : NonZeroAlg c
    · obtain ⟨k, α, β, hi⟩ := iso_row_of_mb c hm hn
      rw [nmb_iso hi, nmb_row]; exact nmbVal_mem k α β
    · have : ∀ x y, mul c x y = 0 := by
        intro x y; by_contra h; exact hn ⟨x, y, h⟩
      rw [nmb_zero c this]; simp
  · rw [nmb_noMB c hm]; simp

theorem iso_A20_A19 : Iso (A20 0 0) (A19 1 1) := by isoT ![![1 / 2, 1 / 2], ![1 / 2, -1 / 2]]
theorem iso_A20_A20 : Iso (A20 0 0) (A20 1 1) := by isoT ![![1, 0], ![-1, 1]]
theorem iso_A23_A19 : Iso (A23 0 0) (A19 (-1) (-1)) := by isoT ![![1 / 2, 1 / 2], ![1 / 2, -1 / 2]]
theorem A20_Cn : A20 0 0 = Cn 2 := by
  funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [A20, tab2, Cn]

theorem iso_A23_psi (ψ : ℂ) (hψ : ψ ^ 2 = ψ + 1) : Iso (A23 1 1) (A20 ψ ψ) := by
  have h1 : 1 - ψ ≠ 0 := by intro h; have : ψ = 1 := by linear_combination -h
                            subst this; norm_num at hψ
  isoT ![![-(1 / (1 - ψ)) ^ 2, -(1 / (1 - ψ)) ^ 2 * (ψ - 2)], ![1 / (1 - ψ), 1]]

theorem li_stdB : LinearIndependent ℂ (stdB 2) := by
  have := (Pi.basisFun ℂ (Fin 2)).linearIndependent
  convert this using 1; funext i k; simp [stdB, Pi.single_apply]

theorem iso_A23_zeta (ζ : ℂ) (hζ : ζ ^ 3 = 1) : Iso (A23 1 1) (A23 ζ ζ) := by
  have := thm4_lastCol 22 1 1 (fun p => (ζ * p.1, ζ * p.2)) (by simp [lastCol]; exact ⟨ζ, hζ, rfl⟩)
  have h := iso_of_equivTo li_stdB this
  simp at h
  exact h.symm

set_option maxHeartbeats 4000000 in
theorem val4 (k : Fin 25) (α β : ℂ) (h : nmbVal k α β = 4) :
    Iso (row k α β) (A20 0 0) ∨ Iso (row k α β) (A23 0 0) := by
  fin_cases k
  · have h' := (nmbVal_top 0 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 1 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal23 2 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal23 3 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 4 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 5 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 6 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 7 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 8 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 9 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 10 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal11 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 12 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 13 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 14 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 15 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal16 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal17 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal18 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
    rcases ‹(α, β) = (1, 1) ∨ (α, β) = (-1, -1)› with hh | hh <;> simp only [Prod.mk.injEq] at hh <;> obtain ⟨rfl, rfl⟩ := hh
    · left; exact iso_A20_A19.symm
    · right; exact iso_A23_A19.symm
  · have h' := (nmbVal19 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
    rcases ‹(α, β) = (0, 0) ∨ (α, β) = (1, 1)› with hh | hh <;> simp only [Prod.mk.injEq] at hh <;> obtain ⟨rfl, rfl⟩ := hh
    · left; exact Iso.refl _
    · left; exact iso_A20_A20.symm
  · have h' := (nmbVal2021 20 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
    simp only [Prod.mk.injEq] at *; obtain ⟨rfl, rfl⟩ := ‹α = 0 ∧ β = 0›
    left; convert Iso.refl (A20 0 0) using 1; funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [row, A20, A21, A22, A23, A24, A25, tab2]
  · have h' := (nmbVal2021 21 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
    simp only [Prod.mk.injEq] at *; obtain ⟨rfl, rfl⟩ := ‹α = 0 ∧ β = 0›
    left; convert Iso.refl (A20 0 0) using 1; funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [row, A20, A21, A22, A23, A24, A25, tab2]
  · have h' := (nmbVal22 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
    simp only [Prod.mk.injEq] at *; obtain ⟨rfl, rfl⟩ := ‹α = 0 ∧ β = 0›
    right; convert Iso.refl (A23 0 0) using 1; funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [row, A20, A21, A22, A23, A24, A25, tab2]
  · have h' := (nmbVal2324 23 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
    simp only [Prod.mk.injEq] at *; obtain ⟨rfl, rfl⟩ := ‹α = 0 ∧ β = 0›
    right; convert Iso.refl (A23 0 0) using 1; funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [row, A20, A21, A22, A23, A24, A25, tab2]
  · have h' := (nmbVal2324 24 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
    simp only [Prod.mk.injEq] at *; obtain ⟨rfl, rfl⟩ := ‹α = 0 ∧ β = 0›
    right; convert Iso.refl (A23 0 0) using 1; funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [row, A20, A21, A22, A23, A24, A25, tab2]

theorem val3 (k : Fin 25) (α β : ℂ) (h : nmbVal k α β = 3) : Iso (row k α β) (A23 1 1) := by
  fin_cases k
  · have h' := (nmbVal_top 0 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 1 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal23 2 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal23 3 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 4 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 5 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 6 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 7 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 8 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 9 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 10 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal11 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 12 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_g3 13 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 14 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal_top 15 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal16 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal17 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal18 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal19 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
    obtain ⟨rfl, hψ⟩ := ‹α = β ∧ α ^ 2 = α + 1›; exact (iso_A23_psi α hψ).symm
  · have h' := (nmbVal2021 20 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal2021 21 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal22 α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
    obtain ⟨rfl, hζ⟩ := ‹α = β ∧ α ^ 3 = 1›; exact (iso_A23_zeta α hζ).symm
  · have h' := (nmbVal2324 23 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip
  · have h' := (nmbVal2324 24 (by decide) α β).symm.trans h; clear h
    (try split_ifs at h') <;> first | (exfalso; simp at h'; done) | (exfalso; norm_num at h'; done) | skip

theorem nmb4_iff (c : SC 2) : NMB c = 4 ↔ Iso c (A20 0 0) ∨ Iso c (A23 0 0) := by
  constructor
  · intro h
    have hm : HasMultBasis c := by by_contra hm; rw [nmb_noMB c hm] at h; norm_num at h
    have hn : NonZeroAlg c := by
      by_contra hn
      have : ∀ x y, mul c x y = 0 := fun x y => by by_contra h'; exact hn ⟨x, y, h'⟩
      rw [nmb_zero c this] at h; simp at h
    obtain ⟨k, α, β, hi⟩ := iso_row_of_mb c hm hn
    rw [nmb_iso hi, nmb_row] at h
    rcases val4 k α β h with h' | h'
    · exact Or.inl (hi.trans h')
    · exact Or.inr (hi.trans h')
  · rintro (h | h)
    · rw [nmb_iso h]; exact (nmb_row 19 0 0).trans (by rw [nmbVal19]; simp)
    · rw [nmb_iso h]; exact (nmb_row 22 0 0).trans (by rw [nmbVal22]; simp)

theorem nmb3_iff (c : SC 2) : NMB c = 3 ↔ Iso c (A23 1 1) := by
  constructor
  · intro h
    have hm : HasMultBasis c := by by_contra hm; rw [nmb_noMB c hm] at h; norm_num at h
    have hn : NonZeroAlg c := by
      by_contra hn
      have : ∀ x y, mul c x y = 0 := fun x y => by by_contra h'; exact hn ⟨x, y, h'⟩
      rw [nmb_zero c this] at h; simp at h
    obtain ⟨k, α, β, hi⟩ := iso_row_of_mb c hm hn
    rw [nmb_iso hi, nmb_row] at h
    exact hi.trans (val3 k α β h)
  · intro h
    rw [nmb_iso h]; exact (nmb_row 22 1 1).trans (by rw [nmbVal22]; norm_num)

theorem nmb_values : ∀ v ∈ ({0, 1, 2, 3, 4, ⊤} : Set ℕ∞), ∃ c : SC 2, NMB c = v := by
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨KA1 0, nmb_noMB _ (KA1_noMB 0)⟩
  · exact ⟨row 8 1 1, (nmb_row 8 1 1).trans (by rw [nmbVal_g3 8 (by decide)]; simp)⟩
  · exact ⟨row 2 0 0, (nmb_row 2 0 0).trans (nmbVal23 2 (Or.inl rfl) 0 0)⟩
  · exact ⟨row 22 1 1, (nmb_row 22 1 1).trans (by rw [nmbVal22]; norm_num)⟩
  · exact ⟨row 19 0 0, (nmb_row 19 0 0).trans (by rw [nmbVal19]; simp)⟩
  · exact ⟨row 0 0 0, (nmb_row 0 0 0).trans (nmbVal_top 0 (by decide) 0 0)⟩

macro "linesFin" : tactic =>
  `(tactic| (ext s
             simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_nil_iff, Set.mem_insert_iff,
               Set.mem_singleton_iff, exists_eq_or_imp, or_false, false_and, exists_false,
               exists_eq_left]
             exact Iff.rfl))

macro "linesL" L:term : tactic =>
  `(tactic| (rw [mbLines_list _ $L (by goodL) (by solveRow)]; linesFin))

set_option maxHeartbeats 0 in
theorem L_A03 : MBLines A03 = {stdL, lines2 ![1, 1] ![1, -1]} := by
  linesL [(some 0, none), (some 1, some (-1))]

set_option maxHeartbeats 0 in
theorem L_A20_00 : MBLines (A20 0 0) =
    {stdL, lines2 ![1, 0] ![1, 1], lines2 ![0, 1] ![1, 1], lines2 ![1, 1] ![1, -1]} := by
  linesL [(some 0, none), (some 0, some 1), (none, some 1), (some 1, some (-1))]

set_option maxHeartbeats 0

theorem L_A04 : MBLines A04 = {stdL, lines2 ![1, 1] ![1, -1]} := by
  linesL [(some 0, none), (some 1, some (-1))]

theorem L_A19_11 : MBLines (A19 1 1) =
    {stdL, lines2 ![1, 0] ![1, 1], lines2 ![1, 0] ![1, -1], lines2 ![1, 1] ![1, -1]} := by
  linesL [(some 0, none), (some 0, some 1), (some 0, some (-1)), (some 1, some (-1))]

theorem L_A19_m (s : ℂ) (hs : s ^ 2 = 3) : MBLines (A19 (-1) (-1)) = {stdL, lines2 ![1, 1] ![1, -1],
    lines2 ![1, Complex.I * s] ![1, -(Complex.I / s)], lines2 ![1, -(Complex.I * s)] ![1, Complex.I / s]} := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hI := Complex.I_sq
  rw [mbLines_list _ [(some 0, none), (some 1, some (-1)), (some (Complex.I * s), some (-(Complex.I / s))),
    (some (-(Complex.I * s)), some (Complex.I / s))] (by goodL) ?_]
  · linesFin
  intro p q hpq hg
  rcases p with _ | a <;> rcases q with _ | b
  · exact absurd rfl hpq
  · rw [goodV_comm] at hg; rowsimp at hg; simp; grind
  · rowsimp at hg; simp; grind
  · have hab : a ≠ b := fun h => hpq (by rw [h])
    rowsimp at hg
    obtain ⟨E1, E2, -, E4⟩ := hg
    have := A19m_sol a b s hs hab E1 E2 E4
    simp; tauto

theorem L_A20_11 : MBLines (A20 1 1) =
    {stdL, lines2 ![1, 0] ![1, -1], lines2 ![0, 1] ![1, -1], lines2 ![0, 1] ![1, -1/2]} := by
  linesL [(some 0, none), (some 0, some (-1)), (none, some (-1)), (none, some (-1/2))]

theorem L_A23_00 (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) : MBLines (A23 0 0) = {stdL, lines2 ![1, 1] ![1, -1],
    lines2 ![1, ω] ![1, -ω], lines2 ![1, ω ^ 2] ![1, -ω ^ 2]} := by
  linesL [(some 0, none), (some 1, some (-1)), (some ω, some (-ω)), (some (ω ^ 2), some (-ω ^ 2))]

theorem L_A20_psi (ψ : ℂ) (hψ : ψ ^ 2 = ψ + 1) : MBLines (A20 ψ ψ) = {stdL,
    lines2 ![1, 0] ![1, -1 / (2 * ψ - 1)], lines2 ![1, 1 - ψ] ![1, ψ - 2]} := by
  have : 2 * ψ - 1 ≠ 0 := by intro h; grind
  linesL [(some 0, none), (some 0, some (-1 / (2 * ψ - 1))), (some (1 - ψ), some (ψ - 2))]

theorem L_A23_z (ζ φ φ' : ℂ) (hζ : ζ ^ 3 = 1) (hφ : φ ^ 2 + φ - 1 = 0) (hφ' : φ' ^ 2 + φ' - 1 = 0)
    (hne : φ ≠ φ') :
    MBLines (A23 ζ ζ) = {stdL, lines2 ![1, -ζ] ![1, φ * ζ], lines2 ![1, -ζ] ![1, φ' * ζ]} := by
  have e : (φ - φ') * (φ + φ' + 1) = 0 := by linear_combination hφ - hφ'
  obtain rfl : φ' = -1 - φ := by
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (by linear_combination h) hne
    · linear_combination h
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  linesL [(some 0, none), (some (-ζ), some (φ * ζ)), (some (-ζ), some ((-1 - φ) * ζ))]

theorem L_A17_1 (α : ℂ) (hα : α ≠ 0) : MBLines (A17 α 1) = {stdL, lines2 ![1, 0] ![1, -α]} := by
  linesL [(some 0, none), (some 0, some (-α))]

theorem L_A17 (α β : ℂ) (h1 : β ^ 2 + β = 1) (h2 : α ^ 2 * β = 1) :
    MBLines (A17 α β) = {stdL, lines2 ![1, -α] ![1, -(α * β)]} := by
  linesL [(some 0, none), (some (-α), some (-(α * β)))]

theorem L_A18_1 (β : ℂ) (hβ : β ≠ 0) : MBLines (A18 1 β) = {stdL, lines2 ![1, 0] ![1, -β]} := by
  linesL [(some 0, none), (some 0, some (-β))]

theorem L_A18 (α β : ℂ) (h1 : α ^ 2 + α = 1) (h2 : α * β ^ 2 = 1) :
    MBLines (A18 α β) = {stdL, lines2 ![1, -β] ![1, -(α * β)]} := by
  linesL [(some 0, none), (some (-β), some (-(α * β)))]

theorem L_A19 (α β γ : ℂ) (hγ : γ ^ 2 = α * β) (h1 : (α ^ 2 - 1) * (β ^ 2 - 1) = 0) (h2 : α * β ≠ 0)
    (h3 : (α, β) ≠ (1, 1)) (h4 : (α, β) ≠ (-1, -1)) :
    MBLines (A19 α β) = {stdL, lines2 ![1, γ] ![1, -γ]} := by
  have hγ0 : γ ≠ 0 := by rintro rfl; exact h2 (by simpa using hγ.symm)
  simp only [ne_eq, Prod.mk.injEq, not_and] at h3 h4
  linesL [(some 0, none), (some γ, some (-γ))]

theorem L_A20 (α β : ℂ) (h1 : α + β ≠ 1) (h2 : (α, β) ≠ (0, 0)) (h3 : (α, β) ≠ (1, 1))
    (h4 : ¬ (α = β ∧ α ^ 2 = α + 1)) :
    MBLines (A20 α β) = {stdL, lines2 ![1, 0] ![1, 1 / (1 - α - β)]} := by
  have : 1 - α - β ≠ 0 := by intro h; apply h1; linear_combination -h
  simp only [ne_eq, Prod.mk.injEq, not_and] at h2 h3 h4
  linesL [(some 0, none), (some 0, some (1 / (1 - α - β)))]

theorem L_A20_10 : MBLines (A20 1 0) = {stdL, lines2 ![1, -1] ![0, 1]} := by
  linesL [(some 0, none), (some (-1), none)]
theorem L_A20_01 : MBLines (A20 0 1) = {stdL, lines2 ![1, -1] ![0, 1]} := by
  linesL [(some 0, none), (some (-1), none)]

theorem L_A21_0 (β : ℂ) (h0 : β ≠ 0) (h1 : β ≠ 1) : MBLines (A21 0 β) = {stdL, lines2 ![1, 1 - β] ![0, 1]} := by
  linesL [(some 0, none), (some (1 - β), none)]
theorem L_A21_1 (β : ℂ) (h1 : β ≠ 1) : MBLines (A21 1 β) = {stdL, lines2 ![1, -1] ![0, 1]} := by
  linesL [(some 0, none), (some (-1), none)]
theorem L_A21_0' (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) :
    MBLines (A21 α 0) = {stdL, lines2 ![1, 0] ![1, 1 / (1 - α)]} := by
  have : 1 - α ≠ 0 := fun h => h1 (by linear_combination -h)
  linesL [(some 0, none), (some 0, some (1 / (1 - α)))]
theorem L_A21_1' (α : ℂ) (h1 : α ≠ 1) : MBLines (A21 α 1) = {stdL, lines2 ![1, 0] ![1, -1]} := by
  linesL [(some 0, none), (some 0, some (-1))]
theorem L_A21_d (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) (h2 : α ≠ -1) :
    MBLines (A21 α α) = {stdL, lines2 ![1, 1] ![1, -1]} := by
  linesL [(some 0, none), (some 1, some (-1))]

theorem L_A22_0 (β : ℂ) (h0 : β ≠ 0) (h1 : β ≠ 1) :
    MBLines (A22 0 β) = {stdL, lines2 ![1, 0] ![1, 1 / (1 - β)]} := by
  have : 1 - β ≠ 0 := fun h => h1 (by linear_combination -h)
  linesL [(some 0, none), (some 0, some (1 / (1 - β)))]
theorem L_A22_1 (β : ℂ) (h1 : β ≠ 1) : MBLines (A22 1 β) = {stdL, lines2 ![1, 0] ![1, -1]} := by
  linesL [(some 0, none), (some 0, some (-1))]
theorem L_A22_0' (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) :
    MBLines (A22 α 0) = {stdL, lines2 ![1, 1 - α] ![0, 1]} := by
  linesL [(some 0, none), (some (1 - α), none)]
theorem L_A22_1' (α : ℂ) (h1 : α ≠ 1) : MBLines (A22 α 1) = {stdL, lines2 ![1, -1] ![0, 1]} := by
  linesL [(some 0, none), (some (-1), none)]
theorem L_A22_d (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) (h2 : α ≠ -1) :
    MBLines (A22 α α) = {stdL, lines2 ![1, 1] ![1, -1]} := by
  linesL [(some 0, none), (some 1, some (-1))]

theorem L_A24 (α β : ℂ) (h3 : α ^ 3 = β ^ 3) (hα : α ≠ 0) (h1 : α * β ≠ 1) :
    MBLines (A24 α β) = {stdL, lines2 ![1, β / α] ![1, -(β / α)]} := by
  have hβ : β ≠ 0 := by rintro rfl; exact hα (by simpa using h3)
  have : β / α ≠ 0 := div_ne_zero hβ hα
  linesL [(some 0, none), (some (β / α), some (-(β / α)))]

theorem L_A25 (α β : ℂ) (h3 : α ^ 3 = β ^ 3) (hα : α ≠ 0) (h1 : α * β ≠ 1) :
    MBLines (A25 α β) = {stdL, lines2 ![1, α / β] ![1, -(α / β)]} := by
  have hβ : β ≠ 0 := by rintro rfl; exact hα (by simpa using h3)
  have : α / β ≠ 0 := div_ne_zero hα hβ
  linesL [(some 0, none), (some (α / β), some (-(α / β)))]

theorem nmb_le4 (c : SC 2) (h : NMB c ≠ ⊤) : NMB c ≤ 4 := by
  have := nmb_mem c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h' | h' | h' | h' | h' | h' <;> rw [h'] <;> first | exact absurd h' h | norm_num

theorem prop_8.proved : prop_8.Claim :=
  ⟨nmb_mem, nmb_values, nmb_row, L_A19_11, L_A19_m, L_A20_00, L_A20_11, L_A23_00, L_A20_psi, L_A23_z,
   L_A03, L_A04, L_A17_1, L_A17, L_A18_1, L_A18, L_A19, L_A20, L_A20_10, L_A20_01,
   L_A21_0, L_A21_1, L_A21_0', L_A21_1', L_A21_d, L_A22_0, L_A22_1, L_A22_0', L_A22_1', L_A22_d,
   L_A24, L_A25, nmb_le4, nmb4_iff, iso_A20_A19, iso_A20_A20, A20_Cn ▸ Iso.refl _, iso_A23_A19,
   nmb3_iff, iso_A23_zeta, iso_A23_psi⟩
end MBLean
