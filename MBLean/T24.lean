import MBLean.T23
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Jacobson.Ring
/-! # Chevalley for point sets: projections of constructible subsets of ℂⁿ are constructible. -/
set_option linter.all false
namespace MBLean
open MvPolynomial PrimeSpectrum Topology TopologicalSpace

section
variable {ι : Type*}

theorem IsConstr.univ' : IsConstr (Set.univ : Set (ι → ℂ)) := by
  have := IsConstr.closed (ι := ι) ∅; simpa using this
theorem IsConstr.empty' : IsConstr (∅ : Set (ι → ℂ)) := by
  have := (IsConstr.univ' (ι := ι)).compl; simpa using this
theorem IsConstr.inter {s t : Set (ι → ℂ)} (hs : IsConstr s) (ht : IsConstr t) : IsConstr (s ∩ t) := by
  have := (hs.compl.union ht.compl).compl
  rwa [Set.compl_union, compl_compl, compl_compl] at this
theorem IsConstr.biUnion {α : Type*} (s : Finset α) (f : α → Set (ι → ℂ)) (h : ∀ a ∈ s, IsConstr (f a)) :
    IsConstr (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsConstr.empty' (ι := ι)
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
theorem IsConstr.iUnion {α : Type*} [Fintype α] (f : α → Set (ι → ℂ)) (h : ∀ a, IsConstr (f a)) :
    IsConstr (⋃ a, f a) := by
  have := IsConstr.biUnion Finset.univ f fun a _ => h a
  simpa using this

/-- The point `x` as a prime ideal: the kernel of evaluation at `x`. -/
noncomputable def Pt (x : ι → ℂ) : PrimeSpectrum (MvPolynomial ι ℂ) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

theorem mem_Pt (x : ι → ℂ) (p : MvPolynomial ι ℂ) : p ∈ (Pt x).asIdeal ↔ eval x p = 0 := RingHom.mem_ker

theorem Pt_zeroLocus (x : ι → ℂ) (T : Set (MvPolynomial ι ℂ)) :
    Pt x ∈ zeroLocus T ↔ ∀ p ∈ T, eval x p = 0 := by
  simp [mem_zeroLocus, Set.subset_def, mem_Pt]

theorem fwd [Finite ι] {C : Set (PrimeSpectrum (MvPolynomial ι ℂ))} (hC : IsConstructible C) :
    IsConstr {x | Pt x ∈ C} := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.mpr hC
  have : {x | Pt x ∈ S.toSet} = ⋃ c ∈ S, ({x | ∀ p ∈ Set.range c.g, eval x p = 0} ∩
      {x | ∀ p ∈ ({c.f} : Set (MvPolynomial ι ℂ)), eval x p = 0}ᶜ) := by
    ext x
    simp only [ConstructibleSetData.toSet, BasicConstructibleSetData.toSet, Set.mem_setOf_eq,
      Set.mem_iUnion, Set.mem_diff, Set.mem_inter_iff, Set.mem_compl_iff, Pt_zeroLocus]
  rw [this]
  exact IsConstr.biUnion S _ fun c _ => (IsConstr.closed _).inter (IsConstr.closed _).compl

theorem closed_constructible [Finite ι] (T : Set (MvPolynomial ι ℂ)) : IsConstructible (zeroLocus T) := by
  have ho : IsOpen (zeroLocus T)ᶜ := (isClosed_zeroLocus T).isOpen_compl
  have hr : IsRetrocompact (zeroLocus T)ᶜ := fun U _ _ => NoetherianSpace.isCompact _
  simpa using (hr.isConstructible ho).compl

theorem rev [Finite ι] {Z : Set (ι → ℂ)} (hZ : IsConstr Z) :
    ∃ C : Set (PrimeSpectrum (MvPolynomial ι ℂ)), IsConstructible C ∧ Z = {x | Pt x ∈ C} := by
  induction hZ with
  | closed T =>
    refine ⟨zeroLocus T, closed_constructible T, ?_⟩
    ext x; simp only [Set.mem_setOf_eq]; exact (Pt_zeroLocus x T).symm
  | compl _ ih =>
    obtain ⟨C, hC, rfl⟩ := ih
    exact ⟨Cᶜ, hC.compl, by ext; simp⟩
  | union _ _ ih1 ih2 =>
    obtain ⟨C, hC, rfl⟩ := ih1
    obtain ⟨C', hC', rfl⟩ := ih2
    exact ⟨C ∪ C', hC.union hC', by ext; simp⟩
end

theorem comap_Pt {ι κ : Type*} (z : ι ⊕ κ → ℂ) :
    comap ((rename Sum.inl : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial (ι ⊕ κ) ℂ) : MvPolynomial ι ℂ →+* _)
      (Pt z) = Pt (z ∘ Sum.inl) := by
  ext p
  simp [mem_Pt, eval_rename]

/-- Projection of a constructible set of points is constructible (Chevalley). -/
theorem proj_constr {ι κ : Type} [Fintype ι] [Fintype κ] {Z : Set (ι ⊕ κ → ℂ)} (hZ : IsConstr Z) :
    IsConstr {x : ι → ℂ | ∃ y : κ → ℂ, Sum.elim x y ∈ Z} := by
  obtain ⟨C, hC, rfl⟩ := rev hZ
  let f : MvPolynomial ι ℂ →+* MvPolynomial (ι ⊕ κ) ℂ :=
    ((rename Sum.inl : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial (ι ⊕ κ) ℂ) : MvPolynomial ι ℂ →+* _)
  have hf : f.FinitePresentation := by
    refine RingHom.FinitePresentation.of_comp_finiteType (algebraMap ℂ (MvPolynomial ι ℂ)) ?_ ?_
    · have : f.comp (algebraMap ℂ _) = algebraMap ℂ (MvPolynomial (ι ⊕ κ) ℂ) := by
        ext z; simp [f]
      rw [this]; exact RingHom.finitePresentation_algebraMap.mpr inferInstance
    · exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hCh := isConstructible_comap_image hf hC
  convert fwd hCh using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Pt (Sum.elim x y), hy, ?_⟩
    rw [comap_Pt]; rfl
  · rintro ⟨Q, hQ, hQx⟩
    let V := zeroLocus (f '' (Pt x).asIdeal)
    have hQV : Q ∈ V := by
      rw [mem_zeroLocus]
      rintro _ ⟨p, hp, rfl⟩
      have : p ∈ (comap f Q).asIdeal := by rw [hQx]; exact hp
      simpa using this
    have hCV : IsConstructible (C ∩ V) := hC.inter (closed_constructible _)
    obtain ⟨S, hS⟩ := exists_constructibleSetData_iff.mpr hCV
    have hQS : Q ∈ S.toSet := by rw [hS]; exact ⟨hQ, hQV⟩
    simp only [ConstructibleSetData.toSet, Set.mem_iUnion] at hQS
    obtain ⟨c, hc, hQc⟩ := hQS
    have hlc : IsLocallyClosed c.toSet :=
      (isClosed_zeroLocus _).isLocallyClosed.inter (isClosed_zeroLocus _).isOpen_compl.isLocallyClosed
    obtain ⟨M, hMc, hMcl⟩ := nonempty_inter_closedPoints ⟨Q, hQc⟩ hlc
    have hMCV : M ∈ C ∩ V := by
      rw [← hS]; simp only [ConstructibleSetData.toSet, Set.mem_iUnion]; exact ⟨c, hc, hMc⟩
    have hmax : M.asIdeal.IsMaximal := (isClosed_singleton_iff_isMaximal M).mp hMcl
    obtain ⟨z, hz⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mp hmax
    have hMz : M = Pt z := by
      ext p
      rw [hz, mem_vanishingIdeal_singleton_iff, mem_Pt]; rfl
    have hzx : z ∘ Sum.inl = x := by
      funext i
      have hp : (X i - MvPolynomial.C (x i) : MvPolynomial ι ℂ) ∈ (Pt x).asIdeal := by simp [mem_Pt]
      have := hMCV.2
      rw [mem_zeroLocus] at this
      have h2 := this ⟨_, hp, rfl⟩
      rw [hMz] at h2
      simpa [f, mem_Pt, sub_eq_zero] using h2
    refine ⟨z ∘ Sum.inr, ?_⟩
    have : Sum.elim x (z ∘ Sum.inr) = z := by
      funext w; cases w with
      | inl i => simp [← hzx]
      | inr j => rfl
    rw [this, ← hMz]; exact hMCV.1
end MBLean
