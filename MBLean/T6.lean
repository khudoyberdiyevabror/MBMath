import MBLean.T5
/-! Proposition 23. -/
set_option linter.all false
namespace MBLean
open Function

/-- The coordinate `k` of an `M`-ary operation, as a multilinear form. -/
noncomputable def mulmCoord {N M : ℕ} (c : SCm N M) (k : Fin N) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin M => Fin N → ℂ) ℂ :=
  ∑ i : Fin M → Fin N, c i k •
    (MultilinearMap.mkPiAlgebra ℂ (Fin M) ℂ).compLinearMap (fun r => LinearMap.proj (i r))

theorem mulmCoord_apply {N M : ℕ} (c : SCm N M) (k : Fin N) (u : Fin M → Fin N → ℂ) :
    mulmCoord c k u = mulm c u k := by
  simp [mulmCoord, mulm, MultilinearMap.sum_apply, mul_comm]

/-- `ψ ∘ μ` as a multilinear form, for an operation on `ℂ²`. -/
noncomputable def formOf {M : ℕ} (c : SCm 2 M) (ψ : Module.Dual ℂ (Fin 2 → ℂ)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin M => Fin 2 → ℂ) ℂ :=
  ψ ![1, 0] • mulmCoord c 0 + ψ ![0, 1] • mulmCoord c 1

theorem formOf_apply {M : ℕ} (c : SCm 2 M) (ψ : Module.Dual ℂ (Fin 2 → ℂ)) (u) :
    formOf c ψ u = ψ (mulm c u) := by
  rw [dual_apply2 ψ (mulm c u)]
  simp [formOf, mulmCoord_apply]

theorem phi3_frame : FrameI phi3 := by
  intro i j hij
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := LinearMap.congr_fun hst ![1, 0]
  have h1 := LinearMap.congr_fun hst ![0, 1]
  fin_cases i <;> fin_cases j <;> simp [phi3] at hij h0 h1 ⊢ <;> simp_all


theorem phi3_span : Submodule.span ℂ (Set.range phi3) = ⊤ := by
  rw [eq_top_iff]; intro ψ _
  have : ψ = ψ ![1, 0] • phi3 0 + ψ ![0, 1] • phi3 1 := by
    refine LinearMap.ext fun w => ?_
    rw [dual_apply2 ψ w]; simp [phi3]
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The labelling given by three disjoint sets. -/
def kapG {M : ℕ} (G : Fin 3 → Finset (Fin M → Fin 3)) (i : Fin M → Fin 3) : Fin 3 :=
  if i ∈ G 0 then 0 else if i ∈ G 1 then 1 else if i ∈ G 2 then 2 else 0

theorem kapG_of_mem {M : ℕ} (G : Fin 3 → Finset (Fin M → Fin 3))
    (hd : ∀ l l', l ≠ l' → Disjoint (G l) (G l')) {i : Fin M → Fin 3} {l : Fin 3} (hi : i ∈ G l) :
    kapG G i = l := by
  have h01 : i ∉ G 0 ∨ l = 0 := by
    by_cases hl : l = 0
    · exact Or.inr hl
    · exact Or.inl fun h => Finset.disjoint_left.mp (hd l 0 hl) hi h
  have h11 : i ∉ G 1 ∨ l = 1 := by
    by_cases hl : l = 1
    · exact Or.inr hl
    · exact Or.inl fun h => Finset.disjoint_left.mp (hd l 1 hl) hi h
  fin_cases l <;> simp_all [kapG]

theorem crit_of_G {M : ℕ} (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (c : SCm 2 M)
    (G : Fin 3 → Finset (Fin M → Fin 3)) (hd : ∀ l l', l ≠ l' → Disjoint (G l) (G l'))
    (hs : ∀ l (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin M => Fin 2 → ℂ) ℂ),
      ∃ lam : (Fin M → Fin 3) → ℂ, ∀ u, f u = ∑ i ∈ G l, lam i * tens φ i u) :
    Crit c φ (kapG G) := by
  classical
  intro l
  obtain ⟨lam, hlam⟩ := hs l (formOf c (φ l))
  refine ⟨fun i => if i ∈ G l then lam i else 0, fun u => ?_⟩
  rw [← formOf_apply, hlam, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G l)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ G l)) (fun i hi => by
    simp only [Finset.mem_filter] at hi; simp [hi.2]), add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [kapG_of_mem G hd hi, hi]

theorem prop_23.proved : prop_23.Claim := by
  intro K m hK hm
  have h3 : 3 ∈ {N | ∀ c : SCT 2 K m, ∃ d : SCT N K m, HasMultBasisT d ∧ EmbedsT c d} := by
    intro c
    apply (lem_20.proved 2 3 K m (fun s => by have := hm s; omega) c).mpr
    choose G hG using fun s => lem_22.proved phi3 phi3_frame (m s) (hm s)
    exact ⟨phi3, phi3_span, fun s => kapG (G s), fun s => crit_of_G phi3 (c s) (G s) (hG s).1 (hG s).2⟩
  exact le_antisymm (Nat.sInf_le h3) (lem_21.proved K m hK (fun s => by have := hm s; omega)).2
end MBLean
