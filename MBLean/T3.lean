import MBLean.T2
import MBLean.S7
/-! Lemma 20 (embedding criterion). -/
set_option linter.all false
namespace MBLean
open Function

theorem mulm_expand {N m : ℕ} (d : SCm N m) (f : Fin N → Fin N → ℂ) (a : Fin m → Fin N → ℂ) :
    mulm d (fun r => ∑ j, a r j • f j) =
      ∑ i : Fin m → Fin N, (∏ r, a r (i r)) • mulm d (fun r => f (i r)) := by
  funext k
  simp only [mulm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => by ring

theorem mulm_apply_eq {N m : ℕ} (d : SCm N m) (x : Fin m → Fin N → ℂ) (k : Fin N) :
    mulm d x k = ∑ i : Fin m → Fin N, (∏ r, x r (i r)) * d i k := rfl

theorem lem_20.proved : lem_20.Claim := by
  classical
  intro n N K m hm c
  constructor
  · rintro ⟨d, ⟨f, hf⟩, ι, hι, hhom⟩
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · -- `N = 0`: then `n = 0`
      have hn : ∀ x : Fin n → ℂ, x = 0 := fun x => hι (Subsingleton.elim _ _)
      refine ⟨fun l => isEmptyElim l, ?_, fun s i => isEmptyElim (i ⟨0, by have := hm s; omega⟩),
        fun s l => isEmptyElim l⟩
      rw [eq_top_iff]; intro ψ _
      have : ψ = 0 := by ext x; simp [hn (Pi.single x 1)]
      rw [this]; exact Submodule.zero_mem _
    let Bf := basisOfLinearIndependentOfCardEqFinrank hf.1 (by simp)
    have hBf : ∀ j, Bf j = f j := fun j => by simp [Bf]
    let φ : Fin N → Module.Dual ℂ (Fin n → ℂ) := fun l => (Bf.coord l).comp ι
    choose κ t ht using hf.2
    refine ⟨φ, ?_, κ, fun s l => ⟨fun i => t s i, fun u => ?_⟩⟩
    · -- the forms span the dual
      have hsurj := LinearMap.dualMap_surjective_of_injective hι
      have hspan : Submodule.span ℂ (Set.range fun l => Bf.coord l) = ⊤ := by
        have := Bf.dualBasis.span_eq
        convert this using 2
        ext ψ; simp only [Set.mem_range]
        constructor <;> rintro ⟨l, rfl⟩ <;> exact ⟨l, by ext; simp [Module.Basis.dualBasis_apply]⟩
      have : Set.range φ = ι.dualMap '' Set.range fun l => Bf.coord l := by
        ext ψ; simp [φ, LinearMap.dualMap_apply']
      rw [this, ← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
      exact hsurj
    · -- condition (14)
      have hexp : ∀ r, ι (u r) = ∑ j, φ j (u r) • f j := by
        intro r
        conv_lhs => rw [← Bf.sum_repr (ι (u r))]
        simp [φ, hBf]
      have h1 : φ l (mulm (c s) u) = Bf.coord l (mulm (d s) (fun r => ι (u r))) := by
        simp [φ, hhom]
      rw [h1]
      simp_rw [hexp]
      rw [mulm_expand, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ht s i, map_smul, ← hBf, Module.Basis.coord_apply, Module.Basis.repr_self,
        smul_eq_mul, smul_eq_mul, Finsupp.single_apply]
      simp only [tens]
      split_ifs <;> first | ring1 | (exfalso; simp_all) | simp_all
  · rintro ⟨φ, hφ, κ, hcrit⟩
    choose lam hlam using hcrit
    let d : SCT N K m := fun s i k => if κ s i = k then lam s k i else 0
    let ι : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ) := LinearMap.pi φ
    refine ⟨d, ⟨stdB N, stdB_li N, fun s i => ⟨κ s i, lam s (κ s i) i, ?_⟩⟩, ι, ?_, fun s u => ?_⟩
    · rw [mulm_std]; funext k; simp only [d, stdB, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases h : κ s i = k
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    · intro x y hxy
      rw [← sub_eq_zero]
      apply (Module.forall_dual_apply_eq_zero_iff ℂ (x - y)).mp
      intro ψ
      have hψ : ψ ∈ Submodule.span ℂ (Set.range φ) := hφ ▸ Submodule.mem_top
      induction hψ using Submodule.span_induction with
      | mem ψ hψ =>
        obtain ⟨l, rfl⟩ := hψ
        have := congrFun hxy l; simp [ι] at this; simp [this]
      | zero => simp
      | add ψ ψ' _ _ h h' => simp [h, h']
      | smul a ψ _ h => simp [h]
    · funext l
      simp only [ι, LinearMap.pi_apply]
      rw [hlam s l u, mulm_apply_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [d, tens, LinearMap.pi_apply]
      split_ifs <;> first | ring1 | simp_all
end MBLean
