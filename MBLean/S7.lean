import MBLean.Claims
import MBLean.Basic

/-! Theorem 17: embedding into an `n²`-dimensional algebra of the same type with a
multiplicative basis.

Basis `f_{(i,l)}` of `ℂ^{n²}`, embedding `eᵢ ↦ ∑_l f_{(i,l)}`, and
`μ_s(f_{(i₀,l₀)}, …, f_{(i_{m-1},l_{m-1})}) = c_s(i₀,…,i_{m-1}; l₀) f_{(l₀,l₁)}` if `l_r = l₁` for all
`r ≥ 2`, and `0` otherwise (this uses `m_s ≥ 2`). -/

set_option linter.all false
namespace MBLean
open Function

theorem mulm_std {N m : ℕ} (c : SCm N m) (j : Fin m → Fin N) :
    mulm c (fun r => stdB N (j r)) = c j := by
  funext k
  simp only [mulm, stdB]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hij
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Pi.single_apply, hr]), zero_mul]
  · simp

theorem stdB_li (N : ℕ) : LinearIndependent ℂ (stdB N) := by
  have hs : stdB N = ⇑(Pi.basisFun ℂ (Fin N)) := by funext i; simp [stdB]
  exact hs ▸ (Pi.basisFun ℂ (Fin N)).linearIndependent

/-- `Fin n × Fin n ≃ Fin (n²)`. -/
def Eq2 (n : ℕ) : Fin n × Fin n ≃ Fin (n ^ 2) := finProdFinEquiv.trans (finCongr (sq n).symm)

/-- Pairs of index functions `≃` index functions into `Fin (n²)`. -/
def Phi (n M : ℕ) : (Fin M → Fin n) × (Fin M → Fin n) ≃ (Fin M → Fin (n ^ 2)) where
  toFun p r := Eq2 n (p.1 r, p.2 r)
  invFun j := (fun r => ((Eq2 n).symm (j r)).1, fun r => ((Eq2 n).symm (j r)).2)
  left_inv p := by simp
  right_inv j := by funext r; simp

@[simp] theorem Phi_apply (n M : ℕ) (p : (Fin M → Fin n) × (Fin M → Fin n)) (r : Fin M) :
    Phi n M p r = Eq2 n (p.1 r, p.2 r) := rfl

theorem thm_17.proved : thm_17.Claim := by
  classical
  intro n K m hm c
  let E := Eq2 n
  let i0 : ∀ s, Fin (m s) := fun s => ⟨0, by have := hm s; omega⟩
  let i1 : ∀ s, Fin (m s) := fun s => ⟨1, by have := hm s; omega⟩
  let cond : ∀ s, (Fin (m s) → Fin (n ^ 2)) → Prop := fun s j =>
    ∀ r : Fin (m s), 2 ≤ r.val → (E.symm (j r)).2 = (E.symm (j (i1 s))).2
  let d : SCT (n ^ 2) K m := fun s j q =>
    if cond s j ∧ q = E ((E.symm (j (i0 s))).2, (E.symm (j (i1 s))).2) then
      c s (fun r => (E.symm (j r)).1) (E.symm (j (i0 s))).2 else 0
  let φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n ^ 2) → ℂ) := LinearMap.funLeft ℂ ℂ (fun q => (E.symm q).1)
  have hφ : ∀ x q, φ x q = x (E.symm q).1 := fun x q => rfl
  refine ⟨d, ⟨stdB (n ^ 2), stdB_li _, fun s j => ?_⟩, φ, ?_, fun s x => ?_⟩
  · -- the standard basis is multiplicative
    refine ⟨E ((E.symm (j (i0 s))).2, (E.symm (j (i1 s))).2),
      if cond s j then c s (fun r => (E.symm (j r)).1) (E.symm (j (i0 s))).2 else 0, ?_⟩
    rw [mulm_std]
    funext q
    simp only [d, Pi.smul_apply, stdB, Pi.single_apply, smul_eq_mul]
    by_cases h1 : cond s j <;> by_cases h2 : q = E ((E.symm (j (i0 s))).2, (E.symm (j (i1 s))).2) <;>
      simp [h1, h2]
  · -- the embedding is injective
    intro x y h
    funext i
    have := congrFun h (E (i, i))
    simpa [hφ] using this
  · -- it respects the operations
    funext q
    obtain ⟨⟨k, l⟩, rfl⟩ := E.surjective q
    rw [hφ]
    simp only [Equiv.symm_apply_apply, mulm, hφ]
    rw [← (Phi n (m s)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    let ls : Fin (m s) → Fin n := fun r => if r.val = 0 then k else l
    rw [Finset.sum_eq_single ls]
    · -- the surviving term
      have hc : cond s (Phi n (m s) (i, ls)) := by
        intro r hr
        simp [Phi, E, ls, i1]
        omega
      have hq : E (k, l) = E ((E.symm (Phi n (m s) (i, ls) (i0 s))).2,
          (E.symm (Phi n (m s) (i, ls) (i1 s))).2) := by
        simp [Phi, E, ls, i0, i1]
      simp only [d, hc, hq, and_self, if_true]
      simp [Phi, E, ls, i0]
    · intro l' _ hl'
      simp only [d]
      rw [if_neg, mul_zero]
      rintro ⟨hc, hq⟩
      apply hl'
      simp only [cond, Phi_apply, E, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hc hq
      funext r
      simp only [ls]
      by_cases h0 : r.val = 0
      · rw [if_pos h0, hq.1]; congr 1; exact Fin.ext h0
      · rw [if_neg h0]
        by_cases h1 : r.val = 1
        · rw [hq.2]; congr 1; exact Fin.ext h1
        · rw [hc r (by omega), hq.2]
    · simp


theorem thmB_a.proved : thmB_a.Claim := thm_17.proved

end MBLean
