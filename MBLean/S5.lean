import MBLean.S4

/-! Corollary 35. -/

set_option linter.all false
set_option maxHeartbeats 2000000
namespace MBLean
open Matrix Function

theorem M35_inj : Function.Injective M35.mulVecLin := by
  intro x y h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [M35, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  funext k; fin_cases k <;> simp [h0, h1, h2]

theorem M35_mul (x y : V 3) :
    M35.mulVec (mul C11 x y) = mul G4 (M35.mulVec x) (M35.mulVec y) := by
  rw [C11_mul]; funext k; fin_cases k <;>
  simp [mul, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, M35, G4, tabT,
    vecHead, vecTail] <;> ring

/-- A 3-dimensional algebra without multiplicative basis does not embed into an algebra of
dimension `≤ 3` with a multiplicative basis. -/
theorem no_embed_small (c : SC 3) (hc : ¬ HasMultBasis c) :
    ∀ N ≤ 3, ∀ d : SC N, HasMultBasis d → ¬ Embeds c d := by
  intro N hN d hd ⟨φ, hφ, hm⟩
  have h3 : 3 ≤ N := by
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa using this
  obtain rfl : N = 3 := le_antisymm hN h3
  let e := LinearEquiv.ofInjectiveEndo φ hφ
  have hiso : Iso c d := ⟨e, fun x y => by simp [e, hm]⟩
  exact hc (HasMultBasis.of_iso (Iso.symm hiso) hd)

theorem cor_35.proved : cor_35.Claim := by
  have hno := no_embed_small C11 ex_11.proved.2
  exact ⟨tabT_std _ _, ⟨M35_inj, M35_mul⟩, hno, ⟨C11, ex_11.proved.1, hno⟩⟩

end MBLean
