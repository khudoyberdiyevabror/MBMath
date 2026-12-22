import MBLean.S1b

/-! Proposition 8: the second bases listed for `N(A) = 2`. -/

set_option linter.all false
set_option maxHeartbeats 400000
namespace MBLean
open Matrix

macro "mbp" : tactic => `(tactic| (
  refine mb2_of_det _ _ _ ?_ ?_
  · simp <;> (try field_simp) <;> grind
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | (left; simp [mul2_apply, tab2, A03, A04, A17, A18, A19, A20, A21, A22, A24, A25, vecHead, vecTail] <;> (try field_simp) <;> grind)
    | (right; simp [mul2_apply, tab2, A03, A04, A17, A18, A19, A20, A21, A22, A24, A25, vecHead, vecTail] <;> (try field_simp) <;> grind)))

theorem a19c (α β γ : ℂ) (hg : γ ^ 2 = α * β) (h1 : (α ^ 2 - 1) * (β ^ 2 - 1) = 0) (h2 : α * β ≠ 0) : IsMultBasis (A19 α β) ![![1, γ], ![1, -γ]] := by
  have hγ : γ ≠ 0 := by rintro rfl; apply h2; rw [← hg]; ring
  have sq1 : ∀ x : ℂ, x ^ 2 - 1 = 0 → x = 1 ∨ x = -1 := fun x hx => by
    have : (x - 1) * (x + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases mul_eq_zero.mp h1 with h | h <;> rcases sq1 _ h with rfl | rfl <;> mbp

theorem prop_8b.proved : prop_8b.Claim := by
  refine ⟨by mbp, by mbp, fun α h => by mbp, fun α β h1 h2 => by mbp, fun β h => by mbp,
    fun α β h1 h2 => by mbp, a19c, fun α β h => by mbp, by mbp, by mbp,
    fun β h h' => by mbp, fun β h' => by mbp, fun α h h' => by mbp, fun α h' => by mbp,
    fun α h h1 h2 => by mbp, fun β h h' => by mbp, fun β h' => by mbp, fun α h h' => by mbp,
    fun α h' => by mbp, fun α h h1 h2 => by mbp, fun α β h1 h2 h3 => by mbp,
    fun α β h1 h2 h3 => ?_⟩
  have hb : β ≠ 0 := by rintro rfl; apply h2; simpa using h1
  mbp

end MBLean
