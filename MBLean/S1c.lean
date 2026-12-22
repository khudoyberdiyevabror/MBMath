import MBLean.S1b

/-! Remark 7: associative, commutative and anticommutative rows of Table 1. -/

set_option linter.all false
namespace MBLean
open Matrix

def AC (c : SC 2) : Prop := ∀ i j l k : Fin 2, ∑ a, c i j a * c a l k = ∑ a, c j l a * c i a k

theorem assoc2_iff (c : SC 2) : IsAssoc c ↔ AC c := by
  constructor
  · intro h i j l k
    have := congrFun (h (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)) k
    rw [mul_single, mul_single] at this
    simpa [mul, Pi.single_apply, Finset.sum_ite_eq', Finset.mul_sum, mul_comm] using this
  · intro h x y z
    funext k
    have e := fun i j l => h i j l k
    simp only [Fin.sum_univ_two] at e
    simp only [mul2_apply]
    linear_combination x 0 * y 0 * z 0 * e 0 0 0 + x 0 * y 0 * z 1 * e 0 0 1 +
      x 0 * y 1 * z 0 * e 0 1 0 + x 0 * y 1 * z 1 * e 0 1 1 + x 1 * y 0 * z 0 * e 1 0 0 +
      x 1 * y 0 * z 1 * e 1 0 1 + x 1 * y 1 * z 0 * e 1 1 0 + x 1 * y 1 * z 1 * e 1 1 1

theorem comm2_iff (c : SC 2) : IsComm c ↔ ∀ k, c 0 1 k = c 1 0 k := by
  constructor
  · intro h k
    have := congrFun (h (Pi.single 0 1) (Pi.single 1 1)) k
    rwa [mul_single, mul_single] at this
  · intro h x y; funext k; simp only [mul2_apply]; rw [h k]; ring

theorem anticomm2_iff (c : SC 2) :
    IsAnticomm c ↔ ∀ k, c 0 0 k = 0 ∧ c 1 1 k = 0 ∧ c 0 1 k = - c 1 0 k := by
  constructor
  · intro h k
    have h00 := congrFun (h (Pi.single 0 1) (Pi.single 0 1)) k
    have h11 := congrFun (h (Pi.single 1 1) (Pi.single 1 1)) k
    have h01 := congrFun (h (Pi.single 0 1) (Pi.single 1 1)) k
    simp only [mul_single, Pi.neg_apply] at h00 h11 h01
    refine ⟨by linear_combination h00 / 2, by linear_combination h11 / 2, h01⟩
  · intro h x y; funext k; simp only [mul2_apply, Pi.neg_apply]
    obtain ⟨a, b, d⟩ := h k
    rw [a, b, d]; ring

theorem self_mul_iff (x : ℂ) : x * x = x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h; have : x * (x - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination h)
  · rintro (rfl | rfl) <;> ring

theorem self_mul_iff' (x : ℂ) : x = x * x ↔ x = 0 ∨ x = 1 := by
  rw [eq_comm]; exact self_mul_iff x

theorem one_eq_mul_self_iff (x : ℂ) : 1 = x * x ↔ x = 1 ∨ x = -1 := by
  rw [eq_comm]; exact mul_self_eq_one_iff

macro "r7" : tactic => `(tactic| (
  simp [AC, Fin.forall_fin_two, Fin.sum_univ_two, tab2, A01, A02, A03, A04, A05, A06, A07, A08,
    A09, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25,
    self_mul_iff, self_mul_iff', one_eq_mul_self_iff, mul_self_eq_one_iff, vecHead, vecTail]
  <;> first | done | grind | aesop))

theorem rem_7a.proved : rem_7a.Claim := by
  simp only [rem_7a.Claim, assoc2_iff]
  refine ⟨?_, fun α β => ?_, fun α β => ?_, fun α β => ?_, fun α β => ?_, fun α β => ?_,
    fun α β => ?_, ?_, fun α => ?_, ?_, ?_, ?_, ?_, fun α => ?_, fun α => ?_, fun α => ?_,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α β => ?_, fun α β => ?_,
    fun α β => ?_, fun α β => ?_, fun α β => ?_⟩ <;> r7

theorem rem_7b.proved : rem_7b.Claim := by
  simp only [rem_7b.Claim, comm2_iff]
  refine ⟨?_, fun α => ?_, ?_, ?_, ?_, ?_, ?_, fun α => ?_, fun α => ?_, fun α => ?_,
    fun α => ?_, fun α β => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α β => ?_,
    fun α β => ?_, fun α β => ?_, fun α β => ?_, fun α β => ?_, fun α β => ?_, fun α β => ?_,
    fun α β => ?_, fun α β => ?_, fun α β => ?_⟩ <;> r7

theorem rem_7c.proved : rem_7c.Claim := by
  simp only [rem_7c.Claim, anticomm2_iff]
  refine ⟨?_, fun α => ?_, ?_, ?_, ?_, ?_, ?_, fun α => ?_, fun α => ?_, fun α => ?_,
    fun α => ?_, fun α β => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α β => ?_,
    fun α β => ?_, fun α β => ?_, fun α β => ?_, fun α β => ?_, fun α β => ?_, fun α β => ?_,
    fun α β => ?_, fun α β => ?_, fun α β => ?_⟩ <;> r7

end MBLean
