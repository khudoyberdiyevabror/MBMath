import MBLean.Claims
import MBLean.Basic

/-! Section 2: Lemma 24. -/

set_option linter.all false
set_option maxHeartbeats 1000000
namespace MBLean
open Matrix

theorem MA_inj : Function.Injective MA.mulVecLin := by
  intro x y h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp [MA, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext k; fin_cases k <;> simp [h0, h1]

theorem MB_inj : Function.Injective MB.mulVecLin := by
  intro x y h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp [MB, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext k; fin_cases k <;> simp [h0, h1]

theorem lem24A (c : SC 2) (h : hypA c) : EmbedVia c (tabA c) MA := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨tabT_std _ _, MA_inj, ?_⟩
  intro x y; funext k; fin_cases k <;>
  simp [mul, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, tabT, MA, tabA,
    vecHead, vecTail, h1, h2, h3] <;> ring

theorem lem24B (c : SC 2) (h : hypB c) : EmbedVia c (tabB c) MB := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨tabT_std _ _, MB_inj, ?_⟩
  intro x y; funext k; fin_cases k <;>
  simp [mul, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, tabT, MB, tabB,
    vecHead, vecTail, h1, h2, ← h3] <;> ring

theorem lem24C (c : SC 2) (h : hypC c) : EmbedVia c (tabC c) MB := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨tabT_std _ _, MB_inj, ?_⟩
  intro x y; funext k; fin_cases k <;>
  simp [mul, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, tabT, MB, tabC,
    vecHead, vecTail, h1, h2, h3] <;> ring

theorem lem24D (c : SC 2) (h : hypD c) : EmbedVia c (tabD c) MB := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨tabT_std _ _, MB_inj, ?_⟩
  intro x y; funext k; fin_cases k <;>
  simp [mul, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, tabT, MB, tabD,
    vecHead, vecTail, h1, h2, h3] <;> ring

theorem lem24E (c : SC 2) (h : hypE c) : EmbedVia c (tabE c) MB := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨tabT_std _ _, MB_inj, ?_⟩
  intro x y; funext k; fin_cases k <;>
  simp [mul, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, tabT, MB, tabE,
    vecHead, vecTail, h1, h2, h3, h4] <;> ring

theorem mul_op {n} (c : SC n) (x y : Fin n → ℂ) : mul (op c) x y = mul c y x := by
  funext k; simp only [mul, op]; rw [Finset.sum_comm]; congr 1; funext i; congr 1; funext j; ring

theorem EmbedVia.embeds {c : SC 2} {d : SC 3} {M} (h : EmbedVia c d M) :
    HasMultBasis d ∧ Embeds c d :=
  ⟨⟨_, h.1⟩, ⟨M.mulVecLin, h.2.1, fun x y => by simpa using h.2.2 x y⟩⟩

theorem op_case {c : SC 2} {d : SC 3} (h : HasMultBasis d ∧ Embeds (op c) d) :
    ∃ e : SC 3, HasMultBasis e ∧ Embeds c e := by
  obtain ⟨⟨b, hli, hb⟩, φ, hφ, hm⟩ := h
  refine ⟨op d, ⟨b, hli, fun i j => ?_⟩, φ, hφ, fun x y => ?_⟩
  · obtain ⟨k, t, h⟩ := hb j i; exact ⟨k, t, by rw [mul_op]; exact h⟩
  · rw [mul_op, ← hm, mul_op]

theorem lem_24.proved : lem_24.Claim := by
  intro c
  refine ⟨lem24A c, lem24B c, lem24C c, lem24D c, lem24E c, ?_⟩
  rintro (h | h | h | h | h)
  · exact op_case (lem24A _ h).embeds
  · exact op_case (lem24B _ h).embeds
  · exact op_case (lem24C _ h).embeds
  · exact op_case (lem24D _ h).embeds
  · exact op_case (lem24E _ h).embeds

end MBLean
