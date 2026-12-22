import MBLean.Claims

/-! Counting the types of a two-dimensional multiplicative basis (finite checks by the kernel). -/

set_option linter.all false
namespace MBLean

theorem txt_types.proved : txt_types.Claim :=
  ⟨by simp, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem txt_44.proved : txt_44.Claim := by unfold txt_44.Claim; decide +kernel

end MBLean
