import MBLean.S4
import MBLean.S6
import MBLean.S7

/-! Witnesses that the hypotheses of the proved claims can be satisfied. -/

set_option linter.all false
namespace MBLean

theorem zero_multBasisT (N K : ℕ) (m : Fin K → ℕ) [NeZero N] :
    IsMultBasisT (fun s : Fin K => (fun _ _ => 0 : SCm N (m s))) (stdB N) :=
  ⟨stdB_li N, fun s i => ⟨0, 0, by funext k; simp [mulm]⟩⟩

theorem thmB_a.nonvacuous : ∃ (n : ℕ) (K : ℕ) (m : Fin K → ℕ) (_ : ∀ (s : Fin K), 2 ≤ m s)
    (c : MBLean.SCT n K m), True :=
  ⟨1, 1, fun _ => 2, fun _ => le_refl _, fun _ _ _ => 0, trivial⟩

theorem thm_17.nonvacuous : ∃ (n : ℕ) (K : ℕ) (m : Fin K → ℕ) (_ : ∀ (s : Fin K), 2 ≤ m s)
    (c : MBLean.SCT n K m), True :=
  ⟨1, 1, fun _ => 2, fun _ => le_refl _, fun _ _ _ => 0, trivial⟩

theorem thm_2.nonvacuous : ∃ (n : ℕ) (N : ℕ) (_ : 2 ≤ n) (c : MBLean.SCm N n)
    (b : Fin N → Fin N → ℂ) (_ : MBLean.IsMultBasisT (K := 1) (m := fun _ => n) (fun x => c) b), True :=
  ⟨2, 1, le_refl _, fun _ _ => 0, stdB 1, zero_multBasisT 1 1 (fun _ => 2), trivial⟩

theorem prop_43b.nonvacuous : ∃ (N : ℕ) (K : ℕ) (m : Fin K → ℕ) (c : MBLean.SCT N K m)
    (b : Fin N → Fin N → ℂ) (_ : MBLean.IsMultBasisT c b) (s : Fin K) (r : Fin (m s))
    (i : Fin N), True :=
  ⟨1, 1, fun _ => 2, fun _ _ _ => 0, stdB 1, zero_multBasisT 1 1 (fun _ => 2), 0, 0, 0, trivial⟩

theorem cor_44.nonvacuous : ∃ (N : ℕ) (K : ℕ) (m : Fin K → ℕ) (c : MBLean.SCT N K m)
    (_ : ∃ U : Submodule ℂ (Fin N → ℂ), U ≠ ⊤ ∧ MBLean.SA c ⊆ ↑U), True :=
  ⟨2, 1, fun _ => 3, C47, ⟨U0 2, U0_ne_top 2, fun x hx => by
    rw [C47_SA] at hx; exact (mem_U0 x).mpr hx⟩, trivial⟩

end MBLean
