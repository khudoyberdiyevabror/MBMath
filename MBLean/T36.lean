import MBLean.T35
import MBLean.S9
/-! # Witnesses that the hypotheses of the remaining claims can be satisfied. -/
set_option linter.all false
namespace MBLean

theorem cor_15.nonvacuous : ∃ (L : MBLean.KVLabel) (_ : MBLean.KVvalid L), True :=
  ⟨.A2, by simp [KVvalid], trivial⟩

theorem rem_19.nonvacuous : ∃ (N : ℕ) (d : MBLean.SCT N 1 fun x => 1) (_ : MBLean.HasMultBasisT d), True :=
  ⟨1, fun _ _ _ => 0, ⟨stdB 1, zero_multBasisT 1 1 (fun _ => 1)⟩, trivial⟩

theorem lem_20.nonvacuous : ∃ (n : ℕ) (N : ℕ) (K : ℕ) (m : Fin K → ℕ) (_ : ∀ (s : Fin K), 2 ≤ m s)
    (c : MBLean.SCT n K m), True :=
  ⟨1, 1, 1, fun _ => 2, fun _ => le_refl _, fun _ _ _ => 0, trivial⟩

theorem lem_21.nonvacuous : ∃ (K : ℕ) (m : Fin K → ℕ) (_ : 0 < K) (_ : ∀ (s : Fin K), 2 ≤ m s), True :=
  ⟨1, fun _ => 2, Nat.one_pos, fun _ => le_refl _, trivial⟩

theorem lem_22.nonvacuous : ∃ (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (_ : MBLean.FrameI φ) (m : ℕ) (_ : 3 ≤ m),
    True :=
  ⟨phi3, phi3_frame, 3, le_refl _, trivial⟩

theorem prop_23.nonvacuous : ∃ (K : ℕ) (m : Fin K → ℕ) (_ : 0 < K) (_ : ∀ (s : Fin K), 3 ≤ m s), True :=
  ⟨1, fun _ => 3, Nat.one_pos, fun _ => le_refl _, trivial⟩

theorem thm_29.nonvacuous : ∃ (K : ℕ) (m : Fin K → ℕ) (_ : ∀ (s : Fin K), 2 ≤ m s) (_ : 2 ≤ MBLean.nbin m),
    True :=
  ⟨2, fun _ => 2, fun _ => le_refl _, by decide, trivial⟩

theorem prop_33.nonvacuous : ∃ (n : ℕ) (_ : 1 ≤ n), True := ⟨1, le_refl _, trivial⟩

theorem prop_40a.nonvacuous : ∃ (n : ℕ) (_ : 1 ≤ n), True := ⟨1, le_refl _, trivial⟩

theorem prop_41a.nonvacuous : ∃ (n : ℕ) (b : Fin n → Fin n → ℂ) (_ : MBLean.IsMultBasis (MBLean.Cn n) b), True :=
  ⟨4, Cex.bA, Cex.mbA, trivial⟩

theorem mb_std1 : IsMultBasis (Cn 1) (stdB 1) :=
  ⟨stdB_li 1, fun i j => ⟨0, 1, by
    rw [mul_Cn]; funext k; fin_cases i; fin_cases j; fin_cases k; simp [stdB]⟩⟩

theorem prop_41b.nonvacuous : ∃ (n : ℕ) (d : MBLean.SC n) (_ : MBLean.IsMultBasis d (MBLean.stdB n))
    (φ : (Fin n → ℂ) ≃ₗ[ℂ] Fin n → ℂ) (_ : ∀ (x y : Fin n → ℂ), φ (MBLean.mul d x y) =
      MBLean.mul (MBLean.Cn n) (φ x) (φ y)), True :=
  ⟨1, Cn 1, mb_std1, LinearEquiv.refl ℂ _, fun _ _ => rfl, trivial⟩

theorem prop_41c.nonvacuous : ∃ (n : ℕ) (b : Fin n → Fin n → ℂ)
    (_ : MBLean.IsMultBasis (MBLean.Cn n) b), True :=
  ⟨4, Cex.bA, Cex.mbA, trivial⟩

theorem prop_43a.nonvacuous : ∃ (N : ℕ) (K : ℕ) (m : Fin K → ℕ) (c : MBLean.SCT N K m)
    (b : Fin N → Fin N → ℂ) (_ : MBLean.IsMultBasisT c b) (s : Fin K) (r : Fin (m s)) (i : Fin N), True :=
  ⟨1, 1, fun _ => 2, fun _ _ _ => 0, stdB 1, zero_multBasisT 1 1 (fun _ => 2), 0, 0, 0, trivial⟩

theorem prop_48.nonvacuous : ∃ (n : ℕ) (c : MBLean.SC n) (_ : MBLean.SqFull c ∨ n ≤ 2)
    (_ : MBLean.HasMultBasis (MBLean.dsum c MBLean.D0)), True := by
  refine ⟨0, fun i => i.elim0, Or.inr (by norm_num), ⟨stdB 1, stdB_li 1, fun i j => ⟨i, 0, ?_⟩⟩, trivial⟩
  funext k; simp [mul, dsum, Fin.addCases, D0]
end MBLean
