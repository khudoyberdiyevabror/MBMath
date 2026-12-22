import MBLean.Claims
import MBLean.Basic

/-! Theorem 2: every multiplicative basis of an `n`-ary algebra (`n ≥ 2`) can be rescaled to a
canonical one. The scalars come from a fixed point of a contraction (Banach). -/

set_option linter.all false
namespace MBLean
open Function

theorem mulm_smul {N m : ℕ} (c : SCm N m) (a : Fin m → ℂ) (x : Fin m → Fin N → ℂ) :
    mulm c (fun r => a r • x r) = (∏ r, a r) • mulm c x := by
  funext k
  simp only [mulm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Solving `s (g i) = n * s i + a i` for the indices in `S`. -/
theorem exists_fixed {N : ℕ} (n : ℕ) (hn : 2 ≤ n) (S : Fin N → Prop) [DecidablePred S]
    (g : Fin N → Fin N) (a : Fin N → ℂ) :
    ∃ s : Fin N → ℂ, ∀ i, S i → s (g i) = n * s i + a i := by
  let T : (Fin N → ℂ) → (Fin N → ℂ) := fun s i => if S i then (s (g i) - a i) / n else 0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hK : (1 / (n : NNReal)) < 1 := by
    rw [div_lt_one (by exact_mod_cast (show 0 < n by omega))]
    exact_mod_cast (show 1 < n by omega)
  have hL : LipschitzWith (1 / (n : NNReal)) T := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_pi_le_iff (by positivity)]
    intro i
    simp only [T]
    split_ifs
    · rw [dist_eq_norm, ← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_natCast,
        ← dist_eq_norm]
      have := dist_le_pi_dist x y (g i)
      push_cast
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right hn0]
      exact this
    · simp; positivity
  have hT : ContractingWith (1 / (n : NNReal)) T := ⟨hK, hL⟩
  obtain ⟨p, hp⟩ : ∃ p, T p = p := ⟨_, ContractingWith.fixedPoint_isFixedPt (f := T) hT⟩
  refine ⟨p, fun i hi => ?_⟩
  have hfix := congrFun hp i
  simp only [T, hi, if_true] at hfix
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp at hfix
  linear_combination hfix

theorem thm_2.proved : thm_2.Claim := by
  classical
  intro n N hn c b hb
  -- the "squares" `μ(bᵢ,…,bᵢ) = w i • b (g i)`
  have hsq : ∀ i, ∃ k, ∃ t : ℂ, mulm c (fun _ => b i) = t • b k := fun i =>
    hb.2 0 (fun _ => i)
  choose g w hgw using hsq
  obtain ⟨s, hs⟩ := exists_fixed n hn (fun i => w i ≠ 0) g (fun i => Complex.log (w i))
  refine ⟨fun i => Complex.exp (s i), fun i => Complex.exp_ne_zero _, ⟨?_, ?_⟩, fun i => ?_⟩
  · -- rescaling keeps linear independence
    have := hb.1.units_smul (fun i => Units.mk0 (Complex.exp (s i)) (Complex.exp_ne_zero _))
    convert this using 1
    funext i; simp [Units.smul_def]
  · intro _ j
    obtain ⟨k, t, h⟩ := hb.2 0 j
    refine ⟨k, (∏ r, Complex.exp (s (j r))) * t / Complex.exp (s k), ?_⟩
    simp only
    rw [mulm_smul (a := fun r => Complex.exp (s (j r))), h, smul_smul, smul_smul,
      div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  · simp only
    rw [mulm_smul (a := fun _ => Complex.exp (s i)), hgw, smul_smul]
    by_cases hw : w i = 0
    · left; simp [hw]
    · right
      refine ⟨g i, ?_⟩
      congr 1
      rw [hs i hw, Complex.exp_add, Complex.exp_log hw, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Complex.exp_nat_mul]

end MBLean
