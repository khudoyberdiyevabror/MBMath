import MBLean.T21
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
/-! # Proposition 6: dimension of the set of algebras with a multiplicative basis. -/
set_option linter.all false
namespace MBLean
open MvPolynomial Cardinal Matrix

theorem trdeg_away {m : ℕ} (D : MvPolynomial (Fin m) ℂ) (hD : D ≠ 0) :
    Algebra.trdeg ℂ (Localization.Away D) = m := by
  have hM : Submonoid.powers D ≤ nonZeroDivisors _ := powers_le_nonZeroDivisors_of_noZeroDivisors hD
  haveI : IsDomain (Localization.Away D) := IsLocalization.isDomain_localization hM
  haveI : FaithfulSMul (MvPolynomial (Fin m) ℂ) (Localization.Away D) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsLocalization.injective _ hM)
  haveI := IsLocalization.isAlgebraic (Localization.Away D) (Submonoid.powers D)
  rw [← trdeg_add_eq ℂ (MvPolynomial (Fin m) ℂ) (A := Localization.Away D), _root_.trdeg_eq_zero (R := MvPolynomial (Fin m) ℂ) (A := Localization.Away D),
    add_zero, MvPolynomial.trdeg_of_isDomain]
  simp

theorem chart_dep {ι : Type*} {m r : ℕ} (hr : m < r) (N : ι → MvPolynomial (Fin m) ℂ)
    (D : MvPolynomial (Fin m) ℂ) (g : Fin r → MvPolynomial ι ℂ) :
    ∃ G : MvPolynomial (Fin r) ℂ, G ≠ 0 ∧ ∀ p : Fin m → ℂ, eval p D ≠ 0 →
      eval (fun a => eval (fun i => eval p (N i) / eval p D) (g a)) G = 0 := by
  by_cases hD : D = 0
  · exact ⟨1, one_ne_zero, fun p hp => by simp [hD] at hp⟩
  let u : Localization.Away D := IsLocalization.Away.invSelf D
  let y : Fin r → Localization.Away D :=
    fun a => aeval (fun i => algebraMap _ (Localization.Away D) (N i) * u) (g a)
  have hy : ¬ AlgebraicIndependent ℂ y := by
    intro h
    have := h.cardinalMk_le_trdeg
    rw [trdeg_away D hD] at this
    simp at this; omega
  rw [algebraicIndependent_iff] at hy
  push Not at hy
  obtain ⟨G, hG, hG0⟩ := hy
  refine ⟨G, hG0, fun p hp => ?_⟩
  let ψ : Localization.Away D →+* ℂ :=
    IsLocalization.Away.lift D (g := (eval p : MvPolynomial (Fin m) ℂ →+* ℂ)) (isUnit_iff_ne_zero.mpr hp)
  have hψ : ∀ x, ψ (algebraMap _ (Localization.Away D) x) = eval p x := fun x =>
    IsLocalization.Away.lift_eq D _ x
  have hC : ∀ z : ℂ, ψ (algebraMap ℂ (Localization.Away D) z) = z := fun z => by
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin m) ℂ) (Localization.Away D), hψ]
    simp
  have hu : ψ u = (eval p D)⁻¹ := by
    have h1 : algebraMap _ (Localization.Away D) D * u = 1 := IsLocalization.Away.mul_invSelf D
    have h2 := congrArg ψ h1
    rw [map_mul, hψ, map_one] at h2
    field_simp; linear_combination h2
  have hcomp : ∀ (H : MvPolynomial ι ℂ) (v : ι → Localization.Away D),
      ψ (aeval v H) = eval (fun i => ψ (v i)) H := by
    intro H v
    rw [aeval_def, eval₂_comp_left]
    rw [show ψ.comp (algebraMap ℂ (Localization.Away D)) = RingHom.id ℂ from RingHom.ext hC]
    rfl
  have hcomp' : ∀ (H : MvPolynomial (Fin r) ℂ) (v : Fin r → Localization.Away D),
      ψ (aeval v H) = eval (fun i => ψ (v i)) H := by
    intro H v
    rw [aeval_def, eval₂_comp_left]
    rw [show ψ.comp (algebraMap ℂ (Localization.Away D)) = RingHom.id ℂ from RingHom.ext hC]
    rfl
  have := congrArg ψ hG
  rw [hcomp', map_zero] at this
  have hyψ : (fun i => ψ (y i)) = fun a => eval (fun i => eval p (N i) / eval p D) (g a) := by
    funext a; simp only [y, hcomp, map_mul, hψ, hu, div_eq_mul_inv]
  rw [hyψ] at this; exact this

theorem dep_of_charts {ι : Type*} {S : Set (ι → ℂ)} {m n r : ℕ} (hr : m < r)
    (N : Fin n → ι → MvPolynomial (Fin m) ℂ) (D : Fin n → MvPolynomial (Fin m) ℂ)
    (hS : ∀ s ∈ S, ∃ j p, eval p (D j) ≠ 0 ∧ s = fun i => eval p (N j i) / eval p (D j))
    (g : Fin r → MvPolynomial ι ℂ) :
    ∃ G : MvPolynomial (Fin r) ℂ, G ≠ 0 ∧ ∀ s ∈ S, eval (fun a => eval s (g a)) G = 0 := by
  choose G hG0 hG using fun j => chart_dep hr (N j) (D j) g
  refine ⟨∏ j, G j, Finset.prod_ne_zero_iff.mpr fun j _ => hG0 j, fun s hs => ?_⟩
  obtain ⟨j, p, hp, rfl⟩ := hS s hs
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hG j p hp)

theorem zdim_le_of_charts {ι : Type*} {S : Set (ι → ℂ)} {m n : ℕ}
    (N : Fin n → ι → MvPolynomial (Fin m) ℂ) (D : Fin n → MvPolynomial (Fin m) ℂ)
    (hS : ∀ s ∈ S, ∃ j p, eval p (D j) ≠ 0 ∧ s = fun i => eval p (N j i) / eval p (D j)) :
    zdim S ≤ m := by
  refine iSup₂_le fun r ⟨g, hg⟩ => ?_
  by_contra h
  have hr : m < r := by exact_mod_cast not_le.mp h
  obtain ⟨G, hG0, hG⟩ := dep_of_charts hr N D hS g
  exact hG0 (hg G hG)

theorem generic_of_charts {ι : Type*} [Fintype ι] {S : Set (ι → ℂ)} {m n : ℕ}
    (hm : m < Fintype.card ι)
    (N : Fin n → ι → MvPolynomial (Fin m) ℂ) (D : Fin n → MvPolynomial (Fin m) ℂ)
    (hS : ∀ s ∈ S, ∃ j p, eval p (D j) ≠ 0 ∧ s = fun i => eval p (N j i) / eval p (D j)) :
    GenericNot S Set.univ := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨G, hG0, hG⟩ := dep_of_charts hm N D hS (fun a => X (e a))
  refine ⟨rename e G, ?_, fun s hs => ?_⟩
  · by_contra h; push Not at h
    apply hG0
    apply rename_injective e e.injective
    rw [map_zero]
    exact MvPolynomial.funext fun x => by simpa using h x trivial
  · rw [eval_rename]; simpa [Function.comp_def] using hG s hs

theorem zdim_ge_of_dense {ι : Type*} {S : Set (ι → ℂ)} {r : ℕ} (g : Fin r → MvPolynomial ι ℂ)
    (Q : MvPolynomial (Fin r) ℂ) (hQ : Q ≠ 0)
    (h : ∀ y : Fin r → ℂ, eval y Q ≠ 0 → ∃ s ∈ S, ∀ a, eval s (g a) = y a) : (r : ℕ∞) ≤ zdim S := by
  refine le_iSup₂_of_le (f := fun (r : ℕ) (_ : ∃ g : Fin r → MvPolynomial ι ℂ, AlgIndepOn S g) => (r : ℕ∞))
    r ⟨g, fun G hG => ?_⟩ le_rfl
  have : G * Q = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, map_zero]
    by_cases hy : eval y Q = 0
    · rw [hy, mul_zero]
    · obtain ⟨s, hs, hsy⟩ := h y hy
      have := hG s hs
      rw [show (fun a => eval s (g a)) = y from funext hsy] at this
      rw [this, zero_mul]
  exact (mul_eq_zero.mp this).resolve_right hQ

/-! ### Lower bounds -/

/-- The algebra with `L_{e₀} = M` and `L_{e₁} = u·1 + v·M`. -/
def pairAlg (m00 m01 m10 m11 u v : ℂ) : SC 2 :=
  tab2 ![m00, m10] ![m01, m11] ![u + v * m00, v * m10] ![v * m01, u + v * m11]

theorem pairAlg_mb (m00 m01 m10 m11 u v : ℂ) (h10 : m10 ≠ 0)
    (hd : (m00 - m11) ^ 2 + 4 * m01 * m10 ≠ 0) : HasMultBasis (pairAlg m00 m01 m10 m11 u v) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((m00 - m11) ^ 2 + 4 * m01 * m10) two_pos
  have hr0 : r ≠ 0 := by rintro rfl; apply hd; rw [← hr]; ring
  obtain ⟨l1, hl1⟩ : ∃ l, l = (m00 + m11 + r) / 2 := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ l, l = (m00 + m11 - r) / 2 := ⟨_, rfl⟩
  have e1 : l1 ^ 2 - (m00 + m11) * l1 + (m00 * m11 - m01 * m10) = 0 := by
    subst hl1; linear_combination hr / 4
  have e2 : l2 ^ 2 - (m00 + m11) * l2 + (m00 * m11 - m01 * m10) = 0 := by
    subst hl2; linear_combination hr / 4
  have ep : ∀ (x : Fin 2 → ℂ) (l : ℂ), l ^ 2 - (m00 + m11) * l + (m00 * m11 - m01 * m10) = 0 →
      mul (pairAlg m00 m01 m10 m11 u v) x ![l - m11, m10] = (x 0 * l + x 1 * (u + v * l)) • ![l - m11, m10] := by
    intro x l e
    funext k; fin_cases k <;> simp [mul, pairAlg, tab2, Fin.sum_univ_two]
    · linear_combination (-(x 0 + v * x 1)) * e
    · ring
  refine ⟨![![l1 - m11, m10], ![l2 - m11, m10]], ?_, ?_⟩
  · have := li_of_det (u := ![l1 - m11, m10]) (v := ![l2 - m11, m10]) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      intro h; apply mul_ne_zero h10 hr0; rw [hl1, hl2] at h; linear_combination h)
    convert this using 1
    try (ext i; fin_cases i <;> rfl)
  · intro i j
    refine ⟨j, ?_⟩
    fin_cases i <;> fin_cases j
    · exact ⟨_, ep _ _ e1⟩
    · exact ⟨_, ep _ _ e2⟩
    · exact ⟨_, ep _ _ e1⟩
    · exact ⟨_, ep _ _ e2⟩

/-- The six coordinates `c₁₁¹, c₁₁², c₁₂¹, c₁₂², c₂₁¹, c₂₁²`. -/
noncomputable def g6 : Fin 6 → MvPolynomial (Fin 2 × Fin 2 × Fin 2) ℂ :=
  ![X (0, 0, 0), X (0, 0, 1), X (0, 1, 0), X (0, 1, 1), X (1, 0, 0), X (1, 0, 1)]

noncomputable def Q6 : MvPolynomial (Fin 6) ℂ := X 1 * ((X 0 - X 3) ^ 2 + 4 * X 2 * X 1)

theorem zdim_MB_ge : (6 : ℕ∞) ≤ zdim (MBset 2 fun _ => True) := by
  have := zdim_ge_of_dense (S := MBset 2 fun _ => True) g6 Q6 (by
    intro h; have := congrArg (eval ![0, 1, 1, 0, 0, 0]) h
    simp [Q6] at this; try norm_num at this) (fun y hy => by
    simp only [Q6, map_mul, map_add, map_sub, map_pow, eval_X, map_ofNat] at hy
    have h1 : y 1 ≠ 0 := left_ne_zero_of_mul hy
    have hd := right_ne_zero_of_mul hy
    refine ⟨pt (pairAlg (y 0) (y 2) (y 1) (y 3) (y 4 - y 5 / y 1 * y 0) (y 5 / y 1)),
      ⟨_, rfl, trivial, pairAlg_mb _ _ _ _ _ _ h1 (by simpa using hd)⟩, fun a => ?_⟩
    fin_cases a <;> simp [g6, pt, pairAlg, tab2] <;> field_simp <;> ring)
  exact_mod_cast this

/-- The commutative algebra with `e₁e₁ = (P1,P2)`, `e₁e₂ = e₂e₁ = (Q1,Q2)`, `e₂e₂ = (R1,R2)`. -/
def commAlg (P1 P2 Q1 Q2 R1 R2 : ℂ) : SC 2 := tab2 ![P1, P2] ![Q1, Q2] ![Q1, Q2] ![R1, R2]

theorem commAlg_comm (P1 P2 Q1 Q2 R1 R2 : ℂ) : IsComm (commAlg P1 P2 Q1 Q2 R1 R2) := by
  intro x y; funext k; fin_cases k <;> simp [mul, commAlg, tab2, Fin.sum_univ_two] <;> ring

noncomputable def resl (P1 Q1 Q2 R1 R2 u v : MvPolynomial (Fin 5) ℂ) : MvPolynomial (Fin 5) ℂ :=
  R1 * u ^ 2 - (Q1 - R2) * u * v - Q2 * v ^ 2

theorem lin_ne {R1 Q1 Q2 R2 u v s : ℂ} (hs : R1 * s ^ 2 + (Q1 - R2) * s - Q2 = 0)
    (h : R1 * u ^ 2 - (Q1 - R2) * u * v - Q2 * v ^ 2 ≠ 0) : u + v * s ≠ 0 := by
  intro h0; apply h
  have : u = -(v * s) := by linear_combination h0
  subst this; linear_combination v ^ 2 * hs

noncomputable def Q5 : MvPolynomial (Fin 5) ℂ :=
  X 3 * resl (X 0) (X 1) (X 2) (X 3) (X 4) (X 0 - X 2) (X 1) *
    resl (X 0) (X 1) (X 2) (X 3) (X 4) (X 0 + X 2) (X 1 + X 4)

def ix (a b c : Fin 2) (h : a ≤ b) : {p : Fin 2 × Fin 2 × Fin 2 // p.1 ≤ p.2.1} := ⟨(a, b, c), h⟩

noncomputable def g5 : Fin 5 → MvPolynomial {p : Fin 2 × Fin 2 × Fin 2 // p.1 ≤ p.2.1} ℂ :=
  ![X (ix 0 0 0 (by decide)), X (ix 0 1 0 (by decide)), X (ix 0 1 1 (by decide)),
    X (ix 1 1 0 (by decide)), X (ix 1 1 1 (by decide))]

theorem commAlg_mb (P1 Q1 Q2 R1 R2 s t : ℂ) (hs : R1 * s ^ 2 + (Q1 - R2) * s - Q2 = 0)
    (ht : (P1 + s * Q1 - Q2) * t ^ 2 + (2 * Q1 - R2 + s * R1) * t + R1 = 0) (hst : 1 - s * t ≠ 0) :
    HasMultBasis (commAlg P1 (s * P1 + s ^ 2 * Q1 - s * Q2) Q1 Q2 R1 R2) := by
  refine ⟨![![1, s], ![t, 1]], ?_, ?_⟩
  · have := li_of_det (u := ![1, s]) (v := ![t, 1]) (by simpa using hst)
    convert this using 1
    try (ext i; fin_cases i <;> rfl)
  · intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨0, P1 + 2 * s * Q1 + s ^ 2 * R1, ?_⟩
      funext k; fin_cases k <;> simp [mul, commAlg, tab2, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (-s) * hs | linear_combination (-1) * hs | linear_combination s * hs | linear_combination hs | linear_combination (1 - s * t) * ht + t ^ 2 * hs | linear_combination -(1 - s * t) * ht - t ^ 2 * hs
    · refine ⟨0, t * P1 + (1 + s * t) * Q1 + s * R1, ?_⟩
      funext k; fin_cases k <;> simp [mul, commAlg, tab2, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (-s) * hs | linear_combination (-1) * hs | linear_combination s * hs | linear_combination hs | linear_combination (1 - s * t) * ht + t ^ 2 * hs | linear_combination -(1 - s * t) * ht - t ^ 2 * hs
    · refine ⟨0, t * P1 + (1 + s * t) * Q1 + s * R1, ?_⟩
      funext k; fin_cases k <;> simp [mul, commAlg, tab2, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (-s) * hs | linear_combination (-1) * hs | linear_combination s * hs | linear_combination hs | linear_combination (1 - s * t) * ht + t ^ 2 * hs | linear_combination -(1 - s * t) * ht - t ^ 2 * hs
    · refine ⟨1, t ^ 2 * (s * P1 + s ^ 2 * Q1 - s * Q2) + 2 * t * Q2 + R2, ?_⟩
      funext k; fin_cases k <;> simp [mul, commAlg, tab2, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (-s) * hs | linear_combination (-1) * hs | linear_combination s * hs | linear_combination hs | linear_combination (1 - s * t) * ht + t ^ 2 * hs | linear_combination -(1 - s * t) * ht - t ^ 2 * hs

theorem zdim_comm_ge : (5 : ℕ∞) ≤ zdim CommMB6 := by
  have := zdim_ge_of_dense (S := CommMB6) g5 Q5 (by
    intro h; have := congrArg (eval ![1, 0, 0, 1, 0]) h
    simp [Q5, resl] at this) (fun y hy => by
    simp only [Q5, resl, map_mul, map_add, map_sub, map_pow, eval_X] at hy
    have hR : y 3 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have hA := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have hG := right_ne_zero_of_mul hy
    obtain ⟨s, hs⟩ := quad_root (y 3) (y 1 - y 4) (-y 2) hR
    have hs' : y 3 * s ^ 2 + (y 1 - y 4) * s - y 2 = 0 := by linear_combination hs
    have hα := lin_ne hs' hA
    obtain ⟨t, ht⟩ := quad_root (y 0 - y 2 + y 1 * s) (2 * y 1 - y 4 + s * y 3) (y 3) hα
    have ht' : (y 0 + s * y 1 - y 2) * t ^ 2 + (2 * y 1 - y 4 + s * y 3) * t + y 3 = 0 := by
      linear_combination ht
    have hst : 1 - s * t ≠ 0 := by
      intro h0
      apply lin_ne hs' hG
      linear_combination s ^ 2 * ht' - 2 * hs' + (2 * (y 0 + s * y 1 - y 2) - (y 0 + s * y 1 - y 2) * (1 - s * t) + (2 * y 1 - y 4 + s * y 3) * s) * h0
    refine ⟨ptC (commAlg (y 0) (s * y 0 + s ^ 2 * y 1 - s * y 2) (y 1) (y 2) (y 3) (y 4)),
      ⟨_, commAlg_comm _ _ _ _ _ _, commAlg_mb _ _ _ _ _ s t hs' ht' hst, rfl⟩, fun a => ?_⟩
    fin_cases a <;> simp [g5, ptC, ix, commAlg, tab2])
  exact_mod_cast this

/-! ### Upper bounds -/

set_option maxHeartbeats 4000000 in
theorem row_affine (k : Fin 25) (α β : ℂ) (i j l : Fin 2) :
    row k α β i j l = row k 0 0 i j l + α * (row k 1 0 i j l - row k 0 0 i j l) +
      β * (row k 0 1 i j l - row k 0 0 i j l) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13, A14, A15, A16,
      A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2]

set_option maxHeartbeats 4000000 in
theorem row_comm (k : Fin 25) (α β : ℂ) (h : IsComm (row k α β)) : row k α β = row k α α := by
  have h01 : ∀ l, row k α β 0 1 l = row k α β 1 0 l := fun l => by
    have := congrFun (h (Pi.single 0 1) (Pi.single 1 1)) l
    simpa [mul_single] using this
  have h0 := h01 0
  have h1 := h01 1
  fin_cases k
  all_goals first
    | (simp only [row, Matrix.cons_val, Fin.isValue]; done)
    | (simp [row]; done)
    | (have hb : β = α := by
        simp [row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13, A14, A15, A16,
          A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2] at h0 h1; grind
       rw [hb])
  all_goals simp_all [row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13, A14, A15, A16,
      A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2]

theorem comm_of_iso {c d : SC 2} (h : Iso c d) (hc : IsComm c) : IsComm d := by
  obtain ⟨φ, hφ⟩ := h
  intro x y
  have hx := φ.apply_symm_apply x
  have hy := φ.apply_symm_apply y
  rw [← hx, ← hy, ← hφ, ← hφ, hc]

theorem zero_of_not_nz {c : SC 2} (h : ¬ NonZeroAlg c) (i j l : Fin 2) : c i j l = 0 := by
  simp only [NonZeroAlg, not_exists, not_not] at h
  have := congrFun (h (Pi.single i 1) (Pi.single j 1)) l
  simpa [mul_single] using this

theorem iso_formula {c d : SC 2} (h : Iso c d) : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.det ≠ 0 ∧
    ∀ i j l, c i j l = (∑ r, M.adjugate l r * ∑ p, ∑ q, M p i * M q j * d p q r) / M.det := by
  obtain ⟨φ, hφ⟩ := h
  set M := LinearMap.toMatrix' (φ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
  have hM : ∀ v, φ v = M *ᵥ v := fun v => by
    simp [M, LinearMap.toMatrix'_mulVec]
  have hdet : M.det ≠ 0 := by
    have : M * LinearMap.toMatrix' (φ.symm : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) = 1 := by
      show LinearMap.toMatrix' _ * LinearMap.toMatrix' _ = 1
      rw [← LinearMap.toMatrix'_comp]
      have : (φ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).comp (φ.symm : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) =
        LinearMap.id := by ext; simp
      rw [this, LinearMap.toMatrix'_id]
    intro h0
    have := congrArg Matrix.det this
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  refine ⟨M, hdet, fun i j l => ?_⟩
  rw [eq_div_iff hdet]
  have key := hφ (Pi.single i 1) (Pi.single j 1)
  rw [mul_single, hM, hM, hM] at key
  have := congrArg (fun w => (M.adjugate *ᵥ w) l) key
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul] at this
  rw [mul_comm, this]
  simp [Matrix.mulVec, dotProduct, mul, Fin.sum_univ_two, Pi.single_apply]
  try ring

noncomputable def rowP {m : ℕ} (k : Fin 25) (a b : MvPolynomial (Fin m) ℂ) (i j l : Fin 2) :
    MvPolynomial (Fin m) ℂ :=
  C (row k 0 0 i j l) + a * C (row k 1 0 i j l - row k 0 0 i j l) +
    b * C (row k 0 1 i j l - row k 0 0 i j l)

noncomputable def NP {m : ℕ} (x : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ)) (k : Fin 25)
    (a b : MvPolynomial (Fin m) ℂ) (i j l : Fin 2) : MvPolynomial (Fin m) ℂ :=
  ∑ r, x.adjugate l r * ∑ p, ∑ q, x p i * x q j * rowP k a b p q r

theorem eval_NP {m : ℕ} (v : Fin m → ℂ) (x : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ))
    (k : Fin 25) (a b : MvPolynomial (Fin m) ℂ) (i j l : Fin 2) :
    eval v (NP x k a b i j l) = ∑ r, (x.map (eval v)).adjugate l r *
      ∑ p, ∑ q, x.map (eval v) p i * x.map (eval v) q j * row k (eval v a) (eval v b) p q r := by
  have hadj : ∀ l r, eval v (x.adjugate l r) = (x.map (eval v)).adjugate l r := fun l r =>
    congrFun (congrFun (RingHom.map_adjugate (eval v) x) l) r
  simp only [NP, map_sum, map_mul, hadj, Matrix.map_apply, rowP, map_add, eval_C, row_affine k (eval v a)]

theorem eval_det {m : ℕ} (v : Fin m → ℂ) (x : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ)) :
    eval v x.det = (x.map (eval v)).det := RingHom.map_det (eval v) x

noncomputable def xM {m : ℕ} (h : 4 ≤ m) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ) :=
  !![X ⟨0, by omega⟩, X ⟨1, by omega⟩; X ⟨2, by omega⟩, X ⟨3, by omega⟩]

noncomputable def N8 (j : Fin 26) (q : Fin 2 × Fin 2 × Fin 2) : MvPolynomial (Fin 6) ℂ :=
  if h : j.val < 25 then NP (xM (by norm_num)) ⟨j, h⟩ (X 4) (X 5) q.1 q.2.1 q.2.2 else 0
noncomputable def D8 (j : Fin 26) : MvPolynomial (Fin 6) ℂ :=
  if j.val < 25 then (xM (m := 6) (by norm_num)).det else 1

theorem xM_eval6 (M : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) :
    (xM (m := 6) (by norm_num)).map (eval ![M 0 0, M 0 1, M 1 0, M 1 1, α, β]) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xM]

theorem zdim_MB_le : zdim (MBset 2 fun _ => True) ≤ 6 := by
  have := zdim_le_of_charts (S := MBset 2 fun _ => True) N8 D8 (by
    rintro s ⟨c, rfl, -, hm⟩
    by_cases hn : NonZeroAlg c
    · obtain ⟨k, α, β, hi⟩ := iso_row_of_mb c hm hn
      obtain ⟨M, hdet, hc⟩ := iso_formula hi
      refine ⟨⟨k, by omega⟩, ![M 0 0, M 0 1, M 1 0, M 1 1, α, β], ?_, ?_⟩
      · simp only [D8, k.isLt, if_true, eval_det, xM_eval6]; exact hdet
      · funext q
        simp only [N8, D8, k.isLt, dif_pos, if_true, eval_det, eval_NP, xM_eval6, pt]
        rw [hc]; simp
    · refine ⟨⟨25, by norm_num⟩, 0, by simp [D8], ?_⟩
      funext q; simp [N8, D8, pt, zero_of_not_nz hn])
  exact_mod_cast this

noncomputable def N6 (k : Fin 25) (q : {p : Fin 2 × Fin 2 × Fin 2 // p.1 ≤ p.2.1}) :
    MvPolynomial (Fin 5) ℂ :=
  NP (xM (by norm_num)) k (X 4) (X 4) q.1.1 q.1.2.1 q.1.2.2

theorem xM_eval5 (M : Matrix (Fin 2) (Fin 2) ℂ) (α : ℂ) :
    (xM (m := 5) (by norm_num)).map (eval ![M 0 0, M 0 1, M 1 0, M 1 1, α]) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xM]

theorem zdim_comm_le : zdim CommMB6 ≤ 5 := by
  let N : Fin 26 → {p : Fin 2 × Fin 2 × Fin 2 // p.1 ≤ p.2.1} → MvPolynomial (Fin 5) ℂ :=
    fun j q => if h : j.val < 25 then N6 ⟨j, h⟩ q else 0
  let D : Fin 26 → MvPolynomial (Fin 5) ℂ :=
    fun j => if j.val < 25 then (xM (m := 5) (by norm_num)).det else 1
  have := zdim_le_of_charts (S := CommMB6) N D (by
    rintro s ⟨c, hcomm, hm, rfl⟩
    by_cases hn : NonZeroAlg c
    · obtain ⟨k, α, β, hi⟩ := iso_row_of_mb c hm hn
      have hr := row_comm k α β (comm_of_iso hi hcomm)
      rw [hr] at hi
      obtain ⟨M, hdet, hc⟩ := iso_formula hi
      refine ⟨⟨k, by omega⟩, ![M 0 0, M 0 1, M 1 0, M 1 1, α], ?_, ?_⟩
      · simp only [D, k.isLt, if_true, eval_det, xM_eval5]; exact hdet
      · funext q
        simp only [N, N6, D, k.isLt, dif_pos, if_true, eval_det, eval_NP, xM_eval5, ptC]
        rw [hc]; simp
    · refine ⟨⟨25, by norm_num⟩, 0, by simp [D], ?_⟩
      funext q; simp [N, D, ptC, zero_of_not_nz hn])
  exact_mod_cast this

theorem prop_6.proved : prop_6.Claim := by
  refine ⟨le_antisymm (by exact_mod_cast zdim_MB_le) zdim_MB_ge,
    le_antisymm (by exact_mod_cast zdim_comm_le) zdim_comm_ge, ?_, ?_⟩
  · exact generic_of_charts (m := 6) (by simp) N8 D8 (by
      rintro s ⟨c, rfl, -, hm⟩
      by_cases hn : NonZeroAlg c
      · obtain ⟨k, α, β, hi⟩ := iso_row_of_mb c hm hn
        obtain ⟨M, hdet, hc⟩ := iso_formula hi
        refine ⟨⟨k, by omega⟩, ![M 0 0, M 0 1, M 1 0, M 1 1, α, β], ?_, ?_⟩
        · simp only [D8, k.isLt, if_true, eval_det, xM_eval6]; exact hdet
        · funext q
          simp only [N8, D8, k.isLt, dif_pos, if_true, eval_det, eval_NP, xM_eval6, pt]
          rw [hc]; simp
      · refine ⟨⟨25, by norm_num⟩, 0, by simp [D8], ?_⟩
        funext q; simp [N8, D8, pt, zero_of_not_nz hn])
  · let N : Fin 26 → {p : Fin 2 × Fin 2 × Fin 2 // p.1 ≤ p.2.1} → MvPolynomial (Fin 5) ℂ :=
      fun j q => if h : j.val < 25 then N6 ⟨j, h⟩ q else 0
    let D : Fin 26 → MvPolynomial (Fin 5) ℂ :=
      fun j => if j.val < 25 then (xM (m := 5) (by norm_num)).det else 1
    exact generic_of_charts (m := 5) (by decide) N D (by
      rintro s ⟨c, hcomm, hm, rfl⟩
      by_cases hn : NonZeroAlg c
      · obtain ⟨k, α, β, hi⟩ := iso_row_of_mb c hm hn
        have hr := row_comm k α β (comm_of_iso hi hcomm)
        rw [hr] at hi
        obtain ⟨M, hdet, hc⟩ := iso_formula hi
        refine ⟨⟨k, by omega⟩, ![M 0 0, M 0 1, M 1 0, M 1 1, α], ?_, ?_⟩
        · simp only [D, k.isLt, if_true, eval_det, xM_eval5]; exact hdet
        · funext q
          simp only [N, N6, D, k.isLt, dif_pos, if_true, eval_det, eval_NP, xM_eval5, ptC]
          rw [hc]; simp
      · refine ⟨⟨25, by norm_num⟩, 0, by simp [D], ?_⟩
        funext q; simp [N, D, ptC, zero_of_not_nz hn])
end MBLean
