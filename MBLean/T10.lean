import MBLean.T9
import MBLean.Claims3
/-! # Theorem 4: existence (every multiplicative basis rescales to a row of Table 1) and the
transformations of the last column. -/
set_option linter.all false
namespace MBLean
open Function

/-- The table after rescaling `fᵢ = sᵢ e_{σ i}`. -/
noncomputable def resc (σ : Equiv.Perm (Fin 2)) (s : Fin 2 → ℂ) (d : SC 2) : SC 2 :=
  fun i j k => s i * s j / s k * d (σ i) (σ j) (σ k)

theorem resc_tabIn {c d : SC 2} {b : Fin 2 → Fin 2 → ℂ} (h : TabIn c b d) (σ : Equiv.Perm (Fin 2))
    {s : Fin 2 → ℂ} (hs : ∀ i, s i ≠ 0) : TabIn c (fun i => s i • b (σ i)) (resc σ s d) := by
  intro i j
  rw [mul_smul_left, mul_smul_right, h, smul_smul]
  simp only [resc, smul_smul]
  rw [Finset.smul_sum, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]; congr 1; field_simp [hs k]

theorem tabIn_unique {c d d' : SC 2} {b : Fin 2 → Fin 2 → ℂ} (hb : LinearIndependent ℂ b)
    (h : TabIn c b d) (h' : TabIn c b d') : d = d' := by
  funext i j k
  have := (h i j).symm.trans (h' i j)
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
  simp_rw [← sub_smul] at this
  have := Fintype.linearIndependent_iff.mp hb _ this k
  exact sub_eq_zero.mp this

theorem tabIn_std (c : SC 2) : TabIn c (stdB 2) c := by
  intro i j
  rw [stdB, stdB, mul_single]
  funext k; simp [stdB, Fin.sum_univ_two, Pi.single_apply]

theorem resc_resc (σ τ : Equiv.Perm (Fin 2)) (s u : Fin 2 → ℂ) (d : SC 2) :
    resc σ s (resc τ u d) = resc (σ.trans τ) (fun i => s i * u (σ i)) d := by
  funext i j k; simp only [resc, Equiv.trans_apply]; ring


def Cls (d : SC 2) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 2)) (s : Fin 2 → ℂ) (k : Fin 25) (α β : ℂ), (∀ i, s i ≠ 0) ∧
    resc σ s d = row k α β

theorem cls_of_resc {d : SC 2} (τ : Equiv.Perm (Fin 2)) (u : Fin 2 → ℂ) (hu : ∀ i, u i ≠ 0)
    (h : Cls (resc τ u d)) : Cls d := by
  obtain ⟨σ, s, k, α, β, hs, he⟩ := h
  exact ⟨σ.trans τ, fun i => s i * u (σ i), k, α, β, fun i => mul_ne_zero (hs i) (hu _),
    by rw [← resc_resc, he]⟩

macro "leaf" σ:term:max s:term:max k:term:max a:term:max b:term:max : tactic =>
  `(tactic| (refine ⟨$σ, $s, $k, $a, $b, ?_, ?_⟩
             · intro i; fin_cases i <;> simp_all
             · funext i j l
               fin_cases i <;> fin_cases j <;> fin_cases l <;>
                 simp [resc, row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13,
                   A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2] <;>
                 (try field_simp) <;> (try grind)))


theorem B21 (a b x y u v : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hp : x = 0 ∨ y = 0) (hq : u = 0 ∨ v = 0) :
    Cls (tab2 ![0, a] ![x, y] ![u, v] ![b, 0]) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((a ^ 2 * b)⁻¹) (by norm_num : 0 < 3)
  have hr' : r ^ 3 * (a ^ 2 * b) = 1 := by rw [hr]; field_simp
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr'
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((b ^ 2 * a)⁻¹) (by norm_num : 0 < 3)
    have hw' : w ^ 3 * (b ^ 2 * a) = 1 := by rw [hw]; field_simp
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw'
    leaf (Equiv.swap 0 1) ![w, w ^ 2 * b] 22 (w ^ 2 * b * v) (w ^ 2 * b * y)
  · leaf 1 ![r, r ^ 2 * a] 24 (r * y) (r ^ 2 * a * u)
  · leaf 1 ![r, r ^ 2 * a] 23 (r ^ 2 * a * x) (r * v)
  · leaf 1 ![r, r ^ 2 * a] 22 (r ^ 2 * a * x) (r ^ 2 * a * u)

theorem B00 (x y u v : ℂ) (hp : x = 0 ∨ y = 0) (hq : u = 0 ∨ v = 0)
    (hn : ¬ (x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0)) : Cls (tab2 0 ![x, y] ![u, v] 0) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · rcases eq_or_ne v 0 with rfl | hv
    · have hy : y ≠ 0 := by rintro rfl; simp at hn
      leaf (Equiv.swap 0 1) ![1, 1 / y] 0 0 0
    · leaf (Equiv.swap 0 1) ![1, 1 / v] 1 (y / v) 0
  · rcases eq_or_ne y 0 with rfl | hy
    · have hu : u ≠ 0 := by rintro rfl; simp at hn
      leaf 1 ![1, 1 / u] 0 0 0
    · rcases eq_or_ne u 0 with rfl | hu
      · leaf (Equiv.swap 0 1) ![1, 1 / y] 0 0 0
      · leaf 1 ![1 / y, 1 / u] 3 0 0
  · rcases eq_or_ne x 0 with rfl | hx
    · have hv : v ≠ 0 := by rintro rfl; simp at hn
      leaf (Equiv.swap 0 1) ![1, 1 / v] 1 0 0
    · rcases eq_or_ne v 0 with rfl | hv
      · leaf 1 ![1, 1 / x] 1 0 0
      · leaf 1 ![1 / v, 1 / x] 2 0 0
  · rcases eq_or_ne x 0 with rfl | hx
    · have hu : u ≠ 0 := by rintro rfl; simp at hn
      leaf 1 ![1, 1 / u] 0 0 0
    · leaf 1 ![1, 1 / x] 1 (u / x) 0

theorem sqrt_ex (z : ℂ) (hz : z ≠ 0) : ∃ r : ℂ, r ^ 2 * z = 1 ∧ r ≠ 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ (by norm_num : 0 < 2)
  refine ⟨r, by rw [hr]; field_simp, ?_⟩
  rintro rfl; simp at hr; exact hz (by simpa using hr.symm)

theorem B01 (b x y u v : ℂ) (hb : b ≠ 0) (hp : x = 0 ∨ y = 0) (hq : u = 0 ∨ v = 0) :
    Cls (tab2 0 ![x, y] ![u, v] ![b, 0]) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · rcases eq_or_ne y 0 with rfl | hy
    · rcases eq_or_ne v 0 with rfl | hv
      · leaf 1 ![b, 1] 4 0 0
      · obtain ⟨r, hr, hr0⟩ := sqrt_ex (b * v) (mul_ne_zero hb hv)
        leaf 1 ![1 / v, r] 6 0 0
    · obtain ⟨r, hr, hr0⟩ := sqrt_ex (b * y) (mul_ne_zero hb hy)
      leaf 1 ![1 / y, r] 10 (v / y) 0
  · rcases eq_or_ne y 0 with rfl | hy
    · rcases eq_or_ne u 0 with rfl | hu
      · leaf 1 ![b, 1] 4 0 0
      · leaf 1 ![b / u ^ 2, 1 / u] 5 0 0
    · obtain ⟨r, hr, hr0⟩ := sqrt_ex (b * y) (mul_ne_zero hb hy)
      leaf 1 ![1 / y, r] 9 (r * u) 0
  · rcases eq_or_ne x 0 with rfl | hx
    · rcases eq_or_ne v 0 with rfl | hv
      · leaf 1 ![b, 1] 4 0 0
      · obtain ⟨r, hr, hr0⟩ := sqrt_ex (b * v) (mul_ne_zero hb hv)
        leaf 1 ![1 / v, r] 6 0 0
    · leaf 1 ![b / x ^ 2, 1 / x] 8 (b * v / x ^ 2) 0
  · rcases eq_or_ne x 0 with rfl | hx
    · rcases eq_or_ne u 0 with rfl | hu
      · leaf 1 ![b, 1] 4 0 0
      · leaf 1 ![b / u ^ 2, 1 / u] 5 0 0
    · leaf 1 ![b / x ^ 2, 1 / x] 7 (u / x) 0

theorem B02 (b x y u v : ℂ) (hb : b ≠ 0) (hp : x = 0 ∨ y = 0) (hq : u = 0 ∨ v = 0) :
    Cls (tab2 0 ![x, y] ![u, v] ![0, b]) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · rcases eq_or_ne y 0 with rfl | hy
    · rcases eq_or_ne v 0 with rfl | hv
      · leaf 1 ![1, 1 / b] 11 0 0
      · leaf 1 ![1 / v, 1 / b] 12 0 0
    · leaf 1 ![1 / y, 1 / b] 14 (v / y) 0
  · rcases eq_or_ne y 0 with rfl | hy
    · leaf 1 ![1, 1 / b] 11 0 (u / b)
    · leaf 1 ![1 / y, 1 / b] 13 (u / b) 0
  · rcases eq_or_ne v 0 with rfl | hv
    · leaf 1 ![1, 1 / b] 11 (x / b) 0
    · leaf 1 ![1 / v, 1 / b] 12 (x / b) 0
  · leaf 1 ![1, 1 / b] 11 (x / b) (u / b)

theorem B11 (a b x y u v : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hp : x = 0 ∨ y = 0) (hq : u = 0 ∨ v = 0) :
    Cls (tab2 ![a, 0] ![x, y] ![u, v] ![b, 0]) := by
  obtain ⟨r, hr, hr0⟩ := sqrt_ex (a * b) (mul_ne_zero ha hb)
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · leaf 1 ![1 / a, r] 18 (y / a) (v / a)
  · leaf 1 ![1 / a, r] 17 (y / a) (r * u)
  · leaf 1 ![1 / a, r] 16 (r * x) (v / a)
  · leaf 1 ![1 / a, r] 15 (r * x) (r * u)

theorem B12 (a b x y u v : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hp : x = 0 ∨ y = 0) (hq : u = 0 ∨ v = 0) :
    Cls (tab2 ![a, 0] ![x, y] ![u, v] ![0, b]) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · leaf (Equiv.swap 0 1) ![1 / b, 1 / a] 19 (v / a) (y / a)
  · leaf 1 ![1 / a, 1 / b] 21 (y / a) (u / b)
  · leaf 1 ![1 / a, 1 / b] 20 (x / b) (v / a)
  · leaf 1 ![1 / a, 1 / b] 19 (x / b) (u / b)

theorem resc_swap (P Q R S : Fin 2 → ℂ) : resc (Equiv.swap 0 1) 1 (tab2 P Q R S) =
    tab2 ![S 1, S 0] ![R 1, R 0] ![Q 1, Q 0] ![P 1, P 0] := by
  funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [resc, tab2]

theorem cls_swap {P Q R S : Fin 2 → ℂ}
    (h : Cls (tab2 ![S 1, S 0] ![R 1, R 0] ![Q 1, Q 0] ![P 1, P 0])) : Cls (tab2 P Q R S) :=
  cls_of_resc (Equiv.swap 0 1) 1 (fun _ => one_ne_zero) (by rwa [resc_swap])

theorem cls_all (d : SC 2) (h1 : ∀ i j, d i j 0 = 0 ∨ d i j 1 = 0) (h2 : ∃ i j k, d i j k ≠ 0) :
    Cls d := by
  have hd : d = tab2 ![d 0 0 0, d 0 0 1] ![d 0 1 0, d 0 1 1] ![d 1 0 0, d 1 0 1]
      ![d 1 1 0, d 1 1 1] := by
    funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have hp := h1 0 1; have hq := h1 1 0; have h00 := h1 0 0; have h11 := h1 1 1
  have hn : ¬ (d 0 0 0 = 0 ∧ d 0 0 1 = 0 ∧ d 0 1 0 = 0 ∧ d 0 1 1 = 0 ∧ d 1 0 0 = 0 ∧
      d 1 0 1 = 0 ∧ d 1 1 0 = 0 ∧ d 1 1 1 = 0) := by
    rintro ⟨h0, h1, h2', h3, h4, h5, h6, h7⟩
    obtain ⟨i, j, k, h⟩ := h2
    apply h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> assumption
  rw [hd]
  generalize d 0 0 0 = a0 at *; generalize d 0 0 1 = a1 at *
  generalize d 0 1 0 = x at *; generalize d 0 1 1 = y at *
  generalize d 1 0 0 = u at *; generalize d 1 0 1 = v at *
  generalize d 1 1 0 = b0 at *; generalize d 1 1 1 = b1 at *
  have hz : (![0, 0] : Fin 2 → ℂ) = 0 := by ext i; fin_cases i <;> rfl
  rcases h00 with rfl | rfl <;> rcases h11 with rfl | rfl
  · -- (a1 e2, b1 e2)
    rcases eq_or_ne a1 0 with rfl | ha
    · rcases eq_or_ne b1 0 with rfl | hb
      · simpa only [hz] using B00 x y u v hp hq (by tauto)
      · simpa only [hz] using B02 b1 x y u v hb hp hq
    · rcases eq_or_ne b1 0 with rfl | hb
      · apply cls_swap; simpa [hz] using B01 a1 v u y x ha hq.symm hp.symm
      · apply cls_swap; simpa using B11 b1 a1 v u y x hb ha hq.symm hp.symm
  · -- (a1 e2, b0 e1)
    rcases eq_or_ne a1 0 with rfl | ha
    · rcases eq_or_ne b0 0 with rfl | hb
      · simpa only [hz] using B00 x y u v hp hq (by tauto)
      · simpa only [hz] using B01 b0 x y u v hb hp hq
    · rcases eq_or_ne b0 0 with rfl | hb
      · apply cls_swap; simpa [hz] using B01 a1 v u y x ha hq.symm hp.symm
      · exact B21 a1 b0 x y u v ha hb hp hq
  · -- (a0 e1, b1 e2)
    rcases eq_or_ne a0 0 with rfl | ha
    · rcases eq_or_ne b1 0 with rfl | hb
      · simpa only [hz] using B00 x y u v hp hq (by tauto)
      · simpa only [hz] using B02 b1 x y u v hb hp hq
    · rcases eq_or_ne b1 0 with rfl | hb
      · apply cls_swap; simpa [hz] using B02 a0 v u y x ha hq.symm hp.symm
      · exact B12 a0 b1 x y u v ha hb hp hq
  · -- (a0 e1, b0 e1)
    rcases eq_or_ne a0 0 with rfl | ha
    · rcases eq_or_ne b0 0 with rfl | hb
      · simpa only [hz] using B00 x y u v hp hq (by tauto)
      · simpa only [hz] using B01 b0 x y u v hb hp hq
    · rcases eq_or_ne b0 0 with rfl | hb
      · apply cls_swap; simpa [hz] using B02 a0 v u y x ha hq.symm hp.symm
      · exact B11 a0 b0 x y u v ha hb hp hq

/-- Multiplication as a bilinear map. -/
noncomputable def mulBL {n : ℕ} (c : SC n) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.mk₂ ℂ (mul c) (mul_add_left c) (mul_smul_left c) (mul_add_right c) (mul_smul_right c)

noncomputable def basisOf {n : ℕ} [NeZero n] (b : Fin n → Fin n → ℂ) (hb : LinearIndependent ℂ b) :
    Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank hb (by simp)

theorem basisOf_coe {n : ℕ} [NeZero n] (b : Fin n → Fin n → ℂ) (hb : LinearIndependent ℂ b) :
    ⇑(basisOf b hb) = b := coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- The table of `c` in a basis `b`. -/
noncomputable def tabMB {n : ℕ} [NeZero n] (c : SC n) (b : Fin n → Fin n → ℂ)
    (hb : LinearIndependent ℂ b) : SC n :=
  fun i j k => (basisOf b hb).repr (mul c (b i) (b j)) k

theorem tabIn_tabMB {n : ℕ} [NeZero n] (c : SC n) (b : Fin n → Fin n → ℂ)
    (hb : LinearIndependent ℂ b) : TabIn c b (tabMB c b hb) := by
  intro i j
  have := (basisOf b hb).sum_repr (mul c (b i) (b j))
  rw [basisOf_coe] at this
  exact this.symm

theorem zero_of_basis_zero {n : ℕ} [NeZero n] (c : SC n) (b : Fin n → Fin n → ℂ)
    (hb : LinearIndependent ℂ b) (h : ∀ i j, mul c (b i) (b j) = 0) : ∀ x y, mul c x y = 0 := by
  have : mulBL c = 0 := by
    apply LinearMap.ext_basis (basisOf b hb) (basisOf b hb)
    intro i j; simp [mulBL, basisOf_coe, h]
  intro x y
  have := LinearMap.congr_fun₂ this x y
  simpa [mulBL] using this

theorem thm4_exist (c : SC 2) (b : Fin 2 → Fin 2 → ℂ) (hb : IsMultBasis c b) (hn : NonZeroAlg c) :
    ∃ k α β, EquivTo c b (row k α β) := by
  set d := tabMB c b hb.1
  have h1 : ∀ i j, d i j 0 = 0 ∨ d i j 1 = 0 := by
    intro i j
    obtain ⟨k0, t, ht⟩ := hb.2 i j
    have hk : d i j = fun k => t * (Finsupp.single k0 (1 : ℂ)) k := by
      funext k
      simp only [d, tabMB, ht]
      rw [show b k0 = basisOf b hb.1 k0 by rw [basisOf_coe], map_smul, Module.Basis.repr_self]
      simp [Finsupp.single_apply]
    rw [hk]; fin_cases k0 <;> simp
  have h2 : ∃ i j k, d i j k ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨x, y, hxy⟩ := hn
    apply hxy
    refine zero_of_basis_zero c b hb.1 (fun i j => ?_) x y
    rw [tabIn_tabMB c b hb.1 i j]
    have hc' : ∀ i j k, d i j k = 0 := fun i j k => hc i j k
    have h0 := hc' i j 0; have h1 := hc' i j 1
    simp only [d] at h0 h1; simp [h0, h1]
  obtain ⟨σ, s, k, α, β, hs, he⟩ := cls_all d h1 h2
  exact ⟨k, α, β, σ, s, hs, he ▸ resc_tabIn (tabIn_tabMB c b hb.1) σ hs⟩

theorem equiv_of_resc {c d : SC 2} (σ : Equiv.Perm (Fin 2)) (s : Fin 2 → ℂ) (hs : ∀ i, s i ≠ 0)
    (h : resc σ s c = d) : EquivTo c (stdB 2) d :=
  ⟨σ, s, hs, h ▸ resc_tabIn (tabIn_std c) σ hs⟩

macro "rsc" : tactic =>
  `(tactic| (funext i j l
             fin_cases i <;> fin_cases j <;> fin_cases l <;>
               simp [resc, row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13,
                 A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2] <;>
               (try field_simp) <;> (try grind)))

set_option maxHeartbeats 4000000 in
theorem thm4_lastCol (k : Fin 25) (α β : ℂ) (g : ℂ × ℂ → ℂ × ℂ) (hg : g ∈ lastCol k) :
    EquivTo (row k α β) (stdB 2) (row k (g (α, β)).1 (g (α, β)).2) := by
  have hid : EquivTo (row k α β) (stdB 2) (row k α β) :=
    equiv_of_resc 1 1 (fun _ => one_ne_zero) (by rsc)
  have hneg : ∀ i, (![1, -1] : Fin 2 → ℂ) i ≠ 0 := by intro i; fin_cases i <;> simp
  fin_cases k <;> simp [lastCol] at hg

  rotate_left 0
  all_goals try (subst hg; exact hid)
  · rcases hg with rfl | rfl
    · exact hid
    · exact equiv_of_resc 1 ![1, -1] hneg (by rsc)
  · rcases hg with rfl | rfl
    · exact hid
    · exact equiv_of_resc 1 ![1, -1] hneg (by rsc)
  · rcases hg with rfl | rfl
    · exact hid
    · exact equiv_of_resc 1 ![1, -1] hneg (by rsc)
  · rcases hg with rfl | rfl
    · exact hid
    · exact equiv_of_resc 1 ![1, -1] hneg (by rsc)
  · rcases hg with rfl | rfl
    · exact hid
    · exact equiv_of_resc (Equiv.swap 0 1) 1 (fun _ => one_ne_zero) (by rsc)
  · rcases hg with rfl | rfl
    · exact hid
    · exact equiv_of_resc (Equiv.swap 0 1) 1 (fun _ => one_ne_zero) (by rsc)
  · obtain ⟨ζ, hζ, rfl⟩ := hg
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
    exact equiv_of_resc 1 ![ζ ^ 2, ζ] (by intro i; fin_cases i <;> simp [hζ0]) (by rsc)
  all_goals obtain ⟨ζ, hζ, rfl | rfl⟩ := hg
  all_goals have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  · exact equiv_of_resc 1 ![ζ, ζ ^ 2] (by intro i; fin_cases i <;> simp [hζ0]) (by rsc)
  · exact equiv_of_resc (Equiv.swap 0 1) ![ζ, ζ ^ 2] (by intro i; fin_cases i <;> simp [hζ0]) (by rsc)
  · exact equiv_of_resc 1 ![ζ, ζ ^ 2] (by intro i; fin_cases i <;> simp [hζ0]) (by rsc)
  · exact equiv_of_resc (Equiv.swap 0 1) ![ζ, ζ ^ 2] (by intro i; fin_cases i <;> simp [hζ0]) (by rsc)
end MBLean
