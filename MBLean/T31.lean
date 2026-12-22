import MBLean.T30
import Mathlib.Data.Fin.Tuple.Sort
/-! # Proposition 40 (B): the 32 classes of multiplicative bases of ℂ³. -/
set_option linter.all false
namespace MBLean

/-- Componentwise power of a vector. -/
def vpow {n : ℕ} (v : Fin n → ℂ) (m : ℕ) : Fin n → ℂ := fun r => v r ^ m

theorem pow_on_line {n : ℕ} (b : Fin n → Fin n → ℂ) (hb : IsMultBasis (Cn n) b) (a : Fin n) :
    ∀ m : ℕ, ∃ (k : Fin n) (s : ℂ), vpow (b a) (m + 1) = s • b k := by
  intro m
  induction m with
  | zero => exact ⟨a, 1, by funext r; simp [vpow]⟩
  | succ m ih =>
    obtain ⟨k, s, hk⟩ := ih
    obtain ⟨k', t, hk'⟩ := hb.2 k a
    refine ⟨k', s * t, ?_⟩
    have : vpow (b a) (m + 1 + 1) = s • mul (Cn n) (b k) (b a) := by
      rw [mul_Cn]; funext r
      have := congrFun hk r
      simp only [vpow, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [pow_succ, this]; ring
    rw [this, hk', smul_smul]

/-- All nonzero coordinates of a vector of a multiplicative basis of `ℂⁿ` have the same `d`-th
power for some `1 ≤ d ≤ n`. -/
theorem mb_roots {n : ℕ} (b : Fin n → Fin n → ℂ) (hb : IsMultBasis (Cn n) b) (a : Fin n) :
    ∃ d t, 1 ≤ d ∧ d ≤ n ∧ ∀ r, b a r ≠ 0 → b a r ^ d = t := by
  classical
  choose k s hks using pow_on_line b hb a
  obtain ⟨m1, m2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : Fin (n + 1) => k m.val) (by simp)
  have hs : ∀ m, s m ≠ 0 := fun m h0 => by
    have hv : b a ≠ 0 := hb.1.ne_zero a
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hv
    have := congrFun (hks m) r
    simp [vpow, h0] at this
    exact hr this
  wlog hlt : m1.val < m2.val generalizing m1 m2
  · exact this m2 m1 hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun e => hne (Fin.ext e).symm))
  refine ⟨m2.val - m1.val, s m2.val / s m1.val, by omega, by omega, fun r hr => ?_⟩
  have h1 := congrFun (hks m1.val) r
  have h2 := congrFun (hks m2.val) r
  simp only [vpow, Pi.smul_apply, smul_eq_mul] at h1 h2
  have heq' : k m1.val = k m2.val := heq
  rw [heq'] at h1
  have hp : b a r ^ (m1.val + 1) ≠ 0 := pow_ne_zero _ hr
  rw [eq_div_iff (hs _)]
  have : b a r ^ (m2.val + 1) = b a r ^ (m2.val - m1.val) * b a r ^ (m1.val + 1) := by
    rw [← pow_add]; congr 1; omega
  have hb0 : b (k m2.val) r ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact hp h1
  apply mul_right_cancel₀ hb0
  calc b a r ^ (m2.val - m1.val) * s m1.val * b (k m2.val) r
      = b a r ^ (m2.val - m1.val) * b a r ^ (m1.val + 1) := by rw [h1]; ring
    _ = s m2.val * b (k m2.val) r := by rw [← this, h2]

namespace C3
abbrev Code := ℕ × ℕ × ℕ
def cm (a b : ℕ) : ℕ := if a == 0 || b == 0 then 0 else ((a - 1 + (b - 1)) % 6) + 1
def vm (u v : Code) : Code := (cm u.1 v.1, cm u.2.1 v.2.1, cm u.2.2 v.2.2)
def sc (t : ℕ) (u : Code) : Code := vm (t, t, t) u
def isNorm (u : Code) : Bool :=
  if u.1 != 0 then u.1 == 1 else if u.2.1 != 0 then u.2.1 == 1 else u.2.2 == 1
def codes : List Code :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b => (List.range 7).map fun c => (a, b, c)
def ncodes : List Code := codes.filter isNorm
def isZ (u : Code) : Bool := u.1 == 0 && u.2.1 == 0 && u.2.2 == 0
def propTo (w e : Code) : Bool := (List.range 6).any fun t => sc (t + 1) e == w
def inT (w : Code) (T : List Code) : Bool := isZ w || T.any fun e => propTo w e
def zp : ℕ → ℤ × ℤ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (-1, 1) | 4 => (-1, 0) | 5 => (0, -1) | _ => (1, -1)
def pm (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def pa (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def pn (x : ℤ × ℤ) : ℤ × ℤ := (-x.1, -x.2)
def det3 (u v w : Code) : ℤ × ℤ :=
  let a := zp u.1; let b := zp u.2.1; let c := zp u.2.2
  let d := zp v.1; let e := zp v.2.1; let f := zp v.2.2
  let g := zp w.1; let h := zp w.2.1; let i := zp w.2.2
  pa (pa (pm a (pa (pm e i) (pn (pm f h)))) (pn (pm b (pa (pm d i) (pn (pm f g)))))) (pm c (pa (pm d h) (pn (pm e g))))
def closed (x y z : Code) : Bool := [x, y, z].all fun e => [x, y, z].all fun f => inT (vm e f) [x, y, z]
def validU (x y z : Code) : Bool := closed x y z && det3 x y z != (0, 0)

/-- `ω = e^{iπ/3}`. -/
noncomputable def ω : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
theorem ω_sq : ω ^ 2 = ω - 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω, pow_two] <;> nlinarith
noncomputable def ev (x : ℤ × ℤ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * ω
theorem ev_pm (x y : ℤ × ℤ) : ev (pm x y) = ev x * ev y := by
  simp only [ev, pm]; push_cast; linear_combination (-(x.2 : ℂ) * y.2) * ω_sq
theorem ev_pa (x y : ℤ × ℤ) : ev (pa x y) = ev x + ev y := by simp only [ev, pa]; push_cast; ring
theorem ev_pn (x : ℤ × ℤ) : ev (pn x) = - ev x := by simp only [ev, pn]; push_cast; ring
theorem ev_eq_zero (x : ℤ × ℤ) : ev x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have him' : (x.2 : ℝ) * (Real.sqrt 3 / 2) = 0 := by simpa [ev, ω] using him
    have h2' : x.2 = 0 := by
      have : (x.2 : ℝ) = 0 := by
        rcases mul_eq_zero.mp him' with h | h
        · exact h
        · exact absurd (by linarith : Real.sqrt 3 = 0) h3
      exact_mod_cast this
    have hre' : (x.1 : ℝ) + (x.2 : ℝ) * (1 / 2) = 0 := by simpa [ev, ω] using hre
    rw [h2'] at hre'
    have h1' : x.1 = 0 := by simp at hre'; exact_mod_cast hre'
    ext <;> simp [h1', h2']
  · rintro rfl; simp [ev]
theorem ev_inj {x y : ℤ × ℤ} (h : ev x = ev y) : x = y := by
  have : ev (pa x (pn y)) = 0 := by rw [ev_pa, ev_pn, h]; ring
  rw [ev_eq_zero] at this
  simp only [pa, pn, Prod.mk.injEq] at this
  ext <;> omega

noncomputable def zc (k : ℕ) : ℂ := ev (zp k)
theorem zp_inj : ∀ a < 7, ∀ b < 7, zp a = zp b → a = b := by decide +kernel
theorem zc_inj {a b : ℕ} (ha : a < 7) (hb : b < 7) (h : zc a = zc b) : a = b := zp_inj a ha b hb (ev_inj h)
theorem zp_cm : ∀ a < 7, ∀ b < 7, zp (cm a b) = pm (zp a) (zp b) ∧ cm a b < 7 := by decide +kernel
theorem zc_cm {a b : ℕ} (ha : a < 7) (hb : b < 7) : zc (cm a b) = zc a * zc b := by
  rw [zc, (zp_cm a ha b hb).1, ev_pm]; rfl
theorem cm_lt {a b : ℕ} (ha : a < 7) (hb : b < 7) : cm a b < 7 := (zp_cm a ha b hb).2
theorem zc_zero : zc 0 = 0 := by simp [zc, zp, ev]
theorem zc_one : zc 1 = 1 := by simp [zc, zp, ev]

/-- The sixth roots of unity are the codes `1,…,6`. -/
theorem root6 (z : ℂ) (h : z ^ 6 = 1) : ∃ k, 1 ≤ k ∧ k < 7 ∧ z = zc k := by
  have h14 : (z - zc 1) * (z - zc 4) = z ^ 2 - 1 := by simp only [zc, zp, ev]; push_cast; ring
  have h26 : (z - zc 2) * (z - zc 6) = z ^ 2 - z + 1 := by
    simp only [zc, zp, ev]; push_cast; linear_combination (-1 : ℂ) * ω_sq
  have h35 : (z - zc 3) * (z - zc 5) = z ^ 2 + z + 1 := by
    simp only [zc, zp, ev]; push_cast; linear_combination (-1 : ℂ) * ω_sq
  have hf : ((z - zc 1) * (z - zc 4)) * ((z - zc 2) * (z - zc 6)) * ((z - zc 3) * (z - zc 5)) = 0 := by
    rw [h14, h26, h35]; linear_combination h
  simp only [mul_eq_zero, sub_eq_zero] at hf
  rcases hf with ((h | h) | (h | h)) | (h | h)
  exacts [⟨1, by norm_num, by norm_num, h⟩, ⟨4, by norm_num, by norm_num, h⟩, ⟨2, by norm_num, by norm_num, h⟩,
    ⟨6, by norm_num, by norm_num, h⟩, ⟨3, by norm_num, by norm_num, h⟩, ⟨5, by norm_num, by norm_num, h⟩]

def VL : List (Code × Code × Code) := [((0, 0, 1), (0, 1, 0), 1, 0, 0), ((0, 0, 1), (0, 1, 0), 1, 0, 1), ((0, 0, 1), (0, 1, 0), 1, 1, 0), ((0, 0, 1), (0, 1, 0), 1, 1, 1), ((0, 0, 1), (0, 1, 1), 1, 0, 0), ((0, 0, 1), (0, 1, 1), 1, 0, 1), ((0, 0, 1), (0, 1, 1), 1, 1, 1), ((0, 0, 1), (1, 0, 0), 1, 1, 0), ((0, 0, 1), (1, 0, 0), 1, 1, 1), ((0, 0, 1), (1, 0, 1), 1, 1, 1), ((0, 0, 1), (1, 1, 0), 1, 4, 0), ((0, 0, 1), (1, 1, 1), 1, 4, 1), ((0, 0, 1), (1, 1, 1), 1, 4, 4), ((0, 1, 0), (0, 1, 1), 1, 0, 0), ((0, 1, 0), (0, 1, 1), 1, 1, 0), ((0, 1, 0), (0, 1, 1), 1, 1, 1), ((0, 1, 0), (1, 0, 0), 1, 0, 1), ((0, 1, 0), (1, 0, 0), 1, 1, 1), ((0, 1, 0), (1, 0, 1), 1, 0, 4), ((0, 1, 0), (1, 1, 0), 1, 1, 1), ((0, 1, 0), (1, 1, 1), 1, 1, 4), ((0, 1, 0), (1, 1, 1), 1, 4, 4), ((0, 1, 1), (0, 1, 4), 1, 0, 0), ((0, 1, 1), (0, 1, 4), 1, 1, 1), ((1, 0, 0), (1, 0, 1), 1, 1, 0), ((1, 0, 0), (1, 0, 1), 1, 1, 1), ((1, 0, 0), (1, 1, 0), 1, 1, 1), ((1, 0, 0), (1, 1, 1), 1, 1, 4), ((1, 0, 0), (1, 1, 1), 1, 4, 1), ((1, 0, 1), (1, 0, 4), 1, 1, 1), ((1, 1, 0), (1, 1, 1), 1, 4, 0), ((1, 1, 1), (1, 3, 5), 1, 5, 3)]
def inL (x : Code) (T : Code × Code × Code) : Bool := x == T.1 || x == T.2.1 || x == T.2.2
def setEq (x y z : Code) (T : Code × Code × Code) : Bool :=
  inL x T && inL y T && inL z T && inL T.1 (x, y, z) && inL T.2.1 (x, y, z) && inL T.2.2 (x, y, z)
def key (x : Code) : ℕ := 49 * x.1 + 7 * x.2.1 + x.2.2
def above (x : Code) : List Code := ncodes.filter fun y => key x < key y
def K2 : Bool := ncodes.all fun x => (above x).all fun y => (above y).all fun z =>
  !validU x y z || VL.any (setEq x y z)
theorem K2_eq : K2 = true := by decide +kernel
def K3 : Bool := VL.all fun T => validU T.1 T.2.1 T.2.2 && ncodes.contains T.1 && ncodes.contains T.2.1 &&
  ncodes.contains T.2.2
theorem K3_eq : K3 = true := by decide +kernel
theorem K4 : VL.Nodup := by decide +kernel
def K5 : Bool := VL.all fun T => VL.all fun T' => !(setEq T.1 T.2.1 T.2.2 T') || T == T'
theorem K5_eq : K5 = true := by decide +kernel
def K6 : Bool := ncodes.all fun x => !isZ x && ncodes.all fun y =>
  (List.range 6).all fun m => !(sc (m + 1) y == x) || x == y
theorem K6_eq : K6 = true := by decide +kernel
theorem VL_length : VL.length = 32 := by decide +kernel

def cd (x : Code) : Fin 3 → ℕ := ![x.1, x.2.1, x.2.2]
noncomputable def vecC (x : Code) : Fin 3 → ℂ := fun r => zc (cd x r)
def Bd (x : Code) : Prop := ∀ r, cd x r < 7

theorem code_ext {x y : Code} (h : ∀ r, cd x r = cd y r) : x = y := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨a', b', c'⟩ := y
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp [cd] at h0 h1 h2; simp [h0, h1, h2]
theorem cd_vm (u v : Code) (r : Fin 3) : cd (vm u v) r = cm (cd u r) (cd v r) := by fin_cases r <;> rfl
theorem cd_sc (t : ℕ) (u : Code) (r : Fin 3) : cd (sc t u) r = cm t (cd u r) := by fin_cases r <;> rfl
theorem isZ_iff (w : Code) : isZ w = true ↔ ∀ r, cd w r = 0 := by
  obtain ⟨a, b, c⟩ := w
  simp only [isZ, Bool.and_eq_true, beq_iff_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [cd, and_assoc]
theorem pivot (g : Code) (h : isNorm g = true) : ∃ r, cd g r = 1 := by
  obtain ⟨a, b, c⟩ := g
  rcases Nat.eq_zero_or_pos a with ha | ha
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · exact ⟨2, by simp_all [isNorm, cd]⟩
    · exact ⟨1, by simp_all [isNorm, cd, hb.ne']⟩
  · exact ⟨0, by simp_all [isNorm, cd, ha.ne']⟩
theorem mem_ncodes (x : Code) : x ∈ ncodes ↔ isNorm x = true ∧ Bd x := by
  obtain ⟨a, b, c⟩ := x
  simp only [ncodes, codes, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq,
    Bd, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp only [cd]
  constructor
  · rintro ⟨⟨a', ha, b', hb, c', hc, rfl, rfl, rfl⟩, hn⟩; exact ⟨hn, by simp [ha, hb, hc]⟩
  · rintro ⟨hn, h0, h1, h2⟩; exact ⟨⟨a, by simpa using h0, b, by simpa using h1, c, by simpa using h2, rfl, rfl, rfl⟩, hn⟩
theorem bd_vm {u v : Code} (hu : Bd u) (hv : Bd v) : Bd (vm u v) := fun r => by
  rw [cd_vm]; exact cm_lt (hu r) (hv r)

theorem vecC_mul {u v : Code} (hu : Bd u) (hv : Bd v) : mul (Cn 3) (vecC u) (vecC v) = vecC (vm u v) := by
  rw [mul_Cn]; funext r; simp only [vecC, cd_vm, zc_cm (hu r) (hv r)]

theorem prop_iff {w g : Code} (hw : Bd w) (hg : Bd g) (hn : isNorm g = true) :
    (∃ t : ℂ, vecC w = t • vecC g) ↔ (isZ w = true ∨ ∃ m < 6, sc (m + 1) g = w) := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases t0 : t = 0
    · left; rw [isZ_iff]; intro r
      have := congrFun ht r; simp [vecC, t0] at this
      exact zc_inj (hw r) (by norm_num) (this.trans zc_zero.symm)
    · right
      obtain ⟨p, hp⟩ := pivot g hn
      have hpw := congrFun ht p
      simp only [vecC, Pi.smul_apply, smul_eq_mul, hp, zc_one, mul_one] at hpw
      have hne : cd w p ≠ 0 := fun h0 => t0 (by rw [← hpw, h0, zc_zero])
      refine ⟨cd w p - 1, by have := hw p; omega, code_ext fun r => ?_⟩
      have hr := congrFun ht r
      simp only [vecC, Pi.smul_apply, smul_eq_mul] at hr
      rw [cd_sc]
      have e : cd w p - 1 + 1 = cd w p := by omega
      rw [e]
      apply zc_inj (cm_lt (hw p) (hg r)) (hw r)
      rw [zc_cm (hw p) (hg r), hpw, hr]
  · rintro (h | ⟨m, hm, h⟩)
    · refine ⟨0, ?_⟩; rw [isZ_iff] at h; funext r; simp [vecC, h r, zc_zero]
    · refine ⟨zc (m + 1), ?_⟩; funext r
      simp only [vecC, Pi.smul_apply, smul_eq_mul, ← h, cd_sc]
      exact zc_cm (by omega) (hg r)

theorem det_vecC (x y z : Code) : (Matrix.of ![vecC x, vecC y, vecC z]).det = ev (det3 x y z) := by
  simp only [Matrix.det_fin_three, det3, ev_pm, ev_pa, ev_pn]
  simp [vecC, cd, zc]; ring

theorem li_iff (x y z : Code) : LinearIndependent ℂ ![vecC x, vecC y, vecC z] ↔ det3 x y z ≠ (0, 0) := by
  have : LinearIndependent ℂ ![vecC x, vecC y, vecC z] ↔ IsUnit (Matrix.of ![vecC x, vecC y, vecC z]) :=
    Matrix.linearIndependent_row_iff_isUnit
  rw [this, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_vecC, Ne, ev_eq_zero]

theorem closed_iff (x y z : Code) : closed x y z = true ↔
    ∀ i j : Fin 3, inT (vm (![x, y, z] i) (![x, y, z] j)) [x, y, z] = true := by
  simp only [closed, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Fin.forall_fin_succ,
    IsEmpty.forall_iff, and_true]
  simp [and_assoc]

theorem inT_iff (w x y z : Code) : inT w [x, y, z] = true ↔
    isZ w = true ∨ ∃ k : Fin 3, ∃ m < 6, sc (m + 1) (![x, y, z] k) = w := by
  simp only [inT, propTo, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true,
    List.mem_range, beq_iff_eq, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  simp [or_assoc]

theorem code_of_mb (b : Fin 3 → Fin 3 → ℂ) (hb : IsMultBasis (Cn 3) b) (a : Fin 3) :
    ∃ x ∈ ncodes, ∃ s : ℂ, s ≠ 0 ∧ b a = s • vecC x := by
  obtain ⟨d, t, hd1, hd3, hr⟩ := mb_roots b hb a
  have hv : b a ≠ 0 := hb.1.ne_zero a
  have cc : ∀ s : ℂ, s ≠ 0 → s ^ d = t → ∀ r, ∃ k < 7, b a r = s * zc k := by
    intro s hs hst r
    by_cases h0 : b a r = 0
    · exact ⟨0, by norm_num, by rw [h0, zc_zero, mul_zero]⟩
    · have ht : t ≠ 0 := by rw [← hst]; exact pow_ne_zero _ hs
      have h1 : (b a r / s) ^ d = 1 := by rw [div_pow, hr r h0, hst, div_self ht]
      have h6 : (b a r / s) ^ 6 = 1 := by
        interval_cases d
        · rw [show 6 = 1 * 6 by rfl, pow_mul, h1, one_pow]
        · rw [show 6 = 2 * 3 by rfl, pow_mul, h1, one_pow]
        · rw [show 6 = 3 * 2 by rfl, pow_mul, h1, one_pow]
      obtain ⟨k, -, hk, hz⟩ := root6 _ h6
      exact ⟨k, hk, by rw [← hz]; field_simp⟩
  by_cases h0 : b a 0 ≠ 0
  · obtain ⟨k1, hk1, e1⟩ := cc (b a 0) h0 (hr 0 h0) 1
    obtain ⟨k2, hk2, e2⟩ := cc (b a 0) h0 (hr 0 h0) 2
    refine ⟨(1, k1, k2), ?_, b a 0, h0, ?_⟩
    · rw [mem_ncodes]; refine ⟨by simp [isNorm], fun r => ?_⟩; fin_cases r <;> simp [cd, hk1, hk2]
    · funext r; fin_cases r <;> simp [vecC, cd, zc_one, e1, e2]
  push_neg at h0
  by_cases h1 : b a 1 ≠ 0
  · obtain ⟨k2, hk2, e2⟩ := cc (b a 1) h1 (hr 1 h1) 2
    refine ⟨(0, 1, k2), ?_, b a 1, h1, ?_⟩
    · rw [mem_ncodes]; refine ⟨by simp [isNorm], fun r => ?_⟩; fin_cases r <;> simp [cd, hk2]
    · funext r; fin_cases r <;> simp [vecC, cd, zc_one, zc_zero, h0, e2]
  push_neg at h1
  have h2 : b a 2 ≠ 0 := fun h2 => hv (funext fun r => by fin_cases r <;> simp [h0, h1, h2])
  refine ⟨(0, 0, 1), ?_, b a 2, h2, ?_⟩
  · rw [mem_ncodes]; refine ⟨by simp [isNorm], fun r => ?_⟩; fin_cases r <;> simp [cd]
  · funext r; fin_cases r <;> simp [vecC, cd, zc_one, zc_zero, h0, h1]

theorem mb_iff_valid (x y z : Code) (hx : x ∈ ncodes) (hy : y ∈ ncodes) (hz : z ∈ ncodes)
    (b : Fin 3 → Fin 3 → ℂ) (s : Fin 3 → ℂ) (hs : ∀ a, s a ≠ 0)
    (hb : ∀ a, b a = s a • vecC (![x, y, z] a)) :
    IsMultBasis (Cn 3) b ↔ validU x y z = true := by
  set X := ![x, y, z] with hXdef
  have hX : ∀ a, X a ∈ ncodes := by intro a; fin_cases a <;> assumption
  have hB : ∀ a, Bd (X a) := fun a => ((mem_ncodes _).mp (hX a)).2
  have hN : ∀ a, isNorm (X a) = true := fun a => ((mem_ncodes _).mp (hX a)).1
  have hV : (fun a => vecC (X a)) = ![vecC x, vecC y, vecC z] := by funext a; fin_cases a <;> rfl
  have hLI : LinearIndependent ℂ b ↔ det3 x y z ≠ (0, 0) := by
    rw [← li_iff, ← hV]
    have hb' : b = fun a => (Units.mk0 (s a) (hs a)) • vecC (X a) := funext fun a => by rw [hb]; rfl
    rw [hb']
    constructor
    · intro h
      have := h.units_smul (fun a => (Units.mk0 (s a) (hs a))⁻¹)
      convert this using 1; funext a; simp only [Pi.smul_apply']; rw [smul_smul, inv_mul_cancel, one_smul]
    · intro h; exact h.units_smul _
  have hmul : ∀ i j, mul (Cn 3) (b i) (b j) = (s i * s j) • vecC (vm (X i) (X j)) := by
    intro i j; rw [hb, hb, mul_smul_l, mul_smul_r, vecC_mul (hB i) (hB j), smul_smul]
  have hcl : (∀ i j, ∃ k, ∃ t : ℂ, mul (Cn 3) (b i) (b j) = t • b k) ↔ closed x y z = true := by
    rw [closed_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [inT_iff]
    simp only [hmul]
    constructor
    · rintro ⟨k, t, ht⟩
      rw [hb k, smul_smul] at ht
      have hV' : vecC (vm (X i) (X j)) = ((s i * s j)⁻¹ * (t * s k)) • vecC (X k) := by
        rw [mul_smul, ← ht, smul_smul, inv_mul_cancel₀ (mul_ne_zero (hs i) (hs j)), one_smul]
      rcases (prop_iff (bd_vm (hB i) (hB j)) (hB k) (hN k)).mp ⟨_, hV'⟩ with h | ⟨m, hm, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, m, hm, h⟩
    · rintro (h | ⟨k, m, hm, h⟩)
      · obtain ⟨t, ht⟩ := (prop_iff (bd_vm (hB i) (hB j)) (hB 0) (hN 0)).mpr (Or.inl h)
        refine ⟨0, (s i * s j) * t / s 0, ?_⟩
        rw [ht, hb 0, smul_smul, smul_smul]; congr 1; field_simp [hs 0]
      · obtain ⟨t, ht⟩ := (prop_iff (bd_vm (hB i) (hB j)) (hB k) (hN k)).mpr (Or.inr ⟨m, hm, h⟩)
        refine ⟨k, (s i * s j) * t / s k, ?_⟩
        rw [ht, hb k, smul_smul, smul_smul]; congr 1; field_simp [hs k]
  unfold IsMultBasis
  rw [hLI, hcl, validU, Bool.and_eq_true, bne_iff_ne, and_comm]

noncomputable def lineOf (x : Code) : Submodule ℂ (Fin 3 → ℂ) := ℂ ∙ vecC x
noncomputable def lineSet (T : Code × Code × Code) : Set (Submodule ℂ (Fin 3 → ℂ)) :=
  {lineOf T.1, lineOf T.2.1, lineOf T.2.2}

theorem lineOf_inj {x y : Code} (hx : x ∈ ncodes) (hy : y ∈ ncodes) (h : lineOf x = lineOf y) : x = y := by
  have hm : vecC x ∈ ℂ ∙ vecC y := by rw [← lineOf, ← h]; exact Submodule.mem_span_singleton_self _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  have h6 := List.all_eq_true.mp K6_eq x hx
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h6
  rcases (prop_iff ((mem_ncodes _).mp hx).2 ((mem_ncodes _).mp hy).2 ((mem_ncodes _).mp hy).1).mp
    ⟨t, ht.symm⟩ with hz | ⟨m, hm, he⟩
  · rw [h6.1] at hz; exact absurd hz (by decide)
  · have := List.all_eq_true.mp (List.all_eq_true.mp h6.2 y hy) m (List.mem_range.mpr hm)
    simpa [he] using this

theorem key_inj {x y : Code} (hx : Bd x) (hy : Bd y) (h : key x = key y) : x = y := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨a', b', c'⟩ := y
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  have h0' := hy 0; have h1' := hy 1; have h2' := hy 2
  simp [cd] at h0 h1 h2 h0' h1' h2'
  simp only [key] at h
  simp only [Prod.mk.injEq]; omega

theorem det3_eq01 (x z : Code) : det3 x x z = (0, 0) := by
  rw [← ev_eq_zero, ← det_vecC]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
theorem det3_eq12 (x z : Code) : det3 x z z = (0, 0) := by
  rw [← ev_eq_zero, ← det_vecC]; exact Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl

theorem mbl_eq : MBLines (Cn 3) = lineSet '' {T | T ∈ VL} := by
  ext L; constructor
  · rintro ⟨b, hb, rfl⟩
    choose X hX s hs hbX using code_of_mb b hb
    set σ := Tuple.sort (fun a => key (X a))
    have hmono : Monotone ((fun a => key (X a)) ∘ σ) := Tuple.monotone_sort _
    have hb' : IsMultBasis (Cn 3) (b ∘ σ) := ⟨hb.1.comp σ σ.injective, fun i j => by
      obtain ⟨k, t, h⟩ := hb.2 (σ i) (σ j); exact ⟨σ.symm k, t, by simpa using h⟩⟩
    have hv : validU (X (σ 0)) (X (σ 1)) (X (σ 2)) = true := by
      refine (mb_iff_valid _ _ _ (hX _) (hX _) (hX _) (b ∘ σ) (s ∘ σ) (fun a => hs _) fun a => ?_).mp hb'
      fin_cases a <;> simp [hbX]
    have hd : det3 (X (σ 0)) (X (σ 1)) (X (σ 2)) ≠ (0, 0) := by
      have := hv; rw [validU, Bool.and_eq_true, bne_iff_ne] at this; exact this.2
    have hB : ∀ a, Bd (X a) := fun a => ((mem_ncodes _).mp (hX a)).2
    have l01 : key (X (σ 0)) < key (X (σ 1)) := by
      refine lt_of_le_of_ne (hmono (show (0 : Fin 3) ≤ 1 by decide)) fun e => hd ?_
      rw [key_inj (hB _) (hB _) e]; exact det3_eq01 _ _
    have l12 : key (X (σ 1)) < key (X (σ 2)) := by
      refine lt_of_le_of_ne (hmono (show (1 : Fin 3) ≤ 2 by decide)) fun e => hd ?_
      rw [key_inj (hB _) (hB _) e]; exact det3_eq12 _ _
    have h2 := List.all_eq_true.mp K2_eq _ (hX (σ 0))
    have h3 := List.all_eq_true.mp h2 (X (σ 1)) (by simp [above, hX, l01])
    have h4 := List.all_eq_true.mp h3 (X (σ 2)) (by simp [above, hX, l12])
    rw [hv, Bool.not_true, Bool.false_or] at h4
    obtain ⟨T, hT, hse⟩ := List.any_eq_true.mp h4
    refine ⟨T, hT, ?_⟩
    have hl : ∀ a, ℂ ∙ b a = lineOf (X a) := fun a => by
      rw [hbX, lineOf, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (hs a))]
    have hr : Set.range (fun i => ℂ ∙ b i) = {lineOf (X (σ 0)), lineOf (X (σ 1)), lineOf (X (σ 2))} := by
      rw [← σ.surjective.range_comp]
      ext M; simp only [Set.mem_range, Function.comp, hl, Fin.exists_fin_succ, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      simp [eq_comm, or_assoc]
    rw [hr]
    simp only [setEq, inL, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hse
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := hse
    ext M; simp only [lineSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · rcases a4 with (h | h) | h <;> simp [h]
      · rcases a5 with (h | h) | h <;> simp [h]
      · rcases a6 with (h | h) | h <;> simp [h]
    · rintro (rfl | rfl | rfl)
      · rcases a1 with (h | h) | h <;> simp [h]
      · rcases a2 with (h | h) | h <;> simp [h]
      · rcases a3 with (h | h) | h <;> simp [h]
  · rintro ⟨T, hT, rfl⟩
    have h3 := List.all_eq_true.mp K3_eq T hT
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h3
    obtain ⟨⟨⟨hv, m1⟩, m2⟩, m3⟩ := h3
    refine ⟨![vecC T.1, vecC T.2.1, vecC T.2.2],
      (mb_iff_valid _ _ _ m1 m2 m3 _ (fun _ => 1) (fun _ => one_ne_zero) fun a => ?_).mpr hv, ?_⟩
    · fin_cases a <;> simp
    · ext M; simp only [lineSet, lineOf, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
        Fin.exists_fin_succ]
      simp [eq_comm, or_assoc]

theorem nmb_C3 : NMB (Cn 3) = 32 := by
  have hinj : Set.InjOn lineSet {T | T ∈ VL} := by
    intro T hT T' hT' h
    have h3 := List.all_eq_true.mp K3_eq T hT
    have h3' := List.all_eq_true.mp K3_eq T' hT'
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h3 h3'
    have mem : ∀ x ∈ ncodes, ∀ U ∈ VL, U.1 ∈ ncodes → U.2.1 ∈ ncodes → U.2.2 ∈ ncodes →
        lineOf x ∈ lineSet U → inL x U = true := by
      intro x hx U _ u1 u2 u3 hm
      simp only [lineSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      simp only [inL, Bool.or_eq_true, beq_iff_eq]
      rcases hm with e | e | e
      · exact Or.inl (Or.inl (lineOf_inj hx u1 e))
      · exact Or.inl (Or.inr (lineOf_inj hx u2 e))
      · exact Or.inr (lineOf_inj hx u3 e)
    have hs : setEq T.1 T.2.1 T.2.2 T' = true := by
      simp only [setEq, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact mem _ h3.1.1.2 T' hT' h3'.1.1.2 h3'.1.2 h3'.2 (h ▸ by simp [lineSet])
      · exact mem _ h3.1.2 T' hT' h3'.1.1.2 h3'.1.2 h3'.2 (h ▸ by simp [lineSet])
      · exact mem _ h3.2 T' hT' h3'.1.1.2 h3'.1.2 h3'.2 (h ▸ by simp [lineSet])
      · exact mem _ h3'.1.1.2 (T.1, T.2.1, T.2.2) hT h3.1.1.2 h3.1.2 h3.2 (h.symm ▸ by simp [lineSet])
      · exact mem _ h3'.1.2 (T.1, T.2.1, T.2.2) hT h3.1.1.2 h3.1.2 h3.2 (h.symm ▸ by simp [lineSet])
      · exact mem _ h3'.2 (T.1, T.2.1, T.2.2) hT h3.1.1.2 h3.1.2 h3.2 (h.symm ▸ by simp [lineSet])
    have h5 := List.all_eq_true.mp (List.all_eq_true.mp K5_eq T hT) T' hT'
    rw [hs] at h5; simpa using h5
  rw [NMB, mbl_eq, hinj.encard_image]
  have : {T | T ∈ VL} = (VL.toFinset : Set (Code × Code × Code)) := by ext; simp
  rw [this, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup K4, VL_length]; rfl
end C3

theorem prop_40b.proved : prop_40b.Claim := by
  refine ⟨C3.nmb_C3, ?_, by norm_num⟩
  have h : NMB (Cn 3) ≠ ⊤ := by rw [C3.nmb_C3]; exact ENat.coe_ne_top 32
  calc (32 : ℕ∞) = NMB (Cn 3) := C3.nmb_C3.symm
    _ ≤ Mn 3 := le_iSup₂_of_le (Cn 3) h le_rfl
end MBLean
