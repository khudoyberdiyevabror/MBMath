import MBLean.Defs

/-! General lemmas about the definitions (no results of the paper here). -/

namespace MBLean
open Finset

theorem mul2_apply (c : SC 2) (x y : Fin 2 → ℂ) (k : Fin 2) :
    mul c x y k = x 0 * y 0 * c 0 0 k + x 0 * y 1 * c 0 1 k
      + (x 1 * y 0 * c 1 0 k + x 1 * y 1 * c 1 1 k) := by
  simp [mul, Fin.sum_univ_two]

theorem mul3_apply (c : SC 3) (x y : Fin 3 → ℂ) (k : Fin 3) :
    mul c x y k = ∑ i : Fin 3, ∑ j : Fin 3, x i * y j * c i j k := rfl

theorem mul_add_left {n} (c : SC n) (x x' y : Fin n → ℂ) :
    mul c (x + x') y = mul c x y + mul c x' y := by
  funext k; simp [mul, add_mul, Finset.sum_add_distrib]

theorem mul_add_right {n} (c : SC n) (x y y' : Fin n → ℂ) :
    mul c x (y + y') = mul c x y + mul c x y' := by
  funext k; simp [mul, mul_add, add_mul, Finset.sum_add_distrib]

theorem mul_smul_left {n} (c : SC n) (t : ℂ) (x y : Fin n → ℂ) :
    mul c (t • x) y = t • mul c x y := by
  funext k; simp [mul, Finset.mul_sum, mul_assoc]

theorem mul_smul_right {n} (c : SC n) (t : ℂ) (x y : Fin n → ℂ) :
    mul c x (t • y) = t • mul c x y := by
  funext k; simp only [mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem mul_single {n} (c : SC n) (i j : Fin n) :
    mul c (Pi.single i 1) (Pi.single j 1) = fun k => c i j k := by
  funext k
  simp [mul, Pi.single_apply]

theorem Iso.symm {n} {c d : SC n} (h : Iso c d) : Iso d c := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun x y => ?_⟩
  apply φ.injective
  rw [hφ]; simp

theorem Iso.trans {n} {c d e : SC n} (h : Iso c d) (h' : Iso d e) : Iso c e := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.trans ψ, fun x y => by simp [hφ, hψ]⟩

theorem Iso.refl {n} (c : SC n) : Iso c c := ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩

/-- Having a multiplicative basis is invariant under isomorphism. -/
theorem HasMultBasis.of_iso {n} {c d : SC n} (h : Iso c d) (hc : HasMultBasis c) :
    HasMultBasis d := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨b, hli, hb⟩ := hc
  refine ⟨fun i => φ (b i), hli.map' φ.toLinearMap (LinearEquiv.ker φ), fun i j => ?_⟩
  obtain ⟨k, t, h⟩ := hb i j
  exact ⟨k, t, by simp [← hφ, h]⟩

/-- The standard basis of a table `tabT` is multiplicative. -/
theorem tabT_std {n} (K : Fin n → Fin n → Fin n) (L : Fin n → Fin n → ℂ) :
    IsMultBasis (tabT K L) (stdB n) := by
  have hs : stdB n = ⇑(Pi.basisFun ℂ (Fin n)) := by funext i; simp [stdB]
  refine ⟨hs ▸ (Pi.basisFun ℂ (Fin n)).linearIndependent, fun i j => ⟨K i j, L i j, ?_⟩⟩
  rw [stdB, stdB, mul_single]
  funext k
  simp [tabT, stdB, Pi.single_apply]

/-- In dimension two, a linearly independent pair has non-zero determinant. -/
theorem det_ne_zero_of_li {b : Fin 2 → Fin 2 → ℂ} (h : LinearIndependent ℂ b) :
    b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0 := by
  have hb : b = ![b 0, b 1] := by funext i; fin_cases i <;> rfl
  rw [hb, LinearIndependent.pair_iff] at h
  intro hd
  by_cases h1 : b 1 1 = 0 ∧ b 0 1 = 0
  · by_cases h2 : b 1 0 = 0 ∧ b 0 0 = 0
    · have := h 1 0 (by funext k; fin_cases k <;> simp [h1.2, h2.2])
      exact one_ne_zero this.1
    · have := h (b 1 0) (-b 0 0) (by
        funext k; fin_cases k <;> simp [h1.1, h1.2] <;> ring)
      apply h2; constructor
      · exact this.1
      · simpa using this.2
  · have := h (b 1 1) (-b 0 1) (by
      funext k; fin_cases k <;> simp <;> first | linear_combination hd | linear_combination -hd | ring1)
    apply h1; constructor
    · exact this.1
    · simpa using this.2

/-- A product proportional to a basis vector: the determinant with that vector vanishes. -/
theorem det_zero_of_prop {w u : Fin 2 → ℂ} {t : ℂ} (h : w = t • u) :
    w 0 * u 1 - w 1 * u 0 = 0 := by
  subst h; simp; ring

end MBLean
