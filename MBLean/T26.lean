import MBLean.T25
/-! # Theorem 29, part 2: normalization of frames and polynomial charts for the embeddable algebras. -/
set_option linter.all false
namespace MBLean
open Matrix

/-- Transport of an `M`-ary operation along `G`: `μ' (u) = G μ(G⁻¹u₁, …, G⁻¹u_M)`. -/
noncomputable def gact {M : ℕ} (G : Matrix (Fin 2) (Fin 2) ℂ) (e : SCm 2 M) : SCm 2 M :=
  fun a k => ∑ r, G k r * ∑ b : Fin M → Fin 2, (∏ i, G⁻¹ (b i) (a i)) * e b r

theorem gact_mulm {M : ℕ} (G : Matrix (Fin 2) (Fin 2) ℂ) (e : SCm 2 M) (u : Fin M → Fin 2 → ℂ) :
    mulm (gact G e) u = G *ᵥ mulm e (fun i => G⁻¹ *ᵥ u i) := by
  funext k
  simp only [mulm_apply_eq, gact, Matrix.mulVec, dotProduct]
  have hL : ∀ a : Fin M → Fin 2, (∏ i, u i (a i)) * ∑ r, G k r * ∑ b : Fin M → Fin 2, (∏ i, G⁻¹ (b i) (a i)) * e b r
      = ∑ r, ∑ b : Fin M → Fin 2, G k r * ((∏ i, G⁻¹ (b i) (a i) * u i (a i)) * e b r) := by
    intro a
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  have hR : ∀ r, G k r * ∑ b : Fin M → Fin 2, (∏ i, ∑ j, G⁻¹ (b i) j * u i j) * e b r
      = ∑ b : Fin M → Fin 2, ∑ a : Fin M → Fin 2, G k r * ((∏ i, G⁻¹ (b i) (a i) * u i (a i)) * e b r) := by
    intro r
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]

theorem scm_ext {M : ℕ} {e e' : SCm 2 M} (h : ∀ u, mulm e u = mulm e' u) : e = e' := by
  funext a
  calc e a = mulm e (fun r => e2 (a r)) := (mulm_basis e a).symm
    _ = mulm e' (fun r => e2 (a r)) := h _
    _ = e' a := mulm_basis e' a

theorem gact_mul {M : ℕ} (G H : Matrix (Fin 2) (Fin 2) ℂ)
    (e : SCm 2 M) : gact (G * H) e = gact G (gact H e) := by
  apply scm_ext; intro u
  rw [gact_mulm, gact_mulm, gact_mulm, Matrix.mul_inv_rev]
  simp only [Matrix.mulVec_mulVec]

theorem gact_inv {M : ℕ} {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : IsUnit G.det) (e : SCm 2 M) :
    gact G (gact G⁻¹ e) = e := by
  apply scm_ext; intro u
  rw [gact_mulm, gact_mulm, Matrix.nonsing_inv_nonsing_inv _ hG, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  congr 1; funext i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

theorem mulm_smul_args {M : ℕ} (e : SCm 2 M) (t : ℂ) (u : Fin M → Fin 2 → ℂ) :
    mulm e (fun i => t • u i) = t ^ M • mulm e u := by
  funext k
  simp only [mulm_apply_eq, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

theorem gact_scalar {M : ℕ} {t : ℂ} (ht : t ≠ 0) (e : SCm 2 M) :
    gact (t • (1 : Matrix (Fin 2) (Fin 2) ℂ)) e = (t * t⁻¹ ^ M) • e := by
  apply scm_ext; intro u
  have hinv : (t • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = t⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul, Matrix.one_mul]
  rw [gact_mulm, hinv]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [mulm_smul_args]
  funext k
  simp only [mulm_apply_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Crit is transported along `G`. -/
theorem crit_gact {M : ℕ} {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : IsUnit G.det) {e : SCm 2 M}
    {φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)} {κ : (Fin M → Fin 3) → Fin 3} (h : Crit e φ κ) :
    Crit (gact G e) (fun l => (φ l).comp (Matrix.toLin' G⁻¹)) κ := by
  intro l
  obtain ⟨lam, hl⟩ := h l
  refine ⟨lam, fun u => ?_⟩
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply, gact_mulm, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec, hl]
  rfl

/-- Crit is invariant under rescaling the forms. -/
theorem crit_rescale {M : ℕ} {e : SCm 2 M} {φ ψ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)}
    {κ : (Fin M → Fin 3) → Fin 3} (s : Fin 3 → ℂ) (hs : ∀ l, s l ≠ 0) (hψ : ∀ l, φ l = s l • ψ l)
    (h : Crit e φ κ) : Crit e ψ κ := by
  intro l
  obtain ⟨lam, hl⟩ := h l
  refine ⟨fun i => (s l)⁻¹ * lam i * ∏ r, s (i r), fun u => ?_⟩
  have := hl u
  rw [hψ l] at this
  simp only [LinearMap.smul_apply, smul_eq_mul, tens] at this
  simp only [tens]
  have hs' := hs l
  have e1 : ψ l (mulm e u) = (s l)⁻¹ * ∑ i, if κ i = l then lam i * ∏ r, φ (i r) (u r) else 0 := by
    rw [← this]; field_simp
  rw [e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · simp only [hψ, LinearMap.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]; ring
  · simp

/-- The operations satisfying condition (14) for a fixed frame and labelling. -/
def LspaceM {M : ℕ} (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : (Fin M → Fin 3) → Fin 3) :
    Submodule ℂ (SCm 2 M) where
  carrier := {e | Crit e φ κ}
  zero_mem' l := ⟨0, fun u => by
    have : mulm (0 : SCm 2 M) u = 0 := by funext k; simp [mulm_apply_eq]
    simp [this]⟩
  add_mem' {d d'} hd hd' l := by
    obtain ⟨a, ha⟩ := hd l
    obtain ⟨b, hb⟩ := hd' l
    refine ⟨a + b, fun u => ?_⟩
    have : mulm (d + d') u = mulm d u + mulm d' u := by
      funext k; simp [mulm_apply_eq, mul_add, Finset.sum_add_distrib]
    rw [this, map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [Pi.add_apply] <;> ring
  smul_mem' t {d} hd l := by
    obtain ⟨a, ha⟩ := hd l
    refine ⟨t • a, fun u => ?_⟩
    have : mulm (t • d) u = t • mulm d u := by
      funext k; simp [mulm_apply_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, map_smul, ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [smul_eq_mul] <;> ring

/-- Binary operations as `SC 2`. -/
def toSC (e : SCm 2 2) : SC 2 := fun i j k => e ![i, j] k

theorem sum_fin2fun {α β : Type*} [Fintype α] [AddCommMonoid β] (g : (Fin 2 → α) → β) :
    ∑ a, g a = ∑ i, ∑ j, g ![i, j] := by
  rw [← (piFinTwoEquiv fun _ => α).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem mulm_toSC (e : SCm 2 2) (u : Fin 2 → Fin 2 → ℂ) : mulm e u = mul (toSC e) (u 0) (u 1) := by
  funext k
  rw [mulm_apply_eq, sum_fin2fun]
  simp [mul, toSC, Fin.prod_univ_two]

theorem crit_iff_critL (e : SCm 2 2) (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (κ : (Fin 2 → Fin 3) → Fin 3) :
    Crit e φ κ ↔ CritL (toSC e) φ (fun i j => κ ![i, j]) := by
  constructor
  · intro h l
    obtain ⟨lam, hl⟩ := h l
    refine ⟨fun i j => lam ![i, j], fun u v => ?_⟩
    have := hl ![u, v]
    rw [mulm_toSC, sum_fin2fun] at this
    simpa [tens, Fin.prod_univ_two] using this
  · intro h l
    obtain ⟨lam, hl⟩ := h l
    refine ⟨fun a => lam (a 0) (a 1), fun u => ?_⟩
    rw [mulm_toSC, hl, sum_fin2fun]
    simp [tens, Fin.prod_univ_two]

theorem finrank_LspaceM2 {M : ℕ} (hM : M = 2) (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ))
    (κ : (Fin M → Fin 3) → Fin 3) (hφ : FrameI φ ∨ FrameII φ ∨ FrameIII φ) :
    Module.finrank ℂ (LspaceM φ κ) ≤ 5 := by
  subst hM
  let κ' : Fin 3 → Fin 3 → Fin 3 := fun i j => κ ![i, j]
  have hb : Module.finrank ℂ (Lspace φ κ') ≤ 5 := by
    rcases hφ with h | h | h
    · exact (lem_28.proved φ κ').1 (Or.inl h)
    · exact (lem_28.proved φ κ').1 (Or.inr h)
    · exact ((lem_28.proved φ κ').2 h).trans (by norm_num)
  let T : SCm 2 2 →ₗ[ℂ] SC 2 :=
    { toFun := toSC, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hT : Function.Injective T := by
    intro e e' h
    funext a k
    have := congrFun (congrFun (congrFun h (a 0)) (a 1)) k
    change toSC e (a 0) (a 1) k = toSC e' (a 0) (a 1) k at this
    have ha : ![a 0, a 1] = a := by funext i; fin_cases i <;> rfl
    simpa [toSC, ha] using this
  have hmap : (LspaceM φ κ).map T ≤ Lspace φ κ' := by
    rintro _ ⟨e, he, rfl⟩
    exact (crit_iff_critL e φ κ).mp he
  calc Module.finrank ℂ (LspaceM φ κ) = Module.finrank ℂ ((LspaceM φ κ).map T) :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective T hT _))
    _ ≤ Module.finrank ℂ (Lspace φ κ') := Submodule.finrank_mono hmap
    _ ≤ 5 := hb

theorem finrank_SCm (M : ℕ) : Module.finrank ℂ (SCm 2 M) = 2 ^ (M + 1) := by
  simp [SCm, Module.finrank_pi_fintype, pow_succ]

/-- A subspace of dimension `≤ n` is spanned by some `n` vectors. -/
theorem span_of_finrank_le {V : Type*} [AddCommGroup V] [Module ℂ V] (L : Submodule ℂ V) (n : ℕ) :
    ∃ w : Fin n → V, Module.finrank ℂ L ≤ n → FiniteDimensional ℂ L →
      ∀ v ∈ L, ∃ t : Fin n → ℂ, v = ∑ j, t j • w j := by
  by_cases hfd : FiniteDimensional ℂ L
  · by_cases hn : Module.finrank ℂ L ≤ n
    · let b := Module.finBasis ℂ L
      refine ⟨fun j => if h : (j : ℕ) < Module.finrank ℂ L then (b ⟨j, h⟩ : V) else 0, fun _ _ v hv => ?_⟩
      refine ⟨fun j => if h : (j : ℕ) < Module.finrank ℂ L then b.repr ⟨v, hv⟩ ⟨j, h⟩ else 0, ?_⟩
      have hv' : (⟨v, hv⟩ : L) = ∑ i, b.repr ⟨v, hv⟩ i • b i := (b.sum_repr _).symm
      have hv'' : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : V) := by
        have h1 := congrArg Subtype.val hv'
        rw [Submodule.coe_sum] at h1
        simpa only [Submodule.coe_smul] using h1
      refine hv''.trans ?_
      refine Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _ ?_ ?_
      · intro j hj
        have : ¬ (j : ℕ) < Module.finrank ℂ L := fun h => hj ⟨⟨j, h⟩, rfl⟩
        simp [this]
      · intro i
        simp
    · exact ⟨0, fun h => absurd h hn⟩
  · exact ⟨0, fun _ h => absurd h hfd⟩

abbrev X0 : Module.Dual ℂ (Fin 2 → ℂ) := LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
abbrev X1 : Module.Dual ℂ (Fin 2 → ℂ) := LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1

def optF : Fin 4 → Module.Dual ℂ (Fin 2 → ℂ) := ![X0 + X1, X0, X1, 0]

/-- The standard frames: `x*` at position `p`, `y*` at `q`, and `x*+y*`, `x*`, `y*` or `0` at the
third position. -/
def stdF (f : Fin 3 × Fin 3 × Fin 4) : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ) :=
  fun l => if l = f.1 then X0 else if l = f.2.1 then X1 else optF f.2.2

theorem third (p q : Fin 3) (h : p ≠ q) : ∃ r, r ≠ p ∧ r ≠ q ∧ ∀ l, l = p ∨ l = q ∨ l = r := by
  revert p q; decide

theorem stdF_p (p q : Fin 3) (o : Fin 4) : stdF (p, q, o) p = X0 := by simp [stdF]
theorem stdF_q {p q : Fin 3} (o : Fin 4) (h : p ≠ q) : stdF (p, q, o) q = X1 := by
  simp [stdF, Ne.symm h]
theorem stdF_r {p q r : Fin 3} (o : Fin 4) (hp : r ≠ p) (hq : r ≠ q) : stdF (p, q, o) r = optF o := by
  simp [stdF, hp, hq]

theorem det2f_swap (f g : Module.Dual ℂ (Fin 2 → ℂ)) : det2f g f = - det2f f g := by
  simp only [det2f]; ring

theorem li_pair {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : det2f f g ≠ 0) :
    LinearIndependent ℂ ![f, g] ∧ LinearIndependent ℂ ![g, f] :=
  ⟨li_of_det2f h, li_of_det2f (by rw [det2f_swap]; exact neg_ne_zero.mpr h)⟩

theorem not_li_self (f : Module.Dual ℂ (Fin 2 → ℂ)) : ¬ LinearIndependent ℂ ![f, f] := by
  intro h
  rw [LinearIndependent.pair_iff] at h
  have := h 1 (-1) (by simp)
  simp at this

theorem X0_ne : X0 ≠ 0 := fun h => by
  have := LinearMap.congr_fun h (e2 0); simp [e2] at this
theorem X1_ne : X1 ≠ 0 := fun h => by
  have := LinearMap.congr_fun h (e2 1); simp [e2] at this

theorem stdF_types (f : Fin 3 × Fin 3 × Fin 4) (hf : f.1 ≠ f.2.1) :
    FrameI (stdF f) ∨ FrameII (stdF f) ∨ FrameIII (stdF f) := by
  obtain ⟨p, q, o⟩ := f
  simp only at hf
  obtain ⟨r, hrp, hrq, hall⟩ := third p q hf
  have Fp := stdF_p p q o
  have Fq := stdF_q o hf
  have Fr := stdF_r o hrp hrq
  have d01 : det2f X0 X1 ≠ 0 := by simp [det2f, e2]
  have d02 : det2f X0 (X0 + X1) ≠ 0 := by simp [det2f, e2]
  have d12 : det2f X1 (X0 + X1) ≠ 0 := by simp [det2f, e2]
  fin_cases o
  · left
    intro i j hij
    rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (simp only [Fp, Fq, Fr, optF]; try simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
         first
         | exact (li_pair d01).1 | exact (li_pair d01).2
         | exact (li_pair d02).1 | exact (li_pair d02).2
         | exact (li_pair d12).1 | exact (li_pair d12).2)
  · right; left
    refine ⟨p, r, q, hrp.symm, hrq, hf, ?_, ?_, ?_, ?_⟩
    · rw [Fp]; exact X0_ne
    · rw [Fr]; simpa [optF] using X0_ne
    · rw [Fp, Fr]; simpa [optF] using not_li_self X0
    · rw [Fp, Fq]; exact (li_pair d01).1
  · right; left
    refine ⟨q, r, p, hrq.symm, hrp, Ne.symm hf, ?_, ?_, ?_, ?_⟩
    · rw [Fq]; exact X1_ne
    · rw [Fr]; simpa [optF] using X1_ne
    · rw [Fq, Fr]; simpa [optF] using not_li_self X1
    · rw [Fq, Fp]; exact (li_pair d01).2
  · right; right
    refine ⟨p, q, r, hf, Ne.symm hrq, Ne.symm hrp, ?_, ?_⟩
    · rw [Fr]; simp [optF]
    · rw [Fp, Fq]; exact (li_pair d01).1

noncomputable def Hmat (f g : Module.Dual ℂ (Fin 2 → ℂ)) (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![α * f (e2 0), α * f (e2 1); β * g (e2 0), β * g (e2 1)]

theorem Hmat_X0 (f g : Module.Dual ℂ (Fin 2 → ℂ)) (α β : ℂ) :
    X0.comp (Matrix.toLin' (Hmat f g α β)) = α • f := by
  apply dual_ext <;> simp [Hmat, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem Hmat_X1 (f g : Module.Dual ℂ (Fin 2 → ℂ)) (α β : ℂ) :
    X1.comp (Matrix.toLin' (Hmat f g α β)) = β • g := by
  apply dual_ext <;> simp [Hmat, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem Hmat_det (f g : Module.Dual ℂ (Fin 2 → ℂ)) (α β : ℂ) :
    (Hmat f g α β).det = α * β * det2f f g := by
  simp [Hmat, Matrix.det_fin_two, det2f]; ring

/-- Every spanning frame is a rescaled transport of a standard frame. -/
theorem frame_norm (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (hspan : Submodule.span ℂ (Set.range φ) = ⊤) :
    ∃ f : Fin 3 × Fin 3 × Fin 4, f.1 ≠ f.2.1 ∧ ∃ H : Matrix (Fin 2) (Fin 2) ℂ, IsUnit H.det ∧
      ∃ sc : Fin 3 → ℂ, (∀ l, sc l ≠ 0) ∧ ∀ l, φ l = sc l • (stdF f l).comp (Matrix.toLin' H) := by
  obtain ⟨p, q, hd⟩ := (span_iff_det φ).mp hspan
  have hpq : p ≠ q := by rintro rfl; apply hd; simp only [det2f]; ring
  obtain ⟨r, hrp, hrq, hall⟩ := third p q hpq
  obtain ⟨a, b, hr⟩ := span2 (li_of_det2f hd) (φ r)
  have key : ∀ (o : Fin 4) (α β : ℂ) (sc : Fin 3 → ℂ), α ≠ 0 → β ≠ 0 → (∀ l, sc l ≠ 0) →
      φ p = sc p • (α • φ p) → φ q = sc q • (β • φ q) →
      φ r = sc r • (optF o).comp (Matrix.toLin' (Hmat (φ p) (φ q) α β)) →
      ∃ f : Fin 3 × Fin 3 × Fin 4, f.1 ≠ f.2.1 ∧ ∃ H : Matrix (Fin 2) (Fin 2) ℂ, IsUnit H.det ∧
        ∃ sc : Fin 3 → ℂ, (∀ l, sc l ≠ 0) ∧ ∀ l, φ l = sc l • (stdF f l).comp (Matrix.toLin' H) := by
    intro o α β sc hα hβ hsc h1 h2 h3
    refine ⟨(p, q, o), hpq, Hmat (φ p) (φ q) α β, ?_, sc, hsc, fun l => ?_⟩
    · rw [Hmat_det]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hα hβ) hd)
    · rcases hall l with rfl | rfl | rfl
      · rw [stdF_p, Hmat_X0]; exact h1
      · rw [stdF_q o hpq, Hmat_X1]; exact h2
      · rw [stdF_r o hrp hrq]; exact h3
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · refine key 3 1 1 (fun _ => 1) one_ne_zero one_ne_zero (fun _ => one_ne_zero) ?_ ?_ ?_
    · simp
    · simp
    · simp [optF, hr, ha, hb]
  · refine key 2 1 1 (fun l => if l = r then b else 1) one_ne_zero one_ne_zero
      (fun l => by split_ifs <;> simp [hb]) ?_ ?_ ?_
    · simp [hrp.symm]
    · simp [hrq.symm]
    · rw [show optF 2 = X1 from rfl, Hmat_X1, hr, ha]; simp
  · refine key 1 1 1 (fun l => if l = r then a else 1) one_ne_zero one_ne_zero
      (fun l => by split_ifs <;> simp [ha]) ?_ ?_ ?_
    · simp [hrp.symm]
    · simp [hrq.symm]
    · rw [show optF 1 = X0 from rfl, Hmat_X0, hr, hb]; simp
  · refine key 0 a b (fun l => if l = p then a⁻¹ else if l = q then b⁻¹ else 1) ha hb
      (fun l => by split_ifs <;> simp [ha, hb]) ?_ ?_ ?_
    · simp [smul_smul, inv_mul_cancel₀ ha]
    · simp [Ne.symm hpq, smul_smul, inv_mul_cancel₀ hb]
    · rw [show optF 0 = X0 + X1 from rfl, LinearMap.add_comp, Hmat_X0, Hmat_X1, hr]
      simp [hrp, hrq]

/-- Normalized representatives of `GL₂` modulo scalars. -/
def GnR {R : Type*} [CommRing R] (β : Bool) (g : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  if β then !![1, g 0; g 1, g 2] else !![0, 1; g 0, g 1]

theorem GnR_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (β : Bool) (g : Fin 3 → R) :
    (GnR β g).map φ = GnR β (fun i => φ (g i)) := by
  cases β <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [GnR]

theorem gl_norm (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : IsUnit G.det) :
    ∃ β g, ∃ t : ℂ, t ≠ 0 ∧ G = GnR β g * (t • 1) := by
  by_cases h0 : G 0 0 = 0
  · have h1 : G 0 1 ≠ 0 := by
      intro h1; rw [Matrix.det_fin_two, h0, h1] at hG; simp at hG
    refine ⟨false, ![G 1 0 / G 0 1, G 1 1 / G 0 1, 0], G 0 1, h1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [GnR, h0] <;> field_simp
  · refine ⟨true, ![G 0 1 / G 0 0, G 1 0 / G 0 0, G 1 1 / G 0 0], G 0 0, h0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [GnR] <;> field_simp

def gnum {R : Type*} [CommRing R] {M : ℕ} (G : Matrix (Fin 2) (Fin 2) R)
    (v : (Fin M → Fin 2) → Fin 2 → R) (a : Fin M → Fin 2) (k : Fin 2) : R :=
  ∑ r, G k r * ∑ b : Fin M → Fin 2, (∏ i, G.adjugate (b i) (a i)) * v b r

theorem gnum_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {M : ℕ}
    (G : Matrix (Fin 2) (Fin 2) R) (v : (Fin M → Fin 2) → Fin 2 → R) (a : Fin M → Fin 2) (k : Fin 2) :
    φ (gnum G v a k) = gnum (G.map φ) (fun b r => φ (v b r)) a k := by
  have hadj : ∀ i j, φ (G.adjugate i j) = (G.map φ).adjugate i j := fun i j => by
    have := congrFun (congrFun (RingHom.map_adjugate φ G) i) j
    simpa [RingHom.mapMatrix_apply] using this
  simp [gnum, map_sum, map_mul, map_prod, hadj]

theorem gact_eq_gnum {M : ℕ} {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.det ≠ 0) (v : SCm 2 M)
    (a : Fin M → Fin 2) (k : Fin 2) : gact G v a k = gnum G v a k / G.det ^ M := by
  have hinv : G⁻¹ = G.det⁻¹ • G.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [gact, gnum, hinv, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have hd : G.det⁻¹ ^ M * G.det ^ M = 1 := by rw [← mul_pow, inv_mul_cancel₀ hG, one_pow]
  rw [eq_div_iff (pow_ne_zero _ hG)]
  linear_combination (∏ x, G.adjugate (b x) (a x)) * v b r * hd

theorem det_map_eval {σ : Type*} (p : σ → ℂ) (G : Matrix (Fin 2) (Fin 2) (MvPolynomial σ ℂ)) :
    MvPolynomial.eval p G.det = (G.map (MvPolynomial.eval p)).det := by
  rw [RingHom.map_det]; rfl

section charts
open MvPolynomial
variable {K : ℕ} (m : Fin K → ℕ)

def ell (s : Fin K) : ℕ := if m s = 2 then 5 else 2 ^ (m s + 1)
abbrev Par := Fin 3 ⊕ (Σ s : Fin K, Fin (ell m s))
abbrev Chart := Bool × (Fin 3 × Fin 3 × Fin 4) × (∀ s, (Fin (m s) → Fin 3) → Fin 3)

noncomputable def wfam {M : ℕ} (f : Fin 3 × Fin 3 × Fin 4) (κ : (Fin M → Fin 3) → Fin 3) (n : ℕ) :
    Fin n → SCm 2 M :=
  Classical.choose (span_of_finrank_le (LspaceM (stdF f) κ) n)

theorem wfam_spec {M : ℕ} (f : Fin 3 × Fin 3 × Fin 4) (κ : (Fin M → Fin 3) → Fin 3) (n : ℕ)
    (h : Module.finrank ℂ (LspaceM (stdF f) κ) ≤ n) :
    ∀ v ∈ LspaceM (stdF f) κ, ∃ t : Fin n → ℂ, v = ∑ j, t j • wfam f κ n j :=
  Classical.choose_spec (span_of_finrank_le (LspaceM (stdF f) κ) n) h inferInstance

theorem finrank_ell (f : Fin 3 × Fin 3 × Fin 4) (hf : f.1 ≠ f.2.1) (s : Fin K)
    (κ : (Fin (m s) → Fin 3) → Fin 3) : Module.finrank ℂ (LspaceM (stdF f) κ) ≤ ell m s := by
  unfold ell; split_ifs with h
  · exact finrank_LspaceM2 h _ κ (stdF_types f hf)
  · exact (Submodule.finrank_le _).trans (finrank_SCm _).le

noncomputable def gP : Fin 3 → MvPolynomial (Par m) ℂ := fun i => X (Sum.inl i)
noncomputable def vP (j : Chart m) (s : Fin K) : (Fin (m s) → Fin 2) → Fin 2 → MvPolynomial (Par m) ℂ :=
  fun b r => ∑ l : Fin (ell m s), X (Sum.inr ⟨s, l⟩) * C (wfam j.2.1 (j.2.2 s) (ell m s) l b r)
def Mtot : ℕ := ∑ s, m s
noncomputable def Den (j : Chart m) : MvPolynomial (Par m) ℂ := (GnR j.1 (gP m)).det ^ Mtot m
noncomputable def Num (j : Chart m) (i : ιc m) : MvPolynomial (Par m) ℂ :=
  gnum (GnR j.1 (gP m)) (vP m j i.1) i.2.1 i.2.2 * (GnR j.1 (gP m)).det ^ (Mtot m - m i.1)

theorem emb3_charts (hm : ∀ s, 2 ≤ m s) : ∀ x ∈ Emb3 m, ∃ (j : Chart m) (p : Par m → ℂ),
    eval p (Den m j) ≠ 0 ∧ x = fun i => eval p (Num m j i) / eval p (Den m j) := by
  rintro _ ⟨c, rfl, hemb⟩
  obtain ⟨φ, hspan, κ, hcrit⟩ := (lem_20.proved 2 3 K m hm c).mp hemb
  obtain ⟨f, hf, H, hH, sc, hsc, hφ⟩ := frame_norm φ hspan
  have hL : ∀ s, gact H (c s) ∈ LspaceM (stdF f) (κ s) := by
    intro s
    refine crit_rescale sc hsc (fun l => ?_) (crit_gact hH (hcrit s))
    rw [hφ l, LinearMap.smul_comp, LinearMap.comp_assoc, ← Matrix.toLin'_mul,
      Matrix.mul_nonsing_inv _ hH, Matrix.toLin'_one, LinearMap.comp_id]
  have hGu : IsUnit (H⁻¹).det := Matrix.isUnit_nonsing_inv_det H hH
  obtain ⟨β, g, t, ht, hG⟩ := gl_norm H⁻¹ hGu
  have hdet : (GnR β g).det ≠ 0 := by
    intro h0
    have := hGu.ne_zero
    rw [hG, Matrix.det_mul, h0, zero_mul] at this
    exact this rfl
  have hrep : ∀ s, ∃ ts : Fin (ell m s) → ℂ,
      c s = gact (GnR β g) (∑ l, ts l • wfam f (κ s) (ell m s) l) := by
    intro s
    have hv : (t * t⁻¹ ^ m s) • gact H (c s) ∈ LspaceM (stdF f) (κ s) := Submodule.smul_mem _ _ (hL s)
    obtain ⟨ts, hts⟩ := wfam_spec f (κ s) (ell m s) (finrank_ell m f hf s (κ s)) _ hv
    refine ⟨ts, ?_⟩
    rw [← hts, ← gact_scalar ht, ← gact_mul, ← hG]
    have := gact_inv (M := m s) hGu (c s)
    rw [Matrix.nonsing_inv_nonsing_inv _ hH] at this
    exact this.symm
  choose ts hts using hrep
  let p : Par m → ℂ := Sum.elim g (fun q => ts q.1 q.2)
  have hGP : (GnR β (gP m)).map (eval p) = GnR β g := by
    rw [GnR_map]; congr 1; funext i; simp [gP, p]
  have hv : ∀ s b r, eval p (vP m (β, f, κ) s b r) = (∑ l, ts s l • wfam f (κ s) (ell m s) l) b r := by
    intro s b r
    simp [vP, p, Finset.sum_apply, mul_comm]
  have hden : eval p (Den m (β, f, κ)) = (GnR β g).det ^ Mtot m := by
    simp only [Den, map_pow, det_map_eval, hGP]
  refine ⟨(β, f, κ), p, by rw [hden]; exact pow_ne_zero _ hdet, ?_⟩
  funext ⟨s, a, k⟩
  rw [hden]
  simp only [Num, map_mul, map_pow, det_map_eval, gnum_map, hGP, hv]
  show c s a k = _
  rw [hts s, gact_eq_gnum hdet]
  have hle : m s ≤ Mtot m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  have hpow : (GnR β g).det ^ Mtot m = (GnR β g).det ^ m s * (GnR β g).det ^ (Mtot m - m s) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ hdet)]
end charts
end MBLean
