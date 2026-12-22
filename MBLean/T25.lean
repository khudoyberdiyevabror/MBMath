import MBLean.T24
/-! # Theorem 29, part 1: the embeddable algebras form a constructible set. -/
set_option linter.all false
namespace MBLean
open MvPolynomial

/-- `φ v = ∑_b v_b φ(e_b)`. -/
theorem dual_sum (f : Module.Dual ℂ (Fin 2 → ℂ)) (v : Fin 2 → ℂ) : f v = ∑ b, v b * f (e2 b) := by
  rw [dual_eval f v, Fin.sum_univ_two]

def det2f (f g : Module.Dual ℂ (Fin 2 → ℂ)) : ℂ := f (e2 0) * g (e2 1) - f (e2 1) * g (e2 0)

theorem li_of_det2f {f g : Module.Dual ℂ (Fin 2 → ℂ)} (h : det2f f g ≠ 0) : LinearIndependent ℂ ![f, g] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := LinearMap.congr_fun hst (e2 0)
  have h1 := LinearMap.congr_fun hst (e2 1)
  simp at h0 h1
  have hs : s * det2f f g = 0 := by simp only [det2f]; linear_combination g (e2 1) * h0 - g (e2 0) * h1
  have ht : t * det2f f g = 0 := by simp only [det2f]; linear_combination f (e2 0) * h1 - f (e2 1) * h0
  exact ⟨(mul_eq_zero.mp hs).resolve_right h, (mul_eq_zero.mp ht).resolve_right h⟩

theorem span_iff_det (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) :
    Submodule.span ℂ (Set.range φ) = ⊤ ↔ ∃ p q, det2f (φ p) (φ q) ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    -- a common kernel vector
    obtain ⟨v, hv0, hv⟩ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ l, φ l v = 0 := by
      by_cases hz : ∃ l, φ l ≠ 0
      · obtain ⟨l, hl⟩ := hz
        refine ⟨![-(φ l (e2 1)), φ l (e2 0)], ?_, fun l' => ?_⟩
        · intro h0
          apply hl
          apply dual_ext
          · have := congrFun h0 1; simpa using this
          · have := congrFun h0 0; simpa using this
        · rw [dual_eval]
          have := hc l l'
          simp only [det2f] at this
          simp; linear_combination this
      · push Not at hz
        exact ⟨e2 0, by simp [e2], fun l => by rw [hz l]; rfl⟩
    have hall : ∀ g ∈ Submodule.span ℂ (Set.range φ), g v = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hv l
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    rw [h] at hall
    apply hv0
    funext i
    have := hall (LinearMap.proj i) Submodule.mem_top
    simpa using this
  · rintro ⟨p, q, hpq⟩
    rw [eq_top_iff]
    intro r _
    obtain ⟨a, b, rfl⟩ := span2 (li_of_det2f hpq) r
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))

theorem mulm_basis {M : ℕ} (e : SCm 2 M) (a : Fin M → Fin 2) : mulm e (fun r => e2 (a r)) = e a := by
  funext k
  rw [mulm_apply_eq]
  rw [Finset.sum_eq_single a]
  · simp [e2]
  · intro b _ hb
    obtain ⟨r, hr⟩ : ∃ r, b r ≠ a r := by
      by_contra h; push Not at h; exact hb (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [e2, Pi.single_apply, hr]), zero_mul]
  · simp

theorem crit_iff_basis {M : ℕ} (e : SCm 2 M) (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ))
    (κ : (Fin M → Fin 3) → Fin 3) :
    Crit e φ κ ↔ ∀ l, ∃ lam : (Fin M → Fin 3) → ℂ, ∀ a : Fin M → Fin 2,
      φ l (e a) = ∑ i, if κ i = l then lam i * ∏ r, φ (i r) (e2 (a r)) else 0 := by
  constructor
  · intro h l
    obtain ⟨lam, hl⟩ := h l
    refine ⟨lam, fun a => ?_⟩
    have := hl (fun r => e2 (a r))
    rwa [mulm_basis] at this
  · intro h l
    obtain ⟨lam, hl⟩ := h l
    refine ⟨lam, fun u => ?_⟩
    have hu : u = fun r => ∑ j, u r j • e2 j := by
      funext r k; simp [e2, Pi.single_apply]
    have hm : mulm e u = ∑ a : Fin M → Fin 2, (∏ r, u r (a r)) • e a := by
      conv_lhs => rw [hu]
      rw [mulm_expand]
      simp only [mulm_basis]
    have h1 : φ l (mulm e u) = ∑ a : Fin M → Fin 2, ∑ i, if κ i = l then
        lam i * ((∏ r, u r (a r)) * ∏ r, φ (i r) (e2 (a r))) else 0 := by
      rw [hm, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have h2 : ∀ i : Fin M → Fin 3, tens φ i u =
        ∑ a : Fin M → Fin 2, (∏ r, u r (a r)) * ∏ r, φ (i r) (e2 (a r)) := by
      intro i
      simp only [tens]
      rw [Finset.prod_congr rfl (fun r _ => dual_sum (φ (i r)) (u r))]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2]
    split_ifs
    · rw [Finset.mul_sum]
    · simp

abbrev ιc {K : ℕ} (m : Fin K → ℕ) := Σ s : Fin K, (Fin (m s) → Fin 2) × Fin 2
abbrev κv {K : ℕ} (m : Fin K → ℕ) := (Fin 3 × Fin 2) ⊕ (Σ s : Fin K, Fin 3 × (Fin (m s) → Fin 3))

noncomputable def Epol {K : ℕ} (m : Fin K → ℕ) (κ : ∀ s, (Fin (m s) → Fin 3) → Fin 3)
    (q : Σ s : Fin K, Fin 3 × (Fin (m s) → Fin 2)) : MvPolynomial (ιc m ⊕ κv m) ℂ :=
  ∑ k, X (Sum.inl ⟨q.1, (q.2.2, k)⟩) * X (Sum.inr (Sum.inl (q.2.1, k))) -
  ∑ i, if κ q.1 i = q.2.1 then
    X (Sum.inr (Sum.inr ⟨q.1, (q.2.1, i)⟩)) * ∏ r, X (Sum.inr (Sum.inl (i r, q.2.2 r))) else 0

noncomputable def dpol {K : ℕ} (m : Fin K → ℕ) (pq : Fin 3 × Fin 3) : MvPolynomial (ιc m ⊕ κv m) ℂ :=
  X (Sum.inr (Sum.inl (pq.1, 0))) * X (Sum.inr (Sum.inl (pq.2, 1))) -
    X (Sum.inr (Sum.inl (pq.1, 1))) * X (Sum.inr (Sum.inl (pq.2, 0)))

def Zk {K : ℕ} (m : Fin K → ℕ) (κ : ∀ s, (Fin (m s) → Fin 3) → Fin 3) : Set (ιc m ⊕ κv m → ℂ) :=
  {z | ∀ e ∈ Set.range (Epol m κ), eval z e = 0} ∩
    ⋃ pq : Fin 3 × Fin 3, {z | ∀ e ∈ ({dpol m pq} : Set (MvPolynomial (ιc m ⊕ κv m) ℂ)), eval z e = 0}ᶜ

theorem Zk_constr {K : ℕ} (m : Fin K → ℕ) (κ : ∀ s, (Fin (m s) → Fin 3) → Fin 3) : IsConstr (Zk m κ) :=
  (IsConstr.closed _).inter (IsConstr.iUnion _ fun pq => (IsConstr.closed _).compl)

def dualOf (w : Fin 2 → ℂ) : Module.Dual ℂ (Fin 2 → ℂ) :=
  w 0 • LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 + w 1 • LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1

theorem dualOf_e2 (w : Fin 2 → ℂ) (a : Fin 2) : dualOf w (e2 a) = w a := by
  fin_cases a <;> simp [dualOf, e2]

theorem emb3_eq {K : ℕ} (m : Fin K → ℕ) (hm : ∀ s, 2 ≤ m s) :
    Emb3 m = ⋃ κ : (∀ s, (Fin (m s) → Fin 3) → Fin 3), {x | ∃ y, Sum.elim x y ∈ Zk m κ} := by
  ext x
  simp only [Emb3, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨c, rfl, hemb⟩
    obtain ⟨φ, hspan, κ, hcrit⟩ := (lem_20.proved 2 3 K m hm c).mp hemb
    choose lam hlam using fun s l => (crit_iff_basis (c s) φ (κ s)).mp (hcrit s) l
    obtain ⟨p, q, hpq⟩ := (span_iff_det φ).mp hspan
    refine ⟨κ, Sum.elim (fun la => φ la.1 (e2 la.2)) (fun q => lam q.1 q.2.1 q.2.2), ?_, ?_⟩
    · rintro _ ⟨⟨s, l, a⟩, rfl⟩
      simp only [Epol, map_sub, map_sum, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, map_prod]
      rw [sub_eq_zero]
      simp only [ptT]
      have := hlam s l a
      rw [dual_sum] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [map_prod]
    · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_singleton_iff,
        forall_eq]
      exact ⟨(p, q), by simpa [dpol, det2f] using hpq⟩
  · rintro ⟨κ, y, hz, hd⟩
    let c : SCT 2 K m := fun s a k => x ⟨s, (a, k)⟩
    let φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ) := fun l => dualOf fun a => y (Sum.inl (l, a))
    refine ⟨c, rfl, (lem_20.proved 2 3 K m hm c).mpr ⟨φ, ?_, κ, fun s => ?_⟩⟩
    · rw [span_iff_det]
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_singleton_iff,
        forall_eq] at hd
      obtain ⟨⟨p, q⟩, hpq⟩ := hd
      exact ⟨p, q, by simpa [dpol, det2f, φ, dualOf_e2] using hpq⟩
    · rw [crit_iff_basis]
      intro l
      refine ⟨fun i => y (Sum.inr ⟨s, (l, i)⟩), fun a => ?_⟩
      have := hz _ ⟨⟨s, l, a⟩, rfl⟩
      simp only [Epol, map_sub, map_sum, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, map_prod,
        sub_eq_zero] at this
      rw [dual_sum]
      simp only [φ, dualOf_e2]
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [map_prod]

theorem emb3_constr {K : ℕ} (m : Fin K → ℕ) (hm : ∀ s, 2 ≤ m s) : IsConstr (Emb3 m) := by
  rw [emb3_eq m hm]
  exact IsConstr.iUnion _ fun κ => proj_constr (Zk_constr m κ)
end MBLean
