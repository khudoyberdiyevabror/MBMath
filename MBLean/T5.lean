import MBLean.T4
/-! Lemma 22. -/
set_option linter.all false
namespace MBLean
open Function

abbrev Fn (m : ℕ) := (Fin m → Fin 2 → ℂ) → ℂ

/-- The span of the tensors `tens φ i`, `i ∈ T`, as functions. -/
def Wsp {m : ℕ} (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (T : Finset (Fin m → Fin 3)) :
    Submodule ℂ (Fn m) :=
  Submodule.span ℂ (Set.range fun i : T => tens φ (i : Fin m → Fin 3))

theorem tens_mem {m : ℕ} (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) {T : Finset (Fin m → Fin 3)}
    {i : Fin m → Fin 3} (hi : i ∈ T) : tens φ i ∈ Wsp φ T :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

theorem coeffs_of_mem {m : ℕ} (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (T : Finset (Fin m → Fin 3))
    (F : Fn m) (h : F ∈ Wsp φ T) :
    ∃ lam : (Fin m → Fin 3) → ℂ, ∀ u, F u = ∑ i ∈ T, lam i * tens φ i u := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  refine ⟨fun i => if hi : i ∈ T then c ⟨i, hi⟩ else 0, fun u => ?_⟩
  rw [← hc, Finset.sum_apply, ← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

/-- `u ↦ f (snoc u v)`. -/
def fixLast {m : ℕ} (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => Fin 2 → ℂ) ℂ)
    (v : Fin 2 → ℂ) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => Fin 2 → ℂ) ℂ where
  toFun u := f (Fin.snoc u v)
  map_update_add' := by
    intro inst u i x y
    obtain rfl : inst = instDecidableEqFin m := Subsingleton.elim _ _
    simp only [Fin.snoc_update]; exact f.map_update_add _ _ _ _
  map_update_smul' := by
    intro inst u i t x
    obtain rfl : inst = instDecidableEqFin m := Subsingleton.elim _ _
    simp only [Fin.snoc_update]; exact f.map_update_smul _ _ _ _

/-- Dual vectors to two forms `φ p, φ q`. -/
structure DualPair (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (p q : Fin 3) where
  vp : Fin 2 → ℂ
  vq : Fin 2 → ℂ
  exp : ∀ w, w = φ p w • vp + φ q w • vq

theorem tens_snoc {m : ℕ} (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (i : Fin m → Fin 3) (a : Fin 3)
    (u : Fin (m + 1) → Fin 2 → ℂ) :
    tens φ (Fin.snoc i a) u = tens φ i (Fin.init u) * φ a (u (Fin.last m)) := by
  simp [tens, Fin.prod_univ_castSucc, Fin.init]

/-- The inductive step: from spanning `m`-linear forms to spanning `(m+1)`-linear forms. -/
theorem step_span {m : ℕ} (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (p q : Fin 3)
    (D : DualPair φ p q) (T : Finset (Fin m → Fin 3))
    (hT : ∀ g : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => Fin 2 → ℂ) ℂ, ⇑g ∈ Wsp φ T)
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => Fin 2 → ℂ) ℂ) :
    ⇑f ∈ Wsp φ ((T ×ˢ {p, q}).image fun x => Fin.snoc x.1 x.2) := by
  classical
  obtain ⟨lp, hlp⟩ := coeffs_of_mem φ T _ (hT (fixLast f D.vp))
  obtain ⟨lq, hlq⟩ := coeffs_of_mem φ T _ (hT (fixLast f D.vq))
  have hf : ⇑f = ∑ i ∈ T, (lp i • tens φ (Fin.snoc i p) + lq i • tens φ (Fin.snoc i q)) := by
    funext u
    have hu : u = update u (Fin.last m)
        (φ p (u (Fin.last m)) • D.vp + φ q (u (Fin.last m)) • D.vq) := by
      rw [← D.exp]; simp
    rw [hu, f.map_update_add, f.map_update_smul, f.map_update_smul]
    have e1 : f (update u (Fin.last m) D.vp) = fixLast f D.vp (Fin.init u) := by
      simp only [fixLast, MultilinearMap.coe_mk]
      rw [← Fin.update_snoc_last, Fin.snoc_init_self]
    have e2 : f (update u (Fin.last m) D.vq) = fixLast f D.vq (Fin.init u) := by
      simp only [fixLast, MultilinearMap.coe_mk]
      rw [← Fin.update_snoc_last, Fin.snoc_init_self]
    rw [e1, e2, hlp, hlq]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tens_snoc,
      Finset.sum_add_distrib, Finset.mul_sum, ← hu]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by
      simp [Fin.init, Function.update]; ring
  rw [hf]
  refine Submodule.sum_mem _ fun i hi => Submodule.add_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _ (tens_mem φ (Finset.mem_image.mpr ⟨(i, p), by simp [hi], rfl⟩))
  · exact Submodule.smul_mem _ _ (tens_mem φ (Finset.mem_image.mpr ⟨(i, q), by simp [hi], rfl⟩))

theorem dual_apply2 (A : Module.Dual ℂ (Fin 2 → ℂ)) (w : Fin 2 → ℂ) :
    A w = A ![1, 0] * w 0 + A ![0, 1] * w 1 := by
  have : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by funext k; fin_cases k <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

theorem det_ne_of_li (A B : Module.Dual ℂ (Fin 2 → ℂ)) (h : LinearIndependent ℂ ![A, B]) :
    A ![1, 0] * B ![0, 1] - A ![0, 1] * B ![1, 0] ≠ 0 := by
  intro hd
  rw [LinearIndependent.pair_iff] at h
  set a0 := A ![1, 0]; set a1 := A ![0, 1]; set b0 := B ![1, 0]; set b1 := B ![0, 1]
  have key : ∀ s t : ℂ, s * a0 + t * b0 = 0 → s * a1 + t * b1 = 0 → s = 0 ∧ t = 0 := by
    intro s t h0 h1
    apply h s t
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    rw [dual_apply2 A w, dual_apply2 B w]
    linear_combination w 0 * h0 + w 1 * h1
  by_cases h1 : b1 = 0 ∧ a1 = 0
  · by_cases h0 : b0 = 0 ∧ a0 = 0
    · have := key 1 0 (by simp [h0.2]) (by simp [h1.2]); simp at this
    · have := key b0 (-a0) (by ring) (by rw [h1.1, h1.2]; ring)
      exact h0 ⟨this.1, by simpa using this.2⟩
  · have := key b1 (-a1) (by linear_combination hd) (by ring)
    exact h1 ⟨this.1, by simpa using this.2⟩

noncomputable def dualPair (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (p q : Fin 3)
    (h : LinearIndependent ℂ ![φ p, φ q]) : DualPair φ p q where
  vp := (φ p ![1, 0] * φ q ![0, 1] - φ p ![0, 1] * φ q ![1, 0])⁻¹ • ![φ q ![0, 1], -φ q ![1, 0]]
  vq := (φ p ![1, 0] * φ q ![0, 1] - φ p ![0, 1] * φ q ![1, 0])⁻¹ • ![-φ p ![0, 1], φ p ![1, 0]]
  exp w := by
    have hd := det_ne_of_li _ _ h
    rw [dual_apply2 (φ p) w, dual_apply2 (φ q) w]
    funext k; fin_cases k <;> simp <;> field_simp <;> ring

/-- Tuples with entries `0, 1` only. -/
def Z01 (m : ℕ) : Finset (Fin m → Fin 3) := Finset.univ.filter fun i => ∀ r, i r ≠ 2

theorem Z01_succ (m : ℕ) :
    Z01 (m + 1) = (Z01 m ×ˢ {0, 1}).image fun x => Fin.snoc x.1 x.2 := by
  ext i
  simp only [Z01, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  constructor
  · intro h
    refine ⟨Fin.init i, i (Fin.last m), ⟨fun r => h _, ?_⟩, Fin.snoc_init_self i⟩
    have := h (Fin.last m); revert this; generalize i (Fin.last m) = a; decide +revert
  · rintro ⟨j, a, ⟨hj, ha⟩, rfl⟩ r
    refine Fin.lastCases ?_ (fun r => ?_) r
    · simp only [Fin.snoc_last]; rcases ha with rfl | rfl <;> decide
    · simp only [Fin.snoc_castSucc]; exact hj r

/-- The tensors with entries `0, 1` span all multilinear forms. -/
theorem Z01_span (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (h : LinearIndependent ℂ ![φ 0, φ 1]) :
    ∀ m (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => Fin 2 → ℂ) ℂ), ⇑f ∈ Wsp φ (Z01 m) := by
  intro m
  induction m with
  | zero =>
    intro f
    have hf : ⇑f = f (fun i => isEmptyElim i) • tens φ (fun i => isEmptyElim i) := by
      funext u
      have : u = fun i => isEmptyElim i := funext fun i => isEmptyElim i
      simp [this, tens]
    rw [hf]
    exact Submodule.smul_mem _ _ (tens_mem φ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => isEmptyElim r⟩))
  | succ m ih =>
    intro f
    rw [Z01_succ]
    exact step_span φ 0 1 (dualPair φ 0 1 h) _ ih f

/-- `G₁` of Lemma 22 (indices `0, 1, 2` for `1, 2, 3`). -/
def G1 : Finset (Fin 3 → Fin 3) :=
  {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
    ![2, 1, 1]}

theorem base_span (ψ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (hli : LinearIndependent ℂ ![ψ 0, ψ 1])
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (h2 : ∀ w, ψ 2 w = a * ψ 0 w + b * ψ 1 w)
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => Fin 2 → ℂ) ℂ) : ⇑f ∈ Wsp ψ G1 := by
  have hle : Wsp ψ (Z01 3) ≤ Wsp ψ G1 := by
    rw [Wsp, Submodule.span_le]
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    show tens ψ j ∈ Wsp ψ G1
    simp only [Z01, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have ej : j = ![j 0, j 1, j 2] := by funext r; fin_cases r <;> rfl
    have h01 : ∀ x : Fin 3, x ≠ 2 → x = 0 ∨ x = 1 := by decide
    rcases h01 _ (hj 0) with e0 | e0 <;> rcases h01 _ (hj 1) with e1 | e1 <;>
      rcases h01 _ (hj 2) with e2 | e2 <;> rw [ej, e0, e1, e2] <;>
      first
      | exact tens_mem ψ (by decide)
      | skip
    · -- `100`
      have : tens ψ ![1, 0, 0] = a⁻¹ • (tens ψ ![1, 0, 2] - b • tens ψ ![1, 0, 1]) := by
        funext u; simp [tens, Fin.prod_univ_three, h2]; field_simp; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (tens_mem ψ (by decide))
        (Submodule.smul_mem _ _ (tens_mem ψ (by decide))))
    · -- `111`
      have : tens ψ ![1, 1, 1] = b⁻¹ • (tens ψ ![2, 1, 1] - a • tens ψ ![0, 1, 1]) := by
        funext u; simp [tens, Fin.prod_univ_three, h2]; field_simp; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (tens_mem ψ (by decide))
        (Submodule.smul_mem _ _ (tens_mem ψ (by decide))))
  exact hle (Z01_span ψ hli 3 f)

theorem Wsp_comp {m : ℕ} (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (π : Fin 3 → Fin 3)
    (T : Finset (Fin m → Fin 3)) : Wsp (φ ∘ π) T ≤ Wsp φ (T.image (π ∘ ·)) := by
  rw [Wsp, Submodule.span_le]
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  exact tens_mem φ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

theorem pair_ne (A B : Module.Dual ℂ (Fin 2 → ℂ)) (h : LinearIndependent ℂ ![A, B]) (c : ℂ)
    (hc : ∀ w, B w = c * A w) : False := by
  rw [LinearIndependent.pair_iff] at h
  have := h c (-1) (LinearMap.ext fun w => by simp [hc])
  simp at this

/-- The three sets of Lemma 22 for `m = 3`. -/
def Gb (l : Fin 3) : Finset (Fin 3 → Fin 3) := G1.image ((· + l) ∘ ·)

theorem Gb_disj : ∀ l l' : Fin 3, l ≠ l' → Disjoint (Gb l) (Gb l') := by decide

theorem Gb_span (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (hφ : FrameI φ) (l : Fin 3)
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => Fin 2 → ℂ) ℂ) : ⇑f ∈ Wsp φ (Gb l) := by
  have D := dualPair φ 0 1 (hφ 0 1 (by decide))
  set a := φ 2 D.vp
  set b := φ 2 D.vq
  have h2 : ∀ w, φ 2 w = a * φ 0 w + b * φ 1 w := by
    intro w; conv_lhs => rw [D.exp w]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have ha : a ≠ 0 := fun h => pair_ne _ _ (hφ 1 2 (by decide)) b (fun w => by rw [h2, h]; ring)
  have hb : b ≠ 0 := fun h => pair_ne _ _ (hφ 0 2 (by decide)) a (fun w => by rw [h2, h]; ring)
  fin_cases l
  · have : Gb 0 = G1 := by decide
    show ⇑f ∈ Wsp φ (Gb 0)
    rw [this]; exact base_span φ (hφ 0 1 (by decide)) a b ha hb h2 f
  · have hG : Gb 1 = G1.image ((· + 1) ∘ ·) := rfl
    show ⇑f ∈ Wsp φ (Gb 1)
    rw [hG]
    apply Wsp_comp φ (· + 1)
    refine base_span (φ ∘ (· + 1)) (hφ 1 2 (by decide)) (-b / a) (1 / a) (by simp [ha, hb])
      (by simp [ha]) (fun w => ?_) f
    simp only [comp_apply]
    show φ 0 w = -b / a * φ 1 w + 1 / a * φ 2 w
    rw [h2]; field_simp; ring
  · have hG : Gb 2 = G1.image ((· + 2) ∘ ·) := rfl
    show ⇑f ∈ Wsp φ (Gb 2)
    rw [hG]
    apply Wsp_comp φ (· + 2)
    refine base_span (φ ∘ (· + 2)) ((hφ 2 0 (by decide))) (1 / b) (-a / b) (by simp [hb])
      (by simp [ha, hb]) (fun w => ?_) f
    simp only [comp_apply]
    show φ 1 w = 1 / b * φ 2 w + -a / b * φ 0 w
    rw [h2]; field_simp; ring

/-- The sets of Lemma 22 for every `m ≥ 3`. -/
def Gm : (m : ℕ) → Fin 3 → Finset (Fin (m + 3) → Fin 3)
  | 0 => Gb
  | m + 1 => fun l => (Gm m l ×ˢ {0, 1}).image fun x => Fin.snoc x.1 x.2

theorem Gm_disj : ∀ m (l l' : Fin 3), l ≠ l' → Disjoint (Gm m l) (Gm m l') := by
  intro m
  induction m with
  | zero => exact Gb_disj
  | succ m ih =>
    intro l l' hl
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Gm, Finset.mem_image, Finset.mem_product] at hx hx'
    obtain ⟨⟨i, a⟩, ⟨hi, _⟩, rfl⟩ := hx
    obtain ⟨⟨i', a'⟩, ⟨hi', _⟩, he⟩ := hx'
    have : i' = i := by have := congrArg Fin.init he; simpa using this
    subst this
    exact Finset.disjoint_left.mp (ih l l' hl) hi hi'

theorem Gm_span (φ : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ)) (hφ : FrameI φ) :
    ∀ m (l : Fin 3) (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 3) => Fin 2 → ℂ) ℂ),
      ⇑f ∈ Wsp φ (Gm m l) := by
  intro m
  induction m with
  | zero => exact Gb_span φ hφ
  | succ m ih =>
    intro l f
    exact step_span φ 0 1 (dualPair φ 0 1 (hφ 0 1 (by decide))) _ (ih l) f

theorem lem_22.proved : lem_22.Claim := by
  intro φ hφ m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact ⟨Gm k, Gm_disj k, fun l f => coeffs_of_mem φ _ _ (Gm_span φ hφ k l f)⟩
end MBLean
