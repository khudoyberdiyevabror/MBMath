import MBLean.S4
import MBLean.Claims3
/-! # Remark 12: quasi-multiplicative bases without multiplicative bases in every dimension `n ≥ 3`. -/
set_option linter.all false
namespace MBLean
open Matrix Function

theorem extE_mul {m : ℕ} (W : SC m) (v : Fin m → ℂ) (x y : Fin (m + 1) → ℂ) :
    mul (extE W v) x y = Fin.snoc (α := fun _ => ℂ)
      (mul W (Fin.init x) (Fin.init y) + (x (Fin.last m) * y (Fin.last m)) • v) 0 := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [mul, extE, Fin.sum_univ_castSucc]
  · simp [mul, extE, Fin.sum_univ_castSucc, Fin.init, Finset.sum_add_distrib]

/-- the subspace `V = {x | x_last = 0}` -/
def Pm (m : ℕ) : Submodule ℂ (Fin (m + 1) → ℂ) := LinearMap.ker (LinearMap.proj (Fin.last m))

theorem mem_Pm {m : ℕ} (x : Fin (m + 1) → ℂ) : x ∈ Pm m ↔ x (Fin.last m) = 0 := by simp [Pm]

def eL (m : ℕ) : Fin (m + 1) → ℂ := Pi.single (Fin.last m) 1

theorem extE_quasi {m : ℕ} (W : SC m) (v : Fin m → ℂ) : HasQuasiMultBasis (extE W v) := by
  refine ⟨Pm m, Submodule.span ℂ {eL m}, 1, fun _ => eL m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [Submodule.disjoint_def]
      intro x hx hy
      rw [mem_Pm] at hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have : t = 0 := by simpa [eL] using hx
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have : x = (x - x (Fin.last m) • eL m) + x (Fin.last m) • eL m := by abel
      rw [this]
      refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      rw [mem_Pm]; simp [eL]
  · rw [Ne, Submodule.span_singleton_eq_bot]; intro h
    have := congrFun h (Fin.last m); simp [eL] at this
  · rw [linearIndependent_unique_iff]
    intro h; have := congrFun h (Fin.last m); simp [eL] at this
  · simp [Set.range_const]
  · intro i j; right
    rw [mem_Pm, extE_mul]; simp
  · intro i
    refine ⟨⟨0, fun x hx => ⟨0, ?_⟩⟩, ⟨0, fun x hx => ⟨0, ?_⟩⟩⟩
    · rw [mem_Pm] at hx; rw [extE_mul, zero_smul]
      funext k; refine Fin.lastCases ?_ (fun k => ?_) k
      · simp
      · simp [eL, hx, Fin.init, mul]
    · rw [mem_Pm] at hx; rw [extE_mul, zero_smul]
      funext k; refine Fin.lastCases ?_ (fun k => ?_) k
      · simp
      · simp [eL, hx, Fin.init, mul]
  · right; intro x _ y _
    rw [mem_Pm, extE_mul]; simp

theorem init_snoc0 {m : ℕ} (z : Fin m → ℂ) : Fin.init (Fin.snoc (α := fun _ => ℂ) z 0) = z := by
  funext i; simp [Fin.init]

theorem snoc_init_of_mem {m : ℕ} {w : Fin (m + 1) → ℂ} (hw : w ∈ Pm m) :
    Fin.snoc (α := fun _ => ℂ) (Fin.init w) 0 = w := by
  rw [mem_Pm] at hw
  funext k; refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [hw]
  · simp [Fin.init]

/-- the linear embedding `z ↦ (z, 0)` -/
def embLP (m : ℕ) : (Fin m → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ) where
  toFun z := Fin.snoc (α := fun _ => ℂ) z 0
  map_add' x y := by funext k; refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
  map_smul' t x := by funext k; refine Fin.lastCases ?_ (fun k => ?_) k <;> simp

theorem embL_mem {m : ℕ} (z : Fin m → ℂ) : embLP m z ∈ Pm m := by
  rw [mem_Pm]; simp [embLP]

theorem extE_mul_emb {m : ℕ} (W : SC m) (v : Fin m → ℂ) (x y : Fin m → ℂ) :
    mul (extE W v) (embLP m x) (embLP m y) = embLP m (mul W x y) := by
  rw [extE_mul]; simp [embLP, init_snoc0]

theorem finrank_Pm (m : ℕ) : Module.finrank ℂ (Pm m) = m := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) (Fin.last m))
  have hr : LinearMap.range (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) (Fin.last m)) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro t; exact ⟨fun _ => t, rfl⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  show Module.finrank ℂ (LinearMap.ker _) = m
  rw [add_comm] at h; exact Nat.succ_injective h

theorem extE_noMB {m : ℕ} (W : SC m) (v : Fin m → ℂ) (hW : ¬ HasMultBasis W) (hS : SqFull W) :
    ¬ HasMultBasis (extE W v) := by
  classical
  rintro ⟨b, hbli, hbm⟩
  set K : Finset (Fin (m + 1)) := Finset.univ.filter fun k => b k ∈ Pm m with hK
  set S : Submodule ℂ (Fin (m + 1) → ℂ) := Submodule.span ℂ (Set.range fun k : K => b k) with hSdef
  have hprod : ∀ x y, mul (extE W v) x y ∈ Pm m := by intro x y; rw [mem_Pm, extE_mul]; simp
  have hbb : ∀ i j, mul (extE W v) (b i) (b j) ∈ S := by
    intro i j
    obtain ⟨k, t, h⟩ := hbm i j
    by_cases ht : t = 0
    · rw [h, ht, zero_smul]; exact S.zero_mem
    · have hk : k ∈ K := by
        rw [hK, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : b k = t⁻¹ • mul (extE W v) (b i) (b j) := by rw [h, smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [this]; exact (Pm m).smul_mem _ (hprod _ _)
      rw [h]; exact S.smul_mem _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
  have htop : Submodule.span ℂ (Set.range b) = ⊤ :=
    hbli.span_eq_top_of_card_eq_finrank (by simp)
  have hall : ∀ x y, mul (extE W v) x y ∈ S := by
    have h1 : ∀ x j, mul (extE W v) x (b j) ∈ S := by
      intro x j
      have hx : x ∈ Submodule.span ℂ (Set.range b) := by rw [htop]; trivial
      induction hx using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hbb i j
      | zero => have : mul (extE W v) 0 (b j) = 0 := by funext k; simp [mul]
                rw [this]; exact S.zero_mem
      | add z w _ _ hz hw => rw [mul_add_left]; exact S.add_mem hz hw
      | smul t z _ hz => rw [mul_smul_left]; exact S.smul_mem t hz
    intro x y
    have hy : y ∈ Submodule.span ℂ (Set.range b) := by rw [htop]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨j, rfl⟩ := hz; exact h1 x j
    | zero => have : mul (extE W v) x 0 = 0 := by funext k; simp [mul]
              rw [this]; exact S.zero_mem
    | add z w _ _ hz hw => rw [mul_add_right]; exact S.add_mem hz hw
    | smul t z _ hz => rw [mul_smul_right]; exact S.smul_mem t hz
  have hPS : Pm m ≤ S := by
    intro w hw
    rw [← snoc_init_of_mem hw]
    obtain ⟨z0, hz0⟩ : ∃ z0, z0 = Fin.init w := ⟨_, rfl⟩
    have hz : z0 ∈ Submodule.span ℂ {u | ∃ x y, u = mul W x y} := by rw [hS]; trivial
    show embLP m (Fin.init w) ∈ S
    rw [← hz0]; clear hz0
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨x, y, rfl⟩ := hz; rw [← extE_mul_emb]; exact hall _ _
    | zero => rw [map_zero]; exact S.zero_mem
    | add z u _ _ hz hu => rw [map_add]; exact S.add_mem hz hu
    | smul t z _ hz => rw [map_smul]; exact S.smul_mem t hz
  have hSP : S ≤ Pm m := by
    rw [hSdef, Submodule.span_le]; rintro _ ⟨⟨k, hk⟩, rfl⟩
    rw [hK, Finset.mem_filter] at hk; exact hk.2
  have hliK : LinearIndependent ℂ (fun k : K => b k) := hbli.comp _ Subtype.val_injective
  have hcard : K.card = m := by
    have := finrank_span_eq_card hliK
    rw [← hSdef, le_antisymm hSP hPS, finrank_Pm] at this
    simpa using this.symm
  let e : K ≃ Fin m := Finset.equivFinOfCardEq hcard
  apply hW
  refine ⟨fun i => Fin.init (b (e.symm i)), ?_, ?_⟩
  · apply LinearIndependent.of_comp (embLP m)
    have : (embLP m) ∘ (fun i => Fin.init (b (e.symm i))) = fun i => b (e.symm i) := by
      funext i
      have hm : b (e.symm i) ∈ Pm m := by
        exact (Finset.mem_filter.mp (e.symm i).2).2
      exact snoc_init_of_mem hm
    rw [this]
    exact hliK.comp _ e.symm.injective
  · intro i j
    have hmi : b (e.symm i) ∈ Pm m := by
      exact (Finset.mem_filter.mp (e.symm i).2).2
    have hmj : b (e.symm j) ∈ Pm m := by
      exact (Finset.mem_filter.mp (e.symm j).2).2
    obtain ⟨k, t, h⟩ := hbm (e.symm i) (e.symm j)
    have key : embLP m (mul W (Fin.init (b (e.symm i))) (Fin.init (b (e.symm j)))) = t • b k := by
      rw [← extE_mul_emb]
      show mul (extE W v) (Fin.snoc (α := fun _ => ℂ) _ 0) (Fin.snoc (α := fun _ => ℂ) _ 0) = _
      rw [snoc_init_of_mem hmi, snoc_init_of_mem hmj, h]
    by_cases ht : t = 0
    · refine ⟨i, 0, ?_⟩
      rw [zero_smul]
      have : embLP m (mul W (Fin.init (b (e.symm i))) (Fin.init (b (e.symm j)))) = embLP m 0 := by
        rw [key, ht, zero_smul, map_zero]
      have hinj : Function.Injective (embLP m) := by
        intro x y hxy; have := congrArg Fin.init hxy; simpa [embLP, init_snoc0] using this
      exact hinj this
    · have hk : k ∈ K := by
        rw [hK, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : b k = t⁻¹ • embLP m (mul W (Fin.init (b (e.symm i))) (Fin.init (b (e.symm j)))) := by
          rw [key, smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [this]; exact (Pm m).smul_mem _ (embL_mem _)
      refine ⟨e ⟨k, hk⟩, t, ?_⟩
      have := congrArg Fin.init key
      rw [show (embLP m) = embLP m from rfl] at this
      simp only [embLP, LinearMap.coe_mk, AddHom.coe_mk, init_snoc0] at this
      rw [this]; simp only [Equiv.symm_apply_apply]
      funext l; simp [Fin.init]

theorem Vm_mul_e0 (m : ℕ) (hm : 2 ≤ m) (x : Fin m → ℂ) (k : Fin m) :
    mul (Vm m) x (Pi.single ⟨0, by omega⟩ 1) k =
      if k.val = 0 ∨ k.val = 1 then x ⟨0, by omega⟩ else 0 := by
  simp only [mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [Vm]
  · intro i _ hi
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [Vm, this]; omega
  · simp

theorem Vm_mul_e1 (m : ℕ) (hm : 2 ≤ m) (x : Fin m → ℂ) (k : Fin m) :
    mul (Vm m) x (Pi.single ⟨1, by omega⟩ 1) k = if k.val = 1 then x ⟨0, by omega⟩ else 0 := by
  simp only [mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hk : k.val = 1 <;> simp [Vm, hk]
  · intro i _ hi
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [Vm, this]
    all_goals (intros; simp_all [Fin.ext_iff]; try omega)
  · simp

theorem Vm_SA (m : ℕ) (hm : 2 ≤ m) : SA2 (Vm m) ⊆ ↑(@U0 m ⟨by omega⟩) := by
  intro x hx
  rw [SetLike.mem_coe, @mem_U0 m ⟨by omega⟩]
  by_contra h0
  have h0' : x ⟨0, by omega⟩ ≠ 0 := by
    convert h0 using 2
    exact Fin.ext (by simp)
  have := hx.1 (x ⟨0, by omega⟩) h0' (Pi.single ⟨0, by omega⟩ 1) (by
    have hd : mul (Vm m) x (Pi.single ⟨0, by omega⟩ 1) - x ⟨0, by omega⟩ • Pi.single ⟨0, by omega⟩ 1 =
        x ⟨0, by omega⟩ • Pi.single ⟨1, by omega⟩ 1 := by
      funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Vm_mul_e0 m hm]
      by_cases h0k : k.val = 0
      · have : k = ⟨0, by omega⟩ := Fin.ext h0k
        rw [this]; simp
      · by_cases h1k : k.val = 1
        · have : k = ⟨1, by omega⟩ := Fin.ext h1k
          rw [this]; simp [Pi.single_apply, Fin.ext_iff]
        · simp [h0k, h1k, Pi.single_apply, Fin.ext_iff]
    rw [hd, mul_smul_right]
    funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Vm_mul_e1 m hm, Pi.zero_apply]
    by_cases h1k : k.val = 1
    · have : k = ⟨1, by omega⟩ := Fin.ext h1k
      rw [this]; simp; try ring
    · simp [h1k, Pi.single_apply, Fin.ext_iff])
  have h1 := congrFun this ⟨1, by omega⟩
  simp [Vm_mul_e0 m hm, Pi.single_apply, Fin.ext_iff] at h1
  exact h0' h1

theorem Vm_sqfull (m : ℕ) (hm : 2 ≤ m) : SqFull (Vm m) := by
  set S := Submodule.span ℂ {w | ∃ x y, w = mul (Vm m) x y}
  have hmem : ∀ x y, mul (Vm m) x y ∈ S := fun x y => Submodule.subset_span ⟨x, y, rfl⟩
  have h1 : (Pi.single ⟨1, by omega⟩ 1 : Fin m → ℂ) ∈ S := by
    have := hmem (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1)
    convert this using 1
    rw [mul_single]; funext k; by_cases hk : k.val = 1
    · have : k = ⟨1, by omega⟩ := Fin.ext hk
      rw [this]; simp [Vm]
    · simp [Vm, hk, Pi.single_apply, Fin.ext_iff]
  have h0 : (Pi.single ⟨0, by omega⟩ 1 : Fin m → ℂ) ∈ S := by
    have := S.sub_mem (hmem (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1)) h1
    convert this using 1
    rw [mul_single]; funext k
    by_cases hk0 : k.val = 0
    · have : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [this]; simp [Vm]
    · by_cases hk1 : k.val = 1
      · have : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [this]; simp [Vm]
      · simp [Vm, hk0, hk1, Pi.single_apply, Fin.ext_iff]
  have hk : ∀ k : Fin m, (Pi.single k 1 : Fin m → ℂ) ∈ S := by
    intro k
    by_cases hk0 : k.val = 0
    · have : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [this]; exact h0
    · by_cases hk1 : k.val = 1
      · have : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [this]; exact h1
      · have := hmem (Pi.single k 1) (Pi.single k 1)
        convert this using 1
        rw [mul_single]; funext l
        by_cases hl : l = k
        · subst hl; simp [Vm]; omega
        · have : l.val ≠ k.val := fun h => hl (Fin.ext h)
          simp [Vm, Pi.single_apply, Ne.symm hl]
          all_goals (intros; simp_all [Fin.ext_iff]; try omega)
  rw [SqFull, eq_top_iff, ← (Pi.basisFun ℂ (Fin m)).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  simpa using hk k

theorem Vm_noMB (m : ℕ) (hm : 2 ≤ m) : ¬ HasMultBasis (Vm m) := by
  haveI : NeZero m := ⟨by omega⟩
  exact noMB_of_SA2 (Vm m) (U0 m) (U0_ne_top m) (Vm_SA m hm)

theorem rem_12.proved : rem_12.Claim := by
  refine ⟨fun n hn => ?_, fun m _ W v hW hS => ⟨extE_quasi W v, extE_noMB W v hW hS⟩,
    fun m hm => ⟨Vm_sqfull m hm, Vm_noMB m hm⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨extE (Vm m) 0, extE_quasi _ _, extE_noMB _ _ (Vm_noMB m (by omega)) (Vm_sqfull m (by omega))⟩
end MBLean
