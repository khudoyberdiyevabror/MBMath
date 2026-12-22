import MBLean.Claims2
import MBLean.S3
import MBLean.S1b
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Proposition 43 (A) and other short results of the open-questions section. -/

set_option linter.all false
namespace MBLean
open Polynomial Function

/-- Every monic complex polynomial of degree `N` is `X^e ∏ (X - μ)` with `μ ≠ 0`, `e + #μ = N`. -/
theorem monic_split_form (p : ℂ[X]) (hp : p.Monic) :
    ∃ (e : ℕ) (F : Multiset (ℕ × ℂ)), (∀ q ∈ F, 1 ≤ q.1 ∧ q.2 ≠ 0) ∧
      e + (F.map Prod.fst).sum = p.natDegree ∧
      p = X ^ e * (F.map fun q => X ^ q.1 - C q.2).prod := by
  classical
  set R := p.roots with hR
  have hprod : (R.map fun a => X - C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp IsAlgClosed.card_roots_eq_natDegree
  refine ⟨R.count 0, (R.filter (· ≠ 0)).map (fun a => (1, a)), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Multiset.mem_map, Multiset.mem_filter] at hq
    obtain ⟨a, ⟨_, ha⟩, rfl⟩ := hq
    exact ⟨le_rfl, ha⟩
  · rw [← IsAlgClosed.card_roots_eq_natDegree, ← hR]
    simp only [Multiset.map_map, comp_def, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      mul_one]
    rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add]
    congr 1
    conv_rhs => rw [← Multiset.filter_add_not (fun x => 0 = x) R]
    congr 1
    exact Multiset.filter_congr (fun x _ => by simp [eq_comm])
  · calc p = (R.map fun a => X - C a).prod := hprod.symm
      _ = ((R.filter (· = 0) + R.filter (fun a => ¬ a = 0)).map fun a => X - C a).prod := by
          rw [Multiset.filter_add_not]
      _ = _ := by
          rw [Multiset.map_add, Multiset.prod_add, Multiset.filter_eq' R 0]
          simp [Multiset.map_map, comp_def]

theorem prop_43a.proved : prop_43a.Claim := by
  intro N K m c b hb s r i
  obtain ⟨e, F, hF, hsum, hp⟩ := monic_split_form _ (LinearMap.charpoly_monic (TopL c s r (b i)))
  refine ⟨e, F, hF, ?_, hp⟩
  rw [hsum, LinearMap.charpoly_natDegree]
  simp

theorem mul_Cn {n : ℕ} (x y : Fin n → ℂ) : mul (Cn n) x y = fun k => x k * y k := by
  funext k
  simp [mul, Cn, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem mulm_jordan (v : Fin 2 → ℂ) : mulm (jordan1 0) (fun _ => v) = ![v 0 + v 1, v 1] := by
  funext k
  simp only [mulm, jordan1]
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  fin_cases k <;> simp [Fin.sum_univ_two, Equiv.funUnique]

theorem top_unary {N : ℕ} (d : SCT N 1 (fun _ => 1)) (x y : Fin N → ℂ) :
    Top d 0 0 x y = mulm (d 0) (fun _ => y) := by
  simp only [Top]
  congr 1
  funext r
  rw [Subsingleton.elim r 0]; simp

theorem rem_19.proved : rem_19.Claim := by
  rintro N d ⟨b, hb⟩ ⟨φ, hinj, hφ⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : φ ![1, 0] = φ 0 := Subsingleton.elim _ _
    have := congrFun (hinj this) 0
    simp at this
  have nj := prop_43b.proved N 1 _ d b hb 0 0 ⟨0, hN⟩
  have hf : ∀ v, Top d 0 0 (b ⟨0, hN⟩) (φ v) = φ ![v 0 + v 1, v 1] := by
    intro v
    rw [top_unary, ← mulm_jordan, hφ 0 (fun _ => v)]
  have e2 : (![(0:ℂ), 1] : Fin 2 → ℂ) = ![0, 1] := rfl
  have h1 := hf ![0, 1]
  have h2 := hf ![1, 0]
  simp at h1 h2
  have key : Top d 0 0 (b ⟨0, hN⟩) (φ ![0, 1]) - (1:ℂ) • φ ![0, 1] = φ ![1, 0] := by
    rw [h1, one_smul, ← map_sub]; congr 1; funext k; fin_cases k <;> simp
  have := nj 1 one_ne_zero (φ ![0, 1]) (by rw [key, h2, one_smul, sub_self])
  rw [key] at this
  have := congrFun (hinj (this.trans (map_zero φ).symm)) 0
  simp at this
def fvec {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : Fin n → ℂ :=
  fun i => if σ.symm i ≤ k then 1 else 0

theorem fvec_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    mul (Cn n) (fvec σ i) (fvec σ j) = fvec σ (min i j) := by
  rw [mul_Cn]; funext a; simp only [fvec, le_min_iff]
  split_ifs <;> simp_all

theorem single_mem_span {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    Pi.single (σ k) (1 : ℂ) ∈ Submodule.span ℂ (Set.range (fvec σ)) := by
  by_cases hk : k.val = 0
  · have : Pi.single (σ k) (1 : ℂ) = fvec σ k := by
      funext i; simp only [fvec, Pi.single_apply]
      by_cases h : i = σ k
      · subst h; simp
      · rw [if_neg h, if_neg]; intro hle
        apply h; rw [← Equiv.apply_symm_apply σ i]; congr 1; ext; have := Fin.le_def.mp hle; omega
    rw [this]; exact Submodule.subset_span ⟨k, rfl⟩
  · let k' : Fin n := ⟨k.val - 1, by omega⟩
    have : Pi.single (σ k) (1 : ℂ) = fvec σ k - fvec σ k' := by
      funext i; simp only [fvec, Pi.single_apply, Pi.sub_apply, k', Fin.le_def]
      by_cases h : i = σ k
      · subst h; simp [show ¬ (k.val ≤ k.val - 1) by omega]
      · have h' : (σ.symm i).val ≠ k.val := fun e => h (by rw [← Equiv.apply_symm_apply σ i]; congr 1; exact Fin.ext e)
        rw [if_neg h]
        by_cases h1 : (σ.symm i).val ≤ k.val - 1
        · rw [if_pos (by omega), if_pos h1]; simp
        · rw [if_neg (by omega), if_neg h1]; simp
    rw [this]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k', rfl⟩)

theorem fvec_li {n : ℕ} (σ : Equiv.Perm (Fin n)) : LinearIndependent ℂ (fvec σ) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [← (Pi.basisFun ℂ (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have := single_mem_span σ (σ.symm j)
    simpa using this
  · simp

theorem fvec_mb {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsMultBasis (Cn n) (fvec σ) :=
  ⟨fvec_li σ, fun i j => ⟨min i j, 1, by rw [fvec_mul, one_smul]⟩⟩

theorem card_supp {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (Finset.univ.filter fun i => σ.symm i ≤ k).card = k.val + 1 := by
  have : (Finset.univ.filter fun i => σ.symm i ≤ k) = (Finset.Iic k).map σ.toEmbedding := by
    ext i; simp [Equiv.symm_apply_eq]
  rw [this, Finset.card_map, Fin.card_Iic]

theorem supp_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {k k' : Fin n}
    (h : (ℂ ∙ fvec σ k) = (ℂ ∙ fvec τ k')) :
    (Finset.univ.filter fun i => σ.symm i ≤ k) = (Finset.univ.filter fun i => τ.symm i ≤ k') := by
  obtain ⟨u, hu⟩ := (Submodule.span_singleton_eq_span_singleton).mp h.symm
  ext i
  have := congrFun hu i
  simp only [fvec, Pi.smul_apply, Units.smul_def, smul_eq_mul] at this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi; by_contra hn; rw [if_pos hi, if_neg hn, mul_zero] at this; exact one_ne_zero this.symm
  · intro hi; by_contra hn; rw [if_neg hn, if_pos hi, mul_one] at this; exact u.ne_zero this

theorem lines_le {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : Set.range (fun i => ℂ ∙ fvec σ i) = Set.range (fun i => ℂ ∙ fvec τ i)) (i : Fin n) :
    τ.symm i ≤ σ.symm i := by
  obtain ⟨k', hk'⟩ : (ℂ ∙ fvec σ (σ.symm i)) ∈ Set.range (fun i => ℂ ∙ fvec τ i) := h ▸ ⟨_, rfl⟩
  have hs := supp_eq hk'.symm
  have hc : k'.val = (σ.symm i).val := by
    have := congrArg Finset.card hs; rw [card_supp, card_supp] at this; omega
  have hi := (Finset.ext_iff.mp hs i).mp (by simp)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact Fin.le_def.mpr (by have := Fin.le_def.mp hi; omega)

theorem prop_40a.proved : prop_40a.Claim := by
  intro n _
  let F : Equiv.Perm (Fin n) → Set (Submodule ℂ (Fin n → ℂ)) :=
    fun σ => Set.range (fun i => ℂ ∙ fvec σ i)
  have hF : Injective F := by
    intro σ τ h
    have h1 := lines_le h
    have h2 := lines_le h.symm
    have : σ.symm = τ.symm := Equiv.ext fun i => le_antisymm (h2 i) (h1 i)
    simpa using congrArg Equiv.symm this
  have hsub : Set.range F ⊆ MBLines (Cn n) := by
    rintro _ ⟨σ, rfl⟩; exact ⟨fvec σ, fvec_mb σ, rfl⟩
  calc ((n.factorial : ℕ) : ℕ∞) = (Set.univ : Set (Equiv.Perm (Fin n))).encard := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_perm, Fintype.card_fin]
    _ = (Set.range F).encard := by rw [← Set.image_univ, hF.encard_image]
    _ ≤ NMB (Cn n) := Set.encard_le_encard hsub
theorem mul_dsum_left {n m : ℕ} (c : SC n) (d : SC m) (x y : Fin (n + m) → ℂ) (k : Fin n) :
    mul (dsum c d) x y (Fin.castAdd m k) =
      mul c (fun i => x (Fin.castAdd m i)) (fun j => y (Fin.castAdd m j)) k := by
  simp [mul, dsum, Fin.sum_univ_add]

theorem mul_dsum_right {n m : ℕ} (c : SC n) (d : SC m) (x y : Fin (n + m) → ℂ) (k : Fin m) :
    mul (dsum c d) x y (Fin.natAdd n k) =
      mul d (fun i => x (Fin.natAdd n i)) (fun j => y (Fin.natAdd n j)) k := by
  simp [mul, dsum, Fin.sum_univ_add]

theorem dsum_C1 : dsum (Cn 1) D0 = tab2 ![1, 0] 0 0 0 := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem extBasis_eq {n : ℕ} (b : Fin n → Fin n → ℂ) :
    extBasis b = Fin.snoc (fun i => Fin.snoc (b i) 0) (Pi.single (Fin.last n) 1) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [extBasis]
  · simp only [extBasis, Fin.lastCases_castSucc, Fin.snoc_castSucc]
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k <;> simp

theorem snoc_castAdd {n : ℕ} (a : Fin n → ℂ) (z : ℂ) (k : Fin n) :
    (Fin.snoc a z : Fin (n + 1) → ℂ) (Fin.castAdd 1 k) = a k := Fin.snoc_castSucc (α := fun _ => ℂ) _ _ _

theorem snoc_natAdd {n : ℕ} (a : Fin n → ℂ) (z : ℂ) (k : Fin 1) :
    (Fin.snoc a z : Fin (n + 1) → ℂ) (Fin.natAdd n k) = z := by
  have : Fin.natAdd n k = Fin.last n := by ext; simp [Subsingleton.elim k 0]
  rw [this]; simp

theorem single_castAdd {n : ℕ} (k : Fin n) :
    (Pi.single (Fin.last n) (1 : ℂ) : Fin (n + 1) → ℂ) (Fin.castAdd 1 k) = 0 := by
  rw [Pi.single_apply, if_neg]; intro h; have := congrArg Fin.val h; simp at this; omega

theorem single_natAdd {n : ℕ} (k : Fin 1) :
    (Pi.single (Fin.last n) (1 : ℂ) : Fin (n + 1) → ℂ) (Fin.natAdd n k) = 1 := by
  have : Fin.natAdd n k = Fin.last n := by ext; simp [Subsingleton.elim k 0]
  rw [this]; simp

theorem mul_D0 (x y : Fin 1 → ℂ) : mul D0 x y = 0 := by funext k; simp [mul, D0]

theorem extBasis_mb {n : ℕ} (c : SC n) (b : Fin n → Fin n → ℂ) (hb : IsMultBasis c b) :
    IsMultBasis (dsum c D0) (extBasis b) := by
  rw [extBasis_eq]
  set v : Fin n → Fin (n + 1) → ℂ := fun i => Fin.snoc (b i) 0
  set e : Fin (n + 1) → ℂ := Pi.single (Fin.last n) 1
  let emb : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun a => Fin.snoc a 0
      map_add' := fun a a' => by
        funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      map_smul' := fun t a => by
        funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp }
  have hemb : Injective emb := by
    intro a a' h; funext k; have := congrFun h (Fin.castSucc k); simpa [emb] using this
  have hv : LinearIndependent ℂ v := hb.1.map' emb (LinearMap.ker_eq_bot.mpr hemb)
  have he : e ∉ Submodule.span ℂ (Set.range v) := by
    intro h
    have hle : Submodule.span ℂ (Set.range v) ≤
        LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) (Fin.last n)) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; simp [v]
    have := hle h
    simp [e] at this
  refine ⟨linearIndependent_finSnoc.mpr ⟨hv, he⟩, fun i j => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine ⟨0, 0, ?_⟩
    rw [zero_smul]; funext z
    refine Fin.addCases (fun k => ?_) (fun k => ?_) z
    · rw [mul_dsum_left]; simp only [Fin.snoc_last]
      have : ∀ i, e (Fin.castAdd 1 i) = 0 := single_castAdd
      simp [this, mul]
    · rw [mul_dsum_right, mul_D0]; rfl
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · refine ⟨0, 0, ?_⟩
      rw [zero_smul]; funext z
      refine Fin.addCases (fun k => ?_) (fun k => ?_) z
      · rw [mul_dsum_left]; simp only [Fin.snoc_last]
        have : ∀ i, e (Fin.castAdd 1 i) = 0 := single_castAdd
        simp [this, mul]
      · rw [mul_dsum_right, mul_D0]; rfl
    · obtain ⟨k, t, h⟩ := hb.2 i j
      refine ⟨Fin.castSucc k, t, ?_⟩
      funext z
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) z
      · rw [mul_dsum_left]; simp only [Fin.snoc_castSucc, v]
        simp only [snoc_castAdd, Pi.smul_apply]
        rw [h]; simp
      · rw [mul_dsum_right, mul_D0]; simp [v, snoc_natAdd]

theorem tabT1_mul (x y : Fin 2 → ℂ) : mul (tab2 ![1, 0] 0 0 0) x y = ![x 0 * y 0, 0] := by
  funext k; fin_cases k <;> simp [mul2_apply, tab2]

def bs (s : ℂ) : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![s, 1]]

theorem bs_mb (s : ℂ) : IsMultBasis (tab2 ![1, 0] 0 0 0) (bs s) := by
  refine ⟨li_of_det (by simp [bs]), fun i j => ⟨0, ?_⟩⟩
  fin_cases i <;> fin_cases j
  · exact ⟨1, by rw [tabT1_mul]; funext k; fin_cases k <;> simp [bs]⟩
  · exact ⟨s, by rw [tabT1_mul]; funext k; fin_cases k <;> simp [bs]⟩
  · exact ⟨s, by rw [tabT1_mul]; funext k; fin_cases k <;> simp [bs]⟩
  · exact ⟨s ^ 2, by rw [tabT1_mul]; funext k; fin_cases k <;> simp [bs, sq]⟩

theorem bs_inj : Injective (fun s : ℂ => Set.range (fun i => ℂ ∙ bs s i)) := by
  intro s s' h
  have hm : (ℂ ∙ bs s 1) ∈ Set.range (fun i => ℂ ∙ bs s' i) := by
    simp only at h; rw [← h]; exact ⟨1, rfl⟩
  obtain ⟨i, hi⟩ := hm
  obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_span_singleton.mp hi
  fin_cases i
  · have := congrFun hu 1; simp [bs] at this
  · have h1 := congrFun hu 1; have h0 := congrFun hu 0
    simp [bs, Units.smul_def] at h1 h0
    rw [h1] at h0; simpa using h0.symm

theorem rem_39.proved : rem_39.Claim := by
  refine ⟨fun n c b hb => extBasis_mb c b hb, ?_, ?_, ?_⟩
  · rw [dsum_C1]
    refine ⟨LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap 0 1), fun x y => ?_⟩
    rw [tabT1_mul]
    funext k; fin_cases k <;> simp [mul2_apply, A12, tab2, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft, Equiv.swap_apply_of_ne_of_ne]
  · rw [NMB, Set.encard_eq_top_iff, dsum_C1]
    refine Set.infinite_of_injective_forall_mem bs_inj (fun s => ⟨bs s, bs_mb s, rfl⟩)
  · have : MBLines (Cn 1) = {{⊤}} := by
      ext L
      simp only [MBLines, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have h0 : b 0 ≠ 0 := hb.1.ne_zero 0
        rw [Set.range_unique]
        congr 1
        rw [eq_top_iff]; intro w _
        rw [Submodule.mem_span_singleton]
        have : b 0 0 ≠ 0 := by
          intro h; apply h0; funext k; rw [Subsingleton.elim k 0]; exact h
        refine ⟨w 0 / b 0 0, ?_⟩
        funext k; rw [Subsingleton.elim k 0]; simp; field_simp
      · rintro rfl
        refine ⟨fun _ => fun _ => 1, ⟨linearIndependent_unique_iff.mpr (by
          intro h; have := congrFun h 0; simp at this), fun i j => ⟨0, 1, ?_⟩⟩, ?_⟩
        · rw [mul_Cn]; funext k; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
        · rw [Set.range_unique]; congr 1
          symm; rw [eq_top_iff]; intro w _
          rw [Submodule.mem_span_singleton]; exact ⟨w 0, by funext k; simp [Subsingleton.elim k 0]⟩
    rw [NMB, this, Set.encard_singleton]
end MBLean
