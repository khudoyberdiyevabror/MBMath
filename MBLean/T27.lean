import MBLean.T26
/-! # Theorem 29: assembly (dimension bound, generic non-embeddability, `N_τ(2) = 4`). -/
set_option linter.all false
namespace MBLean
open MvPolynomial

theorem zdim_le_of_charts' {ι J P : Type*} [Fintype J] [Fintype P] {S : Set (ι → ℂ)}
    (N : J → ι → MvPolynomial P ℂ) (D : J → MvPolynomial P ℂ)
    (hS : ∀ s ∈ S, ∃ j p, eval p (D j) ≠ 0 ∧ s = fun i => eval p (N j i) / eval p (D j)) :
    zdim S ≤ Fintype.card P := by
  let eP := Fintype.equivFin P
  let eJ := Fintype.equivFin J
  refine zdim_le_of_charts (n := Fintype.card J) (fun j i => rename eP (N (eJ.symm j) i))
    (fun j => rename eP (D (eJ.symm j))) fun s hs => ?_
  obtain ⟨j, p, h1, h2⟩ := hS s hs
  refine ⟨eJ j, p ∘ eP.symm, ?_, ?_⟩
  · simpa [eval_rename, Function.comp_def] using h1
  · simpa [eval_rename, Function.comp_def] using h2

theorem generic_of_charts' {ι J P : Type*} [Fintype ι] [Fintype J] [Fintype P] {S : Set (ι → ℂ)}
    (hm : Fintype.card P < Fintype.card ι)
    (N : J → ι → MvPolynomial P ℂ) (D : J → MvPolynomial P ℂ)
    (hS : ∀ s ∈ S, ∃ j p, eval p (D j) ≠ 0 ∧ s = fun i => eval p (N j i) / eval p (D j)) :
    GenericNot S Set.univ := by
  let eP := Fintype.equivFin P
  let eJ := Fintype.equivFin J
  refine generic_of_charts (n := Fintype.card J) hm (fun j i => rename eP (N (eJ.symm j) i))
    (fun j => rename eP (D (eJ.symm j))) fun s hs => ?_
  obtain ⟨j, p, h1, h2⟩ := hS s hs
  refine ⟨eJ j, p ∘ eP.symm, ?_, ?_⟩
  · simpa [eval_rename, Function.comp_def] using h1
  · simpa [eval_rename, Function.comp_def] using h2

theorem sum_ell {K : ℕ} (m : Fin K → ℕ) : ∑ s, ell m s + 3 * nbin m = Dτ m := by
  simp only [nbin, Dτ, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold ell; split_ifs with h <;> simp [h]

theorem card_Par {K : ℕ} (m : Fin K → ℕ) : Fintype.card (Par m) = 3 + ∑ s, ell m s := by
  simp [Par, Fintype.card_sum, Fintype.card_sigma]

theorem card_ιc {K : ℕ} (m : Fin K → ℕ) : Fintype.card (ιc m) = Dτ m := by
  simp [ιc, Dτ, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, pow_succ]

/-- An algebra embeddable into an `N`-dimensional algebra with a multiplicative basis, `N ≤ 3`, is
embeddable into a 3-dimensional one (pad the frame of Lemma 20 by zero forms). -/
theorem emb_pad {K : ℕ} (m : Fin K → ℕ) (hm : ∀ s, 2 ≤ m s) (N : ℕ) (hN : N ≤ 3) (c : SCT 2 K m)
    (h : ∃ d : SCT N K m, HasMultBasisT d ∧ EmbedsT c d) : ptT c ∈ Emb3 m := by
  refine ⟨c, rfl, ?_⟩
  obtain ⟨φ, hspan, κ, hcrit⟩ := (lem_20.proved 2 N K m hm c).mp h
  apply (lem_20.proved 2 3 K m hm c).mpr
  let up : Fin N → Fin 3 := Fin.castLE hN
  let φ' : Fin 3 → Module.Dual ℂ (Fin 2 → ℂ) := fun l => if h : (l : ℕ) < N then φ ⟨l, h⟩ else 0
  have hφ' : ∀ i : Fin N, φ' (up i) = φ i := fun i => by simp [φ', up, i.2]
  let κ' : ∀ s, (Fin (m s) → Fin 3) → Fin 3 := fun s i' =>
    if h : ∀ r, (i' r : ℕ) < N then up (κ s (fun r => ⟨i' r, h r⟩)) else 2
  refine ⟨φ', ?_, κ', fun s l => ?_⟩
  · rw [eq_top_iff, ← hspan]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨up i, hφ' i⟩
  · by_cases hl : (l : ℕ) < N
    · obtain ⟨lam, hlam⟩ := hcrit s ⟨l, hl⟩
      refine ⟨fun i' => if h : ∀ r, (i' r : ℕ) < N then lam (fun r => ⟨i' r, h r⟩) else 0, fun u => ?_⟩
      have hl' : φ' l = φ ⟨l, hl⟩ := by simp [φ', hl]
      rw [hl', hlam u]
      refine Fintype.sum_of_injective (fun i r => up (i r)) ?_ _ _ ?_ ?_
      · intro i j hij
        funext r
        have := congrFun hij r
        exact Fin.castLE_injective hN this
      · intro i' hi'
        have hn : ¬ ∀ r, (i' r : ℕ) < N := by
          intro h
          exact hi' ⟨fun r => ⟨i' r, h r⟩, by funext r; simp [up]⟩
        simp [hn]
      · intro i
        have hall : ∀ r, ((up (i r) : Fin 3) : ℕ) < N := fun r => by simp [up]
        have hlow : (fun r => (⟨(up (i r) : ℕ), hall r⟩ : Fin N)) = i := by funext r; simp [up]
        have hk : κ' s (fun r => up (i r)) = up (κ s i) := by
          simp only [κ', dif_pos hall, hlow]
        have heq : (up (κ s i) = l) ↔ (κ s i = ⟨l, hl⟩) := by
          constructor
          · intro h; ext; simpa [up] using congrArg Fin.val h
          · intro h; ext; simp [up, h]
        simp only [hk, dif_pos hall, hlow]
        by_cases hc : κ s i = ⟨l, hl⟩
        · rw [if_pos hc, if_pos (heq.mpr hc)]
          simp only [tens, hφ']
        · rw [if_neg hc, if_neg (fun h => hc (heq.mp h))]
    · refine ⟨0, fun u => ?_⟩
      simp [φ', hl]

theorem NT_eq_four {K : ℕ} (m : Fin K → ℕ) (hm : ∀ s, 2 ≤ m s) (hg : GenericNot (Emb3 m) Set.univ) :
    NT K m 2 = 4 := by
  have h4 : 4 ∈ {N | ∀ c : SCT 2 K m, ∃ d : SCT N K m, HasMultBasisT d ∧ EmbedsT c d} :=
    fun c => thm_17.proved 2 K m hm c
  apply le_antisymm (Nat.sInf_le h4)
  by_contra hlt
  push Not at hlt
  have hmem := Nat.sInf_mem ⟨4, h4⟩
  obtain ⟨P, ⟨x, -, hx⟩, hP⟩ := hg
  apply hx
  apply hP
  let c : SCT 2 K m := fun s a k => x ⟨s, (a, k)⟩
  exact emb_pad m hm (NT K m 2) (by unfold NT; omega) c (hmem c)

theorem thm_29.proved : thm_29.Claim := by
  intro K m hm hb
  have hch := emb3_charts m hm
  have hz : zdim (Emb3 m) ≤ Fintype.card (Par m) := zdim_le_of_charts' (Num m) (Den m) hch
  have hs := sum_ell m
  have hcard : Fintype.card (Par m) = Dτ m - 3 * nbin m + 3 := by
    rw [card_Par]; omega
  have hgen : GenericNot (Emb3 m) Set.univ := by
    refine generic_of_charts' ?_ (Num m) (Den m) hch
    rw [card_Par, card_ιc]; omega
  refine ⟨emb3_constr m hm, ?_, hgen, NT_eq_four m hm hgen⟩
  rw [hcard] at hz
  exact hz
end MBLean
