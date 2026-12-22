import MBLean.T3
import MBLean.S4
import MBLean.Tools
set_option linter.all false
/-! Lemma 21 and Remark 18. -/
namespace MBLean
open Function

/-- An `n`-dimensional algebra embedded in an `n`-dimensional one with a multiplicative basis has
one itself. -/
theorem hasMB_of_embedsT_same {n K : ℕ} {m : Fin K → ℕ} {c d : SCT n K m}
    (he : EmbedsT c d) (hd : HasMultBasisT d) : HasMultBasisT c := by
  obtain ⟨φ, hφ, hhom⟩ := he
  obtain ⟨b, hb⟩ := hd
  let E := LinearEquiv.ofInjectiveEndo φ hφ
  have hE : ∀ x, E x = φ x := fun x => rfl
  refine ⟨fun i => E.symm (b i), hb.1.map' E.symm.toLinearMap (LinearEquiv.ker _), fun s i => ?_⟩
  obtain ⟨k, t, h⟩ := hb.2 s i
  refine ⟨k, t, ?_⟩
  apply E.injective
  rw [hE, hhom, map_smul]
  simp only [← hE, LinearEquiv.apply_symm_apply]
  exact h

theorem hasMB_of_embeds_same {n : ℕ} {c d : SC n} (he : Embeds c d) (hd : HasMultBasis d) :
    HasMultBasis c := by
  obtain ⟨φ, hφ, hhom⟩ := he
  obtain ⟨b, hb⟩ := hd
  let E := LinearEquiv.ofInjectiveEndo φ hφ
  have hE : ∀ x, E x = φ x := fun x => rfl
  refine ⟨fun i => E.symm (b i), hb.1.map' E.symm.toLinearMap (LinearEquiv.ker _), fun i j => ?_⟩
  obtain ⟨k, t, h⟩ := hb.2 i j
  refine ⟨k, t, ?_⟩
  apply E.injective
  rw [hE, hhom, map_smul]
  simp only [← hE, LinearEquiv.apply_symm_apply]
  exact h

theorem rem_18.proved : rem_18.Claim :=
  ⟨KA1 1, KA1_noMB 1, fun d hd he => KA1_noMB 1 (hasMB_of_embeds_same he hd)⟩

/-- The witness operation of arity `M`: `μ(x₁,…,x_M) = x₁(1)⋯x_{M-1}(1) · (x_M(1), x_M(1)+x_M(2))`. -/
def wop (M : ℕ) : SCm 2 M := fun i k =>
  if ∀ r : Fin M, r.val ≠ M - 1 → i r = 0 then
    (if ∀ r : Fin M, r.val = M - 1 → i r = 0 then 1 else if k = 1 then 1 else 0)
  else 0

theorem top_wop {K : ℕ} {m : Fin K → ℕ} (c : SCT 2 K m) (s : Fin K) (hs : c s = wop (m s))
    (hm : 1 ≤ m s) (x y : Fin 2 → ℂ) :
    Top c s ⟨m s - 1, by omega⟩ x y = x 0 ^ (m s - 1) • ![y 0, y 0 + y 1] := by
  classical
  set M := m s
  set r : Fin M := ⟨M - 1, by omega⟩
  let u : Fin 2 → Fin M → Fin 2 := fun j => update (fun _ => 0) r j
  have hu : u 0 ≠ u 1 := by intro h; have := congrFun h r; simp [u] at this
  have hprod : ∀ j, (∏ r' ∈ Finset.univ \ {r}, x (u j r')) = x 0 ^ (M - 1) := by
    intro j
    rw [Finset.prod_congr rfl (g := fun _ => x 0)]
    · rw [Finset.prod_const, Finset.card_sdiff_of_subset (by simp), Finset.card_univ,
        Fintype.card_fin, Finset.card_singleton]
    · intro r' hr'
      have : r' ≠ r := by simpa using hr'
      simp [u, update_of_ne this]
  have hw : ∀ i k, wop M i k ≠ 0 → i = u 0 ∨ i = u 1 := by
    intro i k hik
    by_cases h1 : ∀ r : Fin M, r.val ≠ M - 1 → i r = 0
    · have : i = u (i r) := by
        funext r'; by_cases h : r' = r
        · subst h; simp [u]
        · simp only [u, update_of_ne h]; exact h1 r' (fun e => h (Fin.ext e))
      rcases Fin.exists_fin_two.mp ⟨i r, rfl⟩ with h0 | h0 <;> [left; right] <;> rw [this, h0]
    · exact absurd (by simp [wop, h1]) hik
  funext k
  rw [top_apply, hs]
  rw [Finset.sum_eq_add_of_mem (u 0) (u 1) (Finset.mem_univ _) (Finset.mem_univ _) hu]
  · rw [hprod, hprod]
    have h0 : u 0 r = 0 := by simp [u]
    have h1 : u 1 r = 1 := by simp [u]
    have hw0 : wop M (u 0) k = 1 := by
      simp only [wop]; rw [if_pos, if_pos]
      · intro r' _; by_cases h : r' = r
        · subst h; simp [u]
        · simp [u, update_of_ne h]
      · intro r' _; by_cases h : r' = r
        · subst h; simp [u]
        · simp [u, update_of_ne h]
    have hw1 : wop M (u 1) k = if k = 1 then 1 else 0 := by
      simp only [wop]; rw [if_pos, if_neg]
      · intro hall; have := hall r rfl; simp [u] at this
      · intro r' hr'; have : r' ≠ r := fun e => hr' (by rw [e])
        simp [u, update_of_ne this]
    rw [hw0, hw1, h0, h1]
    fin_cases k <;> simp <;> ring
  · intro i _ hi
    by_cases h : wop M i k = 0
    · exact mul_eq_zero_of_right _ h
    · exact absurd (hw i k h) (by tauto)

/-- The witness algebra of Lemma 21: the operation `0` is `wop`, the others are zero. -/
def wit21 (K : ℕ) (m : Fin K → ℕ) (hK : 0 < K) : SCT 2 K m :=
  fun s => if s = ⟨0, hK⟩ then wop (m s) else 0

theorem wit21_noMB (K : ℕ) (m : Fin K → ℕ) (hK : 0 < K) (hm : ∀ s, 2 ≤ m s) :
    ¬ HasMultBasisT (wit21 K m hK) := by
  apply cor_44.proved
  refine ⟨U0 2, U0_ne_top 2, fun x hx => ?_⟩
  rw [SetLike.mem_coe, mem_U0]
  by_contra hx0
  set s0 : Fin K := ⟨0, hK⟩
  have hs : wit21 K m hK s0 = wop (m s0) := by simp [wit21, s0]
  have hT := top_wop (wit21 K m hK) s0 hs (by have := hm s0; omega) x
  set l := x 0 ^ (m s0 - 1)
  have hl : l ≠ 0 := pow_ne_zero _ hx0
  have nj := hx s0 ⟨m s0 - 1, by have := hm s0; omega⟩ l hl ![1, 0]
  rw [hT, hT] at nj
  have := congrFun (nj (by funext k; fin_cases k <;> simp <;> ring)) 1
  simp at this
  exact hl this

theorem nt_nonempty (K : ℕ) (m : Fin K → ℕ) (hm : ∀ s, 2 ≤ m s) :
    4 ∈ {N | ∀ c : SCT 2 K m, ∃ d : SCT N K m, HasMultBasisT d ∧ EmbedsT c d} :=
  fun c => thm_17.proved 2 K m hm c

theorem lem_21.proved : lem_21.Claim := by
  intro K m hK hm
  refine ⟨⟨wit21 K m hK, wit21_noMB K m hK hm⟩, ?_⟩
  apply le_csInf ⟨4, nt_nonempty K m hm⟩
  intro N hN
  by_contra hlt
  obtain ⟨d, hd, φ, hφ, hhom⟩ := hN (wit21 K m hK)
  have hle := LinearMap.finrank_le_finrank_of_injective hφ
  simp at hle
  have hN2 : N = 2 := by omega
  subst hN2
  exact wit21_noMB K m hK hm (hasMB_of_embedsT_same ⟨φ, hφ, hhom⟩ hd)
end MBLean
