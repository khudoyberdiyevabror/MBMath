import MBLean.T20
import MBLean.T15
/-! # Corollary 15: the algebras of Table 2 without a multiplicative basis. -/
set_option linter.all false
namespace MBLean
open Matrix

def RL (k : Fin 25) (α β : ℂ) (L : KVLabel) : Prop :=
  IsoKV (row k α β) L ∧ ¬ NoMB15 L ∧ (k.val < 16 → ∀ a b c d, L ≠ .E1 a b c d)

theorem quad_root (a b c : ℂ) (ha : a ≠ 0) : ∃ x, a * x ^ 2 + b * x + c = 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) two_pos
  exact ⟨(-b + r) / (2 * a), by field_simp; linear_combination hr⟩

theorem rl_lt {k : Fin 25} {α β : ℂ} {L : KVLabel} (h : IsoKV (row k α β) L) (hn : ¬ NoMB15 L)
    (hE : ∀ a b c d, L ≠ .E1 a b c d) : RL k α β L := ⟨h, hn, fun _ => hE⟩

theorem rl_ge {k : Fin 25} {α β : ℂ} {L : KVLabel} (h : IsoKV (row k α β) L) (hn : ¬ NoMB15 L)
    (hk : 16 ≤ k.val) : RL k α β L := ⟨h, hn, fun h' => absurd h' (by omega)⟩

theorem nE1 (a b c d : ℂ) (hk : 16 ≤ (k : Fin 25).val) (α β : ℂ) (h : Iso (KE1 a b c d) (row k α β)) :
    ¬ NoMB15 (.E1 a b c d) := by
  simp only [NoMB15, not_not]; exact ⟨k, α, β, hk, h⟩

macro "ne1" : tactic => `(tactic| (intro _ _ _ _ h; cases h))

theorem rl0 (α β : ℂ) : ∃ L, RL 0 α β L := ⟨_, rl_lt e01 (by simp [NoMB15]) (by ne1)⟩
theorem rl1 (α β : ℂ) : ∃ L, RL 1 α β L := by
  by_cases h : α = -1
  · subst h; exact ⟨_, rl_lt e02m (by simp [NoMB15]) (by ne1)⟩
  · exact ⟨_, rl_lt (e02 α h) (by simp [NoMB15]) (by ne1)⟩
theorem rl2 (α β : ℂ) : ∃ L, RL 2 α β L := ⟨_, rl_lt e03 (by simp [NoMB15]) (by ne1)⟩
theorem rl3 (α β : ℂ) : ∃ L, RL 3 α β L := ⟨_, rl_lt e04 (by simp [NoMB15]; norm_num) (by ne1)⟩
theorem rl4 (α β : ℂ) : ∃ L, RL 4 α β L := ⟨_, rl_lt e05 (by simp [NoMB15]) (by ne1)⟩
theorem rl5 (α β : ℂ) : ∃ L, RL 5 α β L := ⟨_, rl_lt e06 (by simp [NoMB15]) (by ne1)⟩
theorem rl6 (α β : ℂ) : ∃ L, RL 6 α β L := ⟨_, rl_lt e07 (by simp [NoMB15, E3occ]) (by ne1)⟩
theorem rl7 (α β : ℂ) : ∃ L, RL 7 α β L := by
  by_cases h : α = -1
  · subst h; exact ⟨_, rl_lt e08m (by simp [NoMB15]) (by ne1)⟩
  · exact ⟨_, rl_lt (e08 α h) (by simp [NoMB15]) (by ne1)⟩
theorem rl8 (α β : ℂ) : ∃ L, RL 8 α β L := by
  by_cases h0 : α = 0
  · subst h0; exact ⟨_, rl_lt e09z (by simp [NoMB15]) (by ne1)⟩
  by_cases h1 : α = -1/4
  · subst h1; exact ⟨_, rl_lt e09m (by simp [NoMB15]) (by ne1)⟩
  obtain ⟨γ, hγ⟩ := quad_root α (2 * α + 1) α h0
  exact ⟨_, rl_lt (e09 α γ h0 h1 (by linear_combination hγ))
    (by simp only [NoMB15]; rintro ⟨h, -⟩; apply h; unfold E3occ
        right; right; right; right; right; left; exact ⟨by ring, rfl⟩) (by ne1)⟩
theorem rl9 (α β : ℂ) : ∃ L, RL 9 α β L := by
  by_cases h : α ^ 2 = -4
  · exact ⟨_, rl_lt (e10m α h) (by simp [NoMB15]) (by ne1)⟩
  obtain ⟨γ, hγ⟩ := quad_root 1 (α ^ 2 + 2) 1 one_ne_zero
  exact ⟨_, rl_lt (e10 α γ h (by linear_combination hγ))
    (by simp only [NoMB15]; rintro ⟨h, -⟩; apply h; unfold E3occ
        right; right; right; right; right; right; exact ⟨rfl, rfl⟩) (by ne1)⟩
theorem rl10 (α β : ℂ) : ∃ L, RL 10 α β L := by
  by_cases h : α = -1
  · subst h; exact ⟨_, rl_lt e11m (by simp [NoMB15]) (by ne1)⟩
  · exact ⟨_, rl_lt (e11 α h) (by simp [NoMB15, E3occ]) (by ne1)⟩
theorem rl11 (α β : ℂ) : ∃ L, RL 11 α β L := by
  by_cases h : α + β = 1
  · have hb : β = 1 - α := by linear_combination h
    subst hb; exact ⟨_, rl_lt (e12e α) (by simp [NoMB15]) (by ne1)⟩
  · exact ⟨_, rl_lt (e12 α β h) (by simp [NoMB15]) (by ne1)⟩
theorem rl12 (α β : ℂ) : ∃ L, RL 12 α β L := by
  by_cases h0 : α = 0
  · subst h0; exact ⟨_, rl_lt e13z (by simp [NoMB15]) (by ne1)⟩
  by_cases h1 : α = 1
  · subst h1; exact ⟨_, rl_lt e13a (by simp [NoMB15]) (by ne1)⟩
  exact ⟨_, rl_lt (e13 α h0 h1) (by simp [NoMB15, E3occ]) (by ne1)⟩
theorem rl13 (α β : ℂ) : ∃ L, RL 13 α β L := by
  by_cases h0 : α = 0
  · subst h0; exact ⟨_, rl_lt e14z (by simp [NoMB15]) (by ne1)⟩
  by_cases h1 : α = 1
  · subst h1; exact ⟨_, rl_lt e14a (by simp [NoMB15]) (by ne1)⟩
  exact ⟨_, rl_lt (e14 α h0 h1) (by simp [NoMB15, E3occ]) (by ne1)⟩
theorem rl14 (α β : ℂ) : ∃ L, RL 14 α β L := by
  by_cases h : α = -1
  · subst h; exact ⟨_, rl_lt e15m (by simp [NoMB15]) (by ne1)⟩
  · exact ⟨_, rl_lt (e15 α h) (by simp [NoMB15]) (by ne1)⟩
theorem rl15 (α β : ℂ) : ∃ L, RL 15 α β L := by
  by_cases h4 : (α + β) ^ 2 = 4
  · by_cases hab : α = β
    · subst hab
      have : (α - 1) * (α + 1) = 0 := by linear_combination h4 / 4
      rcases mul_eq_zero.mp this with h | h
      · have : α = 1 := by linear_combination h
        subst this; exact ⟨_, rl_lt e16a (by simp [NoMB15]) (by ne1)⟩
      · have : α = -1 := by linear_combination h
        subst this; exact ⟨_, rl_lt e16b (by simp [NoMB15]) (by ne1)⟩
    · exact ⟨_, rl_lt (e16d α β h4 hab) (by simp [NoMB15]) (by ne1)⟩
  · obtain ⟨a, ha⟩ := quad_root (4 - (α + β) ^ 2) ((α + β) ^ 2 - 4) (1 - α * β)
      (by intro h; apply h4; linear_combination -h)
    exact ⟨_, rl_lt (e16 α β a h4 (by linear_combination ha)) (by simp [NoMB15]) (by ne1)⟩

theorem rlE {k : Fin 25} {α β a b c d : ℂ} (hk : 16 ≤ k.val) (h : IsoKV (row k α β) (.E1 a b c d)) :
    RL k α β (.E1 a b c d) := rl_ge h (nE1 a b c d hk α β h.2.symm) hk

theorem nE2 {a b c : ℂ} (h : E2occ a b c) : ¬ NoMB15 (.E2 a b c) := by
  simp only [NoMB15, not_not]; exact h
theorem nE3 {a b c : ℂ} (h : E3occ a b c) : ¬ NoMB15 (.E3 a b c) := by
  simp only [NoMB15]; rintro ⟨h', -⟩; exact h' h

theorem rl16 (α β : ℂ) : ∃ L, RL 16 α β L := by
  by_cases h0 : β = 0
  · subst h0
    by_cases h4 : α ^ 2 = 4
    · have : (α - 2) * (α + 2) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp this with h | h
      · have : α = 2 := by linear_combination h
        subst this; exact ⟨_, rl_ge e17p (by simp [NoMB15]) (by decide)⟩
      · have : α = -2 := by linear_combination h
        subst this; exact ⟨_, rl_ge e17m (by simp [NoMB15]) (by decide)⟩
    · obtain ⟨a, ha⟩ := quad_root (4 - α ^ 2) (α ^ 2 - 4) 1 (by intro h; apply h4; linear_combination -h)
      exact ⟨_, rl_ge (e17o α a h4 ha) (by simp [NoMB15]) (by decide)⟩
  by_cases h1 : β = 1
  · subst h1
    by_cases hα : α = 0
    · subst hα; exact ⟨_, rl_ge e17z (by simp [NoMB15]) (by decide)⟩
    · exact ⟨_, rl_ge (e17a α hα) (nE2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)⟩
  by_cases h4 : α ^ 2 = 4 * (1 - β)
  · exact ⟨_, rl_ge (e17d α β h4 h0 h1)
      (nE2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by field_simp; ring⟩))))) (by decide)⟩
  obtain ⟨t, ht⟩ := quad_root (β ^ 2) (β * (α ^ 2 - 2)) (1 - α ^ 2 * β) (pow_ne_zero 2 h0)
  exact ⟨_, rlE (by decide) (e17 α β t h0 h1 h4 (by linear_combination ht))⟩

theorem rl17 (α β : ℂ) : ∃ L, RL 17 α β L := by
  by_cases h0 : α = 0
  · subst h0
    by_cases h4 : β ^ 2 = 4
    · have : (β - 2) * (β + 2) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp this with h | h
      · have : β = 2 := by linear_combination h
        subst this; exact ⟨_, rl_ge e18p (by simp [NoMB15]) (by decide)⟩
      · have : β = -2 := by linear_combination h
        subst this; exact ⟨_, rl_ge e18m (by simp [NoMB15]) (by decide)⟩
    · obtain ⟨a, ha⟩ := quad_root (4 - β ^ 2) (β ^ 2 - 4) 1 (by intro h; apply h4; linear_combination -h)
      exact ⟨_, rl_ge (e18o β a h4 ha) (by simp [NoMB15]) (by decide)⟩
  by_cases h1 : α = 1
  · subst h1
    by_cases hβ : β = 0
    · subst hβ; exact ⟨_, rl_ge e18z (by simp [NoMB15]) (by decide)⟩
    · exact ⟨_, rl_ge (e18a β hβ) (nE2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)⟩
  by_cases h4 : β ^ 2 = 4 * (1 - α)
  · exact ⟨_, rl_ge (e18d α β h4 h0 h1)
      (nE2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by field_simp; ring⟩)))))) (by decide)⟩
  obtain ⟨u, hu⟩ := quad_root (α ^ 2) (α * (β ^ 2 - 2)) (1 - α * β ^ 2) (pow_ne_zero 2 h0)
  exact ⟨_, rlE (by decide) (e18 α β u h0 h1 h4 (by linear_combination hu))⟩

theorem rl18 (α β : ℂ) : ∃ L, RL 18 α β L := by
  by_cases h0 : α + β = 0
  · have : β = -α := by linear_combination h0
    subst this; exact ⟨_, rl_ge (e19n α) (by simp [NoMB15]; intro; ring) (by decide)⟩
  by_cases h1 : α + β = 1
  · have : β = 1 - α := by linear_combination h1
    subst this; exact ⟨_, rl_ge (e19c α) (by simp [NoMB15]) (by decide)⟩
  exact ⟨_, rlE (by decide) (e19 α β h0 h1)⟩

theorem rl19 (α β : ℂ) : ∃ L, RL 19 α β L := by
  by_cases h1 : α + β = 1
  · have : β = 1 - α := by linear_combination h1
    subst this; exact ⟨_, rl_ge (e20e α) (nE2 (Or.inl ⟨rfl, rfl⟩)) (by decide)⟩
  exact ⟨_, rlE (by decide) (e20 α β h1)⟩

theorem rl20 (α β : ℂ) : ∃ L, RL 20 α β L := by
  by_cases ha : α = 1
  · subst ha
    by_cases hb : β = 1
    · subst hb; exact ⟨_, rl_ge e21c (by simp [NoMB15]) (by decide)⟩
    · exact ⟨_, rl_ge (e21b β hb).1 (nE2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)⟩
  by_cases hb : β = 1
  · subst hb; exact ⟨_, rl_ge (e21b α ha).2 (nE2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)⟩
  by_cases hab : α * β = 1
  · have h0 : α ≠ 0 := by rintro rfl; simp at hab
    have : β = α⁻¹ := by field_simp; linear_combination hab
    subst this; exact ⟨_, rl_ge (e21d α h0 ha) (nE3 (Or.inl ⟨rfl, rfl⟩)) (by decide)⟩
  exact ⟨_, rlE (by decide) (e21 α β ha hb hab)⟩

theorem rl21 (α β : ℂ) : ∃ L, RL 21 α β L := by
  by_cases ha : α = 1
  · subst ha
    by_cases hb : β = 1
    · subst hb; exact ⟨_, rl_ge e22c (by simp [NoMB15]) (by decide)⟩
    · exact ⟨_, rl_ge (e22b β hb).1 (nE2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)⟩
  by_cases hb : β = 1
  · subst hb; exact ⟨_, rl_ge (e22b α ha).2 (nE2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)⟩
  by_cases hab : α * β = 1
  · have h0 : α ≠ 0 := by rintro rfl; simp at hab
    have : β = α⁻¹ := by field_simp; linear_combination hab
    subst this; exact ⟨_, rl_ge (e22d α h0 ha) (nE3 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)⟩
  exact ⟨_, rlE (by decide) (e22 α β ha hb hab)⟩

theorem rl22 (α β : ℂ) : ∃ L, RL 22 α β L := by
  by_cases hσ : 4 * (α + β) ^ 3 = 27
  · have hσ0 : α + β ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
    refine ⟨_, rl_ge (e23d α β hσ) (nE2 ?_) (by decide)⟩
    right; right; right; right; right; left
    constructor <;> field_simp <;> ring
  obtain ⟨t₁, t₂, t₃, s1, s2, s3⟩ := roots24 (α + β) 0
  have hd := delta24 (α + β) 0 t₁ t₂ t₃ s1 s2 s3
  have hx : t₁ ≠ t₂ := by
    rintro rfl; apply hσ; simp only [Δ24] at hd; linear_combination hd
  have e1 := vieta_root (α + β) 0 t₁ t₂ t₃ s1 s2 s3
  have e2 := vieta_root (α + β) 0 t₂ t₁ t₃ (by linear_combination s1) (by linear_combination s2)
    (by linear_combination s3)
  exact ⟨_, rlE (by decide) (e23 α β t₁ t₂ hσ hx (by linear_combination e1) (by linear_combination e2))⟩

theorem cube27 (α β : ℂ) (hΔ : Δ24 α β = 0) (h9 : α * β = 9) : α ^ 3 = -27 ∧ β ^ 3 = -27 := by
  simp only [Δ24] at hΔ
  have hs : α ^ 3 + β ^ 3 = -54 := by
    have : α ^ 2 * β ^ 2 = 81 := by rw [← mul_pow, h9]; norm_num
    linear_combination hΔ / 4 - this / 4 - 18 * h9 / 4
  have hp : α ^ 3 * β ^ 3 = 729 := by rw [← mul_pow, h9]; norm_num
  have : (α ^ 3 + 27) ^ 2 = 0 := by linear_combination α ^ 3 * hs - hp
  have ha := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact ⟨by linear_combination ha, by linear_combination hs - ha⟩

theorem two24 (α β : ℂ) (hab : α * β ≠ 1) :
    ∃ θ₁ θ₂, TwoRoots24 α β θ₁ θ₂ := by
  obtain ⟨t₁, t₂, t₃, s1, s2, s3⟩ := roots24 α β
  have o1 := one_add24 α β t₁ hab (vieta_root α β t₁ t₂ t₃ s1 s2 s3)
  have o2 := one_add24 α β t₂ hab (vieta_root α β t₂ t₁ t₃ (by linear_combination s1)
    (by linear_combination s2) (by linear_combination s3))
  have o3 := one_add24 α β t₃ hab (vieta_root α β t₃ t₁ t₂ (by linear_combination s1)
    (by linear_combination s2) (by linear_combination s3))
  exact ⟨_, _, _, cub24 α β t₁ t₂ t₃ s1 s2 s3 o1 o2 o3⟩

theorem rl23 (α β : ℂ) : ∃ L, RL 23 α β L := by
  by_cases hab : α * β = 1
  · have h0 : α ≠ 0 := by rintro rfl; simp at hab
    have : β = α⁻¹ := by field_simp; linear_combination hab
    subst this
    by_cases h3 : α ^ 3 = 1
    · exact ⟨_, rl_ge (e24u α h3).1 (by simp [NoMB15]) (by decide)⟩
    · exact ⟨_, rl_ge (e24s α h0 h3) (nE3 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)⟩
  by_cases hΔ : Δ24 α β = 0
  · by_cases h9 : α * β = 9
    · obtain ⟨ha, hb⟩ := cube27 α β hΔ h9
      exact ⟨_, rl_ge (e24c α β ha hb h9).1 (by simp [NoMB15]) (by decide)⟩
    · refine ⟨_, rl_ge (e24d α β hΔ hab h9).1 (nE2 ?_) (by decide)⟩
      right; right; right; right; right; right; left
      refine ⟨rfl, rfl, ?_⟩; intro h; apply hab; linear_combination 4 * h
  obtain ⟨θ₁, θ₂, hT⟩ := two24 α β hab
  exact ⟨_, rlE (by decide) (e24g α β θ₁ θ₂ hab hΔ hT).1⟩

theorem rl24 (α β : ℂ) : ∃ L, RL 24 α β L := by
  by_cases hab : α * β = 1
  · have h0 : α ≠ 0 := by rintro rfl; simp at hab
    have : β = α⁻¹ := by field_simp; linear_combination hab
    subst this
    by_cases h3 : α ^ 3 = 1
    · exact ⟨_, rl_ge (e24u α h3).2.2.1 (by simp [NoMB15]) (by decide)⟩
    · exact ⟨_, rl_ge (e25s α h0 h3) (nE3 (Or.inl ⟨rfl, rfl⟩)) (by decide)⟩
  by_cases hΔ : Δ24 α β = 0
  · by_cases h9 : α * β = 9
    · obtain ⟨ha, hb⟩ := cube27 α β hΔ h9
      exact ⟨_, rl_ge (e24c α β ha hb h9).2 (by simp [NoMB15]) (by decide)⟩
    · refine ⟨_, rl_ge (e24d α β hΔ hab h9).2 (nE2 ?_) (by decide)⟩
      right; right; right; right; right; right; right
      refine ⟨rfl, rfl, ?_⟩; intro h; apply hab; linear_combination 4 * h
  obtain ⟨θ₁, θ₂, hT⟩ := two24 α β hab
  exact ⟨_, rlE (by decide) (e24g α β θ₁ θ₂ hab hΔ hT).2⟩

theorem rowLabel (k : Fin 25) (α β : ℂ) : ∃ L, RL k α β L := by
  fin_cases k
  exacts [rl0 α β, rl1 α β, rl2 α β, rl3 α β, rl4 α β, rl5 α β, rl6 α β, rl7 α β, rl8 α β,
    rl9 α β, rl10 α β, rl11 α β, rl12 α β, rl13 α β, rl14 α β, rl15 α β, rl16 α β, rl17 α β,
    rl18 α β, rl19 α β, rl20 α β, rl21 α β, rl22 α β, rl23 α β, rl24 α β]
theorem e3swap (a b c : ℂ) (hc : c ≠ 0) : Iso (KE3 a b c) (KE3 b a c⁻¹) := by
  refine iso_of_tabIn ![![0, 1], ![1, 0]] (li_of_det (by simp)) ?_
  intro i j; funext l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [mul2_apply, KE3, tab2, Fin.sum_univ_two] <;> field_simp <;> ring

theorem solveΔ (p : ℂ) : ∃ α β : ℂ, α * β = p ∧ Δ24 α β = 0 := by
  have hX : ∃ X : ℂ, X ≠ 0 ∧ 4 * X ^ 2 + (p ^ 2 + 18 * p - 27) * X + 4 * p ^ 3 = 0 := by
    by_cases hp : p = 0
    · subst hp; exact ⟨27 / 4, by norm_num, by norm_num⟩
    · obtain ⟨X, hX⟩ := quad_root 4 (p ^ 2 + 18 * p - 27) (4 * p ^ 3) (by norm_num)
      refine ⟨X, ?_, hX⟩
      rintro rfl; apply hp; simp at hX; exact hX
  obtain ⟨X, hX0, hXe⟩ := hX
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq X (by norm_num : 0 < 3)
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα; exact hX0 hα.symm
  refine ⟨α, p / α, by field_simp, ?_⟩
  have : Δ24 α (p / α) = (4 * X ^ 2 + (p ^ 2 + 18 * p - 27) * X + 4 * p ^ 3) / X := by
    simp only [Δ24]; rw [← hα]; field_simp; ring
  rw [this, hXe, zero_div]

theorem ofKV {k : Fin 25} {α β : ℂ} {L : KVLabel} (h : IsoKV (row k α β) L) :
    ∃ k α β, Iso (KV L) (row k α β) := ⟨k, α, β, h.2.symm⟩

theorem e3form (a b c : ℂ) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (h : E3occ a b c) :
    ∃ k α β, Iso (KV (.E3 a b c)) (row k α β) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hab, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hbc⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ofKV (k := 20) (e21d c hc0 hc1)
  · exact ofKV (k := 21) (e22d c hc0 hc1)
  · rw [hab]
    by_cases hb : b = 1
    · subst hb; exact ofKV (k := 6) (α := 0) (β := 0) e07
    · have h1 : 1 - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      have hne : b / (1 - b) ≠ -1 := by
        intro h; field_simp at h; have : (1 : ℂ) = 0 := by linear_combination h
        norm_num at this
      have := e11 (b / (1 - b)) hne
      have e : b / (1 - b) / (b / (1 - b) + 1) = b := by
        have : b / (1 - b) + 1 = 1 / (1 - b) := by field_simp; ring
        rw [this]; field_simp
      rw [e] at this
      exact ofKV (k := 10) (β := 0) this
  · exact ofKV (k := 12) (β := 0) (e13 c hc0 hc1)
  · rw [hbc]; exact ofKV (k := 13) (β := 0) (e14 c hc0 hc1)
  · by_cases hm : c = -1
    · subst hm; norm_num; exact ofKV (k := 6) (α := 0) (β := 0) e07
    · have hc' : c + 1 ≠ 0 := fun h => hm (by linear_combination h)
      have := e09 (-c / (c + 1) ^ 2) c (by simp [hc0, hc'])
        (by intro h; apply hc1; field_simp at h
            have : (c - 1) ^ 2 = 0 := by linear_combination h
            linear_combination (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))
        (by field_simp; ring)
      rw [show -c⁻¹ = -1 / c by ring] at this
      exact ofKV (k := 8) (β := 0) this
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(c + 1) ^ 2 / c) two_pos
    have := e10 r c (by
        rw [hr]; intro h; apply hc1; field_simp at h
        have : (c - 1) ^ 2 = 0 := by linear_combination -h
        linear_combination (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))
      (by rw [hr]; field_simp; ring)
    exact ofKV (k := 9) (β := 0) this

theorem e2form (a b c : ℂ) (hv : b + c ≠ 1) (h : E2occ a b c) :
    ∃ k α β, Iso (KV (.E2 a b c)) (row k α β) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · have := e20e (1 - a); rw [sub_sub_cancel] at this; exact ofKV (k := 19) this
  · exact ofKV (k := 20) (e21b c (by simpa using hv)).1
  · exact ofKV (k := 21) (e22b b (by simpa using hv)).1
  · have hc0 : c ≠ 0 := by rintro rfl; simp at h
    have hc1 : c ≠ 1 := by simpa using hv
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (4 * (1 - c)) two_pos
    have := e17d r c hr hc0 hc1
    rw [show (1 - c) / c = a by field_simp; linear_combination -h] at this
    exact ofKV (k := 16) this
  · have hb0 : b ≠ 0 := by rintro rfl; simp at h
    have hb1 : b ≠ 1 := by simpa using hv
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (4 * (1 - b)) two_pos
    have := e18d b r hr hb0 hb1
    rw [show (2 * b - 1) / b = a by field_simp; linear_combination h] at this
    exact ofKV (k := 17) this
  · obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (27 / 4 : ℂ) (by norm_num : 0 < 3)
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    have := e23d (σ - σ * (a + 1) / 3) (σ * (a + 1) / 3) (by ring_nf; rw [hσ]; norm_num)
    have e1 : σ - σ * (a + 1) / 3 + σ * (a + 1) / 3 = σ := by ring
    rw [e1] at this
    rw [show 3 * (σ * (a + 1) / 3) / σ - 1 = a by field_simp; ring,
      show 3 * (σ * (a + 1) / 3) / (4 * σ) - 1 = (a - 3) / 4 by field_simp; ring,
      show 3 * (σ - σ * (a + 1) / 3) / (4 * σ) - 1 = -(a + 2) / 4 by field_simp; ring] at this
    exact ofKV (k := 22) this
  · have hc2 : c ≠ 2 := by intro h'; apply hv; rw [h']; norm_num
    obtain ⟨α, β, hab, hΔ⟩ := solveΔ (4 * c + 1)
    have := (e24d α β hΔ (by rw [hab]; intro h'; apply h; linear_combination h' / 4)
      (by rw [hab]; intro h'; apply hc2; linear_combination h' / 4)).1
    rw [show (α * β - 1) / 4 = c by rw [hab]; ring] at this
    exact ofKV (k := 23) this
  · have hb2 : b ≠ 2 := by intro h'; apply hv; rw [h']; norm_num
    obtain ⟨α, β, hab, hΔ⟩ := solveΔ (4 * b + 1)
    have := (e24d α β hΔ (by rw [hab]; intro h'; apply h; linear_combination h' / 4)
      (by rw [hab]; intro h'; apply hb2; linear_combination h' / 4)).2
    rw [show (α * β - 1) / 4 = b by rw [hab]; ring] at this
    exact ofKV (k := 24) this

theorem labRow (L : KVLabel) (hv : KVvalid L) (hn : ¬ NoMB15 L) :
    ∃ k α β, Iso (KV L) (row k α β) := by
  cases L with
  | A1 α => simp [NoMB15] at hn
  | A2 => exact ofKV (k := 7) (β := 0) e08m
  | A3 => exact ofKV (k := 4) (α := 0) (β := 0) e05
  | A4 α =>
    simp [NoMB15] at hn; subst hn; exact ofKV (k := 10) (β := 0) e11m
  | B1 α => simp [NoMB15] at hn
  | B2 a =>
    by_cases h : a = 1
    · subst h; exact ofKV (k := 0) (α := 0) (β := 0) e01
    · have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hne : a / (1 - a) ≠ -1 := by
        intro h'; field_simp at h'; have : (1 : ℂ) = 0 := by linear_combination h'
        norm_num at this
      have := e02 (a / (1 - a)) hne
      rw [show a / (1 - a) / (1 + a / (1 - a)) = a by field_simp; ring] at this
      exact ofKV (k := 1) (β := 0) this
  | B3 => exact ofKV (k := 1) (β := 0) e02m
  | C α β =>
    simp [NoMB15] at hn; subst hn; exact ofKV (k := 18) (e19c α)
  | D1 α β =>
    simp only [NoMB15, not_and, not_not] at hn
    by_cases h2 : 2 * α = 1 + β
    · rw [show α = (1 + β) / 2 by linear_combination h2 / 2]; exact ofKV (k := 18) (e19n β)
    · have hb : β = 0 := by by_contra h; exact h2 (hn h)
      subst hb
      by_cases h0 : α = 0
      · subst h0; exact ofKV (k := 12) (β := 0) e13z
      · have hne : 1 / α - 1 ≠ -1 := by intro h; field_simp at h; exact one_ne_zero (by linear_combination h : (1 : ℂ) = 0)
        have := e15 (1 / α - 1) hne
        rw [show 1 / (1 + (1 / α - 1)) = α by field_simp; ring] at this
        exact ofKV (k := 14) (β := 0) this
  | D2 α β =>
    exact ofKV (k := 11) (e12 β α (by simp only [KVvalid] at hv; rwa [add_comm]))
  | D3 α β =>
    simp [NoMB15] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact ofKV (k := 14) (β := 0) e15m
  | D4 α β =>
    simp only [NoMB15, not_and_or, not_not, Prod.mk.injEq] at hn
    rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ofKV (k := 12) (β := 0) e13a
    · exact ofKV (k := 13) (β := 0) e14a
    · exact ofKV (k := 8) (β := 0) e09m
    · exact ofKV (k := 9) (β := 0) (e10m (2 * Complex.I) (by ring_nf; simp [Complex.I_sq]))
  | E1 a b c d =>
    simp only [NoMB15, not_not] at hn
    obtain ⟨k, α, β, -, h⟩ := hn; exact ⟨k, α, β, h⟩
  | E2 a b c =>
    simp only [NoMB15, not_not] at hn
    exact e2form a b c hv hn
  | E3 a b c =>
    simp only [KVvalid] at hv
    obtain ⟨hc0, hc1⟩ := hv
    simp only [NoMB15, not_and_or, not_not] at hn
    rcases hn with h | h
    · exact e3form a b c hc0 hc1 h
    · obtain ⟨k, α, β, hk⟩ := e3form b a c⁻¹ (inv_ne_zero hc0) (by simpa using hc1) h
      exact ⟨k, α, β, (e3swap a b c hc0).trans hk⟩
  | E4 => simp [NoMB15] at hn
  | E5 a =>
    have := e12e (1 - a); rw [sub_sub_cancel] at this
    exact ofKV (k := 11) this

theorem nz_of (c : SC 2) (i j k : Fin 2) (h : c i j k ≠ 0) : NonZeroAlg c :=
  ⟨_, _, fun h' => h (by have := congrFun h' k; rwa [mul_single] at this)⟩

theorem kv_nz (L : KVLabel) : NonZeroAlg (KV L) := by
  cases L with
  | B1 α => exact nz_of _ 0 1 1 (by simp [KV, KB1, tab2])
  | B2 α =>
    by_cases h : α = 1
    · subst h; exact nz_of _ 1 0 0 (by simp [KV, KB2, tab2])
    · exact nz_of _ 0 1 0 (by simp [KV, KB2, tab2]; exact sub_ne_zero.mpr (Ne.symm h))
  | B3 => exact nz_of _ 0 1 1 (by simp [KV, KB3, tab2])
  | A2 => exact nz_of _ 0 0 1 (by simp [KV, KA2, tab2])
  | A3 => exact nz_of _ 0 0 1 (by simp [KV, KA3, tab2])
  | A4 α => exact nz_of _ 0 0 1 (by simp [KV, KA4, tab2])
  | C α β => exact nz_of _ 0 0 1 (by simp [KV, KC, tab2])
  | A1 α => exact nz_of _ 0 0 0 (by simp [KV, KA1, tab2])
  | D1 α β => exact nz_of _ 0 0 0 (by simp [KV, KD1, tab2])
  | D2 α β => exact nz_of _ 0 0 0 (by simp [KV, KD2, tab2])
  | D3 α β => exact nz_of _ 0 0 0 (by simp [KV, KD3, tab2])
  | D4 α β => exact nz_of _ 0 0 0 (by simp [KV, KD4, tab2])
  | E1 a b c d => exact nz_of _ 0 0 0 (by simp [KV, KE1, tab2])
  | E2 a b c => exact nz_of _ 0 0 0 (by simp [KV, KE2, tab2])
  | E3 a b c => exact nz_of _ 0 0 0 (by simp [KV, KE3, tab2])
  | E4 => exact nz_of _ 0 0 0 (by simp [KV, KE4, tab2])
  | E5 a => exact nz_of _ 0 0 0 (by simp [KV, KE5, tab2])

theorem hasMB_row (k : Fin 25) (α β : ℂ) : HasMultBasis (row k α β) := by
  obtain ⟨r, α', β', h⟩ := row_to_B k α β
  exact HasMultBasis.of_iso h ⟨stdB 2, cor5_2 r α' β'⟩

theorem equiv_pres (L L' : KVLabel) (h : KVequiv L L') (hn : ¬ NoMB15 L')
    (hE : ∀ a b c d, L ≠ .E1 a b c d) : ¬ NoMB15 L := by
  cases L <;> cases L' <;> simp only [KVequiv, KVLabel.A1.injEq, KVLabel.A4.injEq, KVLabel.B1.injEq,
    KVLabel.B2.injEq, KVLabel.C.injEq, KVLabel.D1.injEq, KVLabel.D2.injEq, KVLabel.D3.injEq,
    KVLabel.D4.injEq, KVLabel.E1.injEq, KVLabel.E2.injEq, KVLabel.E3.injEq, KVLabel.E5.injEq,
    reduceCtorEq] at h <;> (try exact absurd rfl (hE _ _ _ _))
  all_goals first
    | (subst_vars; exact hn)
    | skip
  · simp only [NoMB15, not_not] at hn ⊢; rcases h with h | h <;> subst h <;> simp_all
  · obtain ⟨rfl, h⟩ := h; simp only [NoMB15, not_not] at hn ⊢; rcases h with h | h <;> subst h <;> simp_all
  · obtain ⟨rfl, h⟩ := h; simp only [NoMB15, not_and, not_not] at hn ⊢
    intro hb; have := hn hb
    rcases h with rfl | rfl
    · exact this
    · linear_combination -this
  · obtain ⟨rfl, rfl⟩ := h; exact hn
  · obtain ⟨rfl, rfl⟩ := h; exact hn
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact hn
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hn
    · simp only [NoMB15, inv_inv] at hn ⊢; tauto

theorem cor_15.conditional : cor_15.Cited → cor_15.Claim := by
  intro hC L hv
  have p1 : HasMultBasis (KV L) ↔ ∃ k α β, Iso (KV L) (row k α β) :=
    ⟨fun h => iso_row_of_mb _ h (kv_nz L),
     fun ⟨k, α, β, h⟩ => HasMultBasis.of_iso h.symm (hasMB_row k α β)⟩
  refine ⟨p1, fun h => ?_, fun hn => p1.2 (labRow L hv hn)⟩
  obtain ⟨k, α, β, hi⟩ := p1.1 h
  obtain ⟨L', hL', hn', hlt⟩ := rowLabel k α β
  have heq := hC.2 L L' hv hL'.1 (hi.trans hL'.2)
  by_cases hE : ∃ a b c d, L = .E1 a b c d
  · obtain ⟨a, b, c, d, rfl⟩ := hE
    by_cases hk : 16 ≤ k.val
    · simp only [NoMB15, not_not]; exact ⟨k, α, β, hk, hi⟩
    · exfalso
      have hne := hlt (by omega)
      cases L' <;> simp [KVequiv] at heq
      exact hne _ _ _ _ rfl
  · push Not at hE
    exact equiv_pres L L' heq hn' hE
end MBLean
