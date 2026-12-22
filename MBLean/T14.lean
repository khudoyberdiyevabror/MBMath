import MBLean.T12
/-! # Proposition 8: the number `N(A)` of multiplicative bases of every row of Table 1. -/
set_option linter.all false
namespace MBLean

theorem nmbVal_g3 (k : Fin 25) (hk : k ∈ ({8, 9, 10, 12, 13} : Finset (Fin 25))) (α β : ℂ) :
    nmbVal k α β = if α = 0 then ⊤ else 1 := by
  unfold nmbVal
  rw [if_neg (by fin_cases k <;> simp at hk ⊢ <;> decide),
    if_neg (by fin_cases k <;> simp at hk ⊢ <;> decide), if_pos hk]

set_option maxHeartbeats 0 in
theorem nmb_g3 (k : Fin 25) (hk : k ∈ ({8, 9, 10, 12, 13} : Finset (Fin 25))) (α β : ℂ) :
    NMB (row k α β) = nmbVal k α β := by
  rw [nmbVal_g3 k hk]
  fin_cases k <;> simp at hk <;> split_ifs with h0
  · subst h0; nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
  · nmbL [(some 0, none)]
  · subst h0; nmbInf {t | t ∉ ({0, 1, -1} : Finset ℂ)} (fun t => some (1 / t))
  · nmbL [(some 0, none)]
  · subst h0; nmbInf {t | t ∉ ({0, 1, -1} : Finset ℂ)} (fun t => some (1 / t))
  · nmbL [(some 0, none)]
  · subst h0; nmbInf Set.univ (fun _ => none)
  · nmbL [(some 0, none)]
  · subst h0; nmbInf Set.univ (fun _ => none)
  · nmbL [(some 0, none)]

theorem nmbVal11 (α β : ℂ) : nmbVal 11 α β =
    if α + β = 1 ∨ (α, β) = (0, 0) ∨ (α, β) = (0, -1) ∨ (α, β) = (-1, 0) then ⊤ else 1 := by
  unfold nmbVal
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]

set_option maxHeartbeats 0 in
theorem nmb_A12 (α β : ℂ) : NMB (row 11 α β) = nmbVal 11 α β := by
  rw [nmbVal11]
  split_ifs with h0
  · rcases h0 with h | h | h | h
    · obtain rfl : β = 1 - α := by linear_combination h
      nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      nmbInf Set.univ (fun _ => none)
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun t => some (-t))
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun t => some (-t))
  · nmbL [(some 0, none)]

theorem nmbVal16 (α β : ℂ) : nmbVal 16 α β =
    if β = 0 then ⊤ else if (β = 1 ∧ α ≠ 0) ∨ (β ^ 2 + β = 1 ∧ α ^ 2 * β = 1) then 2 else 1 := by
  unfold nmbVal
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_pos (by decide)]

set_option maxHeartbeats 0 in
theorem nmb_A17 (α β : ℂ) : NMB (row 16 α β) = nmbVal 16 α β := by
  rw [nmbVal16]
  split_ifs with h0 h1
  · subst h0; nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
  · rcases h1 with ⟨rfl, hα⟩ | ⟨h1, h2⟩
    · nmbL [(some 0, none), (some 0, some (-α))]
    · nmbL [(some 0, none), (some (-α), some (-(α * β)))]
  · nmbL [(some 0, none)]

theorem nmbVal17 (α β : ℂ) : nmbVal 17 α β =
    if α = 0 then ⊤ else if (α = 1 ∧ β ≠ 0) ∨ (α ^ 2 + α = 1 ∧ α * β ^ 2 = 1) then 2 else 1 := by
  unfold nmbVal
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos (by decide)]

set_option maxHeartbeats 0 in
theorem nmb_A18 (α β : ℂ) : NMB (row 17 α β) = nmbVal 17 α β := by
  rw [nmbVal17]
  split_ifs with h0 h1
  · subst h0; nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
  · rcases h1 with ⟨rfl, hβ⟩ | ⟨h1, h2⟩
    · nmbL [(some 0, none), (some 0, some (-β))]
    · nmbL [(some 0, none), (some (-β), some (-(α * β)))]
  · nmbL [(some 0, none)]

theorem nmbVal18 (α β : ℂ) : nmbVal 18 α β =
    if (α, β) = (0, 0) then ⊤ else if (α, β) = (1, 1) ∨ (α, β) = (-1, -1) then 4
    else if (α ^ 2 - 1) * (β ^ 2 - 1) = 0 ∧ α * β ≠ 0 then 2 else 1 := by
  unfold nmbVal
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_pos (by decide)]

open Complex in
theorem A19m_sol (a b s : ℂ) (hs : s ^ 2 = 3) (hab : a ≠ b)
    (E1 : (1 + a * a) * a - (-a + -a) = 0 ∨ (1 + a * a) * b - (-a + -a) = 0)
    (E2 : (1 + a * b) * a - (-b + -a) = 0 ∨ (1 + a * b) * b - (-b + -a) = 0)
    (E4 : (1 + b * b) * a - (-b + -b) = 0 ∨ (1 + b * b) * b - (-b + -b) = 0) :
    (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) ∨ (a = I * s ∧ b = -(I / s)) ∨ (a = -(I / s) ∧ b = I * s) ∨
    (a = -(I * s) ∧ b = I / s) ∨ (a = I / s ∧ b = -(I * s)) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hA : ∀ x : ℂ, x ^ 2 + 3 = 0 → x = I * s ∨ x = -(I * s) := by
    intro x hx
    have : (x - I * s) * (x + I * s) = 0 := by linear_combination hx - s ^ 2 * I_sq + hs
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hB : ∀ x : ℂ, x ^ 2 = 1 → x = 1 ∨ x = -1 := by
    intro x hx
    have : (x - 1) * (x + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hC : ∀ x y : ℂ, x ^ 2 = -3 → x * (1 + y ^ 2) + 2 * y = 0 → x * y = 1 ∨ x * y = -3 := by
    intro x y hx hxy
    have : (x * y - 1) * (x * y + 3) = 0 := by linear_combination x * hxy - hx
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hIs : I * s * (I / s) = -1 := by field_simp; simp [I_sq]
  have hA1 := hA a; have hA2 := hA b; have hB1 := hB a; have hB2 := hB b
  have hC1 := hC a b; have hC2 := hC b a
  rcases E1 with E1 | E1 <;> rcases E4 with E4 | E4 <;> rcases E2 with E2 | E2 <;> grind

set_option maxHeartbeats 0 in
theorem nmb_A19 (α β : ℂ) : NMB (row 18 α β) = nmbVal 18 α β := by
  rw [nmbVal18]
  split_ifs with h0 h1 h2
  · simp only [Prod.mk.injEq] at h0; obtain ⟨rfl, rfl⟩ := h0
    nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun _ => some 0)
  · rcases h1 with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · nmbL [(some 0, none), (some 0, some 1), (some 0, some (-1)), (some 1, some (-1))]
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 : ℂ) (by norm_num : 0 < 2)
      have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
      have hI := Complex.I_sq
      rw [nmb_list _ [(some 0, none), (some 1, some (-1)), (some (Complex.I * s), some (-(Complex.I / s))),
        (some (-(Complex.I * s)), some (Complex.I / s))] (by goodL) ?_ (by ndL)]
      · rfl
      intro p q hpq hg
      rcases p with _ | a <;> rcases q with _ | b
      · exact absurd rfl hpq
      · rw [goodV_comm] at hg; rowsimp at hg; simp; grind
      · rowsimp at hg; simp; grind
      · have hab : a ≠ b := fun h => hpq (by rw [h])
        rowsimp at hg
        obtain ⟨E1, E2, -, E4⟩ := hg
        have := A19m_sol a b s hs hab E1 E2 E4
        simp; tauto
  · obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (α * β) (by norm_num : 0 < 2)
    have hγ0 : γ ≠ 0 := by rintro rfl; exact h2.2 (by simpa using hγ.symm)
    nmbL [(some 0, none), (some γ, some (-γ))]
  · nmbL [(some 0, none)]

theorem nmbVal2021 (k : Fin 25) (hk : k = 20 ∨ k = 21) (α β : ℂ) : nmbVal k α β =
    if (α, β) = (1, 1) ∨ (α, β) = (-1, -1) then ⊤ else if (α, β) = (0, 0) then 4
    else if (α = 0 ∧ β ≠ 1) ∨ (α = 1 ∧ β ≠ 1) ∨ (β = 0 ∧ α ≠ 1) ∨ (β = 1 ∧ α ≠ 1) ∨
      (α = β ∧ α ≠ 0 ∧ α ≠ 1 ∧ α ≠ -1) then 2 else 1 := by
  unfold nmbVal
  rcases hk with rfl | rfl <;>
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_pos (by decide)]

set_option maxHeartbeats 0 in
theorem nmb_A21 (α β : ℂ) : NMB (row 20 α β) = nmbVal 20 α β := by
  rw [nmbVal2021 20 (Or.inl rfl)]
  split_ifs with h0 h1 h2
  · rcases h0 with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · nmbInf Set.univ (fun _ => none)
    · nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun t => some (-t))
  · simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    nmbL [(some 0, none), (some 0, some 1), (some 1, none), (some 1, some (-1))]
  · rcases h2 with ⟨rfl, hβ⟩ | ⟨rfl, hβ⟩ | ⟨rfl, hα⟩ | ⟨rfl, hα⟩ | ⟨rfl, ha0, ha1, ha2⟩
    · nmbL [(some 0, none), (some (1 - β), none)]
    · nmbL [(some 0, none), (some (-1), none)]
    · have : 1 - α ≠ 0 := fun h => hα (by linear_combination -h)
      nmbL [(some 0, none), (some 0, some (1 / (1 - α)))]
    · nmbL [(some 0, none), (some 0, some (-1))]
    · nmbL [(some 0, none), (some 1, some (-1))]
  · nmbL [(some 0, none)]

set_option maxHeartbeats 0 in
theorem nmb_A22 (α β : ℂ) : NMB (row 21 α β) = nmbVal 21 α β := by
  rw [nmbVal2021 21 (Or.inr rfl)]
  split_ifs with h0 h1 h2
  · rcases h0 with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · nmbInf Set.univ (fun _ => none)
    · nmbInf {t | t ∉ ({0} : Finset ℂ)} (fun t => some (-t))
  · simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    nmbL [(some 0, none), (some 0, some 1), (some 1, none), (some 1, some (-1))]
  · rcases h2 with ⟨rfl, hβ⟩ | ⟨rfl, hβ⟩ | ⟨rfl, hα⟩ | ⟨rfl, hα⟩ | ⟨rfl, ha0, ha1, ha2⟩
    · have : 1 - β ≠ 0 := fun h => hβ (by linear_combination -h)
      nmbL [(some 0, none), (some 0, some (1 / (1 - β)))]
    · nmbL [(some 0, none), (some 0, some (-1))]
    · nmbL [(some 0, none), (some (1 - α), none)]
    · nmbL [(some 0, none), (some (-1), none)]
    · nmbL [(some 0, none), (some 1, some (-1))]
  · nmbL [(some 0, none)]

theorem nmbVal22 (α β : ℂ) : nmbVal 22 α β =
    if (α, β) = (0, 0) then 4 else if α = β ∧ α ^ 3 = 1 then 3 else 1 := by
  unfold nmbVal
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos (by decide)]

set_option maxHeartbeats 0 in
theorem nmb_A23_gen (α β : ℂ) (h0 : ¬ (α, β) = (0, 0)) (h1 : ¬ (α = β ∧ α ^ 3 = 1)) :
    NMB (row 22 α β) = 1 := by
  nmbL [(some 0, none)]

set_option maxHeartbeats 0 in
theorem nmb_A23_00 (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) : NMB (row 22 0 0) = 4 := by
  nmbL [(some 0, none), (some 1, some (-1)), (some ω, some (-ω)), (some (ω ^ 2), some (-(ω ^ 2)))]

set_option maxHeartbeats 0 in
theorem nmb_A23_z (ζ φ : ℂ) (hζ : ζ ^ 3 = 1) (hφ : φ ^ 2 + φ - 1 = 0) : NMB (row 22 ζ ζ) = 3 := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  nmbL [(some 0, none), (some (-ζ), some (φ * ζ)), (some (-ζ), some ((-1 - φ) * ζ))]

theorem nmb_A23 (α β : ℂ) : NMB (row 22 α β) = nmbVal 22 α β := by
  rw [nmbVal22]
  split_ifs with h0 h1
  · simp only [Prod.mk.injEq] at h0; obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by norm_num : 0 < 2)
    rw [nmb_A23_00 ((-1 + r) / 2) (by linear_combination hr / 4)]
  · obtain ⟨rfl, hζ⟩ := h1
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ) (by norm_num : 0 < 2)
    rw [nmb_A23_z α ((-1 + r) / 2) hζ (by linear_combination hr / 4)]
  · rw [nmb_A23_gen α β h0 h1]

theorem nmbVal2324 (k : Fin 25) (hk : k = 23 ∨ k = 24) (α β : ℂ) : nmbVal k α β =
    if α * β = 1 then ⊤ else if (α, β) = (0, 0) then 4 else if α ^ 3 = β ^ 3 ∧ α ≠ 0 then 2 else 1 := by
  unfold nmbVal
  rcases hk with rfl | rfl <;>
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide)]

theorem sq_split {t r : ℂ} (h : t ^ 2 = r ^ 2) : t = r ∨ t = -r := by
  have : (t - r) * (t + r) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

set_option maxHeartbeats 0 in
theorem nmb_A24 (α β : ℂ) : NMB (row 23 α β) = nmbVal 23 α β := by
  rw [nmbVal2324 23 (Or.inl rfl)]
  split_ifs with h0 h1 h2
  · have hα : α ≠ 0 := by rintro rfl; simp at h0
    obtain ⟨r, hr, hr0⟩ := sqrt_ex α hα
    refine nmb_top' _ {t | t ∉ ({0, r, -r} : Finset ℂ)} (inf_avoid _) (fun t => some (1 / (α * t))) ?_
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_setOf_eq, not_or] at ht
    obtain ⟨ht0, ht1, ht2⟩ := ht
    refine ⟨?_, ?_⟩
    · intro h
      simp only [Option.some.injEq] at h
      have : t ^ 2 = r ^ 2 := by
        field_simp at h
        have e : (t ^ 2 - r ^ 2) * α = 0 := by linear_combination h - hr
        exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hα)
      rcases sq_split this with h | h <;> contradiction
    · rowsimp <;> (try field_simp) <;> grind
  · simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    have := nmb_A23 0 0
    rw [nmbVal22, if_pos rfl] at this
    have e : row 23 0 0 = row 22 0 0 := by
      funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [row, A23, A24, tab2]
    rw [e, this]
  · obtain ⟨h3, hα⟩ := h2
    have : β / α ≠ 0 := by
      intro h; rw [div_eq_zero_iff] at h; rcases h with rfl | h
      · exact hα (by simpa using h3)
      · exact hα h
    nmbL [(some 0, none), (some (β / α), some (-(β / α)))]
  · nmbL [(some 0, none)]

set_option maxHeartbeats 0 in
theorem nmb_A25 (α β : ℂ) : NMB (row 24 α β) = nmbVal 24 α β := by
  rw [nmbVal2324 24 (Or.inr rfl)]
  split_ifs with h0 h1 h2
  · have hα : α ≠ 0 := by rintro rfl; simp at h0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq α (by norm_num : 0 < 2)
    refine nmb_top' _ {t | t ∉ ({0, r, -r} : Finset ℂ)} (inf_avoid _) (fun t => some (α / t)) ?_
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_setOf_eq, not_or] at ht
    obtain ⟨ht0, ht1, ht2⟩ := ht
    refine ⟨?_, ?_⟩
    · intro h
      simp only [Option.some.injEq] at h
      have : t ^ 2 = r ^ 2 := by field_simp at h; linear_combination h - hr
      rcases sq_split this with h | h <;> contradiction
    · rowsimp <;> (try field_simp) <;> grind
  · simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    have := nmb_A23 0 0
    rw [nmbVal22, if_pos rfl] at this
    have e : row 24 0 0 = row 22 0 0 := by
      funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [row, A23, A25, tab2]
    rw [e, this]
  · obtain ⟨h3, hα⟩ := h2
    have hβ : β ≠ 0 := by rintro rfl; exact hα (by simpa using h3)
    have : α / β ≠ 0 := div_ne_zero hα hβ
    nmbL [(some 0, none), (some (α / β), some (-(α / β)))]
  · nmbL [(some 0, none)]

set_option maxHeartbeats 2000000 in
theorem nmb_row (k : Fin 25) (α β : ℂ) : NMB (row k α β) = nmbVal k α β := by
  fin_cases k
  · exact nmb_rows_top 0 (by decide) α β
  · exact nmb_rows_top 1 (by decide) α β
  · exact nmb_A03 α β
  · exact nmb_A04 α β
  · exact nmb_rows_top 4 (by decide) α β
  · exact nmb_rows_top 5 (by decide) α β
  · exact nmb_rows_top 6 (by decide) α β
  · exact nmb_rows_top 7 (by decide) α β
  · exact nmb_g3 8 (by decide) α β
  · exact nmb_g3 9 (by decide) α β
  · exact nmb_g3 10 (by decide) α β
  · exact nmb_A12 α β
  · exact nmb_g3 12 (by decide) α β
  · exact nmb_g3 13 (by decide) α β
  · exact nmb_rows_top 14 (by decide) α β
  · exact nmb_rows_top 15 (by decide) α β
  · exact nmb_A17 α β
  · exact nmb_A18 α β
  · exact nmb_A19 α β
  · exact nmb_A20 α β
  · exact nmb_A21 α β
  · exact nmb_A22 α β
  · exact nmb_A23 α β
  · exact nmb_A24 α β
  · exact nmb_A25 α β
end MBLean
