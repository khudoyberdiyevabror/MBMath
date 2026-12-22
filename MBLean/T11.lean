import MBLean.T10
/-! # Theorem 4: uniqueness for non-zero parameters and the coincidences of rows. -/
set_option linter.all false
namespace MBLean

/-- Positions `4i+2j+l` of the non-zero structure constants of each row (non-zero parameters). -/
def patL : Fin 25 → List ℕ :=
  ![[4], [2, 4], [2, 5], [3, 4], [6], [4, 6], [5, 6], [2, 4, 6], [2, 5, 6], [3, 4, 6], [3, 5, 6],
    [2, 4, 7], [2, 5, 7], [3, 4, 7], [3, 5, 7], [0, 2, 4, 6], [0, 2, 5, 6], [0, 3, 4, 6],
    [0, 3, 5, 6], [0, 2, 4, 7], [0, 2, 5, 7], [0, 3, 4, 7], [1, 2, 4, 6], [1, 2, 5, 6], [1, 3, 4, 6]]

def pat (k : Fin 25) (i j l : Fin 2) : Bool := decide (4 * i.val + 2 * j.val + l.val ∈ patL k)

set_option maxHeartbeats 4000000 in
theorem pat_row (k : Fin 25) (α β : ℂ) (h : ParNZ k α β) (i j l : Fin 2) :
    (row k α β i j l ≠ 0 ↔ pat k i j l = true) := by
  obtain ⟨h1, h2⟩ := h
  fin_cases k <;> simp [npar] at h1 h2 <;> fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13,
      A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2, pat, patL, h1, h2]

theorem pat_id : ∀ k k' : Fin 25, (∀ i j l : Fin 2, pat k' i j l = pat k i j l) → k = k' := by
  decide

theorem pat_sw : ∀ k k' : Fin 25,
    (∀ i j l : Fin 2, pat k' i j l = pat k (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) (Equiv.swap 0 1 l)) →
    k = k' ∧ k ∈ ({2, 3, 20, 21, 23, 24} : Finset (Fin 25)) := by
  decide

theorem perm2 (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

set_option hygiene false in
macro "eqs" : tactic =>
  `(tactic| (have e0 := congrFun (congrFun (congrFun he 0) 0) 0
             have e1 := congrFun (congrFun (congrFun he 0) 0) 1
             have e2 := congrFun (congrFun (congrFun he 0) 1) 0
             have e3 := congrFun (congrFun (congrFun he 0) 1) 1
             have e4 := congrFun (congrFun (congrFun he 1) 0) 0
             have e5 := congrFun (congrFun (congrFun he 1) 0) 1
             have e6 := congrFun (congrFun (congrFun he 1) 1) 0
             have e7 := congrFun (congrFun (congrFun he 1) 1) 1
             simp [resc, row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13,
               A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2, ht0, ht1] at e0 e1 e2 e3 e4 e5 e6 e7))

set_option maxHeartbeats 4000000 in
theorem val_id (k : Fin 25) (α β α' β' : ℂ) (t : Fin 2 → ℂ) (ht : ∀ i, t i ≠ 0)
    (he : resc 1 t (row k α β) = row k α' β') : ∃ g ∈ lastCol k, ParEq k (g (α, β)) (α', β') := by
  have ht0 := ht 0; have ht1 := ht 1
  fin_cases k
  all_goals eqs
  all_goals first
    | (refine ⟨id, by simp [lastCol], ?_⟩; simp [ParEq, npar]; done)
    | (refine ⟨id, by simp [lastCol], ?_⟩; simp [ParEq, npar]; grind)
    | skip
  -- rows A10, A16, A17, A18: t₁ = ±1
  rotate_left 0
  iterate 4
    (have hsq : (t 1 - 1) * (t 1 + 1) = 0 := by field_simp at e6; grind
     rcases mul_eq_zero.mp hsq with h | h
     · refine ⟨id, by simp [lastCol], ?_⟩; simp [ParEq, npar]; grind
     · first
        | (refine ⟨fun p => (-p.1, p.2), by simp [lastCol], ?_⟩; simp [ParEq, npar]; grind)
        | (refine ⟨fun p => (-p.1, -p.2), by simp [lastCol], ?_⟩; simp [ParEq, npar]; grind)
        | (refine ⟨fun p => (p.1, -p.2), by simp [lastCol], ?_⟩; simp [ParEq, npar]; grind))
  · have h3 : t 1 ^ 3 = 1 := by field_simp at e1 e6; grind
    refine ⟨fun p => (t 1 * p.1, t 1 * p.2), ?_, ?_⟩
    · simp only [lastCol]; simp; exact ⟨t 1, h3, rfl⟩
    · simp [ParEq, npar]; grind
  · have h3 : t 0 ^ 3 = 1 := by field_simp at e1 e6; grind
    refine ⟨fun p => (t 0 ^ 2 * p.1, t 0 * p.2), ?_, ?_⟩
    · simp only [lastCol]; simp; exact ⟨t 0, h3, Or.inl rfl⟩
    · simp [ParEq, npar]; field_simp at e1 e6; grind
  · have h3 : t 0 ^ 3 = 1 := by field_simp at e1 e6; grind
    refine ⟨fun p => (t 0 * p.1, t 0 ^ 2 * p.2), ?_, ?_⟩
    · simp only [lastCol]; simp; exact ⟨t 0, h3, Or.inl rfl⟩
    · simp [ParEq, npar]; field_simp at e1 e6; grind

set_option maxHeartbeats 4000000 in
theorem val_sw (k : Fin 25) (hk : k ∈ ({2, 3, 20, 21, 23, 24} : Finset (Fin 25))) (α β α' β' : ℂ)
    (t : Fin 2 → ℂ) (ht : ∀ i, t i ≠ 0) (he : resc (Equiv.swap 0 1) t (row k α β) = row k α' β') :
    ∃ g ∈ lastCol k, ParEq k (g (α, β)) (α', β') := by
  have ht0 := ht 0; have ht1 := ht 1
  fin_cases k <;> simp at hk
  · exact ⟨id, by simp [lastCol], by simp [ParEq, npar]⟩
  · exact ⟨id, by simp [lastCol], by simp [ParEq, npar]⟩
  · eqs
    refine ⟨fun p => (p.2, p.1), by simp [lastCol], ?_⟩; simp [ParEq, npar]; grind
  · eqs
    refine ⟨fun p => (p.2, p.1), by simp [lastCol], ?_⟩; simp [ParEq, npar]; grind
  · eqs
    have h3 : t 0 ^ 3 = 1 := by field_simp at e1 e6; grind
    refine ⟨fun p => (t 0 ^ 2 * p.2, t 0 * p.1), ?_, ?_⟩
    · simp only [lastCol]; simp; exact ⟨t 0, h3, Or.inr rfl⟩
    · simp [ParEq, npar]; field_simp at e1 e6; grind
  · eqs
    have h3 : t 0 ^ 3 = 1 := by field_simp at e1 e6; grind
    refine ⟨fun p => (t 0 * p.2, t 0 ^ 2 * p.1), ?_, ?_⟩
    · simp only [lastCol]; simp; exact ⟨t 0, h3, Or.inr rfl⟩
    · simp [ParEq, npar]; field_simp at e1 e6; grind

theorem resc_ne {σ : Equiv.Perm (Fin 2)} {t : Fin 2 → ℂ} (ht : ∀ i, t i ≠ 0) (d : SC 2) (i j l) :
    resc σ t d i j l ≠ 0 ↔ d (σ i) (σ j) (σ l) ≠ 0 := by
  simp [resc, ht]

theorem li_resc (σ : Equiv.Perm (Fin 2)) (t : Fin 2 → ℂ) (ht : ∀ i, t i ≠ 0) :
    LinearIndependent ℂ (fun i => t i • stdB 2 (σ i)) := by
  have : (fun i => t i • stdB 2 (σ i)) = ![t 0 • stdB 2 (σ 0), t 1 • stdB 2 (σ 1)] := by
    funext i; fin_cases i <;> rfl
  rw [this, LinearIndependent.pair_iff]
  intro a b hab
  have h0 := congrFun hab 0; have h1 := congrFun hab 1
  have := ht 0; have := ht 1
  rcases perm2 σ with rfl | rfl <;> simp [stdB, Pi.single_apply] at h0 h1 <;> simp_all

theorem thm4_uniq (k k' : Fin 25) (α β α' β' : ℂ) (h : ParNZ k α β) (h' : ParNZ k' α' β')
    (he : EquivTo (row k α β) (stdB 2) (row k' α' β')) :
    k = k' ∧ ∃ g ∈ lastCol k, ParEq k (g (α, β)) (α', β') := by
  obtain ⟨σ, t, ht, hT⟩ := he
  have hr : resc σ t (row k α β) = row k' α' β' :=
    tabIn_unique (li_resc σ t ht)
      (resc_tabIn (tabIn_std _) σ ht) hT
  have hp : ∀ i j l, pat k' i j l = pat k (σ i) (σ j) (σ l) := by
    intro i j l
    rw [Bool.eq_iff_iff, ← pat_row k' α' β' h', ← pat_row k α β h, ← hr, resc_ne ht]
  rcases perm2 σ with rfl | rfl
  · have := pat_id k k' hp; subst this
    exact ⟨rfl, val_id k α β α' β' t ht hr⟩
  · obtain ⟨rfl, hk⟩ := pat_sw k k' hp
    exact ⟨rfl, val_sw k hk α β α' β' t ht hr⟩

set_option maxHeartbeats 40000000 in
theorem thm4_coinc (k k' : Fin 25) (α β α' β' : ℂ) (hlt : k < k') :
    row k α β = row k' α' β' ↔ coincA k k' α β α' β' := by
  constructor
  · intro he
    fin_cases k <;> fin_cases k' <;> simp at hlt <;> simp only [coincA] <;>
      (have e0 := congrFun (congrFun (congrFun he 0) 0) 0
       have e1 := congrFun (congrFun (congrFun he 0) 0) 1
       have e2 := congrFun (congrFun (congrFun he 0) 1) 0
       have e3 := congrFun (congrFun (congrFun he 0) 1) 1
       have e4 := congrFun (congrFun (congrFun he 1) 0) 0
       have e5 := congrFun (congrFun (congrFun he 1) 0) 1
       have e6 := congrFun (congrFun (congrFun he 1) 1) 0
       have e7 := congrFun (congrFun (congrFun he 1) 1) 1
       simp [row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13,
         A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2] at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
       <;> grind)
  · intro h
    simp only [coincA] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    (funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [row, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11, A12, A13,
        A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, tab2])

theorem thm_4.proved : thm_4.Claim :=
  ⟨thm4_exist, thm4_lastCol, fun k α β k' α' β' h h' he => thm4_uniq k k' α β α' β' h h' he,
    thm4_coinc⟩

end MBLean
