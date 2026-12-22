import MBLean.T28
import MBLean.T18
import MBLean.T19
import MBLean.T9
import MBLean.S1d
/-! # Proposition 34 and Corollary 36: embedding dimensions for quasi-multiplicative bases. -/
set_option linter.all false
namespace MBLean

theorem sc_ext {n : ℕ} {c d : SC n} (h : ∀ x y, mul c x y = mul d x y) : c = d := by
  funext i j k
  have := congrFun (h (Pi.single i 1) (Pi.single j 1)) k
  rwa [mul_single, mul_single] at this

theorem mul_dsum0 {n : ℕ} (c : SC n) (x y : Fin (n + 1) → ℂ) :
    mul (dsum c D0) x y = Fin.snoc (α := fun _ => ℂ) (mul c (Fin.init x) (Fin.init y)) 0 := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [last_mul_dsum]
  · have := mul_dsum_left c D0 x y k
    simp only [Fin.snoc_castSucc]
    exact this

theorem dsum_eq_extE {n : ℕ} (c : SC n) : dsum c D0 = extE c 0 := by
  apply sc_ext; intro x y
  rw [mul_dsum0, extE_mul]; simp

theorem dsum_quasi {n : ℕ} (c : SC n) : HasQuasiMultBasis (dsum c D0) := by
  rw [dsum_eq_extE]; exact extE_quasi c 0

theorem embeds_dsum {n : ℕ} (c : SC n) : Embeds c (dsum c D0) := by
  refine ⟨embL n, fun x y h => ?_, fun x y => ?_⟩
  · have := congrArg Fin.init h
    simpa [embL, Fin.init_snoc] using this
  · rw [mul_dsum0]
    simp [embL, Fin.init_snoc]

theorem Embeds.trans {n m N : ℕ} {c : SC n} {d : SC m} {e : SC N} (h1 : Embeds c d) (h2 : Embeds d e) :
    Embeds c e := by
  obtain ⟨φ, hφ, hh⟩ := h1
  obtain ⟨ψ, hψ, hh'⟩ := h2
  exact ⟨ψ.comp φ, hψ.comp hφ, fun x y => by simp [hh, hh']⟩

theorem Embeds.le {n N : ℕ} {c : SC n} {d : SC N} (h : Embeds c d) : n ≤ N := by
  obtain ⟨φ, hφ, -⟩ := h
  have := LinearMap.finrank_le_finrank_of_injective hφ
  simpa using this

theorem Embeds.iso {n : ℕ} {c d : SC n} (h : Embeds c d) : Iso c d := by
  obtain ⟨φ, hφ, hh⟩ := h
  have hs : Function.Surjective φ := LinearMap.injective_iff_surjective.mp hφ
  exact ⟨LinearEquiv.ofBijective φ ⟨hφ, hs⟩, fun x y => hh x y⟩

theorem embeds_self {n : ℕ} (c : SC n) : Embeds c c := ⟨LinearMap.id, fun _ _ h => h, fun _ _ => rfl⟩

theorem qmb_of_mb {N : ℕ} (hN : 1 ≤ N) (d : SC N) (h : HasMultBasis d) : HasQuasiMultBasis d := by
  obtain ⟨b, hli, hb⟩ := h
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hsp : Submodule.span ℂ (Set.range b) = ⊤ := by
    have := (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).span_eq
    simpa using this
  refine ⟨⊥, ⊤, N, b, isCompl_bot_top, ?_, hli, hsp, fun i j => Or.inl (hb i j), fun i => ⟨?_, ?_⟩,
    Or.inr fun v hv w hw => ?_⟩
  · intro h
    have : (Pi.single ⟨0, hN⟩ 1 : Fin N → ℂ) ∈ (⊤ : Submodule ℂ (Fin N → ℂ)) := Submodule.mem_top
    rw [h, Submodule.mem_bot] at this
    have := congrFun this ⟨0, hN⟩
    simp at this
  · refine ⟨i, fun v hv => ⟨0, ?_⟩⟩
    rw [Submodule.mem_bot] at hv; subst hv
    funext k; simp [mul]
  · refine ⟨i, fun v hv => ⟨0, ?_⟩⟩
    rw [Submodule.mem_bot] at hv; subst hv
    funext k; simp [mul]
  · rw [Submodule.mem_bot] at hv hw; subst hv; subst hw
    rw [Submodule.mem_bot]; funext k; simp [mul]

theorem qmb_of_iso {n : ℕ} {c d : SC n} (h : Iso c d) (hd : HasQuasiMultBasis d) : HasQuasiMultBasis c := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨V, W, m, e, hc, hW, hli, hsp, h1, h2, h3⟩ := hd
  have hmul : ∀ a b, mul c (φ.symm a) (φ.symm b) = φ.symm (mul d a b) := fun a b => by
    apply φ.injective; rw [hφ]; simp
  refine ⟨V.map φ.symm.toLinearMap, W.map φ.symm.toLinearMap, m, fun i => φ.symm (e i), ?_, ?_, ?_, ?_,
    fun i j => ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (Submodule.orderIsoMapComap φ.symm).isCompl hc
  · intro h0
    exact hW (by rw [← (Submodule.map_symm_eq_iff φ).mp h0, Submodule.map_bot])
  · exact hli.map' φ.symm.toLinearMap (LinearEquiv.ker _)
  · rw [Set.range_comp', ← hsp, Submodule.map_span]; rfl
  · rcases h1 i j with ⟨k, t, hk⟩ | hv
    · left; exact ⟨k, t, by rw [hmul, hk, map_smul]⟩
    · right; rw [hmul]; exact ⟨_, hv, rfl⟩
  · obtain ⟨j, hj⟩ := (h2 i).1
    refine ⟨j, fun v hv => ?_⟩
    obtain ⟨v0, hv0, rfl⟩ := hv
    obtain ⟨t, ht⟩ := hj v0 hv0
    exact ⟨t, by simp only [LinearEquiv.coe_coe]; rw [hmul, ht, map_smul]⟩
  · obtain ⟨j, hj⟩ := (h2 i).2
    refine ⟨j, fun v hv => ?_⟩
    obtain ⟨v0, hv0, rfl⟩ := hv
    obtain ⟨t, ht⟩ := hj v0 hv0
    exact ⟨t, by simp only [LinearEquiv.coe_coe]; rw [hmul, ht, map_smul]⟩
  · rcases h3 with ⟨k, hk⟩ | hV
    · left; refine ⟨k, fun v hv w hw => ?_⟩
      obtain ⟨v0, hv0, rfl⟩ := hv
      obtain ⟨w0, hw0, rfl⟩ := hw
      obtain ⟨t, ht⟩ := hk v0 hv0 w0 hw0
      exact ⟨t, by simp only [LinearEquiv.coe_coe]; rw [hmul, ht, map_smul]⟩
    · right; intro v hv w hw
      obtain ⟨v0, hv0, rfl⟩ := hv
      obtain ⟨w0, hw0, rfl⟩ := hw
      simp only [LinearEquiv.coe_coe]; rw [hmul]
      exact ⟨_, hV v0 hv0 w0 hw0, rfl⟩

theorem mb0 (N : ℕ) : HasMultBasis (0 : SC N) :=
  ⟨stdB N, stdB_li N, fun i j => ⟨i, 0, by funext k; simp [mul]⟩⟩

theorem mb1 (c : SC 1) : HasMultBasis c :=
  ⟨stdB 1, stdB_li 1, fun i j => ⟨0, c 0 0 0, by
    funext k; fin_cases i; fin_cases j; fin_cases k; simp [mul, stdB]⟩⟩

theorem Nq_le_succ (n : ℕ) : Nq n ≤ n + 1 :=
  Nat.sInf_le fun c => ⟨dsum c D0, dsum_quasi c, embeds_dsum c⟩

theorem Nq_mem (n : ℕ) (c : SC n) : ∃ d : SC (Nq n), HasQuasiMultBasis d ∧ Embeds c d :=
  Nat.sInf_mem (s := {N | ∀ c : SC n, ∃ d : SC N, HasQuasiMultBasis d ∧ Embeds c d})
    ⟨n + 1, fun c => ⟨dsum c D0, dsum_quasi c, embeds_dsum c⟩⟩ c

theorem Nq_le_Nn (n : ℕ) (hn : 1 ≤ n) : Nq n ≤ Nn n :=
  Nat.sInf_le fun c => by
    obtain ⟨d, hd, he⟩ := Nn_mem n c
    exact ⟨d, qmb_of_mb (le_trans hn he.le) d hd, he⟩

theorem Nqm_le_Nn (n : ℕ) : Nqm n ≤ Nn n := Nat.sInf_le fun c _ => Nn_mem n c

theorem Nqm_mem (n : ℕ) (c : SC n) (hc : HasQuasiMultBasis c) : EmbMB c (Nqm n) :=
  Nat.sInf_mem (s := {N | ∀ c : SC n, HasQuasiMultBasis c → EmbMB c N})
    ⟨Nn n, fun c _ => Nn_mem n c⟩ c hc

theorem Nn_pred_le (k : ℕ) : Nn k ≤ Nqm (k + 1) :=
  Nat.sInf_le fun c => by
    obtain ⟨d, hd, he⟩ := Nqm_mem (k + 1) (dsum c D0) (dsum_quasi c)
    exact ⟨d, hd, (embeds_dsum c).trans he⟩

theorem Nn_one : Nn 1 = 1 := by
  apply le_antisymm (Nat.sInf_le fun c => ⟨c, mb1 c, embeds_self c⟩)
  obtain ⟨d, -, he⟩ := Nn_mem 1 0
  exact he.le

theorem Nq_one : Nq 1 = 1 := by
  apply le_antisymm (Nat.sInf_le fun c => ⟨c, qmb_of_mb le_rfl c (mb1 c), embeds_self c⟩)
  obtain ⟨d, -, he⟩ := Nq_mem 1 0
  exact he.le

theorem Nn_two : Nn 2 = 3 := by
  apply le_antisymm (Nat.sInf_le fun c => embMB3 c)
  change 3 ≤ Nn 2
  obtain ⟨d, hd, he⟩ := Nn_mem 2 KE4
  have h2 := he.le
  by_contra hlt
  have key : ∀ N (d : SC N), N = 2 → HasMultBasis d → Embeds KE4 d → False := by
    rintro N d rfl hd he
    exact KE4_noMB (HasMultBasis.of_iso he.iso.symm hd)
  exact key _ d (by omega) hd he

theorem Nq_two : Nq 2 = 3 := by
  apply le_antisymm ((Nq_le_Nn 2 (by norm_num)).trans Nn_two.le)
  obtain ⟨d, hd, he⟩ := Nq_mem 2 KE4
  have h2 := he.le
  by_contra hlt
  have key : ∀ N (d : SC N), N = 2 → HasQuasiMultBasis d → Embeds KE4 d → False := by
    rintro N d rfl hd he
    exact KE4_noMB (mb_of_quasi KE4 (qmb_of_iso he.iso hd))
  exact key _ d (by omega) hd he

theorem Nq_three : Nq 3 = 4 := by
  apply le_antisymm (Nq_le_succ 3)
  obtain ⟨d, hd, he⟩ := Nq_mem 3 L13
  have h3 := he.le
  by_contra hlt
  have key : ∀ N (d : SC N), N = 3 → HasQuasiMultBasis d → Embeds L13 d → False := by
    rintro N d rfl hd he
    exact L13_noQ (qmb_of_iso he.iso hd)
  exact key _ d (by omega) hd he

theorem Nqm_two : Nqm 2 = 2 := by
  apply le_antisymm (Nat.sInf_le fun c hc => ⟨c, mb_of_quasi c hc, embeds_self c⟩)
  obtain ⟨d, -, he⟩ := Nqm_mem 2 0 (quasi_of_mb 0 (mb0 2))
  exact he.le

theorem prop_34.proved : prop_34.Claim := by
  refine ⟨fun n hn => ⟨fun c => dsum_quasi c, le_min (Nq_le_succ n) (Nq_le_Nn n hn)⟩, fun n hn => ?_,
    Nq_one, Nn_one, Nq_two, Nn_two, Nq_three, Nqm_two⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact ⟨Nn_pred_le k, Nqm_le_Nn _⟩

theorem cor_36.proved : cor_36.Claim := by
  refine ⟨fun n hn => ?_, fun n hn => ⟨?_, ?_⟩, fun hconj n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := (prop33_core m (by omega)).2.1
    have h2 : (Nn m : ℝ) ≤ Nqm (m + 1) := by exact_mod_cast Nn_pred_le m
    push_cast
    have e1 : ((m : ℝ) + 1 - 1) = m := by ring
    have e2 : ((m : ℝ) + 1 - 2) = (m : ℝ) - 1 := by ring
    rw [e1, e2]
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := Nn_cube m (by omega)
    have h2 := Nn_pred_le m
    by_contra hle
    push Not at hle
    have hN : Nn m ≤ m + 2 := by omega
    have hm4 : 4 ≤ m := by omega
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hk] at h hN hm4
    simp only [Nat.add_sub_cancel] at h
    have hN2 : Nn (k + 1) * Nn (k + 1) ≤ (k + 3) * (k + 3) := Nat.mul_le_mul hN hN
    have hN3 : k * Nn (k + 1) ≤ k * (k + 3) := Nat.mul_le_mul_left k hN
    have hk3 : 3 ≤ k := by omega
    have hsq : Nn (k + 1) ^ 2 = Nn (k + 1) * Nn (k + 1) := sq _
    have hc : (k + 1) ^ 3 ≤ (k + 3) * (k + 3) + k * (k + 3) := by rw [hsq] at h; omega
    nlinarith [Nat.mul_le_mul hk3 hk3, Nat.mul_le_mul (Nat.mul_le_mul hk3 hk3) hk3]
  · exact Nq_le_succ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 := Nn_pred_le m
    rw [hconj m (by omega)] at h2
    have hm : 3 ≤ m := by omega
    have : m + 2 < m ^ 2 - m + 1 := by
      have : m + 2 ≤ m ^ 2 - m := by
        have : 2 * m + 2 ≤ m ^ 2 := by nlinarith
        omega
      omega
    have := lt_of_lt_of_le this h2
    omega
end MBLean
