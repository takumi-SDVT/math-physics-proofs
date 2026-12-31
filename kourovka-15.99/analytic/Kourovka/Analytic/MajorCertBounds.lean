import Kourovka.Analytic.MajorCertDenoms

/-!
# R12b Finite Exact Rational Sum & Inequality Certificates

Proves all rational sum, Euler product, tail comparison, major-arc error,
Delta3/Delta4 main lower bounds, and L2 squared sufficient inequalities
matching `R12b/FINAL/r12_major_lean_sums.py` verbatim.
-/

namespace Kourovka.Analytic.MajorCert
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open scoped BigOperators
open Kourovka.Analytic.MajorDenominators

/-! ## 1. Exact Enumeration of `primes1000` (164 Primes in `[5, 1000] \ {17, 19}`) -/

def isPrimeLe1000 (n : ℕ) : Bool :=
  2 ≤ n && P11.all (fun p => n < p * p || n % p != 0)

theorem prime_iff_isPrimeLe1000 {n : ℕ} (hn : n ≤ 1000) :
    n.Prime ↔ isPrimeLe1000 n = true := by
  unfold isPrimeLe1000
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
             bne_iff_ne, ne_eq]
  constructor
  · intro hpr
    refine ⟨hpr.two_le, ?_⟩
    intro p hp
    have hp_pr : p.Prime := by
      have hall : ∀ q ∈ P11, q.Prime := by decide
      exact hall p hp
    by_cases hsq : n < p * p
    · exact Or.inl hsq
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hpr.eq_one_or_self_of_dvd p hdvd with hp1 | hpn
      · exact hp_pr.ne_one hp1
      · have hp2 := hp_pr.two_le
        nlinarith
  · rintro ⟨hn2, hall⟩
    by_contra hnotpr
    set p := n.minFac
    have hp_pr : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotpr
    have hp_le31 : p < 32 := by nlinarith
    have hp_in_P11 : p ∈ P11 := by
      have hsmall : ∀ k : Fin 32, k.val.Prime → k.val ∈ P11 := by decide
      exact hsmall ⟨p, hp_le31⟩ hp_pr
    rcases hall p hp_in_P11 with hlt | hne
    · nlinarith
    · exact hne (Nat.mod_eq_zero_of_dvd hp_dvd)

private theorem primes1000_filter_eq :
    (List.range' 5 996).filter (fun p => isPrimeLe1000 p && p != 17 && p != 19) =
      primes1000List := by
  decide

theorem primes1000List_isSorted : isSorted primes1000List = true := by decide

theorem primes1000List_nodup : primes1000List.Nodup :=
  nodup_of_isSorted primes1000List_isSorted

theorem primes1000_eq_toFinset : primes1000 = primes1000List.toFinset := by
  ext p
  rw [primes1000, Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, ← primes1000_filter_eq,
      List.mem_filter, List.mem_range'_1]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨h5, h1000⟩, hpr, h17, h19⟩
    exact ⟨by omega, ⟨(prime_iff_isPrimeLe1000 h1000).mp hpr, h17⟩, h19⟩
  · rintro ⟨⟨h5, hlt⟩, ⟨hisp, h17⟩, h19⟩
    have h1000 : p ≤ 1000 := by omega
    exact ⟨⟨h5, h1000⟩, (prime_iff_isPrimeLe1000 h1000).mpr hisp, h17, h19⟩

theorem primes1000_card : primes1000.card = 164 := by
  rw [primes1000_eq_toFinset, card_toFinset_of_isSorted primes1000List_isSorted]
  decide

/-! ## 2. Certified Euler Products (`lo1000` Lower Bound and `absup` Upper Bound) -/

def K_prod : ℕ := 10 ^ 15

theorem prodUpper_primes1000 :
    prodUpperAux K_prod primes1000List = 1004839084893152 := by decide

theorem prodLower_primes1000 :
    prodLowerAux K_prod primes1000List = 995168428986413 := by decide

private theorem primes1000List_ge2 : ∀ p ∈ primes1000List, 2 ≤ p := by
  intro p hp
  have hall : primes1000List.all (fun q => 2 ≤ q) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall p hp)

theorem prod_primes1000_upper :
    ∏ p ∈ primes1000, ((1 : ℚ) + 1 / ((p - 1 : ℕ) : ℚ) ^ 4) ≤
      (1004839084893152 : ℚ) / (K_prod : ℚ) := by
  rw [primes1000_eq_toFinset, List.prod_toFinset _ primes1000List_nodup]
  have h := prodUpperAux_sound (K := K_prod) (by decide) primes1000List K_prod 1
    primes1000List_ge2 (by positivity) (by norm_num [K_prod])
  rw [one_mul, prodUpper_primes1000] at h
  exact h

theorem prod_primes1000_lower :
    (995168428986413 : ℚ) / (K_prod : ℚ) ≤
      ∏ p ∈ primes1000, ((1 : ℚ) - 1 / ((p - 1 : ℕ) : ℚ) ^ 4) := by
  rw [primes1000_eq_toFinset, List.prod_toFinset _ primes1000List_nodup]
  have h := prodLowerAux_sound (K := K_prod) (by decide) primes1000List K_prod 1
    primes1000List_ge2 (by norm_num [K_prod])
  rw [one_mul, prodLower_primes1000] at h
  exact h

theorem lo1000_gt_Smin : lo1000 * (1 - tail1000) > Smin := by
  have hlo : (3 / 32 : ℚ) * (255 / 256) * (323 / 324) * ((995168428986413 : ℚ) / (K_prod : ℚ)) ≤
      lo1000 := by
    unfold lo1000
    have hcoeff : (0 : ℚ) ≤ (3 / 32) * (255 / 256) * (323 / 324) := by positivity
    exact mul_le_mul_of_nonneg_left prod_primes1000_lower hcoeff
  have htail : (0 : ℚ) ≤ 1 - tail1000 := by norm_num [tail1000]
  have hmul := mul_le_mul_of_nonneg_right hlo htail
  have hnum : Smin <
      (3 / 32 : ℚ) * (255 / 256) * (323 / 324) * ((995168428986413 : ℚ) / (K_prod : ℚ)) *
      (1 - tail1000) := by
    norm_num [Smin, tail1000, K_prod]
  linarith

theorem absup_le :
    absup ≤
      (3 / 32 : ℚ) * (17 / 16) * (19 / 18) * ((1004839084893152 : ℚ) / (K_prod : ℚ)) /
      (1 - tail1000) := by
  unfold absup
  have hcoeff : (0 : ℚ) ≤ (3 / 32) * (17 / 16) * (19 / 18) := by positivity
  have htail : (0 : ℚ) < 1 - tail1000 := by norm_num [tail1000]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prod_primes1000_upper hcoeff)
    (le_of_lt htail)

/-! ## 3. Helper Lemmas for Blockwise Sum Bounds -/

private theorem list_sum_floor_le {K : ℕ} (f : ℕ → ℚ) (g : List (ℕ × ℕ) → ℕ)
    (l : List (ℕ × List (ℕ × ℕ)))
    (hstep : ∀ p ∈ l, (g p.2 : ℚ) / (K : ℚ) ≤ f p.1) :
    (((l.map (fun p => g p.2)).sum : ℕ) : ℚ) / (K : ℚ) ≤ (l.map (fun p => f p.1)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (hstep x List.mem_cons_self)
      (ih (fun p hp => hstep p (List.mem_cons_of_mem _ hp)))

private theorem list_sum_le_ceil {K : ℕ} (f : ℕ → ℚ) (g : List (ℕ × ℕ) → ℕ)
    (l : List (ℕ × List (ℕ × ℕ)))
    (hstep : ∀ p ∈ l, f p.1 ≤ (g p.2 : ℚ) / (K : ℚ)) :
    (l.map (fun p => f p.1)).sum ≤ (((l.map (fun p => g p.2)).sum : ℕ) : ℚ) / (K : ℚ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (hstep x List.mem_cons_self)
      (ih (fun p hp => hstep p (List.mem_cons_of_mem _ hp)))

/-! ## 4. `absM` Lower Bound & Tail Comparison `< 0.0000006` (8 Resumable Blocks) -/

def K_abs : ℕ := 10 ^ 15

theorem absM_block0 : (Q_block0.map (fun p => absMTermFloor K_abs p.2)).sum = 105278946125376 := by decide
theorem absM_block1 : (Q_block1.map (fun p => absMTermFloor K_abs p.2)).sum = 81829345339 := by decide
theorem absM_block2 : (Q_block2.map (fun p => absMTermFloor K_abs p.2)).sum = 180616450818 := by decide
theorem absM_block3 : (Q_block3.map (fun p => absMTermFloor K_abs p.2)).sum = 109223157373 := by decide
theorem absM_block4 : (Q_block4.map (fun p => absMTermFloor K_abs p.2)).sum = 580839411 := by decide
theorem absM_block5 : (Q_block5.map (fun p => absMTermFloor K_abs p.2)).sum = 700499573 := by decide
theorem absM_block6 : (Q_block6.map (fun p => absMTermFloor K_abs p.2)).sum = 109492132 := by decide
theorem absM_block7 : (Q_block7.map (fun p => absMTermFloor K_abs p.2)).sum = 2005341 := by decide

theorem absM_ge : (105652007915363 : ℚ) / (K_abs : ℚ) ≤ absM := by
  unfold absM
  rw [sum_denoms_eq_sum_fact]
  have h := list_sum_floor_le (K := K_abs) absMTerm (absMTermFloor K_abs) Q_fact_all
    (fun p hp => absMTermFloor_le (by decide) (Q_fact_all_valid p hp))
  have hsum : (Q_fact_all.map (fun p => absMTermFloor K_abs p.2)).sum = 105652007915363 := by
    simp only [Q_fact_all, List.map_append, List.sum_append,
      absM_block0, absM_block1, absM_block2, absM_block3,
      absM_block4, absM_block5, absM_block6, absM_block7]
  rw [hsum] at h
  exact h

theorem tail_comparison_lt :
    (absup - absM) * 4 / (Smin * Jmin) < (6 / 10000000 : ℚ) := by
  have h1 := absup_le
  have h2 := absM_ge
  have hden : (0 : ℚ) < Smin * Jmin := by norm_num [Smin, Jmin]
  have hnum :
      (((3 / 32 : ℚ) * (17 / 16) * (19 / 18) * ((1004839084893152 : ℚ) / (K_prod : ℚ)) /
        (1 - tail1000) - (105652007915363 : ℚ) / (K_abs : ℚ)) * 4 / (Smin * Jmin)) <
      (6 / 10000000 : ℚ) := by
    norm_num [Smin, Jmin, tail1000, K_prod, K_abs]
  have hle : (absup - absM) * 4 / (Smin * Jmin) ≤
      (((3 / 32 : ℚ) * (17 / 16) * (19 / 18) * ((1004839084893152 : ℚ) / (K_prod : ℚ)) /
        (1 - tail1000) - (105652007915363 : ℚ) / (K_abs : ℚ)) * 4 / (Smin * Jmin)) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    linarith
  linarith

/-! ## 5. Normalized Finite Sum Error `< 0.006072` (8 Resumable Blocks) -/

def K_err : ℕ := 10 ^ 18

theorem err_block0 : (Q_block0.map (fun p => errTermCeil K_err p.2)).sum = 13889903673513 := by decide
theorem err_block1 : (Q_block1.map (fun p => errTermCeil K_err p.2)).sum = 211899409851 := by decide
theorem err_block2 : (Q_block2.map (fun p => errTermCeil K_err p.2)).sum = 208242377615 := by decide
theorem err_block3 : (Q_block3.map (fun p => errTermCeil K_err p.2)).sum = 116869076373 := by decide
theorem err_block4 : (Q_block4.map (fun p => errTermCeil K_err p.2)).sum = 5889655060 := by decide
theorem err_block5 : (Q_block5.map (fun p => errTermCeil K_err p.2)).sum = 3235518109 := by decide
theorem err_block6 : (Q_block6.map (fun p => errTermCeil K_err p.2)).sum = 861221467 := by decide
theorem err_block7 : (Q_block7.map (fun p => errTermCeil K_err p.2)).sum = 81762962 := by decide

theorem errSum_le : errSum ≤ (14436982694950 : ℚ) / (K_err : ℚ) := by
  unfold errSum
  rw [sum_denoms_eq_sum_fact]
  have h := list_sum_le_ceil (K := K_err) errTerm (errTermCeil K_err) Q_fact_all
    (fun p hp => errTerm_le_ceil (by decide) (Q_fact_all_valid p hp))
  have hsum : (Q_fact_all.map (fun p => errTermCeil K_err p.2)).sum = 14436982694950 := by
    simp only [Q_fact_all, List.map_append, List.sum_append,
      err_block0, err_block1, err_block2, err_block3,
      err_block4, err_block5, err_block6, err_block7]
  rw [hsum] at h
  exact h

theorem err_norm_lt : errNorm < (6072 / 1000000 : ℚ) := by
  unfold errNorm
  have hden : (0 : ℚ) < Smin * Jmin := by norm_num [Smin, Jmin]
  have hle : errSum * 60 / (Smin * Jmin) ≤
      ((14436982694950 : ℚ) / (K_err : ℚ)) * 60 / (Smin * Jmin) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    linarith [errSum_le]
  have hnum : ((14436982694950 : ℚ) / (K_err : ℚ)) * 60 / (Smin * Jmin) <
      (6072 / 1000000 : ℚ) := by
    norm_num [Smin, Jmin, K_err]
  linarith

/-! ## 6. Delta3 & Delta4 Main Lower Bounds (`> 6.6916`, `> 6.3155`) (8 Resumable Blocks) -/

def K_del : ℕ := 10 ^ 12

theorem delta3_block0 : (Q_block0.map (fun p => delta3TermFloor K_del p.2)).sum = 21427347564239 := by decide
theorem delta3_block1 : (Q_block1.map (fun p => delta3TermFloor K_del p.2)).sum = 14809352539946 := by decide
theorem delta3_block2 : (Q_block2.map (fun p => delta3TermFloor K_del p.2)).sum = 6062851061531 := by decide
theorem delta3_block3 : (Q_block3.map (fun p => delta3TermFloor K_del p.2)).sum = 7497683667365 := by decide
theorem delta3_block4 : (Q_block4.map (fun p => delta3TermFloor K_del p.2)).sum = 6375854554750 := by decide
theorem delta3_block5 : (Q_block5.map (fun p => delta3TermFloor K_del p.2)).sum = 4297637779730 := by decide
theorem delta3_block6 : (Q_block6.map (fun p => delta3TermFloor K_del p.2)).sum = 2413677701962 := by decide
theorem delta3_block7 : (Q_block7.map (fun p => delta3TermFloor K_del p.2)).sum = 686424119047 := by decide

theorem delta3_main_gt : delta3Main > (66916 / 10000 : ℚ) := by
  unfold delta3Main
  rw [sum_denoms_eq_sum_fact]
  have h := list_sum_floor_le (K := K_del) delta3Term (delta3TermFloor K_del) Q_fact_all
    (fun p hp => delta3TermFloor_le (by decide) (Q_fact_all_valid p hp))
  have hsum : (Q_fact_all.map (fun p => delta3TermFloor K_del p.2)).sum = 63570828988570 := by
    simp only [Q_fact_all, List.map_append, List.sum_append,
      delta3_block0, delta3_block1, delta3_block2, delta3_block3,
      delta3_block4, delta3_block5, delta3_block6, delta3_block7]
  rw [hsum] at h
  have hnum : (66916 / 10000 : ℚ) < (4 / 38 : ℚ) * ((63570828988570 : ℚ) / (K_del : ℚ)) := by
    norm_num [K_del]
  linarith

theorem delta4_block0 : (Q_block0.map (fun p => delta4TermFloor K_del p.2)).sum = 24623911510991 := by decide
theorem delta4_block1 : (Q_block1.map (fun p => delta4TermFloor K_del p.2)).sum = 55264516940849 := by decide
theorem delta4_block2 : (Q_block2.map (fun p => delta4TermFloor K_del p.2)).sum = 41900776354608 := by decide
theorem delta4_block3 : (Q_block3.map (fun p => delta4TermFloor K_del p.2)).sum = 19802675955098 := by decide
theorem delta4_block4 : (Q_block4.map (fun p => delta4TermFloor K_del p.2)).sum = 22721881389638 := by decide
theorem delta4_block5 : (Q_block5.map (fun p => delta4TermFloor K_del p.2)).sum = 23412737184561 := by decide
theorem delta4_block6 : (Q_block6.map (fun p => delta4TermFloor K_del p.2)).sum = 18660661849125 := by decide
theorem delta4_block7 : (Q_block7.map (fun p => delta4TermFloor K_del p.2)).sum = 8341631632711 := by decide

theorem delta4_main_gt : delta4Main > (63155 / 10000 : ℚ) := by
  unfold delta4Main
  rw [sum_denoms_eq_sum_fact]
  have h := list_sum_floor_le (K := K_del) delta4Term (delta4TermFloor K_del) Q_fact_all
    (fun p hp => delta4TermFloor_le (by decide) (Q_fact_all_valid p hp))
  have hsum : (Q_fact_all.map (fun p => delta4TermFloor K_del p.2)).sum = 214728792817581 := by
    simp only [Q_fact_all, List.map_append, List.sum_append,
      delta4_block0, delta4_block1, delta4_block2, delta4_block3,
      delta4_block4, delta4_block5, delta4_block6, delta4_block7]
  rw [hsum] at h
  have hnum : (63155 / 10000 : ℚ) < (4 / 136 : ℚ) * ((214728792817581 : ℚ) / (K_del : ℚ)) := by
    norm_num [K_del]
  linarith

/-! ## 7. Squared Arithmetic Sufficient Inequalities for `Delta >= 6.6` and `Delta >= 6.2` -/

def delta3Err2 : ℚ :=
  e2 ^ 2 * (1571 / 1000) * (60 / (C2 : ℚ)) * ((∑ q ∈ denoms, Nat.totient q : ℕ) : ℚ) / (6646 / 10000)

def delta3MM : ℚ := (66916 / 10000 : ℚ) * (1 - 3 / 100000000)

theorem delta3_l2_sq_suff :
    delta3MM > (66 / 10 : ℚ) + delta3Err2 ∧
    (delta3MM - (66 / 10 : ℚ) - delta3Err2) ^ 2 > 4 * (66 / 10 : ℚ) * delta3Err2 := by
  unfold delta3MM delta3Err2
  rw [denoms_totient_sum]
  norm_num [e2, C2]

def delta4Err2 : ℚ :=
  e3 ^ 2 * (1571 / 1000) * (60 / (C3 : ℚ)) * ((∑ q ∈ denoms, Nat.totient q : ℕ) : ℚ) / (6646 / 10000)

def delta4MM : ℚ := (63155 / 10000 : ℚ) * (1 - 3 / 100000000)

theorem delta4_l2_sq_suff :
    delta4MM > (62 / 10 : ℚ) + delta4Err2 ∧
    (delta4MM - (62 / 10 : ℚ) - delta4Err2) ^ 2 > 4 * (62 / 10 : ℚ) * delta4Err2 := by
  unfold delta4MM delta4Err2
  rw [denoms_totient_sum]
  norm_num [e3, C3]

end Kourovka.Analytic.MajorCert
