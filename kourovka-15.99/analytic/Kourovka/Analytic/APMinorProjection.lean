import Kourovka.Analytic.APShifts
import Kourovka.Analytic.BadWeightBounds

noncomputable section
namespace Kourovka.Analytic
open A17Local MeasureTheory Set Real
open scoped BigOperators ArithmeticFunction.vonMangoldt

theorem AP_project_b (m : ℕ) (X α : ℝ) (hx : 0<X)
    (shift : Fin 3→ℝ) (coeff : Fin 3→ℂ)
    (hc : ∑ i, ‖coeff i‖=1)
    (hp : ∀ n : ℕ, n%2=1 →
      (if (n:ZMod m)=1 then (1:ℂ) else 0)=∑ i,coeff i*e (n*shift i))
    (he : ∀ n : ℕ, n%2=0 → (n:ZMod m)≠1) :
    ‖A18.S m A17.b X α-∑ i,coeff i*A18.S 1 A17.b X (α+shift i)‖≤8/3*log 2 := by
  let F := fun (i : Fin 3) n => coeff i*A18.term 1 A17.b X (α+shift i) n
  have sf (i : Fin 3) (_ : i∈Finset.univ) : Summable (F i) :=
    ((A18.sw hx).of_norm_bounded (A18.tn hx 1 (α+shift i))).mul_left _
  have sm := (A18.sw hx).of_norm_bounded (A18.tn hx m α)
  unfold A18.S
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f:=F) sf,←sm.tsum_sub (summable_sum (f:=F) sf)]
  have bound (n : ℕ) : ‖A18.term m A17.b X α n-∑ i,F i n‖≤A18.loss 2 X n := by
    have eq (i : Fin 3) : F i n=(A18.w X n:ℂ)*e (n*α)*(coeff i*e (n*shift i)) := by
      unfold F A18.term
      simp only [Subsingleton.elim (n:ZMod 1) 1,if_true,A18.wb hx]
      rw [mul_add,e_add]
      ring
    simp_rw [eq,←Finset.mul_sum]
    by_cases ho : n%2=1
    · have hn : n.Coprime 2 := by
        rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
        omega
      rw [A18.loss,if_pos hn,←hp n ho]
      unfold A18.term
      split <;> simp [A18.wb hx]
    · have hn : n%2=0 := by omega
      have hnc : ¬n.Coprime 2 := by
        rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero,hn]
        simp
      rw [A18.loss,if_neg hnc,A18.term,if_neg (he n hn),zero_sub,norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (A18.wn _ _),norm_e,mul_one]
      have hsum : ‖∑ i,coeff i*e (n*shift i)‖≤1 := by
        calc
          _ ≤ ∑ i, ‖coeff i*e (n*shift i)‖ := norm_sum_le _ _
          _ = 1 := by simp [norm_mul,norm_e,hc]
      exact mul_le_of_le_one_right (A18.wn _ _) hsum
  have hs := ((A18.loss_sum hx 2).of_norm_bounded bound).norm
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum bound (A18.loss_sum hx 2)).trans
    (by
      have hpf : Nat.primeFactors 2 = {2} := Nat.Prime.primeFactors Nat.prime_two
      simpa [A18.B,hpf] using A18.loss_bound hx 2))

#print axioms AP_project_b
theorem AP_project_s (m : ℕ) (X α : ℝ) (hx : 0<X)
    (shift : Fin 3→ℝ) (coeff : Fin 3→ℂ)
    (hc : ∑ i, ‖coeff i‖=1)
    (hp : ∀ n : ℕ, n%2=1 →
      (if (n:ZMod m)=1 then (1:ℂ) else 0)=∑ i,coeff i*e (n*shift i))
    (he : ∀ n : ℕ, n%2=0 → (n:ZMod m)≠1) :
    ‖A18.S m A18.s X α-∑ i,coeff i*A18.S 1 A18.s X (α+shift i)‖≤4 := by
  let F := fun (i : Fin 3) u => coeff i*A18.mix 1 X (α+shift i) u
  have hF (i : Fin 3) (_ : i∈Finset.univ) : IntegrableOn (F i) A18.I :=
    (A18.mix_int 1 (α+shift i) hx).const_mul _
  have hsum : IntegrableOn (fun u => ∑ i,F i u) A18.I := integrable_finsetSum _ hF
  have hM := A18.mix_int m α hx
  simp_rw [A18.exchange _ _ hx,←integral_const_mul]
  change ‖(∫ u in A18.I,A18.mix m X α u)-(∑ i,∫ u in A18.I,F i u)‖≤4
  rw [←integral_finsetSum _ hF,←integral_sub hM hsum]
  have hD := (hM.sub hsum).norm
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ u in A18.I,A18.r u*(8/3*log 2) := by
      apply integral_mono_ae hD (A18.int_r.mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have heq : A18.mix m X α u - ∑ i,F i u =
          (A18.r u:ℂ)*(A18.S m A17.b (X*u) α-
            ∑ i,coeff i*A18.S 1 A17.b (X*u) (α+shift i)) := by
        unfold F A18.mix
        rw [mul_sub,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
      change ‖A18.mix m X α u - ∑ i,F i u‖ ≤ _
      rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (A18.rb hu).1]
      exact mul_le_mul_of_nonneg_left
        (AP_project_b m (X*u) α (mul_pos hx (A18.ip hu)) shift coeff hc hp he) (A18.rb hu).1
    _ = (2*log 2)^2*(8/3*log 2) := by rw [integral_mul_const,r_mass]
    _ ≤ 4 := by
      have hp : 0≤log 2 := log_nonneg (by norm_num)
      have hl : log 2≤0.694 := by linarith [log_two_lt_d9]
      calc
        _ ≤ (2*0.694:ℝ)^2*(8/3*0.694) := by
          apply mul_le_mul
          · exact pow_le_pow_left₀ (by positivity) (by linarith) 2
          · linarith
          · positivity
          · positivity
        _ ≤ _ := by norm_num

#print axioms AP_project_s
lemma zmod4_one_iff (n : ℕ) : (n:ZMod 4)=1 ↔ n%4=1 := by
  simpa only [Nat.cast_one,Nat.reduceMod] using ZMod.natCast_eq_natCast_iff' n 1 4
lemma zmod6_one_iff (n : ℕ) : (n:ZMod 6)=1 ↔ n%6=1 := by
  simpa only [Nat.cast_one,Nat.reduceMod] using ZMod.natCast_eq_natCast_iff' n 1 6

theorem ap4_b_projection_bound {X : ℝ} (hx : 0<X) (α : ℝ) :
    ‖A18.S 4 A17.b X α-∑ i,coeff4 i*A18.S 1 A17.b X (α+shift4 i)‖≤4 :=
  (AP_project_b 4 X α hx shift4 coeff4 coeff4_l1 (fun n hn => by
    rw [if_congr (zmod4_one_iff n) rfl rfl]; exact ap4_odd_projection n hn)
    (fun n hn h => by have := (zmod4_one_iff n).mp h; omega)).trans (by linarith [log_two_lt_d9])

theorem ap4_s_projection_bound {X : ℝ} (hx : 0<X) (α : ℝ) :
    ‖A18.S 4 A18.s X α-∑ i,coeff4 i*A18.S 1 A18.s X (α+shift4 i)‖≤4 :=
  AP_project_s 4 X α hx shift4 coeff4 coeff4_l1 (fun n hn => by
    rw [if_congr (zmod4_one_iff n) rfl rfl]; exact ap4_odd_projection n hn)
    (fun n hn h => by have := (zmod4_one_iff n).mp h; omega)

theorem ap6_b_projection_bound {X : ℝ} (hx : 0<X) (α : ℝ) :
    ‖A18.S 6 A17.b X α-∑ i,coeff6 i*A18.S 1 A17.b X (α+shift6 i)‖≤4 :=
  (AP_project_b 6 X α hx shift6 coeff6 coeff6_l1 (fun n hn => by
    rw [if_congr (zmod6_one_iff n) rfl rfl]; exact ap6_odd_projection n hn)
    (fun n hn h => by have := (zmod6_one_iff n).mp h; omega)).trans (by linarith [log_two_lt_d9])

theorem ap6_s_projection_bound {X : ℝ} (hx : 0<X) (α : ℝ) :
    ‖A18.S 6 A18.s X α-∑ i,coeff6 i*A18.S 1 A18.s X (α+shift6 i)‖≤4 :=
  AP_project_s 6 X α hx shift6 coeff6 coeff6_l1 (fun n hn => by
    rw [if_congr (zmod6_one_iff n) rfl rfl]; exact ap6_odd_projection n hn)
    (fun n hn h => by have := (zmod6_one_iff n).mp h; omega)

#print axioms ap4_b_projection_bound
#print axioms ap4_s_projection_bound
#print axioms ap6_b_projection_bound
#print axioms ap6_s_projection_bound
end Kourovka.Analytic
