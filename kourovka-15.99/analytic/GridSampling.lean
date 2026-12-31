import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set Finset

/-- A positive unimodal function sampled at unit spacing. At most the two
samples adjacent to the maximum are charged separately. -/
theorem grid_unimodal_sum {g : ℝ→ℝ} {p S : ℝ} (N : ℕ)
    (hc : Continuous g) (hn : ∀ x, 0≤g x) (hb : ∀ x,g x≤S)
    (hm : MonotoneOn g (Iic p)) (ha : AntitoneOn g (Ici p)) :
    (∑ j∈range (N+1),g j) ≤ (∫ x in (0:ℝ)..N,g x)+2*S := by
  have hS : 0≤S := (hn 0).trans (hb 0)
  by_cases hp0 : p≤0
  · have hanti : AntitoneOn g (Icc (0:ℝ) N) := ha.mono fun x hx => hp0.trans hx.1
    have h := AntitoneOn.sum_le_integral (a:=N) (x₀:=0) (by simpa using hanti)
    change (∑ j∈range N, g (0+↑(j+1))) ≤ _ at h
    simp only [zero_add] at h
    rw [sum_range_succ']
    simp only [Nat.cast_zero]
    linarith [hb 0]
  by_cases hpN : (N:ℝ)≤p
  · have hmono : MonotoneOn g (Icc (0:ℝ) N) := hm.mono fun x hx => hx.2.trans hpN
    have h := MonotoneOn.sum_le_integral (a:=N) (x₀:=0) (by simpa using hmono)
    simp only [zero_add] at h
    rw [sum_range_succ]
    linarith [hb N]
  have hpp : 0≤p := le_of_not_ge hp0
  let m := ⌊p⌋₊
  have hmp : (m:ℝ)≤p := Nat.floor_le hpp
  have hpm : p<m+1 := Nat.lt_floor_add_one p
  have hmN : m+1≤N := by
    have h : (m:ℝ)<N := hmp.trans_lt (lt_of_not_ge hpN)
    have h' : m<N := by exact_mod_cast h
    omega
  have hmN' : (m:ℝ)+1≤N := by exact_mod_cast hmN
  let k := N-(m+1)
  have hk : m+1+k=N := by dsimp [k]; omega
  have hk' : (m:ℝ)+1+k=N := by exact_mod_cast hk
  have hmono : MonotoneOn g (Icc (0:ℝ) m) := hm.mono fun x hx => hx.2.trans hmp
  have hanti : AntitoneOn g (Icc ((m:ℝ)+1) ((m:ℝ)+1+k)) := ha.mono fun x hx => hpm.le.trans hx.1
  have hleft := MonotoneOn.sum_le_integral (a:=m) (x₀:=0) (by simpa using hmono)
  simp only [zero_add] at hleft
  have hright := AntitoneOn.sum_le_integral (a:=k) (x₀:=(m:ℝ)+1) hanti
  rw [hk'] at hright
  have heq : (∑ j∈range (N+1),g j)=
      (∑ j∈range m,g j)+g m+g (m+1)+
      ∑ j∈range k,g ((m:ℝ)+1+↑(j+1)) := by
    rw [show N+1=m+2+k by omega,sum_range_add,sum_range_succ,sum_range_succ]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    congr 1
    apply sum_congr rfl
    intro j hj
    congr 1
    ring
  rw [heq]
  have hmid : 0≤∫ x in (m:ℝ)..(m:ℝ)+1,g x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x hx=>hn x)
  have hjoin :
      (∫ x in (0:ℝ)..m,g x)+(∫ x in (m:ℝ)..(m:ℝ)+1,g x)+
       (∫ x in (m:ℝ)+1..N,g x) = ∫ x in (0:ℝ)..N,g x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  linarith [hleft,hright,hb m,hb ((m:ℝ)+1)]

#print axioms grid_unimodal_sum
end Kourovka.Analytic
