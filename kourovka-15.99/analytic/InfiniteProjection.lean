import Tool2Geometry
import Kourovka.Analytic.APMinorNormalized
import Mathlib.Data.Rat.Lemmas

noncomputable section
namespace Kourovka.Analytic
open Real Set ReducedDenominator
set_option maxHeartbeats 300000

/-- The two actual b-rows and three s-rows, with the original AP shifts. -/
def bRow (j : Fin 2) : Fin 5 := ![2,3] j
def sRow (i : Fin 3) : Fin 5 := ![0,1,4] i
def Kproj (j : Fin 2) : ℕ := ![408,114] j
def shiftRat (i b : Fin 3) : ℚ :=
  if i=1 then ![0,1/3,2/3] b else ![0,1/4,3/4] b

def ratioRat (j : Fin 2) (i : Fin 3) : ℚ :=
  (r12bCoeffs (bRow j):ℚ)/(2*(r12bCoeffs (sRow i):ℚ))
def offsetRat (j : Fin 2) (i b : Fin 3) : ℚ :=
  (r12bCoeffs (bRow j):ℚ)/(r12bCoeffs (sRow i):ℚ) * shiftRat i b

def ratioNum (i : Fin 3) : ℤ := ![8,51,38] i
def offsetNum (i b : Fin 3) : ℤ := ![![0,4,12],![0,34,68],![0,19,57]] i b
lemma ratio_eq (j : Fin 2) (i : Fin 3) :
    ratioRat j i = (ratioNum i : ℚ)/(Kproj j:ℚ) := by
  fin_cases j <;> fin_cases i <;> norm_num [ratioRat,bRow,sRow,Kproj,r12bCoeffs,ratioNum]
lemma offset_eq (j : Fin 2) (i b : Fin 3) :
    offsetRat j i b = (offsetNum i b : ℚ)/(Kproj j:ℚ) := by
  fin_cases j <;> fin_cases i <;> fin_cases b <;> norm_num [offsetRat,bRow,sRow,Kproj,r12bCoeffs,shiftRat,offsetNum]
lemma den_divInt_dvd_nat (a : ℤ) (n : ℕ) : (Rat.divInt a (n:ℤ)).den ∣ n := by
  exact_mod_cast Rat.den_dvd a (n:ℤ)
lemma ratio_den (j : Fin 2) (i : Fin 3) : (ratioRat j i).den ∣ Kproj j := by
  rw [ratio_eq, ← Int.cast_natCast (R:=ℚ), Rat.intCast_div_eq_divInt]
  exact den_divInt_dvd_nat _ _
lemma offset_den (j : Fin 2) (i b : Fin 3) : (offsetRat j i b).den ∣ Kproj j := by
  rw [offset_eq, ← Int.cast_natCast (R:=ℚ), Rat.intCast_div_eq_divInt]
  exact den_divInt_dvd_nat _ _

def projectedRat (j : Fin 2) (i b : Fin 3) (r : ℚ) : ℚ :=
  ratioRat j i*r-offsetRat j i b

lemma projected_den (j : Fin 2) (i b : Fin 3) (r : ℚ) :
    (projectedRat j i b r).den ∣ Kproj j*r.den := by
  unfold projectedRat
  apply (Rat.sub_den_dvd_lcm _ _).trans
  apply Nat.lcm_dvd
  · exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (ratio_den j i) (dvd_refl r.den))
  · exact (offset_den j i b).trans (Nat.dvd_mul_right _ _)

lemma Kproj_pos (j : Fin 2) : 0<Kproj j := by fin_cases j <;> norm_num [Kproj]
lemma shiftRat_eq (i b : Fin 3) : (shiftRat i b:ℝ)=r12Shift (sRow i) b := by
  fin_cases i <;> fin_cases b <;> norm_num [shiftRat,sRow,r12Shift,shift4,shift6]

lemma projected_error (j : Fin 2) (i b : Fin 3) (r : ℚ) (α : ℝ) :
    |(r12bCoeffs (bRow j):ℝ)*α-(projectedRat j i b r:ℝ)| =
      (r12bCoeffs (bRow j):ℝ)/(2*(r12bCoeffs (sRow i):ℝ)) *
        |2*((r12bCoeffs (sRow i):ℝ)*α+r12Shift (sRow i) b)-r| := by
  have hc : (0:ℝ)<r12bCoeffs (sRow i) := by fin_cases i <;> norm_num [sRow,r12bCoeffs]
  have hd : (0:ℝ)≤r12bCoeffs (bRow j) := by positivity
  unfold projectedRat ratioRat offsetRat
  push_cast
  rw [shiftRat_eq]
  have he :
      (r12bCoeffs (bRow j):ℝ)*α-
        ((r12bCoeffs (bRow j):ℝ)/(2*(r12bCoeffs (sRow i):ℝ))*r -
           (r12bCoeffs (bRow j):ℝ)/(r12bCoeffs (sRow i):ℝ)*r12Shift (sRow i) b) =
       (r12bCoeffs (bRow j):ℝ)/(2*(r12bCoeffs (sRow i):ℝ)) *
        (2*((r12bCoeffs (sRow i):ℝ)*α+r12Shift (sRow i) b)-r) := by
    field_simp <;> ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg hd (by positivity))]

/-- A small rational approximation to any of the nine real shifted phases
projects to each real b-row. The strict 15 margin absorbs the ceiling. -/
theorem projection_bound {N R α : ℝ} (hN : 0<N) (hR : 0<R)
    (j : Fin 2) (i b : Fin 3) (r : ℚ)
    (hr : Tool2.t ((r12bCoeffs (sRow i):ℝ)*α+r12Shift (sRow i) b)
      (r12X N (sRow i)) r≤R) :
    ((projectedRat j i b r).den:ℝ)≤(Kproj j:ℝ)*R/2 ∧
    |(r12bCoeffs (bRow j):ℝ)*α-(projectedRat j i b r:ℝ)| <
      15*((Kproj j:ℝ)*R/2)/((projectedRat j i b r).den*r12X N (bRow j)) := by
  have hq : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hd : (0:ℝ)<(projectedRat j i b r).den := by exact_mod_cast (projectedRat j i b r).den_pos
  have hK : (0:ℝ)<Kproj j := by exact_mod_cast Kproj_pos j
  have hdq : ((projectedRat j i b r).den:ℝ)≤(Kproj j:ℝ)*r.den := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Kproj_pos j) r.den_pos) (projected_den j i b r)
  have hsmall := (le_max_left _ _).trans hr
  have hoff := (le_max_right _ _).trans hr
  have hqR : (r.den:ℝ)≤R/2 := by linarith
  refine ⟨hdq.trans ?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hqR hK.le]
  rw [projected_error]
  have hXs : 0<r12X N (sRow i) := by fin_cases i <;> norm_num [r12X,sRow,r12Weights,r12bCoeffs] <;> positivity
  have hXb : 0<r12X N (bRow j) := by fin_cases j <;> norm_num [r12X,bRow,r12Weights,r12bCoeffs] <;> positivity
  have hfac : (r12bCoeffs (bRow j):ℝ)/(2*(r12bCoeffs (sRow i):ℝ))*4*r12X N (bRow j) <
      (15/2)*r12X N (sRow i) := by
    fin_cases j <;> fin_cases i <;> norm_num [r12X,bRow,sRow,r12Weights,r12bCoeffs] <;> linarith
  have hA : 0≤(r12bCoeffs (bRow j):ℝ)/(2*(r12bCoeffs (sRow i):ℝ)) := by positivity
  have hB : 0≤|2*((r12bCoeffs (sRow i):ℝ)*α+r12Shift (sRow i) b)-r| := abs_nonneg _
  apply (lt_div_iff₀ (mul_pos hd hXb)).2
  calc
    _ ≤ ((r12bCoeffs (bRow j):ℝ)/(2*(r12bCoeffs (sRow i):ℝ))) *
        |2*((r12bCoeffs (sRow i):ℝ)*α+r12Shift (sRow i) b)-r| * ((Kproj j:ℝ)*r.den*r12X N (bRow j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdq hXb.le) (mul_nonneg hA hB)
    _ = ((r12bCoeffs (bRow j):ℝ)/(2*(r12bCoeffs (sRow i):ℝ))*4*r12X N (bRow j)) *
        (r12X N (sRow i)*r.den*|2*((r12bCoeffs (sRow i):ℝ)*α+r12Shift (sRow i) b)-r|/4) *
          (Kproj j:ℝ) / r12X N (sRow i) := by field_simp <;> ring
    _ ≤ ((r12bCoeffs (bRow j):ℝ)/(2*(r12bCoeffs (sRow i):ℝ))*4*r12X N (bRow j)) *
        R * (Kproj j:ℝ) / r12X N (sRow i) := by
          gcongr
    _ < 15 * ((Kproj j:ℝ)*R/2) := by
      apply (div_lt_iff₀ hXs).2
      nlinarith only [mul_lt_mul_of_pos_right hfac (mul_pos hR hK)]

#print axioms projected_den
#print axioms projection_bound
end Kourovka.Analytic
