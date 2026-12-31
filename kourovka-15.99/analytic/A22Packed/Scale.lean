import A22Packed.Base
noncomputable section
namespace A22
open Real
def Nmin : ℕ := 12*(2*10^24-9410)+1499
def M : ℝ := 0.09264*1.54
def L := √(π/2)
def w : I → ℝ := ![0.12,0.07,0.25,0.25,0.07]
def S : I → ℝ := ![1.42,1.42,0.736,0.736,1.42]
def X (x : ℝ) (i : I) := x*w i/c i
def U (x : ℝ) (i : I) := 1.01*L*X x i
def cap (x : ℝ) (i : I) := S i*log x/(L*X x i)
def pp (x : ℝ) (i : I) := 1.4262*10*√(X x i)/(L*X x i)
def small (x : ℝ) (i : I) := 19*log 19*16*(19/X x i)^2/(L*X x i)
def equal (x : ℝ) (i j : I) := U x i*S j*log x/(L^2*X x i*X x j)
def directed (x : ℝ) (i j : I) :=
  log x*(L*X x j*S i*1.01624*(1+log x)+2*S j*U x i)/(L^2*X x i*X x j)
def r : I → ℝ := ![50000000000,100000000000,380000000000,200000000000,85000000000]
def F : I → ℝ := ![600000,600000,6000,22000,600000]
lemma Llow : 1.25 ≤ L := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_d2])
lemma Lpos : 0 < L := lt_of_lt_of_le (by norm_num) Llow
lemma data (i : I) : 0 < (c i:ℝ) ∧ 0 < w i ∧ 0 ≤ S i ∧ S i ≤ 1.5 ∧
    50000000000 ≤ r i ∧ 0 < F i ∧ F i ≤ 600000 ∧
    r i ^ 2 * c i ≤ (2200000:ℝ)^4 * w i ∧ S i * 64 * c i ≤ F i * 1.25 * w i := by
  fin_cases i <;> norm_num [c,w,S,r,F]
structure Scale (x t : ℝ) : Prop where
  t1 : 1 ≤ t
  xid : x = (2200000*t)^4
  x1 : 1 ≤ x
  lg : log x ≤ 64*t
lemma scale_exists {x : ℝ} (hx : (Nmin:ℝ) ≤ x) : ∃ t, Scale x t := by
  have h : (2200000:ℝ)^4 ≤ x := by norm_num [Nmin] at hx ⊢; linarith
  have x1 : 1 ≤ x := by linarith
  let t := √(√x)/2200000
  have ht : 1 ≤ t := by
    rw [show t = √(√x)/2200000 from rfl,le_div_iff₀ (by norm_num : (0:ℝ)<2200000),one_mul,
      le_sqrt (by norm_num) (by positivity),le_sqrt (by norm_num) (by linarith)]
    linarith
  have ht0 : 0 < t := by linarith
  have id : x = (2200000*t)^4 := by
    rw [show 2200000*t = √(√x) by unfold t; ring,show (4:ℕ) = 2*2 by decide,pow_mul,
      sq_sqrt (by positivity),sq_sqrt (by linarith)]
  refine ⟨t,ht,id,x1,?_⟩
  have hl := log_le_log (by norm_num : (0:ℝ)<2200000)
    (by norm_num : (2200000:ℝ) ≤ 2^22)
  rw [log_pow] at hl
  rw [id,log_pow,log_mul (by norm_num) ht0.ne']
  norm_num at hl ⊢
  linarith [log_two_lt_d9,log_le_sub_one_of_pos ht0]
end A22
