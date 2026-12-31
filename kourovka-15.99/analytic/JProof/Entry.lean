import JProof.Compare
import JProof.WeightProof
open Real Set MeasureTheory
noncomputable section
namespace Cert
theorem Hp : 0 < H := by unfold H; norm_num
def width (w : ℕ) : ℝ := w/100
theorem wp {w : ℕ} (h : 0 < w) : 0 < width w := by unfold width; positivity
theorem bounds {i : ℕ} {t : ℝ} (ht : t ∈ cell H i) :
    (i:ℝ)*H ≤ t ∧ t ≤ (↑(i+1):ℝ)*H := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact ⟨ht.1.le,ht.2⟩

theorem combine {x y z : ℝ} {a c : ℕ}
    (h : 0 ≤ x) (hx : x ≤ y) (hz : y ≤ z)
    (ha : (a:ℝ)/P ≤ b x) (hc : (c:ℝ)/P ≤ b z) :
    ((min a c:ℕ):ℝ)/P ≤ b y := by
  apply le_trans _ (endpoints h hx hz)
  exact le_min ((div_le_div_of_nonneg_right (by exact_mod_cast min_le_left a c)
    (by positivity)).trans ha) ((div_le_div_of_nonneg_right
    (by exact_mod_cast min_le_right a c) (by positivity)).trans hc)

theorem gridEdge {w : ℕ} (hw : 0 < w) (i j : ℕ) :
    (edge w i j : ℝ)/P ≤ b (i*H/width w/U j) := by
  have h := raw_le (i*40000) (2000*w*(100+j)) (by positivity)
  unfold edge
  convert h using 2
  unfold H width U
  push_cast
  field_simp
  ring

theorem starEndpoint {w i : ℕ} (hw : 0 < w) {t : ℝ} (ht : t ∈ cell H i)
    (j : ℕ) {u : ℝ} (hu : u ∈ Icc (U j) (U (j+1))) :
    ((min (edge w i (j+1)) (edge w (i+1) j) : ℕ):ℝ)/P ≤ b (t/width w/clip u) := by
  have h := bounds ht
  have hH := Hp
  have hW := wp hw
  have ht0 := (mul_nonneg (Nat.cast_nonneg _) hH.le).trans h.1
  have hu0 := (Upos j).trans_le hu.1
  rw [clip,max_eq_right ((Ulo j).trans hu.1)]
  apply combine _ _ _ (gridEdge hw i (j+1)) (gridEdge hw (i+1) j)
  · exact div_nonneg (by positivity) (Upos _).le
  · exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right h.1 hW.le) hu0 hu.2
  exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right h.2 hW.le) (Upos _) hu.1

theorem binBound {w i : ℕ} (hw : 0 < w) {t : ℝ} (ht : t ∈ cell H i)
    (j : ℕ) (hj : j < 300) :
    (summand W w i j : ℝ)/P^2 ≤ ∫ u in U j..U (j+1), integrand (t/width w) u := by
  let v : ℝ := (↑(min (edge w i (j+1)) (edge w (i+1) j)) : ℝ)/P
  have hv : 0 ≤ v := by unfold v; positivity
  calc
    _ = v*((digit W j:ℝ)/P) := by unfold summand v; rw [Nat.cast_mul]; ring
    _ ≤ v*(∫ u in U j..U (j+1), mass u) := mul_le_mul_of_nonneg_left (mass_lower j hj) hv
    _ = ∫ u in U j..U (j+1), v*mass u := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ _ := intervalIntegral.integral_mono_on (Uinc j)
      ((mc.intervalIntegrable _ _).const_mul _) ((icx _).intervalIntegrable _ _)
      fun u hu => mul_le_mul_of_nonneg_right (starEndpoint hw ht j hu) (mp u)

theorem tally_sum (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,Finset.sum_range_succ]

theorem starBound {w i : ℕ} (hw : 0 < w) {t : ℝ} (ht : t ∈ cell H i) :
    (tally (summand W w i) 300 : ℝ)/P^2 ≤ s (t/width w) := by
  rw [tally_sum,Nat.cast_sum,Finset.sum_div,se]
  have h := Finset.sum_le_sum (s:=Finset.range 300)
    (fun j hj => binBound hw ht j (Finset.mem_range.mp hj))
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (fun _ _ => (icx _).intervalIntegrable _ _),
    show U 0 = 1/4 by norm_num [U],show U 300 = 1 by norm_num [U]] at h
  exact h
#print axioms starBound

theorem normBound {p i w : ℕ} {f : ℝ → ℝ} {t : ℝ} (hw : 0 < w)
    (h : (digit p i : ℝ)/S * (width w * (1253315/1000000)) ≤ f (t/width w)) :
    (digit p i : ℝ)/S ≤ density f (width w) t := by
  have hw' := wp hw
  rw [density,le_div_iff₀ (mul_pos hw' Lpos)]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Lupper.le hw'.le)
    (by unfold S; positivity)) h

theorem starEntries (p w : ℕ) (hw : 0 < w)
    (tests : ∀ i < 2000, testS W w p i = true) : Entries p (density s (width w)) := by
  intro i hi t ht
  apply normBound hw
  have e := tests i hi
  rw [testS,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  rcases e with e|e
  · rw [e,Nat.cast_zero,zero_div,zero_mul]
    exact sn.pos _
  apply le_trans _ (starBound hw ht)
  have a : (digit p i : ℝ) * ((P:ℝ)*P*w*1253315) ≤
      (tally (summand W w i) 300:ℝ) * 10^8 * 10^8 := by exact_mod_cast e
  unfold S width
  rw [le_div_iff₀ (pow_pos (show (0:ℝ)<P by exact_mod_cast Ppos) 2)]
  linarith

theorem bulletEdge (i : ℕ) : (raw (i*4) 2000 : ℝ)/P ≤ b (i*H/width 25) := by
  have e := raw_le (i*4) 2000 (by decide)
  convert e using 2
  norm_num [H,width]
  ring

theorem bulletEntries (p : ℕ) (tests : ∀ i < 2000, testB p i = true) :
    Entries p (density b (width 25)) := by
  intro i hi t ht
  apply normBound (by decide)
  have e := tests i hi
  rw [testB,decide_eq_true_eq] at e
  have h := bounds ht
  have hw := wp (by decide : 0 < 25)
  have hH := Hp
  apply le_trans _ (combine (by positivity)
    (div_le_div_of_nonneg_right h.1 hw.le) (div_le_div_of_nonneg_right h.2 hw.le)
    (bulletEdge i) (bulletEdge (i+1)))
  have a : (digit p i : ℝ) * ((P:ℝ)*1253315) ≤
      (↑(min (raw (i*4) 2000) (raw ((i+1)*4) 2000)) : ℝ) * 10^8 * 4000000 :=
    by exact_mod_cast e
  rw [le_div_iff₀ (show (0:ℝ)<P by exact_mod_cast Ppos)]
  unfold S width
  rw [show (↑(25:ℕ):ℝ) = 25 by norm_num]
  linarith
#print axioms starEntries
#print axioms bulletEntries
end Cert
