import JProof.Slice
open MeasureTheory Set
noncomputable section
namespace Cert
variable {ι κ : Type}
structure Table (ι : Type) where
  ids : Finset ι
  off : ι → ℕ
  val : ι → ℝ

def join (a : Table ι) (b : Table κ) : Table (ι × κ) :=
  ⟨a.ids ×ˢ b.ids, fun p => a.off p.1 + b.off p.2, fun p => a.val p.1 * b.val p.2⟩

def waves (a : Table ι) (h : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ a.ids, a.val i * K h n (x - a.off i * h)

def cell (h : ℝ) (i : ℕ) := Ioc (i*h) (i*h+h)
theorem oneCell (h : ℝ) (hp : 0 < h) (i : ℕ) (t : ℝ) :
    K h 0 (t-i*h) = (cell h i).indicator (fun _ => (1:ℝ)) t := by
  rw [Kbase _ _ hp]
  simp [cell,indicator,mem_Ioc,sub_pos,add_comm]

theorem pair (h : ℝ) (hp : 0 < h) (n i j : ℕ) (a b x : ℝ) :
    Integrable (fun t => a * K h 0 (t-i*h) * (b * K h n (x-t-j*h))) ∧
    (∫ t, a * K h 0 (t-i*h) * (b * K h n (x-t-j*h))) =
    a*b * K h (n+1) (x-(↑(i+j):ℝ)*h) := by
  have e : (fun t => a * K h 0 (t-i*h) * (b * K h n (x-t-j*h))) =
      (cell h i).indicator (fun t => a*b*K h n (x-j*h-t)) := by
    funext t
    rw [oneCell _ hp]
    simp only [indicator]
    split <;> rw [show x-t-j*h=x-j*h-t by ring] <;> ring
  rw [e,cell,integrable_indicator_iff measurableSet_Ioc,integral_indicator measurableSet_Ioc]
  have le : (i:ℝ)*h ≤ i*h+h := by linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp
    ((Ki h n (x-j*h) _ _).const_mul _), ?_⟩
  rw [← intervalIntegral.integral_of_le le, intervalIntegral.integral_const_mul]
  have tr := intervalIntegral.integral_comp_add_left (a:=0) (b:=h)
    (fun t => K h n (x-j*h-t)) (i*h)
  rw [add_zero] at tr
  rw [← tr, ← Knext]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  push_cast
  ring_nf

theorem convolve (a : Table ι) (b : Table κ) (h : ℝ) (hp : 0 < h) (n : ℕ) :
    conv (waves a h 0) (waves b h n) = waves (join a b) h (n+1) := by
  funext x
  unfold conv waves
  simp only [join,Finset.sum_product,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => (pair h hp n _ _ _ _ _).2
    exact fun j _ => (pair h hp n _ _ _ _ _).1
  exact fun i _ => integrable_finsetSum _ fun j _ => (pair h hp n _ _ _ _ _).1

def fiveTable (a b c d e : Table ℕ) := join a (join b (join c (join d e)))
def total (z : Table ι) (N : ℕ) := ∑ i ∈ z.ids, z.val i * weight N (z.off i)

theorem step_identity (a b c d e : Table ℕ) (N : ℕ) (h : ℝ) (hp : 0 < h)
    (hn : (N:ℝ)*h=1) :
    five (waves a h 0) (waves b h 0) (waves c h 0) (waves d h 0) (waves e h 0) =
    total (fiveTable a b c d e) N * h^4 / 24 := by
  unfold five
  rw [convolve d e h hp, convolve c _ h hp, convolve b _ h hp, convolve a _ h hp, ← hn]
  unfold waves total fiveTable
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [grid N _ h hp]
  ring
#print axioms step_identity
end Cert
