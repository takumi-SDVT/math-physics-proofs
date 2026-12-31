import JProof.Bridge
import JProof.Regular
open MeasureTheory Set Filter
noncomputable section
namespace Cert
structure Below (a f : ℝ → ℝ) : Prop where
  nice : Nice f
  pos : ∀ x, 0 ≤ a x
  le : ∀ x, a x ≤ f x
theorem Below.mul {a b f g : ℝ → ℝ} (ha : Below a f) (hb : Below b g) :
    Below (conv a b) (conv f g) := by
  refine ⟨ha.nice.convN hb.nice,fun x => integral_nonneg fun t =>
    mul_nonneg (ha.pos _) (hb.pos _), fun x => ?_⟩
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun t => mul_nonneg (ha.pos _) (hb.pos _))
    (ha.nice.integrable hb.nice x)
    (Eventually.of_forall fun t => mul_le_mul (ha.le _) (hb.le _) (hb.pos _) (ha.nice.pos _))

def Entries (p : ℕ) (f : ℝ → ℝ) :=
  ∀ i < 2000, ∀ t ∈ cell H i, (digit p i : ℝ) / S ≤ f t

theorem entries_below {p : ℕ} {f : ℝ → ℝ} (hf : Nice f) (e : Entries p f) :
    Below (step p) f := by
  have hp : 0 < H := by unfold H; norm_num
  have eq (t : ℝ) : step p t = ∑ i ∈ Finset.range 2000,
      (cell H i).indicator (fun _ => (digit p i : ℝ) / S) t := by
    simp only [step,waves,tab,id_eq,oneCell H hp]
    apply Finset.sum_congr rfl
    intro i _
    simp only [indicator]
    split <;> simp
  refine ⟨hf,?_,?_⟩
  · intro t
    rw [eq]
    apply Finset.sum_nonneg
    intro i _
    unfold indicator S
    split <;> positivity
  intro t
  rw [eq]
  by_cases h : ∃ i < 2000, t ∈ cell H i
  · obtain ⟨i,hi,ht⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),indicator_of_mem ht]
    · exact e i hi t ht
    intro j _ hji
    apply indicator_of_notMem
    intro hj
    rcases lt_or_gt_of_ne hji with h|h
    · have q : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right q hp.le,hj.2,ht.1]
    have q : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right q hp.le,hj.1,ht.2]
  rw [Finset.sum_eq_zero (fun i hi => indicator_of_notMem
    (fun ht => h ⟨i,Finset.mem_range.mp hi,ht⟩) _)]
  exact hf.pos _

theorem reduceJ (a : Entries A (density s (12/100))) (d : Entries B (density s (7/100)))
    (c : Entries C (density b (25/100))) : 1.54 < J := by
  have ea := entries_below (sn.dens (by norm_num : (0:ℝ)<12/100)) a
  have eb := entries_below (sn.dens (by norm_num : (0:ℝ)<7/100)) d
  have ec := entries_below (bn.dens (by norm_num : (0:ℝ)<25/100)) c
  exact steps_pass.trans_le ((ea.mul (eb.mul (ec.mul (ec.mul eb)))).le 1)
#print axioms reduceJ
end Cert
