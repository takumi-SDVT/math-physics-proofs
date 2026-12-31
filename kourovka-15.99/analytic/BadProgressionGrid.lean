import MellinGrid
import A22Packed.BadElementaryPair
import A22Packed.Wrapper

noncomputable section
namespace A22
open Real Set MeasureTheory Finset
open scoped ArithmeticFunction.vonMangoldt
open Kourovka.Analytic

/-- Same row weights as r12Eta, written against A22's finite certificate
interface. The connecting equality with the original r12Weight is separate. -/
def rowEta (i : I) (t : ℝ) : ℝ :=
  if i=2 ∨ i=3 then A17.b t else A18.s t

lemma rowEta_nonneg (i : I) (t : ℝ) : 0≤rowEta i t := by
  unfold rowEta
  split
  · exact grid_b_nonneg _
  · rw [A18.s_eq]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact mul_nonneg (A18.rb hu).1 (grid_b_nonneg _)

theorem rowEta_grid (i : I) (X' p : ℝ) (hX : 0<X') (hp : 0<p) (N : ℕ) :
    (∑ j∈range (N+1),rowEta i ((1+p*j)/X'))≤(X'/p)*L+2*S i := by
  fin_cases i
  · exact actual_s_grid X' p hX hp N
  · exact actual_s_grid X' p hX hp N
  · exact actual_b_grid X' p hX hp N
  · exact actual_b_grid X' p hX hp N
  · exact actual_s_grid X' p hX hp N

/-- Exact formula-interface, used later with the original r12Weight. -/
def RowFormula (N : ℕ) (W : Weights) : Prop :=
  ∀ i b, W i b = if b % m i = 1 then Λ b * rowEta i (b/X N i)/(L*X N i) else 0

theorem elementary_cross_row {N : ℕ} {W : Weights} (hn : Nmin≤N)
    (hW : RowFormula N W) (i j : I) (a : ℕ) (ha : a∈R N) (hg : good i a) :
    single N (W j) (crossP i j a) ≤
      log N*((a:ℝ)⁻¹+2*S j/(L*X N j)) := by
  classical
  obtain ⟨t,hs⟩ := scale_exists (by exact_mod_cast hn : (Nmin:ℝ)≤N)
  have hp : 0<a := hg.1.1.pos
  have hpa : 0<(a:ℝ) := by exact_mod_cast hp
  have hx := hs.xpI j
  have hln : 0≤log (N:ℝ) := hs.lp
  have hden := mul_pos Lpos hx
  let v := (R N).filter (crossP i j a)
  let g := fun k : ℕ => 1+a*k
  have hinj : Set.InjOn g (↑(range (N+1)) : Set ℕ) := by
    intro x hx y hy he
    unfold g at he
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  have hsub : v⊆(range (N+1)).image g := by
    intro b hb
    obtain ⟨hbR,hcross⟩ := Finset.mem_filter.mp hb
    obtain ⟨k,hk⟩ := hcross.2.2
    have hbp : 0<b := hcross.2.1.1.1.pos
    have hbN : b≤N := by simpa [R] using hbR
    have he : b=1+a*k := by omega
    have hle : k≤a*k := Nat.le_mul_of_pos_left k hp
    exact mem_image.mpr ⟨k,mem_range.mpr (by omega),he.symm⟩
  have hterm (b : ℕ) (hb : b∈v) :
      W j b≤log N/(L*X N j)*rowEta j (b/X N j) := by
    obtain ⟨hbr,hc⟩ := mem_filter.mp hb
    have hbN : b≤N := by simpa [R] using hbr
    have hb0 : 0<(b:ℝ) := by exact_mod_cast hc.2.1.1.1.pos
    have hlog : log (b:ℝ)≤log (N:ℝ) := log_le_log hb0 (by exact_mod_cast hbN)
    rw [hW j b,if_pos hc.2.1.2]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans hlog)
      (rowEta_nonneg _ _)
  unfold single
  rw [←sum_filter]
  change (∑ b∈v,W j b)≤_
  calc
    _ ≤ ∑ b∈v,log N/(L*X N j)*rowEta j (b/X N j) :=
      sum_le_sum hterm
    _ ≤ ∑ b∈(range (N+1)).image g,log N/(L*X N j)*rowEta j (b/X N j) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>mul_nonneg (div_nonneg hln hden.le) (rowEta_nonneg _ _))
    _ = log N/(L*X N j)*(∑ k∈range (N+1),rowEta j ((1+(a:ℝ)*k)/X N j)) := by
      rw [sum_image hinj,mul_sum]
      simp only [g,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    _ ≤ log N/(L*X N j)*((X N j/a)*L+2*S j) :=
      mul_le_mul_of_nonneg_left (rowEta_grid j _ _ hx hpa N) (div_nonneg hln hden.le)
    _ = _ := by field_simp [Lpos.ne',hx.ne',hpa.ne'] <;> ring

theorem elementary_cross_pairs {N : ℕ} {W : Weights} (hn : Nmin≤N)
    (hW : RowFormula N W) (hw : NN N W)
    (peak : ∀ i a,a∈R N → W i a≤cap N i)
    (total : ∀ i,∑ a∈R N,W i a≤1.01) (i j : I) :
    pair N (W i) (W j) (crossP i j)≤directedElementary N i j :=
  directed_pair_elementary hw i j (peak i) (total i) hn (elementary_cross_row hn hW i j)

#print axioms elementary_cross_row
#print axioms elementary_cross_pairs
end A22
