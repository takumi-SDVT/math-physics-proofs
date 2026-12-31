import Kourovka.A8.PaddedFactor

/-! Generic one-moving-factor rows of small dimension. All actor degrees
are greater than half the dimension; the lcm of distinct actor degrees
exceeds the dimension. Unlike F5's exceptional row, each active support
is therefore a singleton and there is at most one moving block. -/
noncomputable section
namespace Kourovka.A8.LowPaddedFactor
open Kourovka1599.RootCoordinates FactorSupport RowShapes SimpleSplit
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I→ℕ}
variable (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) (hA : A=∏ i,p i)
variable (hc : Nat.Coprime R A) (n : ℕ)
variable (hdeg : ∀ i,n<2*orderOf (R : ZMod (p i)))
variable (hlcm : ∀ i j,i≠j → n<Nat.lcm (orderOf (R : ZMod (p i))) (orderOf (R : ZMod (p j))))

include hinj in
theorem degree_dvd (f : Divisor (ZMod R) A) {i : I} (hi : i∈factorSupport hc hp hA f) :
    orderOf (R : ZMod (p i))∣f.1.natDegree := by
  rw [natDegree_eq_lcm_factorSupport hc hp hinj hA f]
  exact Finset.dvd_lcm hi

include hp hinj hA hc hdeg in
theorem moving_big (f : Divisor (ZMod R) A) (hf : f≠trivialDivisor R A) : n<2*f.1.natDegree := by
  have hne : factorSupport hc hp hA f≠∅ := fun e=>hf ((factorSupport_eq_empty_iff hc hp hinj hA f).mp e)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hle := Nat.le_of_dvd (natDegree_pos_of_divisor f) (degree_dvd hp hinj hA hc f hi)
  exact (hdeg i).trans_le (by omega)

include hinj hlcm in
theorem moving_support_single (f : Divisor (ZMod R) A) (hf : f≠trivialDivisor R A)
    (hd : f.1.natDegree≤n) : ∃ i, factorSupport hc hp hA f={i} := by
  have hne : factorSupport hc hp hA f≠∅ := fun e=>hf ((factorSupport_eq_empty_iff hc hp hinj hA f).mp e)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  refine ⟨i,?_⟩
  ext j
  simp only [Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hn
    have h := Nat.lcm_dvd (degree_dvd hp hinj hA hc f hi) (degree_dvd hp hinj hA hc f hj)
    exact (hlcm i j (Ne.symm hn)).not_ge ((Nat.le_of_dvd (natDegree_pos_of_divisor f) h).trans hd)
  · rintro rfl
    exact hi

def padN (f : Divisor (ZMod R) A) : List (Divisor (ZMod R) A) :=
  f :: List.replicate (n-f.1.natDegree) (trivialDivisor R A)

theorem padN_perm_iff (f g : Divisor (ZMod R) A) :
    (padN n f).Perm (padN n g) ↔ f=g := by
  constructor
  · intro h
    by_cases hf : f=trivialDivisor R A
    · subst f
      have hg : g∈padN n (trivialDivisor R A) := h.symm.mem_iff.mp (by simp [padN])
      simp only [padN,List.mem_cons,List.mem_replicate] at hg
      rcases hg with hg|⟨_,hg⟩ <;> exact hg.symm
    · have hfg : f∈padN n g := h.mem_iff.mp (by simp [padN])
      simp only [padN,List.mem_cons,List.mem_replicate] at hfg
      rcases hfg with hfg|⟨_,hfg⟩
      · exact hfg
      · exact (hf hfg).elim
  · rintro rfl
    exact List.Perm.refl _

theorem partition (L : List (Divisor (ZMod R) A)) :
    ∃ (M : List (Divisor (ZMod R) A)) (k : ℕ),
      (∀ f∈M,f≠trivialDivisor R A) ∧ L.Perm (M++List.replicate k (trivialDivisor R A)) := by
  classical
  induction L with
  | nil => exact ⟨[],0,by simp,List.Perm.refl _⟩
  | cons a tl ih =>
    obtain ⟨M,k,hM,hperm⟩ := ih
    by_cases ha : a=trivialDivisor R A
    · subst ha
      refine ⟨M,k+1,hM,?_⟩
      have h := hperm.cons (trivialDivisor R A)
      have h2 : (trivialDivisor R A :: (M++List.replicate k (trivialDivisor R A))).Perm
          (M++(trivialDivisor R A :: List.replicate k (trivialDivisor R A))) := List.perm_middle.symm
      rw [← List.replicate_succ] at h2
      exact h.trans h2
    · refine ⟨a::M,k,?_,hperm.cons _⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact ha
      · exact hM f hf

include hp hinj hA hc hdeg in
theorem all_padded (L : List (Divisor (ZMod R) A)) (hd : blockDim L=n) (hn : 0<n) :
    ∃ f, L.Perm (padN n f) := by
  obtain ⟨M,k,hM,hperm⟩ := partition L
  have hdim := blockDim_perm hperm
  rw [hd,blockDim_append,blockDim_replicate_trivialDivisor] at hdim
  cases M with
  | nil =>
    simp at hdim
    refine ⟨trivialDivisor R A,?_⟩
    have h1 : (trivialDivisor R A).1.natDegree=1 := trivialFactor_natDegree
    rw [padN,h1]
    have h2 : k=(n-1)+1 := by omega
    rw [← List.replicate_succ, ← h2] 
    simpa using hperm
  | cons f lf =>
    cases lf with
    | nil =>
      simp [blockDim_cons] at hdim
      refine ⟨f,?_⟩
      have hk : k=n-f.1.natDegree := by omega
      simpa [padN,hk] using hperm
    | cons g lg =>
      have hf := moving_big hp hinj hA hc n hdeg f (hM f (by simp))
      have hg := moving_big hp hinj hA hc n hdeg g (hM g (by simp))
      simp only [blockDim_cons] at hdim
      omega

#print axioms all_padded
#print axioms moving_support_single
end Kourovka.A8.LowPaddedFactor
