import Kourovka.A8.ActualSupportPartition

/-! Exact finite sum over every actual kernel tag triple, for each sector. -/
noncomputable section
namespace Kourovka.A8.ActualSectorSum
open Kourovka1599.A5.P4Count Kourovka1599.A5.LocalDegreeTwo
open RowShapes ActualRowSupport ActualActionOrbit ActualSupportPartition
open SupportTableJoin SupportTagWeights F5OrbitPolynomial
open scoped BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
local instance : Fintype F5Row := Fintype.ofEquiv (Fin 3) rowEquiv.symm
local instance : Fintype Tag := Fintype.ofEquiv (Fin 15) tagEquiv.symm
local instance (q : Prop) : Decidable q := Classical.propDecidable q

def tagTripleEquiv : (F5Row → Tag) ≃ Tag × Tag × Tag where
  toFun t := (t .row1,t .row2,t .row3)
  invFun t r := match r with
    | .row1 => t.1
    | .row2 => t.2.1
    | .row3 => t.2.2
  left_inv t := by funext r; cases r <;> rfl
  right_inv t := rfl

def tagIndicator (r : F5Row) (S : Finset (Fin 6)) (i : Tag) : ℕ :=
  if allowed r S i then 1 else 0

def excWeight (a : ℕ) (i : Tag) : ℕ :=
  if i=.inl 0 then a+2 else if active i then 1 else 0

theorem tagIndicator_sum (r : F5Row) (S : Finset (Fin 6))
    (he : ¬(r=.row1 ∧ S={0})) :
    (∑ i : Tag, tagIndicator r S i) = if S=∅ then 15 else 1 := by
  classical
  rw [show (∑ i : Tag, tagIndicator r S i) = Nat.card {i : Tag // allowed r S i} by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact (Finset.card_filter (allowed r S) Finset.univ).symm]
  by_cases h : S=∅
  · subst S
    simpa using allowed_empty_card r
  · rw [if_neg h]
    exact allowed_regular_card r S h he

theorem excWeight_sum (a : ℕ) : (∑ i : Tag, excWeight a i)=a+6 := by
  classical
  have h : ∀ i : Tag, excWeight a i = (if i=.inl 0 then a+2 else 0) + (if active i then 1 else 0) := by
    intro i
    by_cases e : i=.inl 0
    · subst i
      simp [excWeight,active]
    · simp [excWeight,e]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  have he : (∑ i : Tag, if i=.inl 0 then a+2 else 0) = a+2 := by
    rw [Finset.sum_eq_single (.inl 0 : Tag)]
    · simp
    · intro i _ hn
      simp [hn]
    · simp
  have hc : (∑ i : Tag, if active i then 1 else 0) = 4 := by
    rw [← Finset.card_filter,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    exact active_card
  rw [he,hc]

theorem regular_of_allowed (r : F5Row) (S : Finset (Fin 6)) (i : Tag)
    (ha : allowed r S i) (he : ¬(r=.row1 ∧ S={0})) :
    i=.inl 0 ∨ S=∅ := by
  rcases ha with h|h|⟨h1,h2,_⟩
  · exact Or.inr h
  · exact Or.inl h
  · exact (he ⟨h1,h2⟩).elim

variable {p : Fin 6 → ℕ} {A : ℕ} [NeZero A]
variable (hp : ∀ j,(p j).Prime) (hinj : Function.Injective p) (hA : A=∏ j,p j)
variable (R : F5Row → ℕ) [∀ r, Fact (R r).Prime] [∀ r, Fact (3<R r)]
variable (hc : ∀ r, Nat.Coprime (R r) A) (hr : ∀ r, RowOrderHyp r (R r) p)
variable (s : SectorIndex) (t : F5Row → Tag)
abbrev S := supportsOf s.1

include hinj hr in
theorem card_zero_of_disallowed (hs : Squarefree A) (r : F5Row)
    (hn : ¬allowed r (S s r) (t r)) :
    Nat.card (SFQuot hp hA R hc t (S s))=0 := by
  letI := no_disallowed_fiber hp hinj hA R hc hr t (S s) hs r hn
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem exc_private_coordinates (he : s.1.x=[0]) :
    S s .row1={0} ∧ (0:Fin 6)∉S s .row2 ∧ (0:Fin 6)∉S s .row3 ∧ Disjoint (S s .row2) (S s .row3) := by
  have h1 : S s .row1={0} := by
    apply supportCode_injective
    rw [supportsOf_code s.1 s.2, supportCode_singleton_zero]
    exact he
  have h := no_shared s.1 ((classification s.1 s.2).1 he)
  have h0 : (0:Fin 6) ∈ S s .row1 := by rw [h1]; simp
  refine ⟨h1,?_,?_,?_⟩
  · intro h2
    have eq := h 0 .row1 .row2 h0 h2
    cases eq
  · intro h3
    have eq := h 0 .row1 .row3 h0 h3
    cases eq
  · exact Finset.disjoint_left.mpr (fun i hi hj => by cases h i .row2 .row3 hi hj)

include hinj hr in
theorem regular_pointwise (hs : Squarefree A) (he : s.1.x≠[0])
    (mulc : ℕ)
    (hcard : ∀ reg : ∀ r, t r=.inl 0 ∨ S s r=∅,
      Nat.card (SFQuot hp hA R hc t (S s))=mulc) :
    Nat.card (SFQuot hp hA R hc t (S s)) =
      tagIndicator .row1 (S s .row1) (t .row1) *
      (tagIndicator .row2 (S s .row2) (t .row2) *
      tagIndicator .row3 (S s .row3) (t .row3)) * mulc := by
  classical
  by_cases h : ∀ r, allowed r (S s r) (t r)
  · have he' : ∀ r, ¬(r=.row1 ∧ S s r={0}) := by
      rintro r ⟨rfl,hz⟩
      apply he
      have eq := supportsOf_code s.1 s.2 .row1
      change supportCode (S s .row1) = s.1.x at eq
      rw [hz,supportCode_singleton_zero] at eq
      exact eq.symm
    have reg := fun r => regular_of_allowed r _ _ (h r) (he' r)
    rw [hcard reg]
    simp [tagIndicator,h .row1,h .row2,h .row3]
  · push_neg at h
    obtain ⟨r,hr'⟩ := h
    rw [card_zero_of_disallowed hp hinj hA R hc hr s t hs r hr']
    cases r <;> simp [tagIndicator,hr']

include hinj hr in
theorem exceptional_pointwise (hs : Squarefree A) (he : s.1.x=[0])
    (a : ℕ) (ha : 0<a) (hpa : p 0=4*a+1) :
    Nat.card (SFQuot hp hA R hc t (S s)) =
      excWeight a (t .row1) *
      (tagIndicator .row2 (S s .row2) (t .row2) *
      tagIndicator .row3 (S s .row3) (t .row3)) := by
  classical
  obtain ⟨hS,h02,h03,hd⟩ := exc_private_coordinates s he
  by_cases h : ∀ r, allowed r (S s r) (t r)
  · have r2 := regular_of_allowed .row2 _ _ (h .row2) (by simp)
    have r3 := regular_of_allowed .row3 _ _ (h .row3) (by simp)
    have m2 := support_mem s.1 s.2 .row2
    have m3 := support_mem s.1 s.2 .row3
    have h1 := h .row1
    rw [hS,allowed_exceptional_iff] at h1
    rcases h1 with h1|h1
    · rw [exceptional_elem_card hp hinj hA R hc hr t (S s) r2 r3 m2 m3 h02 h03 hd hS h1 a ha hpa]
      simp [tagIndicator,excWeight,h1,h .row2,h .row3]
    · rw [exceptional_nonelt_card hp hinj hA R hc hr t (S s) r2 r3 m2 m3 h02 h03 hd hS hs h1]
      simp [tagIndicator,excWeight,h1,active_not_elem _ h1,h .row2,h .row3]
  · push_neg at h
    obtain ⟨r,hr'⟩ := h
    rw [card_zero_of_disallowed hp hinj hA R hc hr s t hs r hr']
    cases r
    · rw [hS,allowed_exceptional_iff] at hr'
      push_neg at hr'
      simp [excWeight,hr'.1,hr'.2]
    · simp [tagIndicator,hr']
    · simp [tagIndicator,hr']

theorem sum_product_rows (f g h : Tag → ℕ) :
    (∑ t : F5Row → Tag, f (t .row1) * (g (t .row2) * h (t .row3))) =
      (∑ i, f i) * ((∑ i,g i) * (∑ i,h i)) := by
  rw [Fintype.sum_equiv tagTripleEquiv (fun t => f (t .row1) * (g (t .row2) * h (t .row3))) (fun x => f x.1 * (g x.2.1 * h x.2.2)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

theorem rowBase_eq (r : F5Row) : (if S s r=∅ then 15 else 1) = base (codeAt s.1 r) := by
  rw [← supportsOf_code s.1 s.2 r]
  by_cases h : S s r=∅
  · simp [h,base,supportCode_empty]
  · have hc : supportCode (S s r)≠[] := fun hz => h ((supportCode_eq_nil_iff _).mp hz)
    have hn : (supportCode (S s r)).isEmpty=false := by
      cases e : supportCode (S s r)
      · exact (hc e).elim
      · rfl
    simp [h,base,hn]

def sumCard (s : SectorIndex) : ℕ :=
  ∑ t : F5Row→Tag, Nat.card (SFQuot hp hA R hc t (S s))

include hinj hr in
theorem exceptional_sector_sum (hs : Squarefree A) (he : s.1.x=[0])
    (a : ℕ) (ha : 0<a) (hpa : p 0=4*a+1) :
    sumCard hp hA R hc s = (a+6) * (base s.1.y * base s.1.z) := by
  unfold sumCard
  simp_rw [exceptional_pointwise hp hinj hA R hc hr s _ hs he a ha hpa]
  rw [sum_product_rows,excWeight_sum,tagIndicator_sum .row2 _ (by simp),
    tagIndicator_sum .row3 _ (by simp),rowBase_eq s .row2,rowBase_eq s .row3]
  rfl

include hinj hr in
theorem regular_sector_sum (hs : Squarefree A) (he : s.1.x≠[0])
    (mulc : ℕ)
    (hcard : ∀ t : F5Row→Tag, (∀ r, t r=.inl 0 ∨ S s r=∅) →
      Nat.card (SFQuot hp hA R hc t (S s))=mulc) :
    sumCard hp hA R hc s = base s.1.x * (base s.1.y * base s.1.z) * mulc := by
  have he' : ∀ r, ¬(r=.row1 ∧ S s r={0}) := by
    rintro r ⟨rfl,hz⟩
    apply he
    have eq := supportsOf_code s.1 s.2 .row1
    change supportCode (S s .row1) = s.1.x at eq
    rw [hz,supportCode_singleton_zero] at eq
    exact eq.symm
  unfold sumCard
  simp_rw [regular_pointwise hp hinj hA R hc hr s _ hs he mulc (hcard _)]
  rw [← Finset.sum_mul,sum_product_rows,tagIndicator_sum .row1 _ (he' _),
    tagIndicator_sum .row2 _ (he' _),tagIndicator_sum .row3 _ (he' _),
    rowBase_eq s .row1,rowBase_eq s .row2,rowBase_eq s .row3]
  rfl

theorem supports_ne_exceptional (he : s.1.x≠[0]) : S s .row1≠{0} := by
  intro h
  have eq := supportsOf_code s.1 s.2 .row1
  change supportCode (S s .row1) = s.1.x at eq
  rw [h,supportCode_singleton_zero] at eq
  exact he eq.symm

include hinj hr in
theorem private_sector_sum (hs : Squarefree A) (he : s.1.x≠[0]) (hpriv : privateOK s.1) :
    sumCard hp hA R hc s=base s.1.x * (base s.1.y * base s.1.z) := by
  rw [regular_sector_sum hp hinj hA R hc hr s hs he 1]
  · simp
  · intro t reg
    exact regular_private_card hp hinj hA R hc hr t (S s) reg
      (support_mem s.1 s.2) (supports_ne_exceptional s he) (no_shared s.1 hpriv)

include hinj hr in
theorem pair_sector_sum (hs : Squarefree A) (he : s.1.x≠[0])
    (i : Fin 6) (r r' : Fin 3) (hpair : pairOK s.1 i r r') :
    sumCard hp hA R hc s=base s.1.x * (base s.1.y * base s.1.z) * ((p i-1)/period s.1 i.val) := by
  apply regular_sector_sum hp hinj hA R hc hr s hs he
  intro t reg
  obtain ⟨hn,hsh,hpriv⟩ := shared_pair s.1 i r r' hpair
  rw [regular_pair_card hp hinj hA R hc hr t (S s) reg (support_mem s.1 s.2)
    (supports_ne_exceptional s he) i (rowAt r) (rowAt r') hn hsh hpriv]
  have h1 := hr (rowAt r) i
  have h2 := hr (rowAt r') i
  rw [if_pos hpair.2.2.2.2.1] at h1
  rw [if_pos hpair.2.2.2.2.2] at h2
  rw [h1,h2,hpair.2.2.2.1]

include hinj hr in
theorem sector_sum_eq_evaluate (hs : Squarefree A)
    (a1 a2 a3 a4 a5 : ℕ) (ha1 : 0<a1)
    (p1 : p 0=4*a1+1) (p2 : p 1=6*a2+1) (p3 : p 2=12*a3+1)
    (p4 : p 3=12*a4+1) (p5 : p 4=4*a5+1) :
    sumCard hp hA R hc s = evaluate a1 a2 a3 a4 a5 (weight s.1) := by
  classical
  by_cases he : s.1.x=[0]
  · rw [exceptional_sector_sum hp hinj hA R hc hr s hs he a1 ha1 p1]
    by_cases hy : s.1.y=[] <;> by_cases hz : s.1.z=[] <;> simp [weight,evaluate,he,base,hy,hz] <;> ring
  · obtain hpriv|⟨i,r,r',hshared,hpair⟩ := (classification s.1 s.2).2 he
    · rw [private_sector_sum hp hinj hA R hc hr s hs he hpriv.2]
      simp [weight,evaluate,he,hpriv.1]
      ring
    · rw [pair_sector_sum hp hinj hA R hc hr s hs he i r r' hpair]
      have hv := (List.all_eq_true.mp sharing_checks) s.1 s.2
      simp only [valid,hshared] at hv
      simp [he] at hv
      have hdiv := Nat.dvd_of_mod_eq_zero hv.2
      fin_cases i
      · simp at hv
      · simp [scales] at hdiv
        simp [weight,evaluate,he,hshared,scales,p2,Nat.mul_comm 6 a2,Nat.mul_div_assoc a2 hdiv]
        ring
      · simp [scales] at hdiv
        simp [weight,evaluate,he,hshared,scales,p3,Nat.mul_comm 12 a3,Nat.mul_div_assoc a3 hdiv]
        ring
      · simp [scales] at hdiv
        simp [weight,evaluate,he,hshared,scales,p4,Nat.mul_comm 12 a4,Nat.mul_div_assoc a4 hdiv]
        ring
      · simp [scales] at hdiv
        simp [weight,evaluate,he,hshared,scales,p5,Nat.mul_comm 4 a5,Nat.mul_div_assoc a5 hdiv]
        ring
      · simp at hv

local instance sectorDecEq : DecidableEq Sector := fun a b =>
  if h : a.x=b.x ∧ a.y=b.y ∧ a.z=b.z then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (fun e => h (by rw [e]; exact ⟨rfl,rfl,rfl⟩))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
theorem sectors_nodup : sectors.Nodup := by decide +kernel

local instance : Finite SectorIndex := by
  let f : SectorIndex → sectors.toFinset := fun s => ⟨s.1,List.mem_toFinset.mpr s.2⟩
  exact Finite.of_injective f (fun x y h => Subtype.ext (congrArg (fun z : ↥sectors.toFinset => (z : Sector)) h))
local instance : Fintype SectorIndex := Fintype.ofFinite _

include hp hinj hA hc hr in
theorem actual_total_action_count (hs : Squarefree A)
    (a1 a2 a3 a4 a5 : ℕ) (ha1 : 0<a1)
    (p1 : p 0=4*a1+1) (p2 : p 1=6*a2+1) (p3 : p 2=12*a3+1)
    (p4 : p 3=12*a4+1) (p5 : p 4=4*a5+1) :
    Nat.card (Σ t : F5Row→Tag, Quotient (orbitSetoid (A:=A) R t)) =
      9410+323*a1+76*a2+38*a3+136*a4+68*a5 := by
  letI : ∀ t : F5Row→Tag, Finite (Quotient (orbitSetoid (A:=A) R t)) :=
    fun t => by
      letI := acts_finite (A:=A) R t
      infer_instance
  rw [Nat.card_sigma]
  simp_rw [orbit_card_sum hp hinj hA R hc hr]
  rw [Finset.sum_comm]
  change (∑ s : SectorIndex, sumCard hp hA R hc s) = _
  simp_rw [sector_sum_eq_evaluate hp hinj hA R hc hr _ hs a1 a2 a3 a4 a5 ha1 p1 p2 p3 p4 p5]
  rw [← Finset.sum_subtype sectors.toFinset (fun x => List.mem_toFinset) (fun s => evaluate a1 a2 a3 a4 a5 (weight s))]
  rw [List.sum_toFinset _ sectors_nodup]
  exact orbit_polynomial a1 a2 a3 a4 a5

#print axioms actual_total_action_count
#print axioms sector_sum_eq_evaluate
#print axioms exceptional_sector_sum
#print axioms private_sector_sum
#print axioms pair_sector_sum
#print axioms tagIndicator_sum
#print axioms excWeight_sum
#print axioms exceptional_pointwise
#print axioms regular_pointwise
end Kourovka.A8.ActualSectorSum
