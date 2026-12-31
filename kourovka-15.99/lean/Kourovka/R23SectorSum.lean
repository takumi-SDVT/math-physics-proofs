import Kourovka.R23SupportPartition
import Kourovka.R23Incidence

/-! Sum exact actual kernel/action orbit cardinalities using the finite
lower support incidence and proven row tag weights. -/
noncomputable section
namespace Kourovka1599.R23SectorSum
open R23OrbitPolynomial R23GroupOrbit R23ActionTuple R23ActualSupport R23SupportPartition
open R23TagWeights R23ChoiceSupport R23Incidence A5.P4Count
open Kourovka.A8
open scoped BigOperators
local instance : Fintype Tag := Fintype.ofEquiv (Fin 15) tagEquiv.symm
local instance (q : Prop) : Decidable q := Classical.propDecidable q

variable {A R1 R2 R3 : ℕ} [NeZero A]
variable [Fact R1.Prime] [Fact (3<R1)] [Fact R2.Prime] [Fact (3<R2)] [Fact R3.Prime] [Fact (3<R3)]
variable {p : Fin 3→ℕ} (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ i,p i) (hc : ∀ r,Nat.Coprime (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) A)
variable (m : Mode) (h : ∀ r,R23RowTable.RowHyp m r (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) p)
variable (h12 : R1<R2) (h23 : R2<R3) (s : R23ActualSupport.ChoiceIdx)

def multiplier : ℕ :=
  match repeatedActor (sectorOf m s) with
  | none=>1
  | some (a,d)=>(p (actorIndex a)-1)/d

theorem pointwise (t : R23TagTriple) : Nat.card (IFQuot hp hinj hA hc m h t h12 h23 s) =
    if tagAllowed m t s then multiplier (p:=p) m s else 0 := by
  by_cases ha : tagAllowed m t s
  · rw [if_pos ha,Nat.card_congr (allowedEquiv hp hinj hA hc m h t h12 h23 s ha)]
    obtain hpriv|⟨i,r,r',hpair⟩ := sharing m s
    · rw [CommonFactorOrbit.no_shared_card hp hinj hA Rvec hc (supportsOf m s) hpriv.1]
      simp [multiplier,hpriv.2]
    · obtain ⟨hne,hsh,hpr,hd,hd',hre,hdiv⟩ := hpair
      rw [CommonFactorOrbit.shared_prime_card hp hinj hA Rvec hc (supportsOf m s) i r r' hne hsh hpr]
      have h1 := h r i
      have h2 := h r' i
      rw [if_pos hd] at h1
      rw [if_pos hd'] at h2
      rw [h1,h2]
      simp [multiplier,hre,index_actorAt]
  · rw [if_neg ha,card_zero hp hinj hA hc m h t h12 h23 s ha]

def ind4 (c : RowChoice) (i : Tag) : ℕ := if allowed4 c i then 1 else 0
def ind3 (c : RowChoice) (i : Fin 5) : ℕ := if allowed3 c i then 1 else 0

theorem ind4_sum (c : RowChoice) (hmem : c∈row1) : (∑ i : Tag,ind4 c i)=c.tags := by
  rw [show (∑ i : Tag,ind4 c i)=Nat.card {i : Tag // allowed4 c i} by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact (Finset.card_filter (allowed4 c) Finset.univ).symm]
  exact card_row1 c hmem

theorem ind3_sum2 (c : RowChoice) (hmem : c∈row2 m) : (∑ i : Fin 5,ind3 c i)=c.tags := by
  rw [show (∑ i : Fin 5,ind3 c i)=Nat.card {i : Fin 5 // allowed3 c i} by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact (Finset.card_filter (allowed3 c) Finset.univ).symm]
  exact card_row2 m c hmem

theorem ind3_sum3 (c : RowChoice) (hmem : c∈row3 m) : (∑ i : Fin 5,ind3 c i)=c.tags := by
  rw [show (∑ i : Fin 5,ind3 c i)=Nat.card {i : Fin 5 // allowed3 c i} by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact (Finset.card_filter (allowed3 c) Finset.univ).symm]
  exact card_row3 m c hmem

theorem indicator (t : R23TagTriple) (k : ℕ) :
    (if tagAllowed m t s then k else 0) =
      (ind4 (choice m 0 (s 0)) t.1 * (ind3 (choice m 1 (s 1)) t.2.1 * ind3 (choice m 2 (s 2)) t.2.2))*k := by
  unfold tagAllowed ind3 ind4
  split <;> rename_i h
  · simp [h.1,h.2.1,h.2.2]
  · by_cases h1 : allowed4 (choice m 0 (s 0)) t.1 <;>
    by_cases h2 : allowed3 (choice m 1 (s 1)) t.2.1 <;>
    by_cases h3 : allowed3 (choice m 2 (s 2)) t.2.2 <;> simp [h1,h2,h3] at h ⊢

def sumCard : ℕ := ∑ t : R23TagTriple,Nat.card (IFQuot hp hinj hA hc m h t h12 h23 s)

theorem sum_eq_multiplier :
    sumCard hp hinj hA hc m h h12 h23 s = base (sectorOf m s)*multiplier (p:=p) m s := by
  unfold sumCard
  simp_rw [pointwise hp hinj hA hc m h h12 h23 s,indicator m s]
  rw [← Finset.sum_mul,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  rw [ind4_sum _ (choice_mem m 0 _),ind3_sum2 m _ (choice_mem m 1 _),ind3_sum3 m _ (choice_mem m 2 _)]
  simp [base,sectorOf,Nat.mul_assoc]

theorem sum_eq_eval (a b c : ℕ)
    (p0 : p 0=6*a+1) (p1 : p 1=4*b+1) (p2 : p 2=6*c+1) :
    sumCard hp hinj hA hc m h h12 h23 s=eval a b c (weight (sectorOf m s)) := by
  rw [sum_eq_multiplier hp hinj hA hc m h h12 h23 s]
  obtain hpriv|⟨i,r,r',hpair⟩ := sharing m s
  · simp [multiplier,weight,eval,hpriv.2]
  · obtain ⟨hne,hsh,hpr,hd,hd',hre,hdiv⟩ := hpair
    fin_cases i
    · simp [actorAt,scales] at hdiv
      simp [multiplier,weight,eval,hre,actorAt,actorIndex,scales,p0,Nat.mul_comm 6 a,Nat.mul_div_assoc a hdiv]
      ring
    · simp [actorAt,scales] at hdiv
      simp [multiplier,weight,eval,hre,actorAt,actorIndex,scales,p1,Nat.mul_comm 4 b,Nat.mul_div_assoc b hdiv]
      ring
    · simp [actorAt,scales] at hdiv
      simp [multiplier,weight,eval,hre,actorAt,actorIndex,scales,p2,Nat.mul_comm 6 c,Nat.mul_div_assoc c hdiv]
      ring

include hp hinj hA hc h in
theorem actual_total (a b c : ℕ)
    (p0 : p 0=6*a+1) (p1 : p 1=4*b+1) (p2 : p 2=6*c+1) :
    Nat.card (Σ t : R23TagTriple, Quotient (tupleOrbitSetoid (A:=A) h12 h23 t)) =
      (if m=.odd then 1039 else 1030)+16*a+16*b+34*c := by
  letI : ∀ t : R23TagTriple,Finite (Quotient (tupleOrbitSetoid (A:=A) h12 h23 t)) :=
    fun t=>by
      letI := acts_finite (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t
      infer_instance
  rw [Nat.card_sigma]
  simp_rw [orbit_card_sum hp hinj hA hc m h _ h12 h23]
  rw [Finset.sum_comm]
  change (∑ s : R23ActualSupport.ChoiceIdx,sumCard hp hinj hA hc m h h12 h23 s)=_
  simp_rw [sum_eq_eval hp hinj hA hc m h h12 h23 _ a b c p0 p1 p2]
  letI : Fintype (SectorIdx m) := Fintype.ofEquiv R23Incidence.ChoiceIdx (sectorEquiv m)
  rw [Fintype.sum_equiv (sectorEquiv m) (fun s=>eval a b c (weight (sectorOf m s))) (fun z=>eval a b c (weight z.1)) (fun _=>rfl)]
  rw [← Finset.sum_subtype (sectors m).toFinset (fun x=>List.mem_toFinset) (fun s=>eval a b c (weight s))]
  rw [List.sum_toFinset _ (sectors_nodup m)]
  cases m
  · exact odd_polynomial a b c
  · exact even_polynomial a b c

#print axioms pointwise
#print axioms sum_eq_multiplier
#print axioms sum_eq_eval
#print axioms actual_total
end Kourovka1599.R23SectorSum
