import Kourovka.R8ForestAttach
import Kourovka.R8TargetOrbit

/-! Exact arithmetic counts of model catalogues. The free actor orbit
count is isolated as an explicit theorem-sized input, not an axiom. -/
noncomputable section
namespace Kourovka1599.R8ForestCount
open R8Catalogue R8RootCatalogue R8NodeCount R8FreeRoots R8ForestState R8ForestAttach
open R8SeparatedTower R8RankModels R8TargetOrbit
open scoped BigOperators

def FreeActorCount : Prop :=
  ∀ (rs : List Root) (q d : ℕ), q.Prime → 17<q → 0<d → d≤4 →
    (rs.map Root.p).Nodup →
    (∀ r∈rs,r.p≠q ∧ orderOf (q : ZMod r.p)=d ∧ ¬r.p^2∣q^d-1) →
    Nat.card (Orbits (E q d) (freeProduct rs))=2^rs.length

theorem weight_eq {n : ℕ} (F : Forest n) [Fintype F.cat.I] :
    weightSum F=∑ i,2^(freeCount F i) := by
  unfold weightSum
  congr 1
  ext i
  simp

theorem union_weight {m n : ℕ} (A : Forest m) (B : Forest n) (ht : SepTower m n) :
    weightSum (union A B ht)=weightSum A*weightSum B := by
  classical
  letI : Fintype A.cat.I := Fintype.ofFinite _
  letI : Fintype B.cat.I := Fintype.ofFinite _
  letI : Fintype (union A B ht).cat.I := inferInstanceAs (Fintype (A.cat.I×B.cat.I))
  rw [weight_eq,weight_eq,weight_eq]
  change ∑ ij : A.cat.I×B.cat.I,2^((A.split ij.1).free++(B.split ij.2).free).length = _
  simp_rw [List.length_append,pow_add]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]
  rfl

theorem empty_weight : weightSum emptyForest=1 := by
  letI : Fintype emptyForest.cat.I := inferInstanceAs (Fintype Unit)
  rw [weight_eq]
  change (∑ _ : Unit, 2^([] : List Root).length)=1
  simp

theorem empty_gnu : gnu 1=1 := by
  rw [gnu_eq emptyCat]
  change Nat.card Unit=1
  simp

variable {q d n : ℕ} [Fact q.Prime] [Fact (3<q)]
variable (F : Forest n) (K : RootCat q d)
variable (hd : 0<d) (hd4 : d≤4) (hgt : 17<q) (hbig : n<q)
variable (hdeg : ∀ r,r.Prime → r∣n → r≠q ∧ d≤orderOf (q : ZMod r))
variable (hblank : BlankOutside n F.roots q d)
variable (hedge : ∀ r∈F.roots,orderOf (q : ZMod r)=d ∧ ¬r^2∣q^d-1)

include hd hd4 hgt hblank hedge in
theorem actual_elementary_orbit (A19 : FreeActorCount) (j : F.cat.I) :
    Nat.card (Orbits (K.model K.elt) (F.cat.model j)) = 2^(freeCount F j) := by
  obtain ⟨ee⟩ := K.eltIso
  letI : Finite (K.model K.elt) := inferInstance
  rw [Nat.card_congr (source_reduce F j (K.model K.elt) q d (Fact.out : q.Prime) (K.card_eq K.elt) hblank)]
  rw [Nat.card_congr (targetEquiv ee)]
  apply A19 _ q d (Fact.out : q.Prime) hgt hd hd4 (F.split j).primes_nodup
  intro r hr
  have hrroot := (F.split j).root_mem r hr
  exact ⟨(hblank r.p r.hp (F.root_dvd _ hrroot)).1,(hedge r.p hrroot).1,(hedge r.p hrroot).2⟩

include hd hd4 hgt hbig hdeg hblank hedge in
theorem count_attached (A19 : FreeActorCount) :
    gnu (q^d*n)=(Nat.card K.I-1)*gnu n+weightSum F := by
  letI : Fintype F.cat.I := Fintype.ofFinite _
  rw [gnu_eq F.cat,weight_eq]
  exact node_count K F.cat hd hbig hdeg (freeCount F)
    (actual_elementary_orbit F K hd hd4 hgt hblank hedge A19)

variable (hform : ∀ i : K.I,∃ r : Root,r.p=q ∧ Nonempty (K.model i ≃* r.model))

local instance (t : SDIndex K.toCatalogue F.cat) : Decidable (IsFree K F.cat t) := Classical.propDecidable _

theorem attach_freeCount (t : SDIndex K.toCatalogue F.cat) :
    freeCount (attach F K hd hbig hdeg hform) t =
      if IsFree K F.cat t then 1 else 0 := by
  classical
  change (attachSplit F K hd hbig hdeg hform t).free.length=_
  unfold attachSplit
  split <;> simp_all

theorem indicator_card {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    (∑ x : X, if P x then (1:ℕ) else 0)=Nat.card {x : X // P x} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem sum_free_indicator [Fintype (SDIndex K.toCatalogue F.cat)] :
    (∑ t : SDIndex K.toCatalogue F.cat, (if IsFree K F.cat t then (1:ℕ) else 0)) =
      Nat.card K.I*Nat.card F.cat.I := by
  classical
  rw [← free_count K F.cat]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

include hd4 hgt hblank hedge in
theorem attached_weight (A19 : FreeActorCount) :
    weightSum (attach F K hd hbig hdeg hform) =
      (Nat.card K.I-1)*gnu n + weightSum F + Nat.card K.I*gnu n := by
  classical
  let C := attach F K hd hbig hdeg hform
  letI : Fintype C.cat.I := Fintype.ofFinite _
  have hc : gnu (q^d*n)=Nat.card C.cat.I := gnu_eq C.cat
  change weightSum C=_
  rw [weight_eq C]
  change (∑ t : C.cat.I,2^(freeCount C t))=_
  have hrow (t : C.cat.I) : 2^(freeCount C t)=1+(if IsFree K F.cat t then 1 else 0) := by
    have h := attach_freeCount F K hd hbig hdeg hform t
    change freeCount C t=_ at h
    rw [h]; split <;> decide
  simp_rw [hrow]
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,
    ← Nat.card_eq_fintype_card,← hc]
  have hsum : (∑ t : C.cat.I, (if IsFree K F.cat t then (1:ℕ) else 0))=Nat.card K.I*Nat.card F.cat.I := by
    have he : Nat.card {t : C.cat.I // IsFree K F.cat t}=Nat.card K.I*Nat.card F.cat.I := free_count K F.cat
    exact (indicator_card (fun t : C.cat.I => IsFree K F.cat t)).trans he
  rw [hsum,← gnu_eq F.cat,count_attached F K hd hd4 hgt hbig hdeg hblank hedge A19]

#print axioms union_weight
#print axioms empty_weight
#print axioms actual_elementary_orbit
#print axioms count_attached
#print axioms attach_freeCount
#print axioms attached_weight
end Kourovka1599.R8ForestCount
