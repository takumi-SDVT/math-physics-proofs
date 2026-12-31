import Kourovka.R8ForestState

noncomputable section
namespace Kourovka1599.R8ForestAttach
open R8Catalogue R8RootCatalogue R8NodeCount R8FreeRoots R8ForestState R8ChildAction
open R8ForestProduct F5GroupOrbit SemidirectProduct

def leftUnitIso (G : Type*) [Group G] : G≃* PUnit×G where
  toFun g := (PUnit.unit,g)
  invFun := Prod.snd
  left_inv := fun _=>rfl
  right_inv := by rintro ⟨⟨⟩,g⟩;rfl
  map_mul' := by intros;rfl

def singletonIso (r : Root) : r.model≃* freeProduct [r] where
  toFun g := (g,PUnit.unit)
  invFun := Prod.fst
  left_inv := fun _=>rfl
  right_inv := by rintro ⟨g,⟨⟩⟩;rfl
  map_mul' := by intros;rfl

def emptyCat : Catalogue 1 where
  pos := by decide
  I := Unit
  model := fun _=>⟨PUnit⟩
  card_eq := by intro; simp
  distinct := fun _ _ _=>Subsingleton.elim _ _
  complete := by
    intro G _ hG
    have hs := (Nat.card_eq_one_iff_unique.mp hG).1
    exact ⟨(),⟨{
      toFun := fun _=>PUnit.unit
      invFun := fun _=>1
      left_inv := fun _=>Subsingleton.elim _ _
      right_inv := fun _=>rfl
      map_mul' := fun _ _=>rfl }⟩⟩

def emptyForest : Forest 1 where
  cat := emptyCat
  roots := ∅
  root_prime := by simp
  root_dvd := by simp
  split := by
    intro i
    refine {
      free := []
      rest := ⟨PUnit⟩
      iso := leftUnitIso PUnit
      coprime := by simp [freeProduct]
      primes_nodup := by simp
      root_mem := by simp
      restKills := ?_ }
    intro T _ _ q d hq hT hb f
    ext x t
    have h : x=1 := Subsingleton.elim _ _
    rw [h,map_one]
    rfl

variable {q d n : ℕ} [Fact q.Prime] [Fact (3<q)]
variable (F : Forest n) (K : RootCat q d)
variable (hd : 0<d) (hbig : n<q)
variable (hdeg : ∀ r,r.Prime → r∣n → r≠q ∧ d≤orderOf (q : ZMod r))
variable (hform : ∀ i : K.I,∃ r : Root,r.p=q ∧ Nonempty (K.model i ≃* r.model))

include F hbig in
theorem lower_blank {s e : ℕ} (h : BlankOutside (q^d*n) {q} s e) :
    ∀ r,r.Prime → r∣n → r≠s ∧ e<orderOf (s : ZMod r) := by
  intro r hp hr
  have hqne : r≠q := fun he=> (Nat.le_of_dvd F.cat.pos (he ▸ hr)).not_gt hbig
  have hb := h r hp (hr.trans (dvd_mul_left n (q^d)))
  exact ⟨hb.1,hb.2 (by simpa using hqne)⟩

include hbig in
def attachSplit (t : SDIndex K.toCatalogue F.cat) :
    SplitModel (sdModel K.toCatalogue F.cat t) (q^d*n) {q} := by
  classical
  let i := t.1
  let j := t.2.1
  let ρ := t.2.2.out
  by_cases hf : IsFree K F.cat t
  · let r := Classical.choose (hform i)
    have hr := (Classical.choose_spec (hform i)).1
    let er := Classical.choice (Classical.choose_spec (hform i)).2
    have hρ : ρ=1 := (out_eq_one_iff t.2.2).mpr hf
    have e0 : (sdModel K.toCatalogue F.cat t)≃* (K.model i×F.cat.model j) := by
      change (K.model i) ⋊[ρ] (F.cat.model j) ≃* _
      rw [hρ]
      exact mulEquivProd
    have ef : K.model i≃* freeProduct [r] := er.trans (singletonIso r)
    refine {
      free := [r]
      rest := F.cat.model j
      iso := e0.trans (ef.prodCongr (MulEquiv.refl _))
      coprime := ?_
      primes_nodup := by simp
      root_mem := ?_
      restKills := ?_ }
    · rw [← Nat.card_congr ef.toEquiv,K.card_eq,F.cat.card_eq]
      exact ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt F.cat.pos hbig)).pow_left d
    · intro r' hr'
      have he : r'=r := by simpa using hr'
      subst r'
      simpa using hr
    · intro T _ _ s e hs hT hb f
      letI : Fact s.Prime := ⟨hs⟩
      apply action_trivial_of_nonchild f hT
      intro p hp hpdiv
      exact lower_blank F hbig hb p hp (F.cat.card_eq j ▸ hpdiv)
  · refine {
      free := []
      rest := sdModel K.toCatalogue F.cat t
      iso := leftUnitIso _
      coprime := by simp [freeProduct]
      primes_nodup := by simp
      root_mem := by simp
      restKills := ?_ }
    intro T _ _ s e hs hT hb f
    letI : Fact s.Prime := ⟨hs⟩
    have hρ : ρ≠1 := fun h=>hf ((out_eq_one_iff t.2.2).mp h)
    exact blocked_child_kills ρ f hd (K.card_eq i) hT
      (fun p hp hpdiv=>hdeg p hp (F.cat.card_eq j ▸ hpdiv))
      (fun p hp hpdiv=>lower_blank F hbig hb p hp (F.cat.card_eq j ▸ hpdiv)) hρ

def attach : Forest (q^d*n) where
  cat := extend K.toCatalogue F.cat (Fact.out : q.Prime) hbig
  roots := {q}
  root_prime := fun r hr=> (Finset.mem_singleton.mp hr).symm ▸ (Fact.out : q.Prime)
  root_dvd := by
    intro r hr
    rw [Finset.mem_singleton] at hr
    subst r
    exact (dvd_pow_self q hd.ne').trans (dvd_mul_right _ _)
  split := attachSplit F K hd hbig hdeg hform

theorem rank1_form (hgt : 17<q) (i : (rank1 q).I) :
    ∃ r : Root,r.p=q ∧ Nonempty ((rank1 q).model i ≃* r.model) := by
  let r : Root := ⟨q,Fact.out,hgt,.prime⟩
  exact ⟨r,rfl,R8RankModels.prime_complete q (by simpa using (rank1 q).card_eq i)⟩

theorem rank2_form (hgt : 17<q) (i : (rank2 q).I) :
    ∃ r : Root,r.p=q ∧ Nonempty ((rank2 q).model i ≃* r.model) := by
  change Bool at i
  cases i
  · exact ⟨⟨q,Fact.out,hgt,.cyclicSquare⟩,rfl,⟨MulEquiv.refl _⟩⟩
  · exact ⟨⟨q,Fact.out,hgt,.elementarySquare⟩,rfl,⟨MulEquiv.refl _⟩⟩

#print axioms emptyForest
#print axioms attachSplit
#print axioms attach
#print axioms rank1_form
#print axioms rank2_form
end Kourovka1599.R8ForestAttach
