import Kourovka.R8RootCatalogue

/-! Multiplication of forest counts is justified by actual separation of
large-prime towers, not by multiplicativity of GNU in general (which
is false for arbitrary coprime orders). -/
noncomputable section
namespace Kourovka1599.R8SeparatedTower
open R8Catalogue R8ForestProduct F5GroupOrbit Subgroup SemidirectProduct
inductive SepTower (m : ℕ) : ℕ→Prop
  | base : SepTower m 1
  | step {n q d : ℕ} : SepTower m n → q.Prime → 0<d → m*n<q →
      (∀ p,p.Prime → p∣m → p≠q ∧ d<orderOf (q : ZMod p)) →
      SepTower m (q^d*n)

theorem positive {m n : ℕ} (h : SepTower m n) : 0<n := by
  induction h with
  | base => decide
  | step h hq hd hbig hb ih => exact Nat.mul_pos (pow_pos hq.pos _) ih

theorem coprime {m n : ℕ} (hm : 0<m) (h : SepTower m n) : m.Coprime n := by
  induction h with
  | base => simp
  | @step n q d h hq hd hbig hb ih =>
    have hmn := Nat.le_mul_of_pos_right m (positive h)
    exact Nat.coprime_mul_iff_right.mpr
      ⟨((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (hmn.trans_lt hbig))).symm).pow_right _,ih⟩

theorem actual_split {m n : ℕ} (hm : 0<m) (h : SepTower m n) :
    ∀ (G : Type) [Group G], Nat.card G=m*n →
      ∃ A B : GModel,Nat.card A=m ∧ Nat.card B=n ∧ Nonempty (G ≃* A×B) := by
  induction h with
  | base =>
    intro G _ hG
    refine ⟨⟨G⟩,⟨PUnit⟩,by simpa using hG,by simp,?_⟩
    exact ⟨{toFun:=fun g=>(g,PUnit.unit),invFun:=Prod.fst,left_inv:=fun _=>rfl, right_inv:=by rintro ⟨g,⟨⟩⟩;rfl,map_mul':=by intros; rfl}⟩
  | @step n q d h hq hd hbig hblank ih =>
    intro G _ hG
    letI : Fact q.Prime := ⟨hq⟩
    have hn := positive h
    have hGpos : 0<Nat.card G := by rw [hG]; exact Nat.mul_pos hm (Nat.mul_pos (pow_pos hq.pos _) hn)
    letI : Finite G := Nat.finite_of_card_ne_zero hGpos.ne'
    obtain ⟨K,C,hKn,hK,hC,hPg,hcompl,⟨e⟩⟩ := R8ForestSplit.largest_split hq (Nat.mul_pos hm hn) hbig
      (G:=G) (show Nat.card G=q^d*(m*n) by rw [hG];ring)
    letI := hKn
    obtain ⟨A,B,hA,hB,⟨eC⟩⟩ := ih (↑C) hC
    letI : Finite A := Nat.finite_of_card_ne_zero (hA.symm ▸ hm.ne')
    letI : Finite B := Nat.finite_of_card_ne_zero (hB.symm ▸ hn.ne')
    let eBA : C ≃* B×A := eC.trans MulEquiv.prodComm
    let ρ : C→*MulAut K := K.normalizerMonoidHom.comp (inclusion (K.normalizer_eq_top ▸ le_top))
    let σ := transportAction ρ (MulEquiv.refl K) eBA
    have hσ : ∀ a : A,σ (1,a)=1 := by
      let f := σ.comp (MonoidHom.inr B A)
      have hh : f=1 := action_trivial_of_nonchild f hK
        (fun p hp hpA=>hblank p hp (hA ▸ hpA))
      intro a
      exact DFunLike.congr_fun hh a
    let D : GModel := ⟨K ⋊[restrictLeft σ] B⟩
    have hD : Nat.card D=q^d*n := by
      change Nat.card (K ⋊[restrictLeft σ] B)=_
      rw [SemidirectProduct.card,hK,hB]
    refine ⟨A,D,hA,hD,?_⟩
    exact ⟨((e.symm.trans (semidirectTransportIso ρ (MulEquiv.refl K) eBA)).trans
      (split_trivial_component σ hσ)).trans MulEquiv.prodComm⟩

def product {m n : ℕ} (A : Catalogue m) (B : Catalogue n) (h : SepTower m n) :
    Catalogue (m*n) where
  pos := Nat.mul_pos A.pos B.pos
  I := A.I×B.I
  model := fun ij=>⟨A.model ij.1 × B.model ij.2⟩
  card_eq := by intro ij; change Nat.card (_×_)=_; rw [Nat.card_prod,A.card_eq,B.card_eq]
  distinct := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ ⟨e⟩
    have hc : (Nat.card (A.model i)).Coprime (Nat.card (B.model j')) := by rw [A.card_eq,B.card_eq]; exact coprime A.pos h
    have hc' : (Nat.card (A.model i')).Coprime (Nat.card (B.model j)) := by rw [A.card_eq,B.card_eq]; exact coprime A.pos h
    have hi := A.distinct i i' ⟨KernelProductAut.prodMulEquivToFst hc hc' e⟩
    have hj := B.distinct j j' ⟨KernelProductAut.prodMulEquivToSnd hc'.symm hc.symm e⟩
    exact Prod.ext hi hj
  complete := by
    intro G _ hG
    obtain ⟨A',B',hA',hB',⟨e⟩⟩ := actual_split A.pos h G hG
    obtain ⟨i,⟨ei⟩⟩ := A.complete A' hA'
    obtain ⟨j,⟨ej⟩⟩ := B.complete B' hB'
    exact ⟨(i,j),⟨e.trans (ei.prodCongr ej)⟩⟩

theorem gnu_product {m n : ℕ} (A : Catalogue m) (B : Catalogue n) (h : SepTower m n) :
    gnu (m*n)=gnu m*gnu n := by
  rw [gnu_eq (product A B h),gnu_eq A,gnu_eq B]
  exact Nat.card_prod _ _

theorem restrict {m n a : ℕ} (ha : 0<a) (hd : a∣m) (hm : 0<m)
    (h : SepTower m n) : SepTower a n := by
  induction h with
  | base => exact .base
  | step h hq hr hb hn ih =>
    exact .step ih hq hr ((Nat.mul_le_mul_right _ (Nat.le_of_dvd hm hd)).trans_lt hb)
      (fun p hp hpA=>hn p hp (hpA.trans hd))

theorem append {m a b : ℕ} (hA : SepTower m a) (hB : SepTower (m*a) b) :
    SepTower m (a*b) := by
  induction hB with
  | base => simpa using hA
  | @step b q d hB hq hd hb hblank ih =>
    rw [show a*(q^d*b)=q^d*(a*b) by ring]
    exact .step ih hq hd (by simpa [mul_assoc] using hb)
      (fun p hp hpm=>hblank p hp (hpm.trans (dvd_mul_right m a)))

#print axioms restrict
#print axioms append
#print axioms actual_split
#print axioms product
#print axioms gnu_product
end Kourovka1599.R8SeparatedTower
