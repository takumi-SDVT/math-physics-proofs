import Kourovka.R8NodeCount

/-! In an actual coprime direct product, a component acting trivially
cannot change the unmarked action-orbit count. This permits removal
of blocked roots and nonchild vertices before the free-root count. -/
noncomputable section
namespace Kourovka1599.R8FreeFactor
open R8ForestProduct R8NodeCount F5GroupOrbit KernelProductAut
variable {K F N : Type*} [Group K] [Group F] [Group N]

def liftAct (a : F→*MulAut K) : F×N→*MulAut K :=
  a.comp (MonoidHom.fst F N)

theorem compatible_lift_iff (hc : (Nat.card F).Coprime (Nat.card N))
    (a b : F→*MulAut K) :
    ActionOrbitRel (liftAct (N:=N) a) (liftAct (N:=N) b) ↔ ActionOrbitRel a b := by
  constructor
  · rintro ⟨α,β,h⟩
    let βF := (mulAutProdEquiv hc β).1
    refine ⟨α,βF,?_⟩
    intro f
    have ht := h (f,(1:N))
    have he := mulAutProd_eval hc β f (1:N)
    change b (β (f,1)).1 = (α.symm.trans (a f)).trans α at ht
    rw [he] at ht
    exact ht
  · rintro ⟨α,β,h⟩
    refine ⟨α,β.prodCongr (MulEquiv.refl N),?_⟩
    rintro ⟨f,n⟩
    exact h f

def restrictOrbit (hc : (Nat.card F).Coprime (Nat.card N))
    (hN : ∀ (ρ : F×N→*MulAut K) (n : N),ρ (1,n)=1) :
    Orbits K F ≃ Orbits K (F×N) := by
  let f : Orbits K F→Orbits K (F×N) :=
    Quotient.lift (fun a=>Quotient.mk _ (liftAct a))
      (fun a b hab=>Quotient.sound ((compatible_lift_iff hc a b).mpr hab))
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rename_i ρ σ
    exact Quotient.sound ((compatible_lift_iff hc ρ σ).mp (Quotient.exact he))
  · intro a
    induction a using Quotient.inductionOn
    rename_i ρ
    refine ⟨Quotient.mk _ (restrictLeft ρ),?_⟩
    change Quotient.mk _ (liftAct (restrictLeft ρ))=Quotient.mk _ ρ
    congr 1
    ext ⟨f,n⟩ x
    exact DFunLike.congr_fun (action_left_only ρ (hN ρ) f n).symm x

/-- Source isomorphism changes neither the orbit equivalence nor count. -/
def sourceOrbitEquiv {H H' : Type*} [Group H] [Group H']
    (e : H≃*H') : Orbits K H ≃ Orbits K H' := by
  let f : (H→*MulAut K)→(H'→*MulAut K) := fun a=>a.comp e.symm.toMonoidHom
  let g : (H'→*MulAut K)→(H→*MulAut K) := fun a=>a.comp e.toMonoidHom
  have hf (a b : H→*MulAut K) (h : ActionOrbitRel a b) : ActionOrbitRel (f a) (f b) := by
    obtain ⟨α,β,hβ⟩ := h
    refine ⟨α,(e.symm.trans β).trans e,?_⟩
    intro x
    change b (e.symm (e (β (e.symm x)))) = (α.symm.trans (a (e.symm x))).trans α
    rw [e.symm_apply_apply];exact hβ (e.symm x)
  have hg (a b : H'→*MulAut K) (h : ActionOrbitRel a b) : ActionOrbitRel (g a) (g b) := by
    obtain ⟨α,β,hβ⟩ := h
    refine ⟨α,(e.trans β).trans e.symm,?_⟩
    intro x
    change b (e (e.symm (β (e x)))) = (α.symm.trans (a (e x))).trans α
    rw [e.apply_symm_apply];exact hβ (e x)
  refine {
    toFun := Quotient.lift (fun a=>Quotient.mk _ (f a)) (fun a b h=>Quotient.sound (hf a b h))
    invFun := Quotient.lift (fun a=>Quotient.mk _ (g a)) (fun a b h=>Quotient.sound (hg a b h))
    left_inv := ?_
    right_inv := ?_ }
  · intro a
    induction a using Quotient.inductionOn
    rename_i ρ
    change Quotient.mk _ (g (f ρ))=Quotient.mk _ ρ
    congr 1
    ext x k
    change ρ (e.symm (e x)) k=ρ x k
    rw [e.symm_apply_apply]
  · intro a
    induction a using Quotient.inductionOn
    rename_i ρ
    change Quotient.mk _ (f (g ρ))=Quotient.mk _ ρ
    congr 1
    ext x k
    change ρ (e (e.symm x)) k=ρ x k
    rw [e.apply_symm_apply]

#print axioms compatible_lift_iff
#print axioms restrictOrbit
#print axioms sourceOrbitEquiv
end Kourovka1599.R8FreeFactor
