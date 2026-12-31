import Kourovka.R8FreeFactor

noncomputable section
namespace Kourovka1599.R8TargetOrbit
open R8NodeCount F5GroupOrbit
variable {K K' H : Type*} [Group K] [Group K'] [Group H]

def transport (e : K≃*K') (a : H→*MulAut K) : H→*MulAut K' :=
  (MulAut.congr e).toMonoidHom.comp a

theorem transport_rel (e : K≃*K') (a b : H→*MulAut K)
    (h : ActionOrbitRel a b) : ActionOrbitRel (transport e a) (transport e b) := by
  obtain ⟨α,β,hα⟩ := h
  refine ⟨MulAut.congr e α,β,?_⟩
  intro x
  let δ := MulAut.congr e
  change δ (b (β x)) = ((δ α).symm.trans (δ (a x))).trans (δ α)
  rw [ActorCoordinates.conj_eq_mul]
  have he := hα x
  rw [ActorCoordinates.conj_eq_mul] at he
  exact (congrArg δ he).trans (by simp only [map_mul,map_inv])

def targetEquiv (e : K≃*K') : Orbits K H≃Orbits K' H := by
  refine {
    toFun := Quotient.lift (fun a=>Quotient.mk _ (transport e a))
      (fun a b h=>Quotient.sound (transport_rel e a b h))
    invFun := Quotient.lift (fun a=>Quotient.mk _ (transport e.symm a))
      (fun a b h=>Quotient.sound (transport_rel e.symm a b h))
    left_inv := ?_
    right_inv := ?_ }
  · intro a; induction a using Quotient.inductionOn
    rename_i ρ
    change Quotient.mk _ (transport e.symm (transport e ρ))=Quotient.mk _ ρ
    congr 1
    ext x k
    change e.symm (e (ρ x (e.symm (e k))))=ρ x k
    simp
  · intro a; induction a using Quotient.inductionOn
    rename_i ρ
    change Quotient.mk _ (transport e (transport e.symm ρ))=Quotient.mk _ ρ
    congr 1
    ext x k
    change e (e.symm (ρ x (e (e.symm k))))=ρ x k
    simp

#print axioms transport_rel
#print axioms targetEquiv
end Kourovka1599.R8TargetOrbit
