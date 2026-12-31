import Kourovka.R8ForestProduct
import Kourovka.F5GroupOrbit

/-! Isomorphisms between semidirect products with distinct kernel and
complement carriers preserve both isomorphism types, when the
two orders are coprime. This is needed for catalogues of arbitrary
weighted forests, whose complements need not be cyclic. -/
namespace Kourovka1599.R8CrossIso
open SemidirectProduct
variable {K K' H H' : Type*} [Group K] [Group K'] [Group H] [Group H']
variable {ρ : H →* MulAut K} {ρ' : H' →* MulAut K'}

theorem maps_kernel (h : Nat.Coprime (Nat.card K) (Nat.card H'))
    (f : K ⋊[ρ] H →* K' ⋊[ρ'] H') (k : K) :
    rightHom (f (inl k))=1 :=
  KernelProductAut.hom_eq_one_of_coprime h (rightHom.comp (f.comp inl)) k

theorem inl_mem_iff (h : Nat.Coprime (Nat.card K) (Nat.card H'))
    (h' : Nat.Coprime (Nat.card K') (Nat.card H))
    (e : K ⋊[ρ] H ≃* K' ⋊[ρ'] H') (g : K ⋊[ρ] H) :
    e g∈(inl : K' →* K' ⋊[ρ'] H').range ↔ 
      g∈(inl : K →* K ⋊[ρ] H).range := by
  constructor
  · rintro ⟨k,hk⟩
    rw [range_inl_eq_ker_rightHom,MonoidHom.mem_ker]
    rw [← e.symm_apply_apply g,← hk]
    exact maps_kernel h' e.symm.toMonoidHom k
  · rintro ⟨k,rfl⟩
    rw [range_inl_eq_ker_rightHom,MonoidHom.mem_ker]
    exact maps_kernel h e.toMonoidHom k

theorem kernel_iso (h : Nat.Coprime (Nat.card K) (Nat.card H'))
    (h' : Nat.Coprime (Nat.card K') (Nat.card H))
    (e : K ⋊[ρ] H ≃* K' ⋊[ρ'] H') : Nonempty (K ≃* K') := by
  have hpres := inl_mem_iff h h' e
  have he : ∀ k : K,∃ k' : K',inl k'=e (inl k) :=
    fun k=>(hpres (inl k)).mpr ⟨k,rfl⟩
  choose f hf using he
  have hinj : Function.Injective f := by
    intro a b eq
    apply inl_injective (φ:=ρ)
    apply e.injective
    rw [← hf,← hf,eq]
  have hsurj : Function.Surjective f := by
    intro k'
    obtain ⟨x,hx⟩ := e.surjective (inl k')
    obtain ⟨k,rfl⟩ := (hpres x).mp ⟨k',hx.symm⟩
    exact ⟨k,inl_injective (φ:=ρ') ((hf k).trans hx)⟩
  have hm : ∀ a b : K,f (a*b)=f a*f b := by
    intro a b
    apply inl_injective (φ:=ρ')
    calc
      inl (f (a*b)) = e (inl (a*b)) := hf _
      _ = e (inl a * inl b) := by rw [map_mul]
      _ = e (inl a) * e (inl b) := map_mul e _ _
      _ = inl (f a) * inl (f b) := by rw [hf a,hf b]
      _ = inl (f a*f b) := (map_mul inl _ _).symm
  exact ⟨{Equiv.ofBijective f ⟨hinj,hsurj⟩ with map_mul':=hm}⟩

def actor_iso (h : Nat.Coprime (Nat.card K) (Nat.card H'))
    (h' : Nat.Coprime (Nat.card K') (Nat.card H))
    (e : K ⋊[ρ] H ≃* K' ⋊[ρ'] H') : H ≃* H' := by
  let f : H→*H' := rightHom.comp (e.toMonoidHom.comp inr)
  let g : H'→*H := rightHom.comp (e.symm.toMonoidHom.comp inr)
  have hfg (x : H) : g (f x)=x := by
    have hh := congrArg (fun y : K' ⋊[ρ'] H' => rightHom (e.symm y))
      (inl_left_mul_inr_right (e (inr x)))
    simp only [map_mul, MulEquiv.symm_apply_apply] at hh
    have hz : rightHom (e.symm (inl (e (inr x)).left))=1 := maps_kernel h' e.symm.toMonoidHom _
    rw [hz,one_mul] at hh
    exact hh
  have hgf (x : H') : f (g x)=x := by
    have hh := congrArg (fun y : K ⋊[ρ] H => rightHom (e y))
      (inl_left_mul_inr_right (e.symm (inr x)))
    simp only [map_mul, MulEquiv.apply_symm_apply] at hh
    have hz : rightHom (e (inl (e.symm (inr x)).left))=1 := maps_kernel h e.toMonoidHom _
    rw [hz,one_mul] at hh
    exact hh
  exact {toFun:=f,invFun:=g,left_inv:=hfg,right_inv:=hgf,map_mul':=f.map_mul}

#print axioms kernel_iso
#print axioms actor_iso
end Kourovka1599.R8CrossIso
