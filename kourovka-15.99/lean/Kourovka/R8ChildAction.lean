import Kourovka.R8FreeFactor

/-! A child already activated by its descendants is unavailable at the
next node; a free child supplies exactly its own prime-power factor.
All descendant actions on the new parent are proven trivial from the
nonedge residue restrictions. -/
noncomputable section
namespace Kourovka1599.R8ChildAction
open R8Catalogue R8RootCatalogue R8NodeCount R8FreeFactor R8ForestProduct F5GroupOrbit
open SemidirectProduct

variable {K C T : Type*} [Group K] [Group C] [Group T]

theorem rel_one_iff (ρ : C→*MulAut K) : ActionOrbitRel ρ 1 ↔ ρ=1 := by
  constructor
  · rintro ⟨α,β,h⟩
    ext x k
    change ρ x k=k
    apply α.injective
    have he := DFunLike.congr_fun (h x) (α k)
    change α k = α (ρ x (α.symm (α k))) at he
    rw [α.symm_apply_apply] at he
    exact he.symm
  · rintro rfl
    exact actionOrbitRel_refl _

theorem out_eq_one_iff (o : Orbits K C) :
    o.out=1 ↔ o=Quotient.mk _ 1 := by
  constructor
  · intro h
    rw [← Quotient.out_eq o,h]
  · intro h
    apply (rel_one_iff _).mp
    exact Quotient.exact (s:=ActionOrbitSetoid K C) (by rw [Quotient.out_eq,h])

variable [Finite K] [Finite C] [Finite T]
variable {p d q e : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem child_lower_killed (ρ : C→*MulAut K) (f : K ⋊[ρ] C→*MulAut T)
    (hT : Nat.card T=q^e)
    (hblank : ∀ r,r.Prime → r∣Nat.card C → r≠q ∧ e<orderOf (q : ZMod r)) :
    ∀ c : C,f (inr c)=1 := by
  have h := action_trivial_of_nonchild (f.comp inr) hT hblank
  intro c
  exact DFunLike.congr_fun h c

theorem blocked_child_kills (ρ : C→*MulAut K) (f : K ⋊[ρ] C→*MulAut T)
    (hd : 0<d) (hK : Nat.card K=p^d) (hT : Nat.card T=q^e)
    (hdeg : ∀ r,r.Prime → r∣Nat.card C → r≠p ∧ d≤orderOf (p : ZMod r))
    (hblank : ∀ r,r.Prime → r∣Nat.card C → r≠q ∧ e<orderOf (q : ZMod r))
    (hn : ρ≠1) : f=1 := by
  obtain ⟨c,hc⟩ := activated_has_fixedpointfree ρ hd hK hdeg hn
  exact killed_actor_of_activated_child ρ c hc f (child_lower_killed ρ f hT hblank)

def free_child_orbits (hc : (Nat.card K).Coprime (Nat.card C))
    (hT : Nat.card T=q^e)
    (hblank : ∀ r,r.Prime → r∣Nat.card C → r≠q ∧ e<orderOf (q : ZMod r)) :
    Orbits T (K ⋊[(1:C→*MulAut K)] C) ≃ Orbits T K :=
  (sourceOrbitEquiv mulEquivProd).trans
    (restrictOrbit hc (fun ρ c=>by
      have h := action_trivial_of_nonchild (ρ.comp (MonoidHom.inr K C)) hT hblank
      exact DFunLike.congr_fun h c)).symm

theorem blocked_child_card (ρ : C→*MulAut K)
    (hd : 0<d) (hK : Nat.card K=p^d) (hT : Nat.card T=q^e)
    (hdeg : ∀ r,r.Prime → r∣Nat.card C → r≠p ∧ d≤orderOf (p : ZMod r))
    (hblank : ∀ r,r.Prime → r∣Nat.card C → r≠q ∧ e<orderOf (q : ZMod r))
    (hn : ρ≠1) : Nat.card (Orbits T (K ⋊[ρ] C))=1 := by
  have hsub : Subsingleton (Orbits T (K ⋊[ρ] C)) := ⟨by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rename_i a b
    rw [blocked_child_kills ρ a hd hK hT hdeg hblank hn,
      blocked_child_kills ρ b hd hK hT hdeg hblank hn]⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub,⟨Quotient.mk _ 1⟩⟩

#print axioms out_eq_one_iff
#print axioms blocked_child_kills
#print axioms free_child_orbits
#print axioms blocked_child_card
end Kourovka1599.R8ChildAction
