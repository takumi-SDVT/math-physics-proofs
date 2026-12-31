import Kourovka.R8ForestSplit

/-! The nonchild components of the previous forest can be separated
from the newly attached node when the action is trivial on them. -/
namespace Kourovka1599.R8ForestProduct
open SemidirectProduct
variable {K H J : Type*} [Group K] [Group H] [Group J]

def restrictLeft (ρ : H×J →* MulAut K) : H →* MulAut K :=
  ρ.comp (MonoidHom.inl H J)

theorem action_left_only (ρ : H×J →* MulAut K)
    (hn : ∀ j : J,ρ (1,j)=1) (h : H) (j : J) :
    ρ (h,j)=restrictLeft ρ h := by
  have he : (h,j)=(h,(1:J))*((1:H),j) := by ext <;> simp
  rw [he,map_mul,hn,mul_one]
  rfl

def split_trivial_component (ρ : H×J →* MulAut K)
    (hn : ∀ j : J,ρ (1,j)=1) :
    K ⋊[ρ] (H×J) ≃* (K ⋊[restrictLeft ρ] H) × J where
  toFun g := (⟨g.left,g.right.1⟩,g.right.2)
  invFun g := ⟨g.1.left,(g.1.right,g.2)⟩
  left_inv g := by cases g; rfl
  right_inv g := by rcases g with ⟨⟨a,b⟩,c⟩; rfl
  map_mul' a b := by
    apply Prod.ext
    · ext
      · change a.left * ρ a.right b.left =
          a.left * restrictLeft ρ a.right.1 b.left
        rw [← action_left_only ρ hn a.right.1 a.right.2]
      · rfl
    · rfl

theorem action_trivial_of_nonchild (ρ : H →* MulAut K) [Finite H] [Finite K]
    {q d : ℕ} [Fact q.Prime] (hK : Nat.card K=q^d)
    (hblank : ∀ p, p.Prime → p∣Nat.card H → p≠q ∧ d<orderOf (q : ZMod p)) :
    ρ=1 := by
  apply R8ForestSplit.hom_eq_one_of_sylows
  intro p hp hdiv P g hg
  letI : Fact p.Prime := ⟨hp⟩
  let f := ρ.comp (P : Subgroup H).subtype
  letI : MulDistribMulAction (P : Subgroup H) K := MulDistribMulAction.compHom K f
  have hfix := R8KernelRestriction.fixed_top_of_high (P:=K) (Q:=(P : Subgroup H))
    (hblank p hp hdiv).1 P.isPGroup' hK (hblank p hp hdiv).2
  ext k
  have hk : k∈FixedPoints.subgroup (P : Subgroup H) K := by rw [hfix]; exact Subgroup.mem_top k
  change ρ g k=k
  exact hk ⟨g,hg⟩

theorem nontrivial_action_elementary (ρ : H →* MulAut K) [Finite H] [Finite K]
    {q d : ℕ} [Fact q.Prime] (hd : 0<d) (hK : Nat.card K=q^d)
    (hdeg : ∀ p,p.Prime → p∣Nat.card H → p≠q ∧ d≤orderOf (q : ZMod p))
    (hn : ρ≠1) :
    (∀ a b : K,a*b=b*a) ∧ ∀ k : K,k^q=1 := by
  by_contra he
  apply hn
  apply R8ForestSplit.hom_eq_one_of_sylows
  intro p hp hdiv P g hg
  letI : Fact p.Prime := ⟨hp⟩
  let f := ρ.comp (P : Subgroup H).subtype
  letI : MulDistribMulAction (P : Subgroup H) K := MulDistribMulAction.compHom K f
  have hfix : FixedPoints.subgroup (P : Subgroup H) K=⊤ := by
    by_contra hf
    exact he (R8KernelRestriction.elementary_of_nontrivial (P:=K) (Q:=(P : Subgroup H))
      (hdeg p hp hdiv).1 P.isPGroup' hK hd (hdeg p hp hdiv).2 hf)
  ext k
  have hk : k∈FixedPoints.subgroup (P : Subgroup H) K := by rw [hfix]; exact Subgroup.mem_top k
  change ρ g k=k
  exact hk ⟨g,hg⟩

/-- If all lower vertices are nonchildren of the next parent and hence
act trivially, an already activated root cannot act on the next parent.
The action target need not be abelian. -/
theorem killed_actor_of_activated_child {L C B : Type*} [Group L] [Finite L] [Group C] [Group B]
    (ρ : C→*MulAut L) (c : C) (hf : ∀ k : L,ρ c k=k → k=1)
    (f : L ⋊[ρ] C →* B) (hC : ∀ x : C,f (inr x)=1) : f=1 := by
  have hL : f.comp inl=1 := by
    apply R8BlockedActor.invariant_hom_trivial (ρ c) hf
    intro k
    change f (inl (ρ c k))=f (inl k)
    rw [inl_aut,map_mul,map_mul,map_inv inr,map_inv f,hC]
    simp
  ext g
  rw [R8ForestSplit.hom_apply_split ρ f g,hC,mul_one]
  exact DFunLike.congr_fun hL g.left

theorem activated_has_fixedpointfree (ρ : H →* MulAut K) [Finite H] [Finite K]
    {q d : ℕ} [Fact q.Prime] (hd : 0<d) (hK : Nat.card K=q^d)
    (hdeg : ∀ p,p.Prime → p∣Nat.card H → p≠q ∧ d≤orderOf (q : ZMod p))
    (hn : ρ≠1) : ∃ c : H,∀ k : K,ρ c k=k → k=1 := by
  classical
  have hbad : ¬∀ (p : ℕ) (_ : p.Prime) (_ : p∣Nat.card H) (P : Sylow p H),
    ∀ g∈(P : Subgroup H),ρ g=1 := fun h=>hn (R8ForestSplit.hom_eq_one_of_sylows ρ h)
  push_neg at hbad
  obtain ⟨p,hp,hdiv,P,g,hg,hρg⟩ := hbad
  letI : Fact p.Prime := ⟨hp⟩
  let t : P := ⟨g,hg⟩
  let Q := Subgroup.zpowers t
  let f := ρ.comp ((P : Subgroup H).subtype.comp Q.subtype)
  letI : MulDistribMulAction Q K := MulDistribMulAction.compHom K f
  have hQ : IsPGroup p Q := P.isPGroup'.to_subgroup Q
  have htop : FixedPoints.subgroup Q K≠⊤ := by
    intro he
    apply hρg
    ext k
    change ρ g k=k
    have hk : k∈FixedPoints.subgroup Q K := by rw [he];exact Subgroup.mem_top k
    exact hk ⟨t,Subgroup.mem_zpowers t⟩
  have hbot := (R8KernelRestriction.fixed_bot_or_top (P:=K) (Q:=Q)
    (hdeg p hp hdiv).1 hQ hK (hdeg p hp hdiv).2).resolve_right htop
  refine ⟨g,fun k hk=>?_⟩
  have hfixed : k∈FixedPoints.subgroup Q K := by
    intro a
    obtain ⟨z,hz⟩ := a.property
    change ρ (a.val.val) k=k
    have hz' : (g : H)^z=a.val.val := by
      exact congrArg Subtype.val hz
    rw [← hz',map_zpow]
    exact (MulAction.stabilizer (MulAut K) k).zpow_mem hk z
  rw [hbot] at hfixed
  exact hfixed

#print axioms activated_has_fixedpointfree
#print axioms killed_actor_of_activated_child
#print axioms nontrivial_action_elementary
#print axioms action_left_only
#print axioms split_trivial_component
#print axioms action_trivial_of_nonchild
end Kourovka1599.R8ForestProduct
