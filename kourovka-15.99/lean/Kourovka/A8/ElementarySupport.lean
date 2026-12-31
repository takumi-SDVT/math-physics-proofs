import Kourovka.A5.ElementaryModel
import Kourovka.A8.ElementaryActionBridge

/-! Classify support of actual elementary model actor actions.
The support is invariant under the fixed actor unit and kernel conjugacy;
empty support characterizes the trivial action. -/
noncomputable section
namespace Kourovka.A8.ElementarySupport
open Kourovka1599.A5.P4Count Kourovka1599.A5.ElementaryModel
open Kourovka1599.RootCoordinates FactorSupport RowShapes
open SimpleSplit BlockInvariant OperatorSector ElementaryActionBridge
open ActorCoordinates RootBlockLink
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ i,p i) (hc : Nat.Coprime R A)

abbrev Elem := model R (.inl 0)

def modelAutEquiv : MulAut (Elem (R:=R)) ≃* MulAut (Multiplicative (V4 R)) :=
  MulAut.congr (elementaryEquiv R)

def actEquiv : (C A →* MulAut (Elem (R:=R))) ≃
    (C A →* MulAut (Multiplicative (V4 R))) where
  toFun ρ := (modelAutEquiv (R:=R)).toMonoidHom.comp ρ
  invFun σ := (modelAutEquiv (R:=R)).symm.toMonoidHom.comp σ
  left_inv ρ := MonoidHom.ext (fun x => (modelAutEquiv (R:=R)).symm_apply_apply (ρ x))
  right_inv σ := MonoidHom.ext (fun x => (modelAutEquiv (R:=R)).apply_symm_apply (σ x))

def modelOpEquiv : (C A →* MulAut (Elem (R:=R))) ≃ FiniteOrderOp (ZMod R) (V4 R) A :=
  (actEquiv (R:=R) (A:=A)).trans (actionOpEquiv R (V4 R) A)

def modelClass (ρ : C A →* MulAut (Elem (R:=R))) :
    Classes (R:=R) (A:=A) := Quotient.mk _ (modelOpEquiv ρ)

def support (ρ : C A →* MulAut (Elem (R:=R))) : Finset (Fin 6) :=
  PaddedSector.multiSupport hp hA hc (opMSet hc (modelClass ρ)).1

theorem act_compatible_iff (ρ σ : C A →* MulAut (Elem (R:=R)))
    (α : MulAut (Elem (R:=R))) (β : MulAut (C A)) :
    A3.Compatible ρ σ α β ↔
      A3.Compatible (actEquiv ρ) (actEquiv σ) (modelAutEquiv α) β := by
  rw [compatible_iff_comm,compatible_iff_comm]
  let e := modelAutEquiv (R:=R)
  change α * ρ (g A) = σ (g A)^_ * α ↔
    e α * e (ρ (g A)) = e (σ (g A))^_ * e α
  simpa only [map_mul,map_pow] using (e.injective.eq_iff (a:=α * ρ (g A)) (b:=σ (g A)^((actorUnits A β : ZMod A)).val * α)).symm

theorem compatible_mset_iff (ρ σ : C A →* MulAut (Elem (R:=R))) (u : (ZMod A)ˣ) :
    (∃ α : MulAut (Elem (R:=R)), A3.Compatible ρ σ α ((actorUnits A).symm u)) ↔
      (opMSet hc (modelClass σ)).1.map (unitBlockEquiv hc u) = (opMSet hc (modelClass ρ)).1 := by
  change (∃ α : MulAut (Elem (R:=R)), A3.Compatible ρ σ α ((actorUnits A).symm u)) ↔
    (opMSet hc (Quotient.mk (opConjSetoid (ZMod R) (V4 R) A) (modelOpEquiv σ))).1.map (unitBlockEquiv hc u) =
      (opMSet hc (Quotient.mk (opConjSetoid (ZMod R) (V4 R) A) (modelOpEquiv ρ))).1
  rw [opMSet_power_iff_intertwines]
  constructor
  · rintro ⟨α,hα⟩
    have h := (ElementaryActionBridge.orbit_iff R (V4 R) A (actEquiv ρ) (actEquiv σ) u).mp
      ⟨modelAutEquiv α,(act_compatible_iff ρ σ α _).mp hα⟩
    obtain ⟨e,he⟩ := h
    exact ⟨e.symm,he.symm⟩
  · rintro ⟨e,h⟩
    have h' := (ElementaryActionBridge.orbit_iff R (V4 R) A (actEquiv ρ) (actEquiv σ) u).mpr
      ⟨e.symm,h.symm⟩
    obtain ⟨α,hα⟩ := h'
    refine ⟨modelAutEquiv.symm α,(act_compatible_iff ρ σ _ _).mpr ?_⟩
    simpa only [MulEquiv.apply_symm_apply] using hα

theorem multiSupport_power (m : Multiset (Divisor (ZMod R) A)) (u : (ZMod A)ˣ) :
    PaddedSector.multiSupport hp hA hc (m.map (unitBlockEquiv hc u)) =
      PaddedSector.multiSupport hp hA hc m := by
  obtain ⟨L,rfl⟩ := Quotient.exists_rep m
  change PaddedSector.multiSupport hp hA hc ((L : Multiset (Divisor (ZMod R) A)).map (unitBlockEquiv hc u)) = PaddedSector.multiSupport hp hA hc (L : Multiset (Divisor (ZMod R) A))
  rw [Multiset.map_coe,PaddedSector.multiSupport_coe,PaddedSector.multiSupport_coe]
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.map_cons,totalSupport_cons,totalSupport_cons,ih,factorSupport_unitBlockEquiv]

theorem compatible_support (ρ σ : C A →* MulAut (Elem (R:=R))) (α : MulAut (Elem (R:=R)))
    (β : MulAut (C A)) (h : A3.Compatible ρ σ α β) :
    support hp hA hc ρ=support hp hA hc σ := by
  have h' : A3.Compatible ρ σ α ((actorUnits A).symm (actorUnits A β)) := by simpa using h
  have he := (compatible_mset_iff hc ρ σ (actorUnits A β)).mp ⟨α,h'⟩
  unfold support
  rw [← he,multiSupport_power]

include hinj in
theorem support_mem (r : F5Row) (hr : RowOrderHyp r R p)
    (ρ : C A →* MulAut (Elem (R:=R))) :
    supportCode (support hp hA hc ρ) ∈ r.supports := by
  let m := opMSet hc (modelClass ρ)
  obtain ⟨L,hL⟩ := Quotient.exists_rep m.1
  change (L : Multiset (Divisor (ZMod R) A)) = m.1 at hL
  have hdim : blockDim L=4 := by
    have hh : multisetDim m.1=4 := m.2
    rwa [← hL,multisetDim_coe] at hh
  change supportCode (PaddedSector.multiSupport hp hA hc m.1) ∈ r.supports
  rw [← hL,PaddedSector.multiSupport_coe]
  exact totalSupport_mem_supports_of_blockDim_eq_four hc hp hinj hA hr hdim

theorem trivialBlock : blockOp (ZMod R) (trivialFactor R A).1 = 1 := by
  have h : AdjoinRoot.mk (trivialFactor R A).1 (trivialFactor R A).1 = 0 :=
    AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  change AdjoinRoot.mk (trivialFactor R A).1 (Polynomial.X-1) = 0 at h
  rw [map_sub,AdjoinRoot.mk_X,map_one,sub_eq_zero] at h
  ext z
  change AdjoinRoot.root (trivialFactor R A).1 * z = z
  rw [h,one_mul]

theorem trivialBlocks (n : ℕ) :
    blockProdOp (ZMod R) (List.replicate n (show Divisor (ZMod R) A from trivialFactor R A)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (blockOp (ZMod R) (trivialFactor R A).1).prodMap (blockProdOp (ZMod R) (List.replicate n (show Divisor (ZMod R) A from trivialFactor R A))) = 1
    rw [trivialBlock,ih,LinearMap.prodMap_one]

theorem identity_support :
    PaddedSector.multiSupport hp hA hc
      (opMSet hc (Quotient.mk _ (⟨1,by simp⟩ : FiniteOrderOp (ZMod R) (V4 R) A))).1 = ∅ := by
  let L : List (Divisor (ZMod R) A) := List.replicate 4 (trivialFactor R A)
  have hdim : Module.finrank (ZMod R) (V4 R)=blockDim L := by
    rw [dim4]
    exact (blockDim_replicate_trivialDivisor 4).symm
  obtain ⟨T,e,hT,hint⟩ := decomp_realize (V:=V4 R) L hdim
  have hT1 : T=1 := by
    apply LinearMap.ext
    intro z
    apply e.injective
    rw [hint.apply]
    change (blockProdOp (ZMod R) (List.replicate 4 (show Divisor (ZMod R) A from trivialFactor R A))) (e z) = e ((1 : Module.End (ZMod R) (V4 R)) z)
    rw [trivialBlocks]
    rfl
  subst T
  have hm : (opMSet hc (Quotient.mk _ (⟨1,by simp⟩ : FiniteOrderOp (ZMod R) (V4 R) A))).1 =
      (L : Multiset (Divisor (ZMod R) A)) :=
    glEquiv_mk_val_eq (cast_ne_zero hc) ⟨1,by simp⟩ hint
  rw [hm,PaddedSector.multiSupport_coe]
  exact totalSupport_replicate_trivialDivisor hc hp hA 4

include hinj in
theorem empty_sector_subsingleton (r : F5Row) (hr : RowOrderHyp r R p) :
    Subsingleton (OpSector hp hA hc (∅ : Finset (Fin 6))) := by
  have hm : supportCode (∅ : Finset (Fin 6))∈r.supports := by
    rw [supportCode_empty]
    exact nil_mem_supports r
  have he : ¬ (r=.row1 ∧ (∅ : Finset (Fin 6))={0}) := by simp
  let e := singleOpEquiv hp hinj hA hc r ∅ hr hm he
  constructor
  intro f g
  apply e.symm.injective
  apply Subtype.ext
  have hf := (factorSupport_eq_empty_iff hc hp hinj hA (e.symm f).1).mp (e.symm f).2
  have hg := (factorSupport_eq_empty_iff hc hp hinj hA (e.symm g).1).mp (e.symm g).2
  exact hf.trans hg.symm

include hinj in
theorem support_empty_iff (r : F5Row) (hr : RowOrderHyp r R p)
    (ρ : C A →* MulAut (Elem (R:=R))) : support hp hA hc ρ=∅ ↔ ρ=1 := by
  have h1 : modelOpEquiv (1 : C A →* MulAut (Elem (R:=R))) =
      (⟨1,by simp⟩ : FiniteOrderOp (ZMod R) (V4 R) A) := by
    apply Subtype.ext
    change endHom R (V4 R) (modelAutEquiv ((1 : C A →* MulAut (Elem (R:=R))) (g A)))=1
    simp
  constructor
  · intro hs
    let x : OpSector hp hA hc (∅ : Finset (Fin 6)) := ⟨modelClass ρ,hs⟩
    let y : OpSector hp hA hc (∅ : Finset (Fin 6)) := ⟨Quotient.mk _ ⟨1,by simp⟩,identity_support hp hA hc⟩
    letI := empty_sector_subsingleton hp hinj hA hc r hr
    have hxy := congrArg Subtype.val (Subsingleton.elim x y)
    change (Quotient.mk _ (modelOpEquiv ρ) : Classes (R:=R) (A:=A)) = Quotient.mk _ ⟨1,by simp⟩ at hxy
    obtain ⟨e,he⟩ := Quotient.exact hxy
    have ht : (modelOpEquiv ρ).1=1 := by
      apply LinearMap.ext
      intro z
      apply e.injective
      have hh := he.apply z
      simpa using hh
    apply modelOpEquiv.injective
    rw [h1]
    exact Subtype.ext ht
  · rintro rfl
    unfold support modelClass
    rw [h1]
    exact identity_support hp hA hc

#print axioms compatible_mset_iff
#print axioms support_mem
#print axioms support_empty_iff
end Kourovka.A8.ElementarySupport
