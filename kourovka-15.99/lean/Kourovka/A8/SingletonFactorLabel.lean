import Kourovka.A8.FactorLabelTransport
import Kourovka.A8.PaddedSector
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A marked simple divisor with singleton support is precisely a unit
label modulo the one Frobenius step. The actual actor unit is translation
by its coordinate in this quotient. -/
noncomputable section
namespace Kourovka.A8.SingletonFactorLabel
open Kourovka1599.RootCoordinates FactorSupport FactorLabelTransport
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ i, (p i).Prime)
variable (hinj : Function.Injective p) (hA : A = ∏ i, p i) (hc : Nat.Coprime R A)

def sparse (j : Fin 6) (v : (ZMod (p j))ˣ) : Labels (p:=p) :=
  fun i => if h : i=j then h.symm ▸ v else 1

@[simp] theorem sparse_self (j : Fin 6) (v : (ZMod (p j))ˣ) : sparse j v j = v := by
  simp [sparse]

abbrev Single (j : Fin 6) := PaddedSector.Single hp hA hc {j}

def singleton (j : Fin 6) (v : (ZMod (p j))ˣ) : Single hp hA hc j :=
  ⟨factorOfCoord (isPrimitiveRoot_primitiveRoot (R:=R) (A:=A) hc)
      (coord hp hinj hA {j} (sparse j v)),
   factor_support hp hinj hA hc _ {j} (sparse j v)⟩

theorem singleton_power_iff (j : Fin 6) (u : (ZMod A)ˣ)
    (v w : (ZMod (p j))ˣ) :
    factorPow (u : ZMod A) (singleton hp hinj hA hc j v).1 =
      (singleton hp hinj hA hc j w).1 ↔
      ∃ n : ℕ, w = unitLabels hA u j * (step hA hc j)^n * v := by
  have hu := actorUnit_unitLabels hp hinj hA u
  have h := factor_power_iff hp hinj hA hc
    (isPrimitiveRoot_primitiveRoot (R:=R) (A:=A) hc) {j}
    (unitLabels hA u) (sparse j v) (sparse j w)
  rw [hu] at h
  change _ ↔ _ at h
  refine h.trans ?_
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,by simpa only [sparse_self] using hn j (Finset.mem_singleton_self j)⟩
  · rintro ⟨n,hn⟩
    refine ⟨n,fun i hi => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hi
    simpa only [sparse_self] using hn

theorem singleton_surj (j : Fin 6) :
    Function.Surjective (singleton hp hinj hA hc j) := by
  intro f
  obtain ⟨v,hv⟩ := factor_surj_support hp hinj hA hc
    (isPrimitiveRoot_primitiveRoot (R:=R) (A:=A) hc) {j} f.1 f.2
  refine ⟨v j,Subtype.ext ?_⟩
  apply Eq.trans _ hv
  change factorOfCoord (isPrimitiveRoot_primitiveRoot (R:=R) (A:=A) hc)
      (coord hp hinj hA {j} (sparse j (v j))) =
    factorOfCoord (isPrimitiveRoot_primitiveRoot (R:=R) (A:=A) hc) (coord hp hinj hA {j} v)
  apply congrArg (factorOfCoord (isPrimitiveRoot_primitiveRoot (R:=R) (A:=A) hc))
  apply (eq_iff_forall_primeCoord hp hinj hA _ _).mpr
  intro i
  rw [coord_apply,coord_apply]
  by_cases hi : i=j
  · subst i
    simp
  · simp [hi]

abbrev LabelQuot (j : Fin 6) :=
  (ZMod (p j))ˣ ⧸ Subgroup.zpowers (step hA hc j)

theorem singleton_eq_iff (j : Fin 6) (v w : (ZMod (p j))ˣ) :
    singleton hp hinj hA hc j v = singleton hp hinj hA hc j w ↔
      (QuotientGroup.mk v : LabelQuot hA hc j) = QuotientGroup.mk w := by
  have h : (singleton hp hinj hA hc j v).1 = (singleton hp hinj hA hc j w).1 ↔
      ∃ n : ℕ, w = (step hA hc j)^n * v := by
    have hh := singleton_power_iff hp hinj hA hc j 1 v w
    rw [Units.val_one,factorPow_one] at hh
    simpa [unitLabels] using hh
  rw [Subtype.ext_iff,h,QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨n,hn⟩
    have he : v/w = (step hA hc j)^(-(n : ℤ)) := by
      rw [hn,zpow_neg,zpow_natCast]
      simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    rw [he]
    exact Subgroup.zpow_mem_zpowers _ _
  · intro hm
    obtain ⟨k,hk⟩ := hm
    change (step hA hc j)^k = v/w at hk
    have hw : w = (step hA hc j)^(-k)*v := by
      calc
        w = (v/w)⁻¹*v := by simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
        _ = _ := by rw [zpow_neg,hk]
    letI : NeZero (p j) := ⟨(hp j).ne_zero⟩
    have hpos : 0 < orderOf (step hA hc j) :=
      (isOfFinOrder_of_finite (step hA hc j)).orderOf_pos
    let m := -k % (orderOf (step hA hc j) : ℤ)
    have hm0 : 0 ≤ m := Int.emod_nonneg _ (by exact_mod_cast hpos.ne')
    have hpow : (step hA hc j)^m.toNat = (step hA hc j)^(-k) := by
      rw [← zpow_natCast,Int.toNat_of_nonneg hm0,zpow_mod_orderOf]
    exact ⟨m.toNat,by rw [hpow]; exact hw⟩

def labelEquiv (j : Fin 6) : LabelQuot hA hc j ≃ Single hp hA hc j := by
  let f : LabelQuot hA hc j → Single hp hA hc j :=
    Quotient.lift (singleton hp hinj hA hc j) fun a b h =>
      (singleton_eq_iff hp hinj hA hc j a b).mpr (Quotient.sound h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    refine Quotient.inductionOn₂ x y (fun a b h => ?_) h
    exact (singleton_eq_iff hp hinj hA hc j a b).mp h
  · intro s
    obtain ⟨v,hv⟩ := singleton_surj hp hinj hA hc j s
    exact ⟨QuotientGroup.mk v,hv⟩

theorem labelEquiv_mk (j : Fin 6) (v : (ZMod (p j))ˣ) :
    labelEquiv hp hinj hA hc j (QuotientGroup.mk v) = singleton hp hinj hA hc j v := rfl

theorem labelEquiv_power (j : Fin 6) (u : (ZMod A)ˣ) (l : LabelQuot hA hc j) :
    factorPow (u : ZMod A) (labelEquiv hp hinj hA hc j l).1 =
      (labelEquiv hp hinj hA hc j ((QuotientGroup.mk (unitLabels hA u j)) * l)).1 := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective l
  rw [← QuotientGroup.mk_mul,labelEquiv_mk,labelEquiv_mk]
  apply (singleton_power_iff hp hinj hA hc j u v _).mpr
  exact ⟨0,by simp⟩

include hp in
theorem label_cyclic_card (j : Fin 6) (a : ℕ)
    (horder : orderOf (R : ZMod (p j)) = 2) (hpa : p j = 4*a+1) :
    IsAddCyclic (Additive (LabelQuot hA hc j)) ∧
      Nat.card (LabelQuot hA hc j) = 2*a := by
  letI : Fact (p j).Prime := ⟨hp j⟩
  constructor
  · apply isAddCyclic_additive_iff.mpr
    exact isCyclic_of_surjective _ (QuotientGroup.mk'_surjective _)
  · have ho : orderOf (step hA hc j) = 2 := by
      rw [← orderOf_units,step_apply,horder]
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (step hA hc j))
    rw [Nat.card_zpowers,ho,Nat.card_eq_fintype_card (α:=(ZMod (p j))ˣ),ZMod.card_units] at h
    have hpa' : p j-1=4*a := by omega
    rw [hpa'] at h
    change 4*a = Nat.card (LabelQuot hA hc j) * 2 at h
    omega

#print axioms singleton_power_iff
#print axioms singleton_surj
#print axioms labelEquiv
#print axioms labelEquiv_power
#print axioms label_cyclic_card
end Kourovka.A8.SingletonFactorLabel
