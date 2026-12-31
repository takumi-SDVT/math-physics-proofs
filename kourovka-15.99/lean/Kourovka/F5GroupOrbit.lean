import Kourovka.Statement
import Kourovka.GnuCount
import Kourovka.F5Structure
import Kourovka.A3Align
import Kourovka.KernelProductAut
import Kourovka.ActorCoordinates
import Kourovka.A5.P4Count
import Mathlib.GroupTheory.PGroup

/-!
# W1599-17 G17 · Exact Equivalence for `Statement.GroupClasses` in the F5 Regime

For `N = A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4` under the exact hypotheses of
`Kourovka1599.f5_structure` (with `3 < R1`, `3 < R2`, `3 < R3`), this file establishes
the exact equivalence between the original `Kourovka1599.GroupClasses N` and the dependent sum
over triples `t : P4Count.Tag × P4Count.Tag × P4Count.Tag` of cyclic-actor action orbits on
`K_t = model R1 t.1 × model R2 t.2.1 × model R3 t.2.2`:

```
GroupClasses N ≃
  (Σ t : P4Count.Tag × P4Count.Tag × P4Count.Tag,
    Quotient (ActionOrbitSetoid (F5Kernel R1 R2 R3 t) (ActorCoordinates.C A)))
```

together with the resulting exact `gnu N` cardinality identity and the shared-`β`
orbit characterization via `KernelProductAut.exists_compatible_prod3_iff`.
-/

noncomputable section

namespace Kourovka1599.F5GroupOrbit

open Subgroup SemidirectProduct
open Kourovka1599
open Kourovka1599.A5

/-! ## Section 0: Small Finite-Group Helpers -/

private theorem pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (g : G) :
    g ^ Nat.card G = 1 := by
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

theorem actorC_card (A : ℕ) : Nat.card (ActorCoordinates.C A) = A := by
  change Nat.card (Multiplicative (ZMod A)) = A
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem actorC_finite (A : ℕ) [NeZero A] : Finite (ActorCoordinates.C A) :=
  Finite.of_equiv (ZMod A) Multiplicative.ofAdd

/-! ## Section 1: Action-Orbit Setoid on `(C →* MulAut K)` -/

/-- Two actions `ρ, ρ' : C →* MulAut K` are in the same action orbit iff there exist
`α : MulAut K` and `β : MulAut C` satisfying `A3.Compatible ρ ρ' α β`. -/
def ActionOrbitRel {K C : Type*} [Group K] [Group C] (ρ ρ' : C →* MulAut K) : Prop :=
  ∃ (α : MulAut K) (β : MulAut C), A3.Compatible ρ ρ' α β

theorem actionOrbitRel_refl {K C : Type*} [Group K] [Group C] (ρ : C →* MulAut K) :
    ActionOrbitRel ρ ρ := by
  refine ⟨1, 1, fun a => ?_⟩
  ext k
  rfl

theorem actionOrbitRel_symm {K C : Type*} [Group K] [Group C] {ρ ρ' : C →* MulAut K}
    (h : ActionOrbitRel ρ ρ') : ActionOrbitRel ρ' ρ := by
  rcases h with ⟨α, β, hcomp⟩
  refine ⟨α.symm, β.symm, fun a => ?_⟩
  have ha := hcomp (β.symm a)
  rw [MulEquiv.apply_symm_apply] at ha
  ext k
  have hk := congrArg (fun f : MulAut K => α.symm (f (α k))) ha
  simpa [MulEquiv.trans_apply] using hk.symm

theorem actionOrbitRel_trans {K C : Type*} [Group K] [Group C] {ρ ρ' ρ'' : C →* MulAut K}
    (h₁ : ActionOrbitRel ρ ρ') (h₂ : ActionOrbitRel ρ' ρ'') : ActionOrbitRel ρ ρ'' := by
  rcases h₁ with ⟨α₁, β₁, hc₁⟩
  rcases h₂ with ⟨α₂, β₂, hc₂⟩
  refine ⟨α₁.trans α₂, β₁.trans β₂, fun a => ?_⟩
  have h1 := hc₁ a
  have h2 := hc₂ (β₁ a)
  ext k
  have hk := congrArg (fun f : MulAut K => f k) h2
  have hk1 := congrArg (fun f : MulAut K => α₂ (f (α₂.symm k))) h1
  simpa [MulEquiv.trans_apply] using hk.trans hk1

/-- The action-orbit setoid on `C →* MulAut K` induced by `A3.Compatible`. -/
def ActionOrbitSetoid (K C : Type*) [Group K] [Group C] : Setoid (C →* MulAut K) where
  r := ActionOrbitRel
  iseqv := ⟨actionOrbitRel_refl, actionOrbitRel_symm, actionOrbitRel_trans⟩

/-! ## Section 2: Three-Factor Normal Subgroup Product Decomposition -/

section NormalProd3

variable {K : Type*} [Group K] [Finite K]

omit [Finite K] in
/-- Elements of two normal subgroups of coprime finite orders commute. -/
private theorem commute_of_normal_coprime {H₁ H₂ : Subgroup K}
    [H₁.Normal] [H₂.Normal]
    (hcop : Nat.Coprime (Nat.card H₁) (Nat.card H₂))
    {x y : K} (hx : x ∈ H₁) (hy : y ∈ H₂) : x * y = y * x := by
  have hcomm_mem₁ : x * y * x⁻¹ * y⁻¹ ∈ H₁ := by
    have h1 : y * x⁻¹ * y⁻¹ ∈ H₁ := by
      simpa [mul_assoc] using ‹H₁.Normal›.conj_mem x⁻¹ (H₁.inv_mem hx) y
    simpa [mul_assoc] using H₁.mul_mem hx h1
  have hcomm_mem₂ : x * y * x⁻¹ * y⁻¹ ∈ H₂ := by
    have h2 : x * y * x⁻¹ ∈ H₂ := ‹H₂.Normal›.conj_mem y hy x
    exact H₂.mul_mem h2 (H₂.inv_mem hy)
  set c : K := x * y * x⁻¹ * y⁻¹
  have hdvd₁ : orderOf c ∣ Nat.card H₁ := by
    have hord : orderOf c = orderOf (⟨c, hcomm_mem₁⟩ : H₁) := Subgroup.orderOf_coe ⟨c, hcomm_mem₁⟩
    rw [hord]
    exact orderOf_dvd_natCard (⟨c, hcomm_mem₁⟩ : H₁)
  have hdvd₂ : orderOf c ∣ Nat.card H₂ := by
    have hord : orderOf c = orderOf (⟨c, hcomm_mem₂⟩ : H₂) := Subgroup.orderOf_coe ⟨c, hcomm_mem₂⟩
    rw [hord]
    exact orderOf_dvd_natCard (⟨c, hcomm_mem₂⟩ : H₂)
  have hc1 : c = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd₁ hdvd₂))
  have hmul : x * y * (y * x)⁻¹ = 1 := by
    simpa [c, mul_inv_rev, mul_assoc] using hc1
  exact mul_inv_eq_one.mp hmul

/-- If `K` is a finite group with three normal subgroups of pairwise coprime orders whose
product equals `Nat.card K`, then `K ≃* H₁ × H₂ × H₃`. -/
theorem mulEquiv_prod3_of_normal {H₁ H₂ H₃ : Subgroup K}
    [H₁.Normal] [H₂.Normal] [H₃.Normal]
    (h₁₂ : Nat.Coprime (Nat.card H₁) (Nat.card H₂))
    (h₁₃ : Nat.Coprime (Nat.card H₁) (Nat.card H₃))
    (h₂₃ : Nat.Coprime (Nat.card H₂) (Nat.card H₃))
    (hcard : Nat.card K = Nat.card H₁ * Nat.card H₂ * Nat.card H₃) :
    Nonempty (K ≃* H₁ × H₂ × H₃) := by
  have hc12 : ∀ (x : H₁) (y : H₂), (x : K) * (y : K) = (y : K) * (x : K) :=
    fun x y => commute_of_normal_coprime h₁₂ x.2 y.2
  have hc13 : ∀ (x : H₁) (z : H₃), (x : K) * (z : K) = (z : K) * (x : K) :=
    fun x z => commute_of_normal_coprime h₁₃ x.2 z.2
  have hc23 : ∀ (y : H₂) (z : H₃), (y : K) * (z : K) = (z : K) * (y : K) :=
    fun y z => commute_of_normal_coprime h₂₃ y.2 z.2
  let φ : H₁ × H₂ × H₃ →* K :=
    { toFun := fun ⟨x, y, z⟩ => (x : K) * (y : K) * (z : K)
      map_one' := by simp
      map_mul' := by
        rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩
        change ((x₁ * x₂ : H₁) : K) * ((y₁ * y₂ : H₂) : K) * ((z₁ * z₂ : H₃) : K) =
          ((x₁ : K) * (y₁ : K) * (z₁ : K)) * ((x₂ : K) * (y₂ : K) * (z₂ : K))
        simp only [Subgroup.coe_mul]
        calc
          (x₁ : K) * (x₂ : K) * ((y₁ : K) * (y₂ : K)) * ((z₁ : K) * (z₂ : K))
              = (x₁ : K) * ((x₂ : K) * (y₁ : K)) * (y₂ : K) * (z₁ : K) * (z₂ : K) := by
                simp only [mul_assoc]
          _ = (x₁ : K) * ((y₁ : K) * (x₂ : K)) * (y₂ : K) * (z₁ : K) * (z₂ : K) := by
                rw [hc12 x₂ y₁]
          _ = (x₁ : K) * (y₁ : K) * (x₂ : K) * ((y₂ : K) * (z₁ : K)) * (z₂ : K) := by
                simp only [mul_assoc]
          _ = (x₁ : K) * (y₁ : K) * (x₂ : K) * ((z₁ : K) * (y₂ : K)) * (z₂ : K) := by
                rw [hc23 y₂ z₁]
          _ = (x₁ : K) * (y₁ : K) * ((x₂ : K) * (z₁ : K)) * (y₂ : K) * (z₂ : K) := by
                simp only [mul_assoc]
          _ = (x₁ : K) * (y₁ : K) * ((z₁ : K) * (x₂ : K)) * (y₂ : K) * (z₂ : K) := by
                rw [hc13 x₂ z₁]
          _ = ((x₁ : K) * (y₁ : K) * (z₁ : K)) * ((x₂ : K) * (y₂ : K) * (z₂ : K)) := by
                simp only [mul_assoc] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, y, z⟩ hxyz
    change (x : K) * (y : K) * (z : K) = 1 at hxyz
    have pow_prod : ∀ n : ℕ, (x : K) ^ n * (y : K) ^ n * (z : K) ^ n = 1 := by
      intro n
      have hcomm_xy : Commute (x : K) (y : K) := hc12 x y
      have hcomm_xz : Commute (x : K) (z : K) := hc13 x z
      have hcomm_yz : Commute (y : K) (z : K) := hc23 y z
      have hcomm_xyz : Commute ((x : K) * (y : K)) (z : K) := hcomm_xz.mul_left hcomm_yz
      rw [← hcomm_xy.mul_pow, ← hcomm_xyz.mul_pow, hxyz, one_pow]
    have hx_pow : (x : K) ^ (Nat.card H₂ * Nat.card H₃) = 1 := by
      have hp := pow_prod (Nat.card H₂ * Nat.card H₃)
      have hy0 : (y : K) ^ (Nat.card H₂ * Nat.card H₃) = 1 := by
        rw [pow_mul, ← Subgroup.coe_pow, pow_natCard_eq_one y, Subgroup.coe_one, one_pow]
      have hz0 : (z : K) ^ (Nat.card H₂ * Nat.card H₃) = 1 := by
        rw [mul_comm, pow_mul, ← Subgroup.coe_pow, pow_natCard_eq_one z, Subgroup.coe_one, one_pow]
      simpa [hy0, hz0] using hp
    have hy_pow : (y : K) ^ (Nat.card H₁ * Nat.card H₃) = 1 := by
      have hp := pow_prod (Nat.card H₁ * Nat.card H₃)
      have hx0 : (x : K) ^ (Nat.card H₁ * Nat.card H₃) = 1 := by
        rw [pow_mul, ← Subgroup.coe_pow, pow_natCard_eq_one x, Subgroup.coe_one, one_pow]
      have hz0 : (z : K) ^ (Nat.card H₁ * Nat.card H₃) = 1 := by
        rw [mul_comm, pow_mul, ← Subgroup.coe_pow, pow_natCard_eq_one z, Subgroup.coe_one, one_pow]
      simpa [hx0, hz0] using hp
    have hz_pow : (z : K) ^ (Nat.card H₁ * Nat.card H₂) = 1 := by
      have hp := pow_prod (Nat.card H₁ * Nat.card H₂)
      have hx0 : (x : K) ^ (Nat.card H₁ * Nat.card H₂) = 1 := by
        rw [pow_mul, ← Subgroup.coe_pow, pow_natCard_eq_one x, Subgroup.coe_one, one_pow]
      have hy0 : (y : K) ^ (Nat.card H₁ * Nat.card H₂) = 1 := by
        rw [mul_comm, pow_mul, ← Subgroup.coe_pow, pow_natCard_eq_one y, Subgroup.coe_one, one_pow]
      simpa [hx0, hy0] using hp
    have hx1 : x = 1 := by
      have hd1 : orderOf x ∣ Nat.card H₁ := orderOf_dvd_natCard x
      have hd2 : orderOf x ∣ Nat.card H₂ * Nat.card H₃ := by
        rw [← Subgroup.orderOf_coe x]
        exact orderOf_dvd_of_pow_eq_one hx_pow
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
        ((h₁₂.mul_right h₁₃).gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    have hy1 : y = 1 := by
      have hd1 : orderOf y ∣ Nat.card H₂ := orderOf_dvd_natCard y
      have hd2 : orderOf y ∣ Nat.card H₁ * Nat.card H₃ := by
        rw [← Subgroup.orderOf_coe y]
        exact orderOf_dvd_of_pow_eq_one hy_pow
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
        ((h₁₂.symm.mul_right h₂₃).gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    have hz1 : z = 1 := by
      have hd1 : orderOf z ∣ Nat.card H₃ := orderOf_dvd_natCard z
      have hd2 : orderOf z ∣ Nat.card H₁ * Nat.card H₂ := by
        rw [← Subgroup.orderOf_coe z]
        exact orderOf_dvd_of_pow_eq_one hz_pow
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
        ((h₁₃.symm.mul_right h₂₃.symm).gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    ext <;> simp [hx1, hy1, hz1]
  let := Fintype.ofFinite (H₁ × H₂ × H₃)
  let := Fintype.ofFinite K
  have hcard_prod : Fintype.card (H₁ × H₂ × H₃) = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_prod, Nat.card_prod, hcard, mul_assoc]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_prod⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩

end NormalProd3

/-! ## Section 3: Cyclic Group Identification with `ActorCoordinates.C A` -/

/-- Any finite cyclic group of order `A > 0` is isomorphic to `ActorCoordinates.C A`. -/
theorem mulEquiv_actorC_of_isCyclic {H : Type*} [Group H] [Finite H] {A : ℕ}
    (hA : 0 < A) (hH : Nat.card H = A) [IsCyclic H] :
    Nonempty (H ≃* ActorCoordinates.C A) := by
  have : NeZero A := ⟨Nat.ne_of_gt hA⟩
  obtain ⟨gen, hgen⟩ := ‹IsCyclic H›
  have hpow : gen ^ A = 1 := by
    rw [← hH]
    exact pow_natCard_eq_one gen
  let f : ActorCoordinates.C A →* H := ActorCoordinates.homOfRoot A H gen hpow
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨k, rfl⟩ := hgen x
    have hk : gen ^ k = gen ^ (k % (A : ℤ)).toNat := by
      have hdiv : (A : ℤ) * (k / (A : ℤ)) + k % (A : ℤ) = k := Int.mul_ediv_add_emod k A
      have hnonneg : 0 ≤ k % (A : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hA))
      calc
        gen ^ k = gen ^ ((A : ℤ) * (k / (A : ℤ)) + k % (A : ℤ)) := by rw [hdiv]
        _ = (gen ^ (A : ℤ)) ^ (k / (A : ℤ)) * gen ^ (k % (A : ℤ)) := by
              rw [zpow_add, zpow_mul]
        _ = gen ^ (k % (A : ℤ)) := by
              rw [zpow_natCast, hpow, one_zpow, one_mul]
        _ = gen ^ (k % (A : ℤ)).toNat := by
              rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
    refine ⟨Multiplicative.ofAdd (((k % (A : ℤ)).toNat : ℕ) : ZMod A), ?_⟩
    change gen ^ (((k % (A : ℤ)).toNat : ℕ) : ZMod A).val = gen ^ k
    rw [ActorCoordinates.pow_val_natCast hpow, hk]
  have : Finite (ActorCoordinates.C A) := actorC_finite A
  let := Fintype.ofFinite (ActorCoordinates.C A)
  let := Fintype.ofFinite H
  have hcard_eq : Fintype.card (ActorCoordinates.C A) = Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, actorC_card, hH]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

/-! ## Section 4: Transporting a Semidirect Product Action Along Factor Isomorphisms -/

/-- Transport a semidirect action `φ : H →* MulAut K` along `eK : K ≃* K'` and `eH : H ≃* H'`. -/
def transportAction {K K' H H' : Type*} [Group K] [Group K'] [Group H] [Group H']
    (φ : H →* MulAut K) (eK : K ≃* K') (eH : H ≃* H') : H' →* MulAut K' where
  toFun h' := (eK.symm.trans (φ (eH.symm h'))).trans eK
  map_one' := by
    ext k'
    simp
  map_mul' a b := by
    ext k'
    simp [MulEquiv.trans_apply]

/-- The induced isomorphism `K ⋊[φ] H ≃* K' ⋊[transportAction φ eK eH] H'`. -/
def semidirectTransportIso {K K' H H' : Type*} [Group K] [Group K'] [Group H] [Group H']
    (φ : H →* MulAut K) (eK : K ≃* K') (eH : H ≃* H') :
    K ⋊[φ] H ≃* K' ⋊[transportAction φ eK eH] H' :=
  SemidirectProduct.congr eK eH (by
    intro h
    ext k
    simp [transportAction, MulEquiv.trans_apply])

/-! ## Section 5: Cross-Kernel Hall Kernel Preservation & Restriction -/

section CrossKernel

variable {K K' A : Type*} [Group K] [Group K'] [Group A]

/-- Cross-kernel version of `A3.maps_kernel`: when `gcd(|K|, |A|) = 1`, every homomorphism
`K ⋊[ρ] A →* K' ⋊[ρ'] A` sends the kernel `inl.range` into `inl.range`. -/
theorem cross_maps_kernel {ρ : A →* MulAut K} {ρ' : A →* MulAut K'}
    (h : Nat.Coprime (Nat.card K) (Nat.card A))
    (f : K ⋊[ρ] A →* K' ⋊[ρ'] A) {x : K ⋊[ρ] A}
    (hx : x ∈ (inl : K →* K ⋊[ρ] A).range) :
    f x ∈ (inl : K' →* K' ⋊[ρ'] A).range := by
  obtain ⟨k, rfl⟩ := hx
  rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  let g : K →* A := rightHom.comp (f.comp inl)
  change g k = 1
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_one
  rw [← h.gcd_eq_one]
  exact Nat.dvd_gcd ((orderOf_map_dvd g k).trans (orderOf_dvd_natCard k))
    (orderOf_dvd_natCard (g k))

/-- Cross-kernel restriction of a semidirect-product isomorphism to an isomorphism
`K ≃* K'` of the normal Hall kernels. -/
theorem kernelIso_of_semidirectIso {ρ : A →* MulAut K} {ρ' : A →* MulAut K'}
    (h : Nat.Coprime (Nat.card K) (Nat.card A))
    (h' : Nat.Coprime (Nat.card K') (Nat.card A))
    (e : K ⋊[ρ] A ≃* K' ⋊[ρ'] A) :
    Nonempty (K ≃* K') := by
  have hpres : ∀ x : K ⋊[ρ] A,
      e x ∈ (inl : K' →* K' ⋊[ρ'] A).range ↔ x ∈ (inl : K →* K ⋊[ρ] A).range := by
    intro x
    constructor
    · intro hx
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
        cross_maps_kernel h' e.symm.toMonoidHom hx
    · exact cross_maps_kernel h e.toMonoidHom
  have he : ∀ k : K, ∃ k' : K', (inl : K' →* K' ⋊[ρ'] A) k' = e (inl k) :=
    fun k => (hpres (inl k)).mpr ⟨k, rfl⟩
  choose f hf using he
  have hinj : Function.Injective f := by
    intro a b eq
    apply inl_injective (φ := ρ)
    apply e.injective
    rw [← hf, ← hf, eq]
  have hsurj : Function.Surjective f := by
    intro k'
    obtain ⟨x, hx⟩ := e.surjective (inl k')
    obtain ⟨k, rfl⟩ := (hpres x).mp ⟨k', hx.symm⟩
    exact ⟨k, inl_injective (φ := ρ') ((hf k).trans hx)⟩
  have hmul : ∀ a b : K, f (a * b) = f a * f b := by
    intro a b
    apply inl_injective (φ := ρ')
    rw [hf, map_mul inl, map_mul inl, map_mul e, hf, hf]
  exact ⟨{ Equiv.ofBijective f ⟨hinj, hsurj⟩ with map_mul' := hmul }⟩

end CrossKernel

/-! ## Section 6: F5 Kernel Product Models and Arithmetic Helpers -/

/-- A triple of `P4Count.Tag` values labeling the three `p^4` Sylow factors. -/
abbrev F5TagTriple := P4Count.Tag × P4Count.Tag × P4Count.Tag

/-- The concrete product kernel `K_t = model R1 t.1 × model R2 t.2.1 × model R3 t.2.2`
using the actual `P4Count.model` types and group instances. -/
abbrev F5Kernel (R1 R2 R3 : ℕ)
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (t : F5TagTriple) : Type :=
  P4Count.model R1 t.1 × P4Count.model R2 t.2.1 × P4Count.model R3 t.2.2

theorem f5Kernel_card (R1 R2 R3 : ℕ)
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (t : F5TagTriple) :
    Nat.card (F5Kernel R1 R2 R3 t) = R1 ^ 4 * R2 ^ 4 * R3 ^ 4 := by
  rw [Nat.card_prod, Nat.card_prod, P4Count.model_card, P4Count.model_card, P4Count.model_card,
    mul_assoc]

theorem f5Kernel_finite (R1 R2 R3 : ℕ)
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (t : F5TagTriple) :
    Finite (F5Kernel R1 R2 R3 t) := by
  have h1 : 0 < R1 ^ 4 := pow_pos (Fact.out : R1.Prime).pos 4
  have h2 : 0 < R2 ^ 4 := pow_pos (Fact.out : R2.Prime).pos 4
  have h3 : 0 < R3 ^ 4 := pow_pos (Fact.out : R3.Prime).pos 4
  exact Nat.finite_of_card_ne_zero (by rw [f5Kernel_card]; positivity)

/-- Every `P4Count.model p tag` is a finite `p`-group and hence nilpotent. -/
theorem p4Model_isNilpotent (p : ℕ) [Fact p.Prime] [Fact (3 < p)] (tag : P4Count.Tag) :
    Group.IsNilpotent (P4Count.model p tag) := by
  have : Finite (P4Count.model p tag) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 (Fact.out : p.Prime).ne_zero)
  have hp : IsPGroup p (P4Count.model p tag) := IsPGroup.of_card (P4Count.model_card p tag)
  exact hp.isNilpotent

/-- Every F5 product kernel `K_t` is nilpotent (product of three finite `p`-groups). -/
theorem f5Kernel_isNilpotent (R1 R2 R3 : ℕ)
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (t : F5TagTriple) :
    Group.IsNilpotent (F5Kernel R1 R2 R3 t) := by
  have : Group.IsNilpotent (P4Count.model R1 t.1) := p4Model_isNilpotent R1 t.1
  have : Group.IsNilpotent (P4Count.model R2 t.2.1) := p4Model_isNilpotent R2 t.2.1
  have : Group.IsNilpotent (P4Count.model R3 t.2.2) := p4Model_isNilpotent R3 t.2.2
  infer_instance

private theorem sylow_card_of_three_primes {K : Type*} [Group K] [Finite K]
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hcard : Nat.card K = p ^ 4 * q ^ 4 * r ^ 4)
    (P : Sylow p K) :
    Nat.card P = p ^ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [P.card_eq_multiplicity, hcard]
  have hfac : (p ^ 4 * q ^ 4 * r ^ 4).factorization p = 4 := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 4 hq.ne_zero))
      (pow_ne_zero 4 hr.ne_zero),
      Nat.factorization_mul (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 4 hq.ne_zero)]
    simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, hq.factorization_pow,
      hr.factorization_pow, Finsupp.single_apply]
    simp [hpq.symm, hpr.symm]
  rw [hfac]

private theorem coprime_prime_pow_of_lt {A p : ℕ} (hA : 0 < A) (hp : p.Prime) (hlt : A < p) :
    Nat.Coprime (p ^ 4) A := by
  have hndvd : ¬ p ∣ A := Nat.not_dvd_of_pos_of_lt hA hlt
  exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left 4

/-- Helper: transport `GroupTable.ofGroup eq` back to `G` as a `MulEquiv`. -/
private def tcarrierOfGroupEquiv {n : ℕ} {G : Type} [Group G] (e : G ≃ Fin n) :
    TCarrier (GroupTable.ofGroup e) ≃* G where
  toEquiv := e.symm
  map_mul' a b := by
    show e.symm (e (e.symm a * e.symm b)) = e.symm a * e.symm b
    rw [Equiv.symm_apply_apply]

/-! ## Section 7: F5 Decomposition, Tag Uniqueness, and Global Equivalence -/

section F5Main

variable {A R1 R2 R3 : ℕ}

/-- Every group `G : Type` of F5 order `A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4` is isomorphic to a
semidirect product `F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A` for some tag triple `t`
and cyclic action `ρ`. -/
theorem f5_exists_model_semidirect
    (hR1 : R1.Prime) (hR2 : R2.Prime) (hR3 : R3.Prime)
    (hR1_gt3 : 3 < R1) (hR2_gt3 : 3 < R2) (hR3_gt3 : 3 < R3)
    (h1 : A < R1) (h2 : A * R1 ^ 4 < R2) (h3 : A * R1 ^ 4 * R2 ^ 4 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2])
    (G : Type) [Group G] (hcard : Nat.card G = A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4) :
    letI : Fact R1.Prime := ⟨hR1⟩
    letI : Fact (3 < R1) := ⟨hR1_gt3⟩
    letI : Fact R2.Prime := ⟨hR2⟩
    letI : Fact (3 < R2) := ⟨hR2_gt3⟩
    letI : Fact R3.Prime := ⟨hR3⟩
    letI : Fact (3 < R3) := ⟨hR3_gt3⟩
    ∃ (t : F5TagTriple) (ρ : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t)),
      Nonempty (G ≃* F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := by
  have : Fact R1.Prime := ⟨hR1⟩
  have : Fact (3 < R1) := ⟨hR1_gt3⟩
  have : Fact R2.Prime := ⟨hR2⟩
  have : Fact (3 < R2) := ⟨hR2_gt3⟩
  have : Fact R3.Prime := ⟨hR3⟩
  have : Fact (3 < R3) := ⟨hR3_gt3⟩
  have hA : 0 < A := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
  have hNpos : 0 < A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4 := by
    have := hR1.pos; have := hR2.pos; have := hR3.pos; positivity
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hNpos.ne')
  have r12 : R1 < R2 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow (by norm_num) R1) (Nat.le_mul_of_pos_left _ hA)) h2
  have r23 : R2 < R3 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow (by norm_num) R2) (Nat.le_mul_of_pos_left _ (by
      have := hR1.pos; positivity))) h3
  have r13 : R1 < R3 := r12.trans r23
  obtain ⟨K, H, hKn, hK, hH, hcyc, hc, ⟨eSD⟩, hP1n, hP2n, hP3n⟩ :=
    f5_structure hR1 hR2 hR3 hcard h1 h2 h3 hsq hcop hc1 hc2
  have : K.Normal := hKn
  have : IsCyclic H := hcyc
  -- Pick actual Sylow subgroups of K for R1, R2, R3
  obtain ⟨P1⟩ := (inferInstance : Nonempty (Sylow R1 K))
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow R2 K))
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow R3 K))
  have : (P1 : Subgroup K).Normal := hP1n P1
  have : (P2 : Subgroup K).Normal := hP2n P2
  have : (P3 : Subgroup K).Normal := hP3n P3
  have hP1c : Nat.card (P1 : Subgroup K) = R1 ^ 4 :=
    sylow_card_of_three_primes hR1 hR2 hR3 r12.ne r13.ne (by rw [hK]; ring) P1
  have hP2c : Nat.card (P2 : Subgroup K) = R2 ^ 4 :=
    sylow_card_of_three_primes hR2 hR1 hR3 r12.ne' r23.ne (by rw [hK]; ring) P2
  have hP3c : Nat.card (P3 : Subgroup K) = R3 ^ 4 :=
    sylow_card_of_three_primes hR3 hR1 hR2 r13.ne' r23.ne' (by rw [hK]; ring) P3
  have h12cop : Nat.Coprime (Nat.card (P1 : Subgroup K)) (Nat.card (P2 : Subgroup K)) := by
    rw [hP1c, hP2c]
    exact ((Nat.coprime_primes hR1 hR2).mpr r12.ne).pow 4 4
  have h13cop : Nat.Coprime (Nat.card (P1 : Subgroup K)) (Nat.card (P3 : Subgroup K)) := by
    rw [hP1c, hP3c]
    exact ((Nat.coprime_primes hR1 hR3).mpr r13.ne).pow 4 4
  have h23cop : Nat.Coprime (Nat.card (P2 : Subgroup K)) (Nat.card (P3 : Subgroup K)) := by
    rw [hP2c, hP3c]
    exact ((Nat.coprime_primes hR2 hR3).mpr r23.ne).pow 4 4
  obtain ⟨eKprod⟩ := mulEquiv_prod3_of_normal h12cop h13cop h23cop (by
    rw [hK, hP1c, hP2c, hP3c]; ring)
  -- Classify each Sylow factor using P4Count.model_complete
  obtain ⟨t1, ⟨e1⟩⟩ := P4Count.model_complete R1 (P1 : Subgroup K) hP1c
  obtain ⟨t2, ⟨e2⟩⟩ := P4Count.model_complete R2 (P2 : Subgroup K) hP2c
  obtain ⟨t3, ⟨e3⟩⟩ := P4Count.model_complete R3 (P3 : Subgroup K) hP3c
  let t : F5TagTriple := (t1, t2, t3)
  let eK : K ≃* F5Kernel R1 R2 R3 t :=
    eKprod.trans (KernelProductAut.prod3Congr e1 e2 e3)
  -- Identify cyclic H with ActorCoordinates.C A
  obtain ⟨eH⟩ := mulEquiv_actorC_of_isCyclic hA hH
  -- Transport the semidirect product action
  let φ : H →* MulAut K :=
    (K.normalizerMonoidHom).comp (inclusion (K.normalizer_eq_top ▸ le_top))
  let ρ : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t) :=
    transportAction φ eK eH
  let eFinal : G ≃* F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A :=
    eSD.symm.trans (semidirectTransportIso φ eK eH)
  exact ⟨t, ρ, ⟨eFinal⟩⟩

/-- Cross-tag isomorphism rigidity: if two F5 semidirect products over `F5Kernel R1 R2 R3 t`
and `F5Kernel R1 R2 R3 t'` are isomorphic, then `t = t'`. -/
theorem f5_tag_eq_of_semidirectIso
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (hA : 0 < A) (h1 : A < R1) (h12 : R1 < R2) (h23 : R2 < R3)
    {t t' : F5TagTriple}
    {ρ : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t)}
    {ρ' : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t')}
    (e : F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A ≃*
         F5Kernel R1 R2 R3 t' ⋊[ρ'] ActorCoordinates.C A) :
    t = t' := by
  have : NeZero A := ⟨hA.ne'⟩
  have : Finite (F5Kernel R1 R2 R3 t) := f5Kernel_finite R1 R2 R3 t
  have : Finite (F5Kernel R1 R2 R3 t') := f5Kernel_finite R1 R2 R3 t'
  have hR1 : R1.Prime := Fact.out
  have hR2 : R2.Prime := Fact.out
  have hR3 : R3.Prime := Fact.out
  have h13 : R1 < R3 := h12.trans h23
  have hcopK : Nat.Coprime (Nat.card (F5Kernel R1 R2 R3 t)) (Nat.card (ActorCoordinates.C A)) := by
    rw [f5Kernel_card, actorC_card]
    exact ((coprime_prime_pow_of_lt hA hR1 h1).mul_left
      (coprime_prime_pow_of_lt hA hR2 (h1.trans h12))).mul_left
      (coprime_prime_pow_of_lt hA hR3 (h1.trans h13))
  have hcopK' : Nat.Coprime (Nat.card (F5Kernel R1 R2 R3 t')) (Nat.card (ActorCoordinates.C A)) := by
    rw [f5Kernel_card, actorC_card]
    exact ((coprime_prime_pow_of_lt hA hR1 h1).mul_left
      (coprime_prime_pow_of_lt hA hR2 (h1.trans h12))).mul_left
      (coprime_prime_pow_of_lt hA hR3 (h1.trans h13))
  obtain ⟨u⟩ := kernelIso_of_semidirectIso hcopK hcopK' e
  have hc1 : Nat.card (P4Count.model R1 t.1) = Nat.card (P4Count.model R1 t'.1) := by
    rw [P4Count.model_card, P4Count.model_card]
  have hc2 : Nat.card (P4Count.model R2 t.2.1) = Nat.card (P4Count.model R2 t'.2.1) := by
    rw [P4Count.model_card, P4Count.model_card]
  have hc3 : Nat.card (P4Count.model R3 t.2.2) = Nat.card (P4Count.model R3 t'.2.2) := by
    rw [P4Count.model_card, P4Count.model_card]
  have hcop12 : Nat.Coprime (Nat.card (P4Count.model R1 t.1)) (Nat.card (P4Count.model R2 t.2.1)) := by
    rw [P4Count.model_card, P4Count.model_card]
    exact ((Nat.coprime_primes hR1 hR2).mpr h12.ne).pow 4 4
  have hcop13 : Nat.Coprime (Nat.card (P4Count.model R1 t.1)) (Nat.card (P4Count.model R3 t.2.2)) := by
    rw [P4Count.model_card, P4Count.model_card]
    exact ((Nat.coprime_primes hR1 hR3).mpr h13.ne).pow 4 4
  have hcop23 : Nat.Coprime (Nat.card (P4Count.model R2 t.2.1)) (Nat.card (P4Count.model R3 t.2.2)) := by
    rw [P4Count.model_card, P4Count.model_card]
    exact ((Nat.coprime_primes hR2 hR3).mpr h23.ne).pow 4 4
  have : Finite (P4Count.model R1 t.1) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR1.ne_zero)
  have : Finite (P4Count.model R2 t.2.1) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR2.ne_zero)
  have : Finite (P4Count.model R3 t.2.2) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR3.ne_zero)
  have : Finite (P4Count.model R1 t'.1) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR1.ne_zero)
  have : Finite (P4Count.model R2 t'.2.1) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR2.ne_zero)
  have : Finite (P4Count.model R3 t'.2.2) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR3.ne_zero)
  let trip := KernelProductAut.prod3MulEquivEquiv hc1 hc2 hc3 hcop12 hcop13 hcop23 u
  have ht1 : t.1 = t'.1 := P4Count.model_distinct R1 t.1 t'.1 trip.1
  have ht2 : t.2.1 = t'.2.1 := P4Count.model_distinct R2 t.2.1 t'.2.1 trip.2.1
  have ht3 : t.2.2 = t'.2.2 := P4Count.model_distinct R3 t.2.2 t'.2.2 trip.2.2
  rcases t with ⟨a1, a2, a3⟩
  rcases t' with ⟨b1, b2, b3⟩
  simp only at ht1 ht2 ht3
  subst ht1; subst ht2; subst ht3
  rfl

/-- Shared-`β` orbit characterization on `F5Kernel R1 R2 R3 t`: two actions are in the same
`ActionOrbitSetoid` class iff there exists a single shared `β : MulAut (C A)` and three
factor automorphisms `α₁, α₂, α₃` satisfying `A3.Compatible` on all three factors. -/
theorem actionOrbitRel_f5Kernel_iff_shared_beta
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (h12 : R1 < R2) (h23 : R2 < R3)
    (t : F5TagTriple)
    (ρ ρ' : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t)) :
    let hR1 : R1.Prime := Fact.out
    let hR2 : R2.Prime := Fact.out
    let hR3 : R3.Prime := Fact.out
    let hcop12 : Nat.Coprime (Nat.card (P4Count.model R1 t.1)) (Nat.card (P4Count.model R2 t.2.1)) := by
      rw [P4Count.model_card, P4Count.model_card]
      exact ((Nat.coprime_primes hR1 hR2).mpr h12.ne).pow 4 4
    let hcop13 : Nat.Coprime (Nat.card (P4Count.model R1 t.1)) (Nat.card (P4Count.model R3 t.2.2)) := by
      rw [P4Count.model_card, P4Count.model_card]
      exact ((Nat.coprime_primes hR1 hR3).mpr (h12.trans h23).ne).pow 4 4
    let hcop23 : Nat.Coprime (Nat.card (P4Count.model R2 t.2.1)) (Nat.card (P4Count.model R3 t.2.2)) := by
      rw [P4Count.model_card, P4Count.model_card]
      exact ((Nat.coprime_primes hR2 hR3).mpr h23.ne).pow 4 4
    have : Finite (P4Count.model R1 t.1) :=
      Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR1.ne_zero)
    have : Finite (P4Count.model R2 t.2.1) :=
      Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR2.ne_zero)
    have : Finite (P4Count.model R3 t.2.2) :=
      Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR3.ne_zero)
    ActionOrbitRel ρ ρ' ↔
      ∃ (β : MulAut (ActorCoordinates.C A))
        (α₁ : MulAut (P4Count.model R1 t.1))
        (α₂ : MulAut (P4Count.model R2 t.2.1))
        (α₃ : MulAut (P4Count.model R3 t.2.2)),
        A3.Compatible (KernelProductAut.actionFactor1 hcop12 hcop13 hcop23 ρ)
          (KernelProductAut.actionFactor1 hcop12 hcop13 hcop23 ρ') α₁ β ∧
        A3.Compatible (KernelProductAut.actionFactor2 hcop12 hcop13 hcop23 ρ)
          (KernelProductAut.actionFactor2 hcop12 hcop13 hcop23 ρ') α₂ β ∧
        A3.Compatible (KernelProductAut.actionFactor3 hcop12 hcop13 hcop23 ρ)
          (KernelProductAut.actionFactor3 hcop12 hcop13 hcop23 ρ') α₃ β := by
  intro hR1 hR2 hR3 hcop12 hcop13 hcop23
  have : Finite (P4Count.model R1 t.1) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR1.ne_zero)
  have : Finite (P4Count.model R2 t.2.1) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR2.ne_zero)
  have : Finite (P4Count.model R3 t.2.2) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR3.ne_zero)
  exact KernelProductAut.exists_compatible_prod3_iff hcop12 hcop13 hcop23 ρ ρ'

/-- **Main Theorem (W1599-17 G17):**
Exact equivalence between the original `Kourovka1599.GroupClasses (A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4)`
and the dependent sum over `t : P4Count.Tag × P4Count.Tag × P4Count.Tag` of cyclic-actor
action orbits on `F5Kernel R1 R2 R3 t`. -/
def f5_groupClasses_equiv
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (h1 : A < R1) (h2 : A * R1 ^ 4 < R2) (h3 : A * R1 ^ 4 * R2 ^ 4 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2]) :
    GroupClasses (A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4) ≃
      (Σ t : F5TagTriple,
        Quotient (ActionOrbitSetoid (F5Kernel R1 R2 R3 t) (ActorCoordinates.C A))) := by
  classical
  have hR1 : R1.Prime := Fact.out
  have hR2 : R2.Prime := Fact.out
  have hR3 : R3.Prime := Fact.out
  have hR1_gt3 : 3 < R1 := Fact.out
  have hR2_gt3 : 3 < R2 := Fact.out
  have hR3_gt3 : 3 < R3 := Fact.out
  have hA : 0 < A := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
  haveI : NeZero A := ⟨hA.ne'⟩
  haveI : Finite (ActorCoordinates.C A) := actorC_finite A
  have r12 : R1 < R2 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow (by norm_num) R1) (Nat.le_mul_of_pos_left _ hA)) h2
  have r23 : R2 < R3 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow (by norm_num) R2) (Nat.le_mul_of_pos_left _ (by
      have := hR1.pos; positivity))) h3
  have r13 : R1 < R3 := r12.trans r23
  let N := A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4
  -- Cardinality of any F5 semidirect product model equals N
  have hsd_card : ∀ (t : F5TagTriple) (ρ : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t)),
      Nat.card (F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) = N := by
    intro t ρ
    rw [SemidirectProduct.card, f5Kernel_card, actorC_card]
    dsimp [N]
    ring
  have hsd_fin : ∀ (t : F5TagTriple) (ρ : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t)),
      Finite (F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := by
    intro t ρ
    have hNpos : 0 < N := by
      dsimp [N]; have := hR1.pos; have := hR2.pos; have := hR3.pos; positivity
    exact Nat.finite_of_card_ne_zero (by rw [hsd_card t ρ]; exact hNpos.ne')
  -- Build the concrete GroupTable N from a representative (t, ρ)
  let mkTable (t : F5TagTriple) (ρ : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t)) :
      GroupTable N :=
    have : Finite (F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := hsd_fin t ρ
    let eq : (F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) ≃ Fin N :=
      (Finite.equivFin _).trans (finCongr (hsd_card t ρ))
    GroupTable.ofGroup eq
  have hmkEquiv : ∀ (t : F5TagTriple) (ρ : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t)),
      Nonempty (TCarrier (mkTable t ρ) ≃* F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := by
    intro t ρ
    have : Finite (F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := hsd_fin t ρ
    let eq : (F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) ≃ Fin N :=
      (Finite.equivFin _).trans (finCongr (hsd_card t ρ))
    exact ⟨tcarrierOfGroupEquiv eq⟩
  -- Backward map from OrbitSpace to GroupClasses N
  let toGC :
      (Σ t : F5TagTriple,
        Quotient (ActionOrbitSetoid (F5Kernel R1 R2 R3 t) (ActorCoordinates.C A))) →
      GroupClasses N :=
    fun ⟨t, q⟩ =>
      Quotient.liftOn q (fun ρ => Quotient.mk (tableSetoid N) (mkTable t ρ)) (by
        intro ρ ρ' hrel
        rcases hrel with ⟨α, β, hcompat⟩
        obtain ⟨e₁⟩ := hmkEquiv t ρ
        obtain ⟨e₂⟩ := hmkEquiv t ρ'
        exact Quotient.sound (tableIso_of_mulEquiv
          ((e₁.trans (A3.semidirectIso α β hcompat)).trans e₂.symm)))
  have hbij : Function.Bijective toGC := by
    constructor
    · -- Injectivity
      rintro ⟨t, q⟩ ⟨t', q'⟩ heq
      induction q using Quotient.inductionOn
      induction q' using Quotient.inductionOn
      rename_i ρ ρ'
      have hiso : (mkTable t ρ).IsIso (mkTable t' ρ') := Quotient.exact heq
      rcases hiso with ⟨eTab, heTab⟩
      obtain ⟨e₁⟩ := hmkEquiv t ρ
      obtain ⟨e₂⟩ := hmkEquiv t' ρ'
      let eSD : F5Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A ≃*
                F5Kernel R1 R2 R3 t' ⋊[ρ'] ActorCoordinates.C A :=
        (e₁.symm.trans (mulEquiv_of_tableIso eTab heTab)).trans e₂
      have ht : t = t' := f5_tag_eq_of_semidirectIso hA h1 r12 r23 eSD
      subst ht
      have : Finite (F5Kernel R1 R2 R3 t) := f5Kernel_finite R1 R2 R3 t
      have : Group.IsNilpotent (F5Kernel R1 R2 R3 t) := f5Kernel_isNilpotent R1 R2 R3 t
      have hcopK : Nat.Coprime (Nat.card (F5Kernel R1 R2 R3 t))
          (Nat.card (ActorCoordinates.C A)) := by
        rw [f5Kernel_card, actorC_card]
        exact ((coprime_prime_pow_of_lt hA hR1 h1).mul_left
          (coprime_prime_pow_of_lt hA hR2 (h1.trans r12))).mul_left
          (coprime_prime_pow_of_lt hA hR3 (h1.trans r13))
      have hrel : ActionOrbitRel ρ ρ' :=
        (iso_iff_orbit_nilpotent hcopK ρ ρ').mp ⟨eSD⟩
      exact congrArg (Sigma.mk t) (Quotient.sound hrel)
    · -- Surjectivity
      intro x
      induction x using Quotient.inductionOn
      rename_i T
      obtain ⟨t, ρ, ⟨eG⟩⟩ :=
        f5_exists_model_semidirect hR1 hR2 hR3 hR1_gt3 hR2_gt3 hR3_gt3
          h1 h2 h3 hsq hcop hc1 hc2 (TCarrier T) (Nat.card_fin N)
      refine ⟨⟨t, Quotient.mk (ActionOrbitSetoid (F5Kernel R1 R2 R3 t) (ActorCoordinates.C A)) ρ⟩,
        ?_⟩
      obtain ⟨e₁⟩ := hmkEquiv t ρ
      exact Quotient.sound (tableIso_of_mulEquiv (e₁.trans eG.symm))
  exact (Equiv.ofBijective toGC hbij).symm

/-- Exact `gnu` cardinality identity following immediately from `f5_groupClasses_equiv`. -/
theorem f5_gnu_eq_card_sigma
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (h1 : A < R1) (h2 : A * R1 ^ 4 < R2) (h3 : A * R1 ^ 4 * R2 ^ 4 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2]) :
    gnu (A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4) =
      Nat.card (Σ t : F5TagTriple,
        Quotient (ActionOrbitSetoid (F5Kernel R1 R2 R3 t) (ActorCoordinates.C A))) := by
  unfold gnu
  exact Nat.card_congr (f5_groupClasses_equiv h1 h2 h3 hsq hcop hc1 hc2)

/-- Exact `gnu` sum identity over the finite set of `15^3` tag triples. -/
theorem f5_gnu_eq_sum
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (h1 : A < R1) (h2 : A * R1 ^ 4 < R2) (h3 : A * R1 ^ 4 * R2 ^ 4 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2]) :
    letI : Fintype P4Count.Tag := Fintype.ofEquiv (Fin 15) P4Count.tagEquiv.symm
    gnu (A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4) =
      ∑ t : F5TagTriple,
        Nat.card (Quotient (ActionOrbitSetoid (F5Kernel R1 R2 R3 t) (ActorCoordinates.C A))) := by
  let : Fintype P4Count.Tag := Fintype.ofEquiv (Fin 15) P4Count.tagEquiv.symm
  have hA : 0 < A := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
  have : NeZero A := ⟨hA.ne'⟩
  have hCfin : Finite (ActorCoordinates.C A) := actorC_finite A
  have hQfin : ∀ t : F5TagTriple,
      Finite (Quotient (ActionOrbitSetoid (F5Kernel R1 R2 R3 t) (ActorCoordinates.C A))) := by
    intro t
    have hKfin : Finite (F5Kernel R1 R2 R3 t) := f5Kernel_finite R1 R2 R3 t
    have hAutFin : Finite (MulAut (F5Kernel R1 R2 R3 t)) :=
      Finite.of_injective (fun f : MulAut (F5Kernel R1 R2 R3 t) => (f : _ → _))
        DFunLike.coe_injective
    have hHomFin : Finite (ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t)) :=
      Finite.of_injective (fun f : ActorCoordinates.C A →* MulAut (F5Kernel R1 R2 R3 t) =>
        (f : _ → _)) DFunLike.coe_injective
    exact Quotient.finite _
  rw [f5_gnu_eq_card_sigma h1 h2 h3 hsq hcop hc1 hc2]
  have : ∀ t : F5TagTriple,
      Fintype (Quotient (ActionOrbitSetoid (F5Kernel R1 R2 R3 t) (ActorCoordinates.C A))) :=
    fun t => Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

end F5Main

end Kourovka1599.F5GroupOrbit
