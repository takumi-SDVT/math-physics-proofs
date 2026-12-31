import Kourovka.A5.CentralPower
import Kourovka.A5.CentralModels
import Kourovka.A5.CentralDistinct

/-!
# G4 / Branch I: Classification of Cyclic-Center Groups of Order `p^4`

For an arbitrary finite group `G` satisfying `CentralPower.BranchIContext G p`
(`p` prime, `p > 3`, `|G| = p^4`, `|center G| = p^2`, noncommutative) and
`IsCyclic (center G)`, this module proves that `G` is isomorphic to
`CentralModels.IModel p .C0` (when `qMul ctx = 1`) or `CentralModels.IModel p .C1`
(when `qMul ctx ≠ 1`), and that the two cases are mutually exclusive.

Both cases construct an explicit faithful central homomorphism
`Multiplicative (ZMod (p^2)) →* G` and a normalized pair `(a', b')` in `G`, then
apply `CentralModels.Row.recognizeTuple`.
-/

namespace Kourovka.A5.CentralCyclicClass

open Subgroup QuotientGroup Multiplicative
open Kourovka1599.A5.CentralPower
open Kourovka.A5.CentralModels
open scoped commutatorElement

section FaithfulCentralMap

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

private lemma p_sq_pos : 0 < p ^ 2 := pow_pos hp.out.pos 2

private lemma one_lt_p_sq : 1 < p ^ 2 := by
  have h1 : 1 < p := hp.out.one_lt
  nlinarith

private lemma p_lt_p_sq : p < p ^ 2 := by
  have h1 : 1 < p := hp.out.one_lt
  nlinarith

/-- Faithful central homomorphism `Multiplicative (ZMod (p^2)) →* G` sending `ofAdd 1` to `z`,
given `z ∈ center G` of exact order `p^2`. -/
def centralCyclicMap (z : G) (hord : orderOf z = p ^ 2) :
    Multiplicative (ZMod (p ^ 2)) →* G where
  toFun t := z ^ (Multiplicative.toAdd t).val
  map_one' := by
    change z ^ (0 : ZMod (p ^ 2)).val = 1
    simp
  map_mul' s t := by
    have : NeZero (p ^ 2) := ⟨(p_sq_pos (p := p)).ne'⟩
    change z ^ (Multiplicative.toAdd s + Multiplicative.toAdd t).val =
      z ^ (Multiplicative.toAdd s).val * z ^ (Multiplicative.toAdd t).val
    rw [ZMod.val_add, ← pow_add]
    have hmod := pow_mod_orderOf z ((Multiplicative.toAdd s).val + (Multiplicative.toAdd t).val)
    rwa [hord] at hmod

lemma centralCyclicMap_mem_center {z : G} (hz : z ∈ center G) (hord : orderOf z = p ^ 2)
    (t : Multiplicative (ZMod (p ^ 2))) :
    centralCyclicMap z hord t ∈ center G :=
  Subgroup.pow_mem _ hz _

lemma centralCyclicMap_injective {z : G} (hord : orderOf z = p ^ 2) :
    Function.Injective (centralCyclicMap z hord) := by
  have : NeZero (p ^ 2) := ⟨(p_sq_pos (p := p)).ne'⟩
  rw [injective_iff_map_eq_one]
  intro t ht
  change z ^ (Multiplicative.toAdd t).val = 1 at ht
  have hdvd : p ^ 2 ∣ (Multiplicative.toAdd t).val := by
    have h := orderOf_dvd_of_pow_eq_one ht
    rwa [hord] at h
  have hlt : (Multiplicative.toAdd t).val < p ^ 2 := ZMod.val_lt _
  have hval : (Multiplicative.toAdd t).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  have hzero : Multiplicative.toAdd t = 0 := by
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd t), hval, Nat.cast_zero]
  exact Multiplicative.toAdd.injective hzero

@[simp]
lemma centralCyclicMap_ofAdd_zero {z : G} (hord : orderOf z = p ^ 2) :
    centralCyclicMap z hord (ofAdd (0 : ZMod (p ^ 2))) = 1 := by
  change z ^ (0 : ZMod (p ^ 2)).val = 1
  simp

@[simp]
lemma centralCyclicMap_ofAdd_one {z : G} (hord : orderOf z = p ^ 2) :
    centralCyclicMap z hord (ofAdd (1 : ZMod (p ^ 2))) = z := by
  have : NeZero (p ^ 2) := ⟨(p_sq_pos (p := p)).ne'⟩
  change z ^ (1 : ZMod (p ^ 2)).val = z
  have hval : (1 : ZMod (p ^ 2)).val = 1 := by
    have : Fact (1 < p ^ 2) := ⟨one_lt_p_sq (p := p)⟩
    exact ZMod.val_one (p ^ 2)
  rw [hval, pow_one]

@[simp]
lemma centralCyclicMap_ofAdd_p {z : G} (hord : orderOf z = p ^ 2) :
    centralCyclicMap z hord (ofAdd (p : ZMod (p ^ 2))) = z ^ p := by
  change z ^ ((p : ℕ) : ZMod (p ^ 2)).val = z ^ p
  rw [ZMod.val_natCast_of_lt (p_lt_p_sq (p := p))]

end FaithfulCentralMap

section CyclicCenterLemmas

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

omit [Finite G] hp in
private lemma orderOf_gen_eq_p_sq (hZ : Nat.card (center G) = p ^ 2)
    {z₀ : center G} (hz₀ : ∀ w : center G, w ∈ Subgroup.zpowers z₀) :
    orderOf z₀ = p ^ 2 := by
  have htop : Subgroup.zpowers z₀ = ⊤ := by
    ext w
    simp [hz₀ w]
  calc
    orderOf z₀ = Nat.card (Subgroup.zpowers z₀) := (Nat.card_zpowers z₀).symm
    _ = Nat.card (⊤ : Subgroup (center G)) := by rw [htop]
    _ = Nat.card (center G) := Nat.card_congr Subgroup.topEquiv.toEquiv
    _ = p ^ 2 := hZ

private lemma exists_nat_pow_eq_of_orderOf {H : Type*} [Group H] {g x : H}
    (hord : 0 < orderOf g) (hx : x ∈ Subgroup.zpowers g) :
    ∃ k : ℕ, k < orderOf g ∧ g ^ k = x := by
  obtain ⟨n, rfl⟩ := hx
  have hpos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr hord
  let k : ℕ := (n % (orderOf g : ℤ)).toNat
  have hk_lt : k < orderOf g := by
    have hlt := Int.emod_lt_of_pos n hpos
    have hnn := Int.emod_nonneg n (ne_of_gt hpos)
    omega
  refine ⟨k, hk_lt, ?_⟩
  have hk_cast : (k : ℤ) = n % (orderOf g : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n (ne_of_gt hpos))
  change g ^ k = g ^ n
  rw [← zpow_natCast, hk_cast]
  have hdiv : n = (orderOf g : ℤ) * (n / orderOf g) + n % orderOf g :=
    (Int.mul_ediv_add_emod n (orderOf g)).symm
  conv_rhs => rw [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

omit hp in
/-- If `z ∈ center G` has `orderOf z = p^2` and `|center G| = p^2`, then `z` generates `center G`. -/
lemma zpowers_eq_top_of_orderOf_eq_p_sq (hZ : Nat.card (center G) = p ^ 2)
    (z : center G) (hord : orderOf z = p ^ 2) :
    Subgroup.zpowers z = ⊤ := by
  have hcard : Nat.card (Subgroup.zpowers z) = Nat.card (center G) := by
    rw [Nat.card_zpowers, hord, hZ]
  exact Subgroup.eq_top_of_card_eq (Subgroup.zpowers z) hcard

/-- Any element `c ∈ center G` of exact order `p` is the `p`-th power of a generator `z` of
`center G` (with `orderOf (z : G) = p^2`). -/
lemma exists_center_gen_pow_p_eq (hZ : Nat.card (center G) = p ^ 2)
    (hcyc : IsCyclic (center G)) {c : G} (hc : c ∈ center G) (hord_c : orderOf c = p) :
    ∃ z : center G, orderOf (z : G) = p ^ 2 ∧ (z : G) ^ p = c := by
  obtain ⟨z₀, hz₀⟩ := hcyc
  have hord₀ : orderOf z₀ = p ^ 2 := orderOf_gen_eq_p_sq hZ hz₀
  obtain ⟨k, hk_lt, hk_eq⟩ :=
    exists_nat_pow_eq_of_orderOf (by rw [hord₀]; exact p_sq_pos (p := p)) (hz₀ ⟨c, hc⟩)
  rw [hord₀] at hk_lt
  have hcp : (⟨c, hc⟩ : center G) ^ p = 1 := by
    ext
    change c ^ p = 1
    rw [← hord_c]
    exact pow_orderOf_eq_one c
  have hkp : z₀ ^ (k * p) = 1 := by
    rw [pow_mul, hk_eq, hcp]
  have hdvd : p ^ 2 ∣ k * p := by
    rw [← hord₀]
    exact orderOf_dvd_of_pow_eq_one hkp
  have hp_dvd_k : p ∣ k := by
    rw [sq] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_right hp.out.pos hdvd
  obtain ⟨m, rfl⟩ := hp_dvd_k
  have hm_lt : m < p := by
    rw [sq] at hk_lt
    exact Nat.lt_of_mul_lt_mul_left hk_lt
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero, pow_zero] at hk_eq
    have hc1 : c = 1 := (congrArg Subtype.val hk_eq).symm
    rw [hc1, orderOf_one] at hord_c
    exact hp.out.ne_one hord_c.symm
  have hcop_mp : Nat.Coprime m p := by
    exact (hp.out.coprime_iff_not_dvd.mpr fun h =>
      hm_ne_zero (Nat.eq_zero_of_dvd_of_lt h hm_lt)).symm
  have hcop : Nat.Coprime (p ^ 2) m := (hcop_mp.pow_right 2).symm
  refine ⟨z₀ ^ m, ?_, ?_⟩
  · rw [Subgroup.orderOf_coe, orderOf_pow, hord₀, hcop.gcd_eq_one, Nat.div_one]
  · have hpow : (z₀ ^ m) ^ p = ⟨c, hc⟩ := by
      rw [← pow_mul, mul_comm, hk_eq]
    exact congrArg Subtype.val hpow

/-- In a cyclic center of order `p^2`, any element outside `pZ G p` has exact order `p^2`. -/
lemma orderOf_eq_p_sq_of_not_mem_pZ (hZ : Nat.card (center G) = p ^ 2)
    (hcyc : IsCyclic (center G)) {z : center G} (hz : z ∉ pZ G p) :
    orderOf (z : G) = p ^ 2 := by
  obtain ⟨z₀, hz₀⟩ := hcyc
  have hord₀ : orderOf z₀ = p ^ 2 := orderOf_gen_eq_p_sq hZ hz₀
  obtain ⟨k, _, hk_eq⟩ :=
    exists_nat_pow_eq_of_orderOf (by rw [hord₀]; exact p_sq_pos (p := p)) (hz₀ z)
  have hndvd : ¬ p ∣ k := by
    rintro ⟨m, rfl⟩
    apply hz
    refine ⟨z₀ ^ m, ?_⟩
    change (z₀ ^ m) ^ p = z
    rw [← pow_mul, mul_comm, hk_eq]
  have hcop_kp : Nat.Coprime p k := hp.out.coprime_iff_not_dvd.mpr hndvd
  have hcop : Nat.Coprime (p ^ 2) k := hcop_kp.pow_left 2
  rw [Subgroup.orderOf_coe, ← hk_eq, orderOf_pow, hord₀, hcop.gcd_eq_one, Nat.div_one]

/-- In a cyclic center of order `p^2`, the subgroup `pZ G p` of `p`-th powers has cardinality `p`. -/
lemma card_pZ_eq_p (hZ : Nat.card (center G) = p ^ 2) (hcyc : IsCyclic (center G)) :
    Nat.card (pZ G p) = p := by
  obtain ⟨z₀, hz₀⟩ := hcyc
  have hord₀ : orderOf z₀ = p ^ 2 := orderOf_gen_eq_p_sq hZ hz₀
  have hpZ_eq : pZ G p = Subgroup.zpowers (z₀ ^ p) := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨n, rfl⟩ := hz₀ u
      refine ⟨n, ?_⟩
      change (z₀ ^ p) ^ n = (z₀ ^ n) ^ p
      rw [← zpow_natCast z₀ p, ← zpow_mul, ← zpow_natCast (z₀ ^ n) p, ← zpow_mul, mul_comm]
    · rintro ⟨n, rfl⟩
      refine ⟨z₀ ^ n, ?_⟩
      change (z₀ ^ n) ^ p = (z₀ ^ p) ^ n
      rw [← zpow_natCast (z₀ ^ n) p, ← zpow_mul, ← zpow_natCast z₀ p, ← zpow_mul, mul_comm]
  rw [hpZ_eq, Nat.card_zpowers, orderOf_pow, hord₀]
  have hgcd : Nat.gcd (p ^ 2) p = p := by
    rw [sq]
    exact Nat.gcd_eq_right (dvd_mul_left p p)
  rw [hgcd, sq, Nat.mul_div_cancel _ hp.out.pos]

/-- In a cyclic center of order `p^2`, the quotient `center G ⧸ pZ G p` has cardinality `p`. -/
lemma card_center_mod_pZ_eq_p (hZ : Nat.card (center G) = p ^ 2) (hcyc : IsCyclic (center G)) :
    Nat.card (center G ⧸ pZ G p) = p := by
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (pZ G p)
  rw [hZ, card_pZ_eq_p hZ hcyc, sq] at hmul
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos hmul.symm

/-- Given a generator `z : center G` with `orderOf (z : G) = p^2` and `c ∈ center G` of order `p`,
there exists `0 < m < p` such that `((z : G) ^ p) ^ m = c`. -/
lemma exists_pow_p_pow_eq_of_orderOf_eq_p (hZ : Nat.card (center G) = p ^ 2)
    (z : center G) (hord_z : orderOf (z : G) = p ^ 2)
    {c : G} (hc : c ∈ center G) (hord_c : orderOf c = p) :
    ∃ m : ℕ, 0 < m ∧ m < p ∧ ((z : G) ^ p) ^ m = c := by
  have hord_z' : orderOf z = p ^ 2 := by
    rwa [← Subgroup.orderOf_coe]
  have htop : Subgroup.zpowers z = ⊤ := zpowers_eq_top_of_orderOf_eq_p_sq hZ z hord_z'
  have hmem : (⟨c, hc⟩ : center G) ∈ Subgroup.zpowers z := by
    rw [htop]
    trivial
  obtain ⟨k, hk_lt, hk_eq⟩ :=
    exists_nat_pow_eq_of_orderOf (by rw [hord_z']; exact p_sq_pos (p := p)) hmem
  rw [hord_z'] at hk_lt
  have hcp : (⟨c, hc⟩ : center G) ^ p = 1 := by
    ext
    change c ^ p = 1
    rw [← hord_c]
    exact pow_orderOf_eq_one c
  have hkp : z ^ (k * p) = 1 := by
    rw [pow_mul, hk_eq, hcp]
  have hdvd : p ^ 2 ∣ k * p := by
    rw [← hord_z']
    exact orderOf_dvd_of_pow_eq_one hkp
  have hp_dvd_k : p ∣ k := by
    rw [sq] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_right hp.out.pos hdvd
  obtain ⟨m, rfl⟩ := hp_dvd_k
  have hm_lt : m < p := by
    rw [sq] at hk_lt
    exact Nat.lt_of_mul_lt_mul_left hk_lt
  have hm_pos : 0 < m := by
    by_contra hle
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hle
    rw [hm0, mul_zero, pow_zero] at hk_eq
    have hc1 : c = 1 := (congrArg Subtype.val hk_eq).symm
    rw [hc1, orderOf_one] at hord_c
    exact hp.out.ne_one hord_c.symm
  refine ⟨m, hm_pos, hm_lt, ?_⟩
  have hpow : (z ^ p) ^ m = ⟨c, hc⟩ := by
    rw [← pow_mul, hk_eq]
  exact congrArg Subtype.val hpow

end CyclicCenterLemmas

section Classification

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- Case `q = 0`: construct a faithful central map `F` and normalized generators `(a', b')`
satisfying the `Row.recognizeTuple` equations for `CentralModels.cyclic p 0` (`.C0`). -/
theorem exists_normalized_tuple_C0 (ctx : BranchIContext G p) (hcyc : IsCyclic (center G))
    (hq : qMul ctx = 1) :
    ∃ (F : Multiplicative (ZMod (p ^ 2)) →* G) (a' b' : G),
      (∀ t, F t ∈ center G) ∧
      a' ^ p = F (ofAdd (cyclic p 0).A) ∧
      b' ^ p = F (ofAdd (cyclic p 0).B) ∧
      a' * b' * a'⁻¹ * b'⁻¹ = F (ofAdd (cyclic p 0).c) ∧
      Function.Injective F := by
  obtain ⟨L⟩ := exists_basisLift ctx
  have ha_mem : powPHom ctx L.a ∈ pZ G p := by
    have h1 : qMul ctx (QuotientGroup.mk L.a) = 1 := by rw [hq]; rfl
    exact (QuotientGroup.eq_one_iff (powPHom ctx L.a)).mp h1
  have hb_mem : powPHom ctx L.b ∈ pZ G p := by
    have h1 : qMul ctx (QuotientGroup.mk L.b) = 1 := by rw [hq]; rfl
    exact (QuotientGroup.eq_one_iff (powPHom ctx L.b)).mp h1
  obtain ⟨z₁, hz₁⟩ := ha_mem
  obtain ⟨z₂, hz₂⟩ := hb_mem
  let a' : G := L.a * (z₁ : G)⁻¹
  let b' : G := L.b * (z₂ : G)⁻¹
  have ha'_pow : a' ^ p = 1 := by
    dsimp only [a']
    rw [mul_pow_p ctx, inv_pow]
    have hz₁' : (z₁ : G) ^ p = L.a ^ p := congrArg Subtype.val hz₁
    rw [hz₁', mul_inv_cancel]
  have hb'_pow : b' ^ p = 1 := by
    dsimp only [b']
    rw [mul_pow_p ctx, inv_pow]
    have hz₂' : (z₂ : G) ^ p = L.b ^ p := congrArg Subtype.val hz₂
    rw [hz₂', mul_inv_cancel]
  have hcomm : ⁅a', b'⁆ = ⁅L.a, L.b⁆ := by
    dsimp only [a', b']
    exact commutatorElement_mul_center (commutatorElement_mem_center ctx) L.a L.b
      (Subgroup.inv_mem _ z₁.2) (Subgroup.inv_mem _ z₂.2)
  obtain ⟨z, hord_z, hzp⟩ :=
    exists_center_gen_pow_p_eq ctx.hZ hcyc L.commutator_mem_center L.orderOf_commutator
  let F := centralCyclicMap (p := p) (z : G) hord_z
  refine ⟨F, a', b', centralCyclicMap_mem_center z.2 hord_z, ?_, ?_, ?_,
    centralCyclicMap_injective hord_z⟩
  · change a' ^ p = F (ofAdd (0 : ZMod (p ^ 2)))
    rw [ha'_pow, centralCyclicMap_ofAdd_zero]
  · change b' ^ p = F (ofAdd (0 : ZMod (p ^ 2)))
    rw [hb'_pow, centralCyclicMap_ofAdd_zero]
  · change ⁅a', b'⁆ = F (ofAdd (p : ZMod (p ^ 2)))
    rw [hcomm, ← hzp, centralCyclicMap_ofAdd_p]

/-- Case `q = 0`: `G` is isomorphic to `CentralModels.IModel p .C0`. -/
theorem iso_C0_of_qMul_eq_one (ctx : BranchIContext G p) (hcyc : IsCyclic (center G))
    (hq : qMul ctx = 1) :
    Nonempty (G ≃* IModel p .C0) := by
  obtain ⟨F, a', b', hc, ha, hb, hab, faithful⟩ := exists_normalized_tuple_C0 ctx hcyc hq
  obtain ⟨e, _⟩ := (cyclic p 0).recognizeTuple hp.out.one_lt (Nat.card_zmod (p ^ 2))
    F a' b' hc ha hb hab faithful ctx.hG
  exact ⟨e.symm⟩

/-- Helper for `q ≠ 0`: from a `BasisLift`, obtain `(x, y)` with `qMul ctx (mk x) ≠ 1` and
`orderOf ⁅x, y⁆ = p`. -/
private lemma exists_pair_qMul_ne_one_comm_order_p (ctx : BranchIContext G p)
    (hq : qMul ctx ≠ 1) :
    ∃ x y : G, qMul ctx (QuotientGroup.mk x) ≠ 1 ∧ orderOf ⁅x, y⁆ = p := by
  obtain ⟨L⟩ := exists_basisLift ctx
  by_cases hx : qMul ctx (QuotientGroup.mk L.a) ≠ 1
  · exact ⟨L.a, L.b, hx, L.orderOf_commutator⟩
  · push Not at hx
    have hy : qMul ctx (QuotientGroup.mk L.b) ≠ 1 := by
      intro hy
      apply hq
      ext v
      obtain ⟨i, j, hv⟩ := L.span_quotient (QuotientGroup.mk v)
      change qMul ctx (QuotientGroup.mk v) = 1
      rw [hv, map_mul, map_pow, map_pow, hx, hy, one_pow, one_pow, mul_one]
    refine ⟨L.b, L.a, hy, ?_⟩
    rw [← commutatorElement_inv_eq_swap, orderOf_inv]
    exact L.orderOf_commutator

/-- Case `q ≠ 0`: construct a faithful central map `F` and normalized generators `(a', b')`
satisfying the `Row.recognizeTuple` equations for `CentralModels.cyclic p 1` (`.C1`). -/
theorem exists_normalized_tuple_C1 (ctx : BranchIContext G p) (hcyc : IsCyclic (center G))
    (hq : qMul ctx ≠ 1) :
    ∃ (F : Multiplicative (ZMod (p ^ 2)) →* G) (a' b' : G),
      (∀ t, F t ∈ center G) ∧
      a' ^ p = F (ofAdd (cyclic p 1).A) ∧
      b' ^ p = F (ofAdd (cyclic p 1).B) ∧
      a' * b' * a'⁻¹ * b'⁻¹ = F (ofAdd (cyclic p 1).c) ∧
      Function.Injective F := by
  obtain ⟨a', y, ha_ne, hord_c⟩ := exists_pair_qMul_ne_one_comm_order_p ctx hq
  -- `u₁ = qMul (mk a')` generates the order-`p` quotient `center G ⧸ pZ G p`.
  let u₁ : center G ⧸ pZ G p := qMul ctx (QuotientGroup.mk a')
  let u₂ : center G ⧸ pZ G p := qMul ctx (QuotientGroup.mk y)
  have hcard_q : Nat.card (center G ⧸ pZ G p) = p := card_center_mod_pZ_eq_p ctx.hZ hcyc
  have hord_u₁ : orderOf u₁ = p := by
    have hd : orderOf u₁ ∣ p := by
      have h := orderOf_dvd_natCard u₁
      rwa [hcard_q] at h
    rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) ha_ne
    · exact hp'
  have htop_u₁ : Subgroup.zpowers u₁ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord_u₁, hcard_q]
  obtain ⟨k, _, hk_eq⟩ := exists_nat_pow_eq_of_orderOf
    (by rw [hord_u₁]; exact hp.out.pos) (show u₂ ∈ Subgroup.zpowers u₁ by rw [htop_u₁]; trivial)
  -- Shift `y` into `ker (qMul ctx)` by multiplying by `(a' ^ k)⁻¹`.
  let b₁ : G := y * (a' ^ k)⁻¹
  have hb₁_q : qMul ctx (QuotientGroup.mk b₁) = 1 := by
    dsimp only [b₁]
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
      map_mul, map_inv, map_pow]
    change u₂ * (u₁ ^ k)⁻¹ = 1
    rw [hk_eq, mul_inv_cancel]
  have hb₁_mem : powPHom ctx b₁ ∈ pZ G p :=
    (QuotientGroup.eq_one_iff (powPHom ctx b₁)).mp hb₁_q
  obtain ⟨z₂, hz₂⟩ := hb₁_mem
  -- Kill `b₁ ^ p` via a central shift.
  let b₂ : G := b₁ * (z₂ : G)⁻¹
  have hb₂_pow : b₂ ^ p = 1 := by
    dsimp only [b₂]
    rw [mul_pow_p ctx, inv_pow]
    have hz₂' : (z₂ : G) ^ p = b₁ ^ p := congrArg Subtype.val hz₂
    rw [hz₂', mul_inv_cancel]
  have hcomm₂ : ⁅a', b₂⁆ = ⁅a', y⁆ := by
    have hc := commutatorElement_mem_center ctx
    dsimp only [b₂, b₁]
    rw [commutatorElement_mul_center_right hc _ _ (Subgroup.inv_mem _ z₂.2),
      commutatorElement_mul_right hc, commutatorElement_inv_right hc,
      commutatorElement_pow_right hc, commutatorElement_self_eq_one,
      one_pow, inv_one, mul_one]
  -- `z = a'^p` is outside `pZ G p`, so it generates `center G` of order `p^2`.
  let z : center G := powPHom ctx a'
  have hz_not_mem : z ∉ pZ G p := by
    intro hmem
    apply ha_ne
    exact (QuotientGroup.eq_one_iff z).mpr hmem
  have hord_z : orderOf (z : G) = p ^ 2 := orderOf_eq_p_sq_of_not_mem_pZ ctx.hZ hcyc hz_not_mem
  -- Express `⁅a', y⁆` as `((z : G) ^ p) ^ m` with `0 < m < p`, then rescale `b₂` by `m⁻¹ mod p`.
  obtain ⟨m, hm_pos, hm_lt, hm_eq⟩ := exists_pow_p_pow_eq_of_orderOf_eq_p ctx.hZ z hord_z
    (commutatorElement_mem_center ctx a' y) hord_c
  have hm_ne : (m : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
    exact (Nat.not_le_of_lt hm_lt) (Nat.le_of_dvd hm_pos hd)
  let r : ZMod p := (m : ZMod p)⁻¹
  let b' : G := b₂ ^ r.val
  have hb'_pow : b' ^ p = 1 := by
    dsimp only [b']
    rw [← pow_mul, mul_comm, pow_mul, hb₂_pow, one_pow]
  have hzp_pow_p : ((z : G) ^ p) ^ p = 1 := by
    rw [← pow_mul, ← sq, ← hord_z]
    exact pow_orderOf_eq_one (z : G)
  have hmr_zmod : ((m * r.val : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ hm_ne
  have hcomm' : ⁅a', b'⁆ = (z : G) ^ p := by
    dsimp only [b']
    rw [commutatorElement_pow_right (commutatorElement_mem_center ctx), hcomm₂, ← hm_eq, ← pow_mul]
    have hmod : (m * r.val) % p = 1 := by
      have hv := congrArg ZMod.val hmr_zmod
      rw [ZMod.val_natCast, ZMod.val_one] at hv
      exact hv
    have hdiv := Nat.mod_add_div (m * r.val) p
    calc
      ((z : G) ^ p) ^ (m * r.val)
          = ((z : G) ^ p) ^ ((m * r.val) % p + p * (m * r.val / p)) := by rw [hdiv]
      _ = ((z : G) ^ p) ^ 1 * (((z : G) ^ p) ^ p) ^ (m * r.val / p) := by
            rw [pow_add, pow_mul, hmod]
      _ = (z : G) ^ p := by rw [hzp_pow_p, one_pow, mul_one, pow_one]
  let F := centralCyclicMap (p := p) (z : G) hord_z
  refine ⟨F, a', b', centralCyclicMap_mem_center z.2 hord_z, ?_, ?_, ?_,
    centralCyclicMap_injective hord_z⟩
  · change a' ^ p = F (ofAdd (1 : ZMod (p ^ 2)))
    rw [centralCyclicMap_ofAdd_one]
    rfl
  · change b' ^ p = F (ofAdd (0 : ZMod (p ^ 2)))
    rw [hb'_pow, centralCyclicMap_ofAdd_zero]
  · change ⁅a', b'⁆ = F (ofAdd (p : ZMod (p ^ 2)))
    rw [hcomm', centralCyclicMap_ofAdd_p]

/-- Case `q ≠ 0`: `G` is isomorphic to `CentralModels.IModel p .C1`. -/
theorem iso_C1_of_qMul_ne_one (ctx : BranchIContext G p) (hcyc : IsCyclic (center G))
    (hq : qMul ctx ≠ 1) :
    Nonempty (G ≃* IModel p .C1) := by
  obtain ⟨F, a', b', hc, ha, hb, hab, faithful⟩ := exists_normalized_tuple_C1 ctx hcyc hq
  obtain ⟨e, _⟩ := (cyclic p 1).recognizeTuple hp.out.one_lt (Nat.card_zmod (p ^ 2))
    F a' b' hc ha hb hab faithful ctx.hG
  exact ⟨e.symm⟩

/-- Main G4 classification theorem: every arbitrary finite group `G` satisfying
`CentralPower.BranchIContext G p` with cyclic center is isomorphic to
`CentralModels.IModel p .C0` or `CentralModels.IModel p .C1`. -/
theorem central_cyclic_class (ctx : BranchIContext G p) (hcyc : IsCyclic (center G)) :
    Nonempty (G ≃* IModel p .C0) ∨ Nonempty (G ≃* IModel p .C1) := by
  by_cases hq : qMul ctx = 1
  · exact Or.inl (iso_C0_of_qMul_eq_one ctx hcyc hq)
  · exact Or.inr (iso_C1_of_qMul_ne_one ctx hcyc hq)

/-- Exclusivity: no Branch I group can be isomorphic to both `IModel p .C0` and `IModel p .C1`. -/
theorem central_cyclic_class_exclusive (ctx : BranchIContext G p) :
    ¬ (Nonempty (G ≃* IModel p .C0) ∧ Nonempty (G ≃* IModel p .C1)) := by
  rintro ⟨⟨e0⟩, ⟨e1⟩⟩
  have h := models_distinct hp.out ctx.hp3 .C0 .C1 (e0.symm.trans e1)
  cases h

end Classification

end Kourovka.A5.CentralCyclicClass