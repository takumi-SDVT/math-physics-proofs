import Kourovka.A5.CentralPower
import Kourovka.A5.SeriesAction
import Kourovka.A5.CentralModels

/-!
# G10: Central Actor Plane Representation and Power-Map Vanishing

For an arbitrary finite nonabelian group `G` of order `p^4` with prime `p > 3` and center
`Z = center G` of order `p^2` (`ctx : CentralPower.BranchIContext G p`), this module constructs
the natural linear representation of `MulAut G` on the 2-dimensional `ZMod p`-vector space
`Additive (G ⧸ center G)` under the exact instances from `CentralPower`, and establishes:

* `pi ctx : MulAut G →* (Additive (G ⧸ center G) ≃ₗ[ZMod p] Additive (G ⧸ center G))`;
* every automorphism of prime order `x` with `¬ x ∣ p * (p - 1)` fixes `center G` pointwise
  (via the characteristic series `⊥ ≤ commutator G ≤ center G` with factors of order `p`);
* no automorphism of order `x` lies in `(pi ctx).ker`;
* the fixed-point-free plane action predicate `pi_free` and nontriviality `quotient_nontrivial`
  directly consumable by `Kourovka1599.PlaneOrbit`;
* if `MulAut G` contains an element of order `x` with `¬ x ∣ p * (p - 1)`, then
  `qLinear ctx = 0` and `qMul ctx = 1` (without assuming `center G ⧸ pZ G p` is 1-dimensional);
* the exact equivalence `qZero_iff_qMul_eq_one : Kourovka.A5.CentralModels.QZero p G ↔ qMul ctx = 1`
  and its corollary `qZero_of_exists_orderOf`.
-/

namespace Kourovka1599.A5.CentralActorPlane

open Subgroup QuotientGroup
open Kourovka1599.A5.CentralPower
open Kourovka1599.SeriesAction

section Characteristic

variable {G : Type*} [Group G]

/-- The center `center G` is characteristic in `G`. -/
theorem center_map_eq (σ : MulAut G) : (center G).map σ.toMonoidHom = center G := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y ∈ center G at hy
    rw [Subgroup.mem_center_iff] at hy ⊢
    intro g
    obtain ⟨h, rfl⟩ := σ.surjective g
    simpa only [map_mul, MulEquiv.coe_toMonoidHom] using congrArg σ (hy h)
  · intro hx
    refine ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩
    change σ.symm x ∈ center G
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro h
    apply σ.injective
    simpa only [map_mul, σ.apply_symm_apply] using hx (σ h)

/-- The derived subgroup `commutator G` is characteristic in `G`. -/
theorem commutator_map_eq (σ : MulAut G) : (commutator G).map σ.toMonoidHom = commutator G := by
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ σ.surjective]

/-- The multiplicative quotient automorphism induced by `σ : MulAut G` on `G ⧸ center G`. -/
def quotientAut (σ : MulAut G) : MulAut (G ⧸ center G) :=
  QuotientGroup.congr (center G) (center G) σ (center_map_eq σ)

@[simp]
theorem quotientAut_mk (σ : MulAut G) (g : G) :
    quotientAut σ (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := rfl

end Characteristic

section Representation

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- `Additive (G ⧸ center G)` is nontrivial (it has cardinality `p^2 > 1`). -/
theorem quotient_nontrivial (ctx : BranchIContext G p) :
    Nontrivial (Additive (G ⧸ center G)) := by
  have h1 : 1 < Nat.card (Additive (G ⧸ center G)) := by
    change 1 < Nat.card (G ⧸ center G)
    rw [quotient_card ctx]
    have hp1 : 1 < p := hp.out.one_lt
    nlinarith
  exact Finite.one_lt_card_iff_nontrivial.mp h1

/-- The `ZMod p`-linear automorphism of `Additive (G ⧸ center G)` induced by `σ : MulAut G`. -/
def piFun (ctx : BranchIContext G p) (σ : MulAut G) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    Additive (G ⧸ center G) ≃ₗ[ZMod p] Additive (G ⧸ center G) :=
  letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let e : Additive (G ⧸ center G) ≃+ Additive (G ⧸ center G) := (quotientAut σ).toAdditive
  { e with
    map_smul' := fun r v => (e.toAddMonoidHom.toZModLinearMap p).map_smul r v }

/-- The natural representation
`pi ctx : MulAut G →* (Additive (G ⧸ center G) ≃ₗ[ZMod p] Additive (G ⧸ center G))`
under the exact `CentralPower` instances. -/
def pi (ctx : BranchIContext G p) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    MulAut G →* (Additive (G ⧸ center G) ≃ₗ[ZMod p] Additive (G ⧸ center G)) :=
  letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  { toFun := piFun ctx
    map_one' := by
      ext v
      induction v using Additive.rec with | ofMul u =>
      induction u using QuotientGroup.induction_on with | H g =>
      rfl
    map_mul' := fun σ τ => by
      ext v
      induction v using Additive.rec with | ofMul u =>
      induction u using QuotientGroup.induction_on with | H g =>
      rfl }

@[simp]
theorem pi_apply_mk (ctx : BranchIContext G p) (σ : MulAut G) (g : G) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    pi ctx σ (Additive.ofMul (QuotientGroup.mk g)) = Additive.ofMul (QuotientGroup.mk (σ g)) :=
  rfl

/-- Membership in `(pi ctx).ker` is equivalent to acting trivially on `G ⧸ center G`. -/
theorem mem_pi_ker_iff (ctx : BranchIContext G p) (σ : MulAut G) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    σ ∈ (pi ctx).ker ↔
      ∀ g : G, QuotientGroup.mk' (center G) (σ g) = QuotientGroup.mk' (center G) g := by
  let : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  rw [MonoidHom.mem_ker]
  constructor
  · intro hσ g
    have hv := DFunLike.congr_fun hσ (Additive.ofMul (QuotientGroup.mk g))
    exact congrArg Additive.toMul hv
  · intro hquot
    ext v
    induction v using Additive.rec with | ofMul u =>
    induction u using QuotientGroup.induction_on with | H g =>
    exact congrArg Additive.ofMul (hquot g)

end Representation

section CenterRigidity

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

private def restrictCenter (σ : MulAut G) : MulAut (center G) :=
  (σ.subgroupMap (center G)).trans (MulEquiv.subgroupCongr (center_map_eq σ))

omit [Finite G] in
private theorem restrictCenter_pow (σ : MulAut G) {n : ℕ} (hpow : σ ^ n = 1) :
    restrictCenter σ ^ n = 1 := by
  ext z
  have hiter : ∀ k : ℕ, (((restrictCenter σ ^ k) z : center G) : G) = (σ ^ k) (z : G) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply]
      exact congrArg σ ih
  simpa [hpow] using hiter n

/-- Every automorphism of period `n` coprime to `p * (p - 1)` fixes `center G` pointwise.
Uses the characteristic subgroup `L = commutator G ≤ center G` of order `p` and
the quotient `center G ⧸ L` of order `p`. -/
theorem fixes_center_of_pow_eq_one (ctx : BranchIContext G p) {n : ℕ} {σ : MulAut G}
    (hpow : σ ^ n = 1) (hcop : n.Coprime (p * (p - 1))) :
    ∀ z ∈ center G, σ z = z := by
  have hLfix : ∀ c ∈ commutator G, σ c = c :=
    fixed_prime_subgroup (commutator G) (commutator_map_eq σ) hp.out
      (card_commutator_eq_p ctx) hpow hcop
  let C : Subgroup (center G) := (commutator G).subgroupOf (center G)
  have : C.Normal := by
    let : CommGroup (center G) := centerCommGroup G
    infer_instance
  have hCcard : Nat.card C = p := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (commutator_le_center ctx)).toEquiv]
    exact card_commutator_eq_p ctx
  have hQcard : Nat.card (center G ⧸ C) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup C
    rw [ctx.hZ, hCcard, sq] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos hmul.symm
  let τ : MulAut (center G) := restrictCenter σ
  have hτpow : τ ^ n = 1 := restrictCenter_pow σ hpow
  have hCfix : ∀ c ∈ C, τ c = c := fun c hc => Subtype.ext (hLfix c.val hc)
  have hCstable : C.map τ.toMonoidHom = C := by
    ext c
    constructor
    · rintro ⟨b, hb, rfl⟩
      change τ b ∈ C
      rwa [hCfix b hb]
    · intro hc
      exact ⟨c, hc, hCfix c hc⟩
  have hQfix : ∀ z : center G, QuotientGroup.mk' C (τ z) = QuotientGroup.mk' C z :=
    fixed_prime_quotient C hCstable hp.out hQcard hτpow hcop
  have hcopC : n.Coprime (Nat.card C) := by
    rw [hCcard]
    exact hcop.coprime_dvd_right (dvd_mul_right p (p - 1))
  have hτ1 : τ = 1 :=
    eq_one_of_fixed_subgroup_and_quotient C hτpow hcopC hCfix hQfix
  intro z hz
  exact congrArg Subtype.val (DFunLike.congr_fun hτ1 ⟨z, hz⟩)

/-- Every automorphism of prime order `x` with `¬ x ∣ p * (p - 1)` fixes `center G` pointwise. -/
theorem fixes_center_of_orderOf (ctx : BranchIContext G p) {x : ℕ} (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1)) {σ : MulAut G} (hord : orderOf σ = x) :
    ∀ z ∈ center G, σ z = z :=
  fixes_center_of_pow_eq_one ctx (by rw [← hord, pow_orderOf_eq_one])
    (hx.coprime_iff_not_dvd.mpr hndvd)

/-- No automorphism of prime order `x` with `¬ x ∣ p * (p - 1)` lies in `(pi ctx).ker`. -/
theorem not_mem_pi_ker_of_orderOf (ctx : BranchIContext G p) {x : ℕ} (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1)) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    ∀ τ : MulAut G, orderOf τ = x → τ ∉ (pi ctx).ker := by
  let : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  have hcop : x.Coprime (p * (p - 1)) := hx.coprime_iff_not_dvd.mpr hndvd
  have hcopZ : x.Coprime (Nat.card (center G)) := by
    rw [ctx.hZ]
    exact (hcop.coprime_dvd_right (dvd_mul_right p (p - 1))).pow_right 2
  exact no_prime_order_in_ker_of_fixed_subgroup_and_quotient hx (center G) (pi ctx) hcopZ
    (fun τ hord => fixes_center_of_orderOf ctx hx hndvd hord)
    (fun τ hker => (mem_pi_ker_iff ctx τ).mp hker)

/-- Fixed-point-free plane action predicate directly usable by `Kourovka1599.PlaneOrbit`. -/
theorem pi_free (ctx : BranchIContext G p) {x : ℕ} (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1)) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    ∀ τ : MulAut G, orderOf τ = x →
      ∀ v : Additive (G ⧸ center G), pi ctx τ v = v → v = 0 := by
  let : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  exact free_of_no_prime_order_in_ker hx hndvd (quotient_finrank ctx) (pi ctx)
    (not_mem_pi_ker_of_orderOf ctx hx hndvd)

end CenterRigidity

section QZero

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- Any automorphism fixing `center G` pointwise leaves `qLinear ctx` invariant. -/
theorem qLinear_comp_pi_eq (ctx : BranchIContext G p) {σ : MulAut G}
    (hfix : ∀ z ∈ center G, σ z = z) (v : Additive (G ⧸ center G)) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : Module (ZMod p) (Additive (center G ⧸ pZ G p)) := centerModPZModModule G p
    qLinear ctx (pi ctx σ v) = qLinear ctx v := by
  let : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
  let : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let : Module (ZMod p) (Additive (center G ⧸ pZ G p)) := centerModPZModModule G p
  induction v using Additive.rec with | ofMul u =>
  induction u using QuotientGroup.induction_on with | H g =>
  rw [pi_apply_mk, qLinear_apply, qLinear_apply]
  congr 2
  ext
  change (σ g) ^ p = g ^ p
  rw [← map_pow]
  exact hfix (g ^ p) (pow_p_mem_center ctx g)

/-- If `G` admits an automorphism of prime order `x` with `¬ x ∣ p * (p - 1)`, then
`qLinear ctx = 0`. Does not assume `center G ⧸ pZ G p` is 1-dimensional. -/
theorem qLinear_eq_zero_of_orderOf (ctx : BranchIContext G p) {x : ℕ} (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1)) {σ : MulAut G} (hord : orderOf σ = x) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : Module (ZMod p) (Additive (center G ⧸ pZ G p)) := centerModPZModModule G p
    qLinear ctx = 0 := by
  let : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
  let : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let : Module (ZMod p) (Additive (center G ⧸ pZ G p)) := centerModPZModModule G p
  have : Module.Finite (ZMod p) (Additive (G ⧸ center G)) :=
    Module.finite_of_finrank_pos (quotient_finrank ctx ▸ (by decide : 0 < 2))
  have hfixZ : ∀ z ∈ center G, σ z = z := fixes_center_of_orderOf ctx hx hndvd hord
  have hfree : ∀ v : Additive (G ⧸ center G), pi ctx σ v = v → v = 0 :=
    pi_free ctx hx hndvd σ hord
  let T : Additive (G ⧸ center G) →ₗ[ZMod p] Additive (G ⧸ center G) :=
    (pi ctx σ).toLinearMap - LinearMap.id
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hsub : pi ctx σ v - v = 0 := hv
    exact hfree v (sub_eq_zero.mp hsub)
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  ext w
  obtain ⟨v, rfl⟩ := hT_surj w
  change qLinear ctx (pi ctx σ v - v) = 0
  rw [map_sub, qLinear_comp_pi_eq ctx hfixZ v, sub_self]

/-- If `G` admits an automorphism of prime order `x` with `¬ x ∣ p * (p - 1)`, then
`qMul ctx = 1`. -/
theorem qMul_eq_one_of_orderOf (ctx : BranchIContext G p) {x : ℕ} (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1)) {σ : MulAut G} (hord : orderOf σ = x) :
    qMul ctx = 1 := by
  let : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
  let : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let : Module (ZMod p) (Additive (center G ⧸ pZ G p)) := centerModPZModModule G p
  have hlin : qLinear ctx = 0 := qLinear_eq_zero_of_orderOf ctx hx hndvd hord
  ext g
  have hv := DFunLike.congr_fun hlin (Additive.ofMul (QuotientGroup.mk g))
  exact congrArg Additive.toMul hv

/-- Existential form: if any order-`x` automorphism exists, then `qMul ctx = 1`. -/
theorem qMul_eq_one_of_exists_orderOf (ctx : BranchIContext G p) {x : ℕ} (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1)) (hex : ∃ σ : MulAut G, orderOf σ = x) :
    qMul ctx = 1 := by
  obtain ⟨σ, hord⟩ := hex
  exact qMul_eq_one_of_orderOf ctx hx hndvd hord

end QZero

section CentralModelsBridge

variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- Exact equivalence between `CentralModels.QZero p G` and `qMul ctx = 1`. -/
theorem qZero_iff_qMul_eq_one (ctx : BranchIContext G p) :
    Kourovka.A5.CentralModels.QZero p G ↔ qMul ctx = 1 := by
  constructor
  · intro hq
    ext g
    change qMul ctx (QuotientGroup.mk g) = 1
    rw [qMul_mk, QuotientGroup.eq_one_iff]
    obtain ⟨h, hh, hpow⟩ := hq g
    refine ⟨⟨h, hh⟩, ?_⟩
    ext
    exact hpow
  · intro hq g
    have hg : qMul ctx (QuotientGroup.mk g) = 1 := by
      simpa using DFunLike.congr_fun hq (QuotientGroup.mk g)
    rw [qMul_mk, QuotientGroup.eq_one_iff] at hg
    obtain ⟨z, hz⟩ := hg
    exact ⟨z.val, z.property, congrArg Subtype.val hz⟩

/-- Corollary: if any order-`x` automorphism exists with `¬ x ∣ p * (p - 1)`,
then `CentralModels.QZero p G` holds. -/
theorem qZero_of_exists_orderOf (ctx : BranchIContext G p) {x : ℕ} (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1)) (hex : ∃ σ : MulAut G, orderOf σ = x) :
    Kourovka.A5.CentralModels.QZero p G :=
  (qZero_iff_qMul_eq_one ctx).mpr (qMul_eq_one_of_exists_orderOf ctx hx hndvd hex)

end CentralModelsBridge

end Kourovka1599.A5.CentralActorPlane
