import Kourovka.A5.P4Count
import Kourovka.A5.PlaneOrbit
import Kourovka.A5.SeriesAction
import Kourovka.AbelianP4
import Kourovka.SemidirectIso
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
W1599-17 G11:
For prime `p > 3` and odd prime `x` with `x ∣ p + 1` and `¬ x ∣ p * (p - 1)`,
let `A = Multiplicative (ZMod x)`. Each of the two active non-elementary abelian
groups of order `p^4`,
  * `G1 = Multiplicative (AbModel p (P4Count.counts 1))` (`≃ C_(p²) × C_p × C_p`),
  * `G2 = Multiplicative (AbModel p (P4Count.counts 2))` (`≃ C_(p²) × C_(p²)`),
admits a nontrivial action `A →* MulAut G`, and any two nontrivial actions are
compatible (`∃ α β, A3.Compatible ρ σ α β`).
-/

noncomputable section

namespace Kourovka1599.A5.AbelianActorPlanes

open Subgroup

/-! ### Part 1: General transfer along a group isomorphism `G ≃* H` -/

section Transfer

variable {A G H : Type*} [Group A] [Group G] [Group H]

/-- Conjugation isomorphism `MulAut G ≃* MulAut H` induced by `e : G ≃* H`. -/
def mulAutCongr (e : G ≃* H) : MulAut G ≃* MulAut H where
  toFun τ := (e.symm.trans τ).trans e
  invFun σ := (e.trans σ).trans e.symm
  left_inv τ := by ext g; simp
  right_inv σ := by ext h; simp
  map_mul' τ₁ τ₂ := by ext h; simp

lemma mulAutCongr_apply (e : G ≃* H) (τ : MulAut G) (h : H) :
    mulAutCongr e τ h = e (τ (e.symm h)) := rfl

lemma mulAutCongr_symm_apply (e : G ≃* H) (σ : MulAut H) (g : G) :
    (mulAutCongr e).symm σ g = e.symm (σ (e g)) := rfl

/-- Existence of a nontrivial action transfers along a `MulEquiv`. -/
theorem exists_nontrivial_hom_of_mulEquiv (e : G ≃* H)
    (hH : ∃ ρ : A →* MulAut H, ρ ≠ 1) :
    ∃ ρ : A →* MulAut G, ρ ≠ 1 := by
  rcases hH with ⟨ρ, hρ⟩
  refine ⟨(mulAutCongr e).symm.toMonoidHom.comp ρ, ?_⟩
  intro h1
  apply hρ
  ext a h
  have ha := DFunLike.congr_fun h1 a
  have hg := DFunLike.congr_fun ha (e.symm h)
  have hg' : e.symm (ρ a (e (e.symm h))) = e.symm h := hg
  rw [e.apply_symm_apply] at hg'
  exact e.symm.injective hg'

/-- Compatibility of any two nontrivial actions transfers along a `MulEquiv`. -/
theorem compatible_of_mulEquiv (e : G ≃* H)
    (hH : ∀ ρ σ : A →* MulAut H, ρ ≠ 1 → σ ≠ 1 →
      ∃ (α : MulAut H) (β : MulAut A), A3.Compatible ρ σ α β)
    {ρ σ : A →* MulAut G} (hρ : ρ ≠ 1) (hσ : σ ≠ 1) :
    ∃ (α : MulAut G) (β : MulAut A), A3.Compatible ρ σ α β := by
  let ρ' : A →* MulAut H := (mulAutCongr e).toMonoidHom.comp ρ
  let σ' : A →* MulAut H := (mulAutCongr e).toMonoidHom.comp σ
  have hρ' : ρ' ≠ 1 := by
    intro h1
    apply hρ
    ext a g
    have ha := DFunLike.congr_fun h1 a
    have hh := DFunLike.congr_fun ha (e g)
    have hh' : e (ρ a (e.symm (e g))) = e g := hh
    rw [e.symm_apply_apply] at hh'
    exact e.injective hh'
  have hσ' : σ' ≠ 1 := by
    intro h1
    apply hσ
    ext a g
    have ha := DFunLike.congr_fun h1 a
    have hh := DFunLike.congr_fun ha (e g)
    have hh' : e (σ a (e.symm (e g))) = e g := hh
    rw [e.symm_apply_apply] at hh'
    exact e.injective hh'
  obtain ⟨αH, β, hcompat⟩ := hH ρ' σ' hρ' hσ'
  refine ⟨(mulAutCongr e).symm αH, β, ?_⟩
  intro a
  ext g
  have h1 := DFunLike.congr_fun (hcompat a) (e g)
  have h2 : e (σ (β a) g) = αH (e (ρ a (e.symm (αH.symm (e g))))) := by
    simpa [ρ', σ', mulAutCongr] using h1
  have h3 := congrArg e.symm h2
  simpa [mulAutCongr] using h3

end Transfer

/-! ### Part 2: Quadratic ring `S[√D]` for constructing order-`x` automorphisms -/

section QuadRing

/-- The quadratic extension ring `S[√D]` represented as `S × S` with
`(a, b) * (c, e) = (a * c + D * b * e, a * e + b * c)`. -/
@[ext]
structure QuadRing (S : Type*) (D : S) where
  re : S
  im : S

namespace QuadRing

variable {S : Type*} [CommRing S] {D : S}

instance : Zero (QuadRing S D) := ⟨⟨0, 0⟩⟩
instance : One (QuadRing S D) := ⟨⟨1, 0⟩⟩
instance : Add (QuadRing S D) := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg (QuadRing S D) := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance : Sub (QuadRing S D) := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul (QuadRing S D) :=
  ⟨fun u v => ⟨u.re * v.re + D * u.im * v.im, u.re * v.im + u.im * v.re⟩⟩
instance : SMul ℕ (QuadRing S D) := ⟨fun n u => ⟨n • u.re, n • u.im⟩⟩
instance : SMul ℤ (QuadRing S D) := ⟨fun n u => ⟨n • u.re, n • u.im⟩⟩

@[simp] lemma zero_re : (0 : QuadRing S D).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadRing S D).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadRing S D).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadRing S D).im = 0 := rfl
@[simp] lemma add_re (u v : QuadRing S D) : (u + v).re = u.re + v.re := rfl
@[simp] lemma add_im (u v : QuadRing S D) : (u + v).im = u.im + v.im := rfl
@[simp] lemma neg_re (u : QuadRing S D) : (-u).re = -u.re := rfl
@[simp] lemma neg_im (u : QuadRing S D) : (-u).im = -u.im := rfl
@[simp] lemma sub_re (u v : QuadRing S D) : (u - v).re = u.re - v.re := rfl
@[simp] lemma sub_im (u v : QuadRing S D) : (u - v).im = u.im - v.im := rfl
@[simp] lemma mul_re (u v : QuadRing S D) :
    (u * v).re = u.re * v.re + D * u.im * v.im := rfl
@[simp] lemma mul_im (u v : QuadRing S D) :
    (u * v).im = u.re * v.im + u.im * v.re := rfl

instance : CommRing (QuadRing S D) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Additive equivalence `QuadRing S D ≃+ S × S`. -/
def toProdAddEquiv : QuadRing S D ≃+ S × S where
  toFun u := (u.re, u.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance [Finite S] : Finite (QuadRing S D) :=
  Finite.of_equiv (S × S) toProdAddEquiv.symm.toEquiv

/-- The norm `re^2 - D * im^2` on `QuadRing S D`. -/
def norm (u : QuadRing S D) : S := u.re ^ 2 - D * u.im ^ 2

lemma norm_one : norm (1 : QuadRing S D) = 1 := by simp [norm]

lemma norm_mul (u v : QuadRing S D) : norm (u * v) = norm u * norm v := by
  simp only [norm, mul_re, mul_im]
  ring

lemma isUnit_iff_norm_isUnit (u : QuadRing S D) : IsUnit u ↔ IsUnit (norm u) := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have h : norm u * norm v = 1 := by rw [← norm_mul, huv, norm_one]
    exact ⟨⟨norm u, norm v, h, by rw [mul_comm, h]⟩, rfl⟩
  · rintro ⟨n, hn⟩
    let v : QuadRing S D := ⟨u.re * (n⁻¹ : Sˣ), -(u.im * (n⁻¹ : Sˣ))⟩
    have huv : u * v = 1 := by
      ext
      · change u.re * (u.re * (n⁻¹ : Sˣ)) + D * u.im * -(u.im * (n⁻¹ : Sˣ)) = 1
        calc u.re * (u.re * (n⁻¹ : Sˣ)) + D * u.im * -(u.im * (n⁻¹ : Sˣ))
            = (u.re ^ 2 - D * u.im ^ 2) * (n⁻¹ : Sˣ) := by ring
          _ = (n : S) * (n⁻¹ : Sˣ) := by
              have hnorm : u.re ^ 2 - D * u.im ^ 2 = (n : S) := hn.symm
              rw [hnorm]
          _ = 1 := by simp
      · change u.re * -(u.im * (n⁻¹ : Sˣ)) + u.im * (u.re * (n⁻¹ : Sˣ)) = 0
        ring
    exact ⟨⟨u, v, huv, by rw [mul_comm, huv]⟩, rfl⟩

/-- Left multiplication by a unit `u : (QuadRing S D)ˣ` as a `MulAut` of
`Multiplicative (S × S)`. -/
def unitToMulAut : (QuadRing S D)ˣ →* MulAut (Multiplicative (S × S)) where
  toFun u :=
    let e : QuadRing S D ≃+ QuadRing S D :=
      { toFun := fun z => (u : QuadRing S D) * z
        invFun := fun z => (u⁻¹ : (QuadRing S D)ˣ) * z
        left_inv := fun z => by simp [← mul_assoc]
        right_inv := fun z => by simp [← mul_assoc]
        map_add' := fun _ _ => mul_add _ _ _ }
    ((toProdAddEquiv.symm.trans e).trans toProdAddEquiv).toMultiplicative
  map_one' := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd (toProdAddEquiv (1 * toProdAddEquiv.symm x.toAdd)) = x
    simp
  map_mul' u v := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd (toProdAddEquiv (((u * v : (QuadRing S D)ˣ) : QuadRing S D) *
      toProdAddEquiv.symm x.toAdd)) =
      Multiplicative.ofAdd (toProdAddEquiv ((u : QuadRing S D) *
        toProdAddEquiv.symm (toProdAddEquiv ((v : QuadRing S D) *
          toProdAddEquiv.symm x.toAdd))))
    simp [mul_assoc]

lemma unitToMulAut_injective : Function.Injective (unitToMulAut (S := S) (D := D)) := by
  intro u v h
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1, 0))
  have h2 : toProdAddEquiv ((u : QuadRing S D) * 1) =
      toProdAddEquiv ((v : QuadRing S D) * 1) := by
    simpa [unitToMulAut, toProdAddEquiv] using congrArg Multiplicative.toAdd h1
  apply Units.ext
  simpa using toProdAddEquiv.injective h2

end QuadRing

/-- Every odd prime field `ZMod p` has a non-square element. -/
lemma exists_nonsquare_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ d : ZMod p, ∀ t : ZMod p, t ^ 2 ≠ d := by
  have h1ne : (1 : (ZMod p)ˣ) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have hv : (1 : ZMod p) = -1 := congrArg Units.val h
      calc (2 : ZMod p) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + (-1) := by nth_rw 2 [hv]
        _ = 0 := add_neg_cancel 1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd)
  have hnotinj : ¬ Function.Injective (fun u : (ZMod p)ˣ => u ^ 2) := by
    intro hinj
    exact h1ne (hinj (by simp))
  have hnotsurj : ¬ Function.Surjective (fun u : (ZMod p)ˣ => u ^ 2) :=
    fun hsurj => hnotinj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective] at hnotsurj
  push Not at hnotsurj
  obtain ⟨d, hd⟩ := hnotsurj
  refine ⟨(d : ZMod p), fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have : (d : ZMod p) = 0 := by simpa using ht.symm
    exact d.ne_zero this
  · exact hd (Units.mk0 t ht0) (Units.ext (by simpa using ht))

/-- `Nat.card (QuadRing (ZMod p) d)ˣ = p^2 - 1` when `d` is a non-square in `ZMod p`. -/
lemma card_units_quadRing_zmod {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hd : ∀ t : ZMod p, t ^ 2 ≠ d) :
    Nat.card (QuadRing (ZMod p) d)ˣ = p ^ 2 - 1 := by
  classical
  let : Fintype (QuadRing (ZMod p) d) :=
    Fintype.ofEquiv (ZMod p × ZMod p) QuadRing.toProdAddEquiv.symm.toEquiv
  have hcardR : Fintype.card (QuadRing (ZMod p) d) = p ^ 2 := by
    rw [Fintype.card_congr QuadRing.toProdAddEquiv.toEquiv, Fintype.card_prod, ZMod.card, sq]
  have hisUnit : ∀ u : QuadRing (ZMod p) d, IsUnit u ↔ u ≠ 0 := by
    intro u
    rw [QuadRing.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero]
    constructor
    · intro hn h0
      subst h0
      simp [QuadRing.norm] at hn
    · intro hu hn
      apply hu
      by_cases hb : u.im = 0
      · have ha : u.re ^ 2 = 0 := by simpa [QuadRing.norm, hb] using hn
        ext
        · exact sq_eq_zero_iff.mp ha
        · exact hb
      · exfalso
        have hsq : (u.re * u.im⁻¹) ^ 2 = d := by
          have heq : u.re ^ 2 = d * u.im ^ 2 := sub_eq_zero.mp hn
          calc (u.re * u.im⁻¹) ^ 2 = u.re ^ 2 * (u.im ^ 2)⁻¹ := by ring
            _ = (d * u.im ^ 2) * (u.im ^ 2)⁻¹ := by rw [heq]
            _ = d * (u.im ^ 2 * (u.im ^ 2)⁻¹) := by ring
            _ = d := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hb), mul_one]
        exact hd (u.re * u.im⁻¹) hsq
  have e : (QuadRing (ZMod p) d)ˣ ≃ {u : QuadRing (ZMod p) d // u ≠ 0} :=
    { toFun := fun u => ⟨u.val, (hisUnit u.val).mp u.isUnit⟩
      invFun := fun u => ((hisUnit u.val).mpr u.property).unit
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hcardR]
  simp

/-- `Nat.card (QuadRing (ZMod (p^2)) D)ˣ = p^2 * (p^2 - 1)` when `D mod p` is a non-square. -/
lemma card_units_quadRing_zmod_sq {p : ℕ} [Fact p.Prime] {D : ZMod (p ^ 2)}
    (hD : ∀ t : ZMod p, t ^ 2 ≠ ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) D) :
    Nat.card (QuadRing (ZMod (p ^ 2)) D)ˣ = p ^ 2 * (p ^ 2 - 1) := by
  classical
  have hp : p.Prime := Fact.out
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let : Fintype (QuadRing (ZMod (p ^ 2)) D) :=
    Fintype.ofEquiv (ZMod (p ^ 2) × ZMod (p ^ 2)) QuadRing.toProdAddEquiv.symm.toEquiv
  have hunit_zmod : ∀ z : ZMod (p ^ 2), IsUnit z ↔ π z ≠ 0 := by
    intro z
    rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
    have hπ : π (z.val : ZMod (p ^ 2)) = 0 ↔ p ∣ z.val := by
      have hcast : π (z.val : ZMod (p ^ 2)) = (z.val : ZMod p) := by simp [π]
      rw [hcast, ZMod.natCast_eq_zero_iff]
    rw [Nat.coprime_pow_right_iff (by decide : 0 < 2), Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    exact not_congr hπ.symm
  have hisUnit : ∀ u : QuadRing (ZMod (p ^ 2)) D,
      IsUnit u ↔ (π u.re, π u.im) ≠ (0, 0) := by
    intro u
    rw [QuadRing.isUnit_iff_norm_isUnit, hunit_zmod]
    have hnorm : π (QuadRing.norm u) = (π u.re) ^ 2 - π D * (π u.im) ^ 2 := by
      simp [QuadRing.norm, map_sub, map_mul, map_pow]
    rw [hnorm]
    constructor
    · intro hn h0
      have h1 : π u.re = 0 := congrArg Prod.fst h0
      have h2 : π u.im = 0 := congrArg Prod.snd h0
      simp [h1, h2] at hn
    · intro hu hn
      apply hu
      by_cases hb : π u.im = 0
      · have ha : (π u.re) ^ 2 = 0 := by simpa [hb] using hn
        exact Prod.ext (sq_eq_zero_iff.mp ha) hb
      · exfalso
        have hsq : (π u.re * (π u.im)⁻¹) ^ 2 = π D := by
          have heq : (π u.re) ^ 2 = π D * (π u.im) ^ 2 := sub_eq_zero.mp hn
          calc (π u.re * (π u.im)⁻¹) ^ 2 = (π u.re) ^ 2 * ((π u.im) ^ 2)⁻¹ := by ring
            _ = (π D * (π u.im) ^ 2) * ((π u.im) ^ 2)⁻¹ := by rw [heq]
            _ = π D * ((π u.im) ^ 2 * ((π u.im) ^ 2)⁻¹) := by ring
            _ = π D := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hb), mul_one]
        exact hD (π u.re * (π u.im)⁻¹) hsq
  have e : (QuadRing (ZMod (p ^ 2)) D)ˣ ≃
      {u : QuadRing (ZMod (p ^ 2)) D // (π u.re, π u.im) ≠ (0, 0)} :=
    { toFun := fun u => ⟨u.val, (hisUnit u.val).mp u.isUnit⟩
      invFun := fun u => ((hisUnit u.val).mpr u.property).unit
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hker_card : Fintype.card {a : ZMod (p ^ 2) // π a = 0} = p := by
    let f : ZMod p → {a : ZMod (p ^ 2) // π a = 0} := fun k =>
      ⟨(p * k.val : ℕ), by
        have hcast : π ((p * k.val : ℕ) : ZMod (p ^ 2)) = ((p * k.val : ℕ) : ZMod p) := by
          simp [π]
        rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro k₁ k₂ h
        have hv : ((p * k₁.val : ℕ) : ZMod (p ^ 2)).val = ((p * k₂.val : ℕ) : ZMod (p ^ 2)).val :=
          congrArg (fun x => x.val.val) h
        have hlt1 : p * k₁.val < p ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_left k₁.val_lt hp.pos
        have hlt2 : p * k₂.val < p ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_left k₂.val_lt hp.pos
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
        exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.pos hv)
      · rintro ⟨a, ha⟩
        have hcast : π a = (a.val : ZMod p) := by
          simp [π]
        have hdvd : p ∣ a.val := (ZMod.natCast_eq_zero_iff a.val p).mp (hcast ▸ ha)
        obtain ⟨q, hq⟩ := hdvd
        have hqlt : q < p := by
          have : p * q < p * p := by rw [← hq, ← sq]; exact a.val_lt
          exact Nat.lt_of_mul_lt_mul_left this
        refine ⟨(q : ZMod p), Subtype.ext ?_⟩
        change ((p * (q : ZMod p).val : ℕ) : ZMod (p ^ 2)) = a
        rw [ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
    rw [← Fintype.card_of_bijective hf_bij, ZMod.card]
  have hbad_card :
      Fintype.card {u : QuadRing (ZMod (p ^ 2)) D // (π u.re, π u.im) = (0, 0)} = p ^ 2 := by
    let ebad : {u : QuadRing (ZMod (p ^ 2)) D // (π u.re, π u.im) = (0, 0)} ≃
        {a : ZMod (p ^ 2) // π a = 0} × {b : ZMod (p ^ 2) // π b = 0} :=
      { toFun := fun u => (⟨u.val.re, congrArg Prod.fst u.property⟩,
          ⟨u.val.im, congrArg Prod.snd u.property⟩)
        invFun := fun ab => ⟨⟨ab.1.val, ab.2.val⟩, Prod.ext ab.1.property ab.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr ebad, Fintype.card_prod, hker_card, sq]
  have hcardR : Fintype.card (QuadRing (ZMod (p ^ 2)) D) = p ^ 4 := by
    rw [Fintype.card_congr QuadRing.toProdAddEquiv.toEquiv, Fintype.card_prod, ZMod.card]
    ring
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl, hcardR, hbad_card]
  have h1le : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hle : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 4)
  zify [h1le, hle]
  ring

end QuadRing

/-! ### Part 3: Helper lemmas for `ZMod p`-linearity and cyclic actions -/

section Helpers

/-- Any additive automorphism of a `ZMod p`-module is `ZMod p`-linear. -/
def addEquivToZModLinearEquiv {p : ℕ} [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] (f : W ≃+ W) : W ≃ₗ[ZMod p] W where
  toAddEquiv := f
  map_smul' c w := by
    have hc : ∀ (r : ZMod p) (v : W), r • v = r.val • v := fun r v => by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [hc, hc, RingHom.id_apply]
    exact map_nsmul f c.val w

/-- Construct a nontrivial homomorphism `Multiplicative (ZMod x) →* H` from an element
of prime order `x`. -/
lemma exists_nontrivial_hom_of_orderOf {H : Type*} [Group H] {x : ℕ} (hx : x.Prime)
    {τ : H} (hord : orderOf τ = x) :
    ∃ ρ : Multiplicative (ZMod x) →* H, ρ ≠ 1 := by
  have : Fact x.Prime := ⟨hx⟩
  have hpow : τ ^ x = 1 := by rw [← hord, pow_orderOf_eq_one]
  let ρ : Multiplicative (ZMod x) →* H :=
    { toFun := fun a => τ ^ a.toAdd.val
      map_one' := by simp
      map_mul' := fun a b => by
        change τ ^ ((a.toAdd + b.toAdd : ZMod x).val) = τ ^ a.toAdd.val * τ ^ b.toAdd.val
        rw [← pow_add, ZMod.val_add]
        have hmod := Nat.div_add_mod (a.toAdd.val + b.toAdd.val) x
        calc τ ^ ((a.toAdd.val + b.toAdd.val) % x)
            = 1 * τ ^ ((a.toAdd.val + b.toAdd.val) % x) := (one_mul _).symm
          _ = (τ ^ x) ^ ((a.toAdd.val + b.toAdd.val) / x) *
                τ ^ ((a.toAdd.val + b.toAdd.val) % x) := by rw [hpow, one_pow]
          _ = τ ^ (x * ((a.toAdd.val + b.toAdd.val) / x) +
                (a.toAdd.val + b.toAdd.val) % x) := by rw [← pow_mul, ← pow_add]
          _ = τ ^ (a.toAdd.val + b.toAdd.val) := by rw [hmod] }
  refine ⟨ρ, ?_⟩
  intro h1
  have hval := DFunLike.congr_fun h1 (Multiplicative.ofAdd (1 : ZMod x))
  have hone : ((1 : ZMod x).val) = 1 := ZMod.val_one x
  have hτ1 : τ = 1 := by
    simpa [ρ, hone] using hval
  exact hx.ne_one (by simpa [hτ1] using hord.symm)

lemma natCard_multiplicative_zmod (x : ℕ) [NeZero x] :
    Nat.card (Multiplicative (ZMod x)) = x := by
  change Nat.card (ZMod x) = x
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma prime_ne_two_of_gt_three {p : ℕ} (hp3 : 3 < p) : p ≠ 2 := by omega

lemma dvd_sq_sub_one_of_dvd_add_one {p x : ℕ} (hp : p.Prime) (hxdvd : x ∣ p + 1) :
    x ∣ p ^ 2 - 1 := by
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have h1 : 1 ≤ p := hp.one_le
    zify [h1, Nat.one_le_pow 2 p hp.pos]
    ring
  rw [hfac]
  exact dvd_mul_of_dvd_right hxdvd (p - 1)

lemma finrank_prod_zmod (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

end Helpers

/-! ### Part 4: Concrete model `M2 = ZMod (p^2) × ZMod (p^2)` (`counts 2`) -/

section Model2

abbrev M2 (p : ℕ) := ZMod (p ^ 2) × ZMod (p ^ 2)
abbrev K2 (p : ℕ) := Multiplicative (M2 p)

variable {p x : ℕ} [Fact p.Prime]

/-- Existence of a nontrivial `A`-action on `K2 p`. -/
theorem exists_nontrivial_K2 (hp3 : 3 < p) (hx : x.Prime) (hxdvd : x ∣ p + 1) :
    ∃ ρ : Multiplicative (ZMod x) →* MulAut (K2 p), ρ ≠ 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨d, hd⟩ := exists_nonsquare_zmod (p := p) (prime_ne_two_of_gt_three hp3)
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  let D : ZMod (p ^ 2) := (d.val : ZMod (p ^ 2))
  have hπD : π D = d := by
    have h1 : π (d.val : ZMod (p ^ 2)) = (d.val : ZMod p) := by simp [π]
    rw [h1, ZMod.natCast_zmod_val]
  have hD : ∀ t : ZMod p, t ^ 2 ≠ π D := by simpa [hπD] using hd
  have hcard : Nat.card (QuadRing (ZMod (p ^ 2)) D)ˣ = p ^ 2 * (p ^ 2 - 1) :=
    card_units_quadRing_zmod_sq hD
  have hxdvd' : x ∣ Nat.card (QuadRing (ZMod (p ^ 2)) D)ˣ := by
    rw [hcard]
    exact dvd_mul_of_dvd_right (dvd_sq_sub_one_of_dvd_add_one hp hxdvd) (p ^ 2)
  have : Fact x.Prime := ⟨hx⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (QuadRing (ZMod (p ^ 2)) D)ˣ) x hxdvd'
  have hord : orderOf (QuadRing.unitToMulAut u) = x := by
    rw [orderOf_injective QuadRing.unitToMulAut QuadRing.unitToMulAut_injective u, hu]
  exact exists_nontrivial_hom_of_orderOf hx hord

/-- The `p`-th power subgroup `K2^p` of `K2 p`. -/
def B2 (p : ℕ) : Subgroup (K2 p) where
  carrier := {g | ∃ h : K2 p, h ^ p = g}
  mul_mem' := by
    rintro _ _ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
    exact ⟨h₁ * h₂, mul_pow h₁ h₂ p⟩
  one_mem' := ⟨1, one_pow p⟩
  inv_mem' := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h⁻¹, inv_pow h p⟩

omit [Fact p.Prime] in
lemma mem_B2_iff (g : K2 p) : g ∈ B2 p ↔ ∃ m : M2 p, p • m = g.toAdd := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.toAdd, rfl⟩
  · rintro ⟨m, hm⟩
    exact ⟨Multiplicative.ofAdd m, by
      apply Multiplicative.toAdd.injective
      simpa using hm⟩

lemma mem_B2_iff_proj (g : K2 p) :
    g ∈ B2 p ↔
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) g.toAdd.1 = 0 ∧
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) g.toAdd.2 = 0 := by
  have hp : p.Prime := Fact.out
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hsingle : ∀ a : ZMod (p ^ 2), (∃ c : ZMod (p ^ 2), p • c = a) ↔ π a = 0 := by
    intro a
    constructor
    · rintro ⟨c, rfl⟩
      rw [nsmul_eq_mul, map_mul]
      have : π (p : ZMod (p ^ 2)) = 0 := by simp [π]
      rw [this, zero_mul]
    · intro ha
      have hcast : π a = (a.val : ZMod p) := by
        simp [π]
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff a.val p).mp (hcast ▸ ha)
      refine ⟨(q : ZMod (p ^ 2)), ?_⟩
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
  rw [mem_B2_iff]
  constructor
  · rintro ⟨⟨c₁, c₂⟩, hm⟩
    have h1 : p • c₁ = g.toAdd.1 := congrArg Prod.fst hm
    have h2 : p • c₂ = g.toAdd.2 := congrArg Prod.snd hm
    exact ⟨(hsingle _).mp ⟨c₁, h1⟩, (hsingle _).mp ⟨c₂, h2⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨c₁, hc₁⟩ := (hsingle _).mpr h1
    obtain ⟨c₂, hc₂⟩ := (hsingle _).mpr h2
    exact ⟨(c₁, c₂), Prod.ext hc₁ hc₂⟩

lemma card_B2 : Nat.card (B2 p) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let f : ZMod p × ZMod p → B2 p := fun w =>
    ⟨Multiplicative.ofAdd ((p * w.1.val : ℕ), (p * w.2.val : ℕ)), by
      rw [mem_B2_iff]
      refine ⟨(w.1.val, w.2.val), Prod.ext ?_ ?_⟩ <;>
        simp [nsmul_eq_mul, Nat.cast_mul]⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro w₁ w₂ h
      have h1 : ((p * w₁.1.val : ℕ) : ZMod (p ^ 2)).val = ((p * w₂.1.val : ℕ) : ZMod (p ^ 2)).val :=
        congrArg (fun x => x.val.toAdd.1.val) h
      have h2 : ((p * w₁.2.val : ℕ) : ZMod (p ^ 2)).val = ((p * w₂.2.val : ℕ) : ZMod (p ^ 2)).val :=
        congrArg (fun x => x.val.toAdd.2.val) h
      have hlt : ∀ u : ZMod p, p * u.val < p ^ 2 := fun u => by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_left u.val_lt hp.pos
      rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_natCast_of_lt (hlt _)] at h1 h2
      exact Prod.ext
        (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.pos h1))
        (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.pos h2))
    · rintro ⟨g, hg⟩
      obtain ⟨h1, h2⟩ := (mem_B2_iff_proj g).mp hg
      let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      have extract : ∀ a : ZMod (p ^ 2), π a = 0 → ∃ u : ZMod p, ((p * u.val : ℕ) : ZMod (p ^ 2)) = a := by
        intro a ha
        have hcast : π a = (a.val : ZMod p) := by
          simp [π]
        obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff a.val p).mp (hcast ▸ ha)
        have hqlt : q < p := by
          have : p * q < p * p := by rw [← hq, ← sq]; exact a.val_lt
          exact Nat.lt_of_mul_lt_mul_left this
        refine ⟨(q : ZMod p), ?_⟩
        rw [ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
      obtain ⟨u₁, hu₁⟩ := extract g.toAdd.1 h1
      obtain ⟨u₂, hu₂⟩ := extract g.toAdd.2 h2
      refine ⟨(u₁, u₂), Subtype.ext ?_⟩
      apply Multiplicative.toAdd.injective
      exact Prod.ext hu₁ hu₂
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_zmod, sq]

omit [Fact p.Prime] in
lemma map_B2_eq (τ : MulAut (K2 p)) (g : K2 p) (hg : g ∈ B2 p) : τ g ∈ B2 p := by
  rcases hg with ⟨h, rfl⟩
  exact ⟨τ h, (map_pow τ h p).symm⟩

/-- Reduction mod `p` from `M2 p` to `ZMod p × ZMod p`. -/
def proj2 (p : ℕ) : M2 p →+ ZMod p × ZMod p where
  toFun m :=
    (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) m.1,
     ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) m.2)
  map_zero' := by simp
  map_add' _ _ := by simp

/-- Lift a vector in `ZMod p × ZMod p` to `M2 p`. -/
def lift2 (p : ℕ) (w : ZMod p × ZMod p) : M2 p :=
  ((w.1.val : ZMod (p ^ 2)), (w.2.val : ZMod (p ^ 2)))

lemma proj2_lift2 (w : ZMod p × ZMod p) : proj2 p (lift2 p w) = w := by
  refine Prod.ext ?_ ?_
  · change ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (w.1.val : ZMod (p ^ 2)) = w.1
    rw [map_natCast, ZMod.natCast_zmod_val]
  · change ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (w.2.val : ZMod (p ^ 2)) = w.2
    rw [map_natCast, ZMod.natCast_zmod_val]

lemma proj2_eq_zero_iff (m : M2 p) : proj2 p m = 0 ↔ Multiplicative.ofAdd m ∈ B2 p := by
  rw [mem_B2_iff_proj]
  exact Prod.ext_iff

lemma proj2_aut_congr (τ : MulAut (K2 p)) {m₁ m₂ : M2 p} (h : proj2 p m₁ = proj2 p m₂) :
    proj2 p (τ (Multiplicative.ofAdd m₁)).toAdd =
    proj2 p (τ (Multiplicative.ofAdd m₂)).toAdd := by
  have hsub : proj2 p (m₁ - m₂) = 0 := by rw [map_sub, h, sub_self]
  have hmem : Multiplicative.ofAdd (m₁ - m₂) ∈ B2 p := (proj2_eq_zero_iff _).mp hsub
  have hmem' : τ (Multiplicative.ofAdd (m₁ - m₂)) ∈ B2 p := map_B2_eq τ _ hmem
  have hmem'' : Multiplicative.ofAdd (τ (Multiplicative.ofAdd (m₁ - m₂))).toAdd ∈ B2 p := by
    rwa [ofAdd_toAdd]
  have h0 : proj2 p (τ (Multiplicative.ofAdd (m₁ - m₂))).toAdd = 0 :=
    (proj2_eq_zero_iff _).mpr hmem''
  have htoAdd : (τ (Multiplicative.ofAdd (m₁ - m₂))).toAdd =
      (τ (Multiplicative.ofAdd m₁)).toAdd - (τ (Multiplicative.ofAdd m₂)).toAdd := by
    have : Multiplicative.ofAdd (m₁ - m₂) =
        Multiplicative.ofAdd m₁ * (Multiplicative.ofAdd m₂)⁻¹ := by
      apply Multiplicative.toAdd.injective
      simp [sub_eq_add_neg]
    rw [this, map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg]
  rw [htoAdd, map_sub, sub_eq_zero] at h0
  exact h0

/-- The induced action of `MulAut (K2 p)` on the plane `ZMod p × ZMod p = G2 / pG2`. -/
def rep2 : MulAut (K2 p) →* ((ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) where
  toFun τ :=
    addEquivToZModLinearEquiv
      { toFun := fun w => proj2 p (τ (Multiplicative.ofAdd (lift2 p w))).toAdd
        invFun := fun w => proj2 p (τ.symm (Multiplicative.ofAdd (lift2 p w))).toAdd
        left_inv := fun w => by
          dsimp only
          have h1 := proj2_aut_congr τ.symm
            (proj2_lift2 (proj2 p (τ (Multiplicative.ofAdd (lift2 p w))).toAdd))
          rw [h1, ofAdd_toAdd, τ.symm_apply_apply, toAdd_ofAdd, proj2_lift2]
        right_inv := fun w => by
          dsimp only
          have h1 := proj2_aut_congr τ
            (proj2_lift2 (proj2 p (τ.symm (Multiplicative.ofAdd (lift2 p w))).toAdd))
          rw [h1, ofAdd_toAdd, τ.apply_symm_apply, toAdd_ofAdd, proj2_lift2]
        map_add' := fun w₁ w₂ => by
          have h1 : proj2 p (lift2 p (w₁ + w₂)) = proj2 p (lift2 p w₁ + lift2 p w₂) := by
            rw [map_add, proj2_lift2, proj2_lift2, proj2_lift2]
          rw [proj2_aut_congr τ h1, ofAdd_add, map_mul, toAdd_mul, map_add] }
  map_one' := by
    ext w
    · exact congrArg Prod.fst (proj2_lift2 w)
    · exact congrArg Prod.snd (proj2_lift2 w)
  map_mul' τ₁ τ₂ := by
    ext w
    · have h1 := proj2_aut_congr τ₁
        (proj2_lift2 (proj2 p (τ₂ (Multiplicative.ofAdd (lift2 p w))).toAdd))
      exact congrArg Prod.fst h1.symm
    · have h1 := proj2_aut_congr τ₁
        (proj2_lift2 (proj2 p (τ₂ (Multiplicative.ofAdd (lift2 p w))).toAdd))
      exact congrArg Prod.snd h1.symm

lemma rep2_apply (τ : MulAut (K2 p)) (m : M2 p) :
    rep2 τ (proj2 p m) = proj2 p (τ (Multiplicative.ofAdd m)).toAdd := by
  change proj2 p (τ (Multiplicative.ofAdd (lift2 p (proj2 p m)))).toAdd =
    proj2 p (τ (Multiplicative.ofAdd m)).toAdd
  exact proj2_aut_congr τ (proj2_lift2 (proj2 p m))

lemma no_prime_order_in_ker_rep2 (hx : x.Prime) (hndvd : ¬ x ∣ p * (p - 1)) :
    ∀ τ : MulAut (K2 p), orderOf τ = x → τ ∉ (rep2 (p := p)).ker := by
  have hp : p.Prime := Fact.out
  intro τ hord hker
  have hpow : τ ^ x = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hcop : x.Coprime (Nat.card (B2 p)) := by
    rw [card_B2]
    exact ((hx.coprime_iff_not_dvd.mpr hndvd).coprime_dvd_right (dvd_mul_right p (p - 1))).pow_right 2
  have hcoset : ∀ g : K2 p, g⁻¹ * τ g ∈ B2 p := by
    intro g
    have h1 : rep2 τ (proj2 p g.toAdd) = proj2 p g.toAdd := by
      rw [MonoidHom.mem_ker.mp hker]
      rfl
    rw [rep2_apply, ofAdd_toAdd] at h1
    have h0 : proj2 p ((τ g).toAdd - g.toAdd) = 0 := by rw [map_sub, h1, sub_self]
    have hmem := (proj2_eq_zero_iff _).mp h0
    have heq : Multiplicative.ofAdd ((τ g).toAdd - g.toAdd) = g⁻¹ * τ g := by
      apply Multiplicative.toAdd.injective
      simp [sub_eq_add_neg, add_comm]
    rwa [heq] at hmem
  have hfix : ∀ b ∈ B2 p, τ b = b := by
    rintro b ⟨h, rfl⟩
    obtain ⟨c, hc⟩ := hcoset h
    have hτh : τ h = h * c ^ p := by
      rw [hc]
      simp
    have hcp2 : (c ^ p) ^ p = 1 := by
      rw [← pow_mul, ← sq]
      apply Multiplicative.toAdd.injective
      change (p ^ 2) • c.toAdd = 0
      refine Prod.ext ?_ ?_ <;>
        change (p ^ 2) • _ = (0 : ZMod (p ^ 2)) <;>
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [map_pow, hτh, mul_pow, hcp2, mul_one]
  have hτ1 : τ = 1 := SeriesAction.eq_one_of_fixed_subgroup_and_cosets (B2 p) hpow hcop hfix hcoset
  exact hx.ne_one (by simpa [hτ1] using hord.symm)

/-- Uniqueness (single orbit) of nontrivial `A`-actions on `K2 p`. -/
theorem compatible_K2 (hx : x.Prime) (hndvd : ¬ x ∣ p * (p - 1))
    {ρ σ : Multiplicative (ZMod x) →* MulAut (K2 p)} (hρ : ρ ≠ 1) (hσ : σ ≠ 1) :
    ∃ (α : MulAut (K2 p)) (β : MulAut (Multiplicative (ZMod x))), A3.Compatible ρ σ α β := by
  have : Fact x.Prime := ⟨hx⟩
  have : NeZero x := ⟨hx.ne_zero⟩
  have hfree := SeriesAction.free_of_no_prime_order_in_ker hx hndvd (finrank_prod_zmod p)
    (rep2 (p := p)) (no_prime_order_in_ker_rep2 hx hndvd)
  have hchar := SeriesAction.actor_cast_ne_zero (p := p) hx hndvd
  exact PlaneOrbit.compatible (rep2 (p := p)) hfree hchar (natCard_multiplicative_zmod x) hρ hσ

end Model2

/-! ### Part 5: Concrete model `M1 = ZMod (p^2) × (ZMod p × ZMod p)` (`counts 1`) -/

section Model1

abbrev M1 (p : ℕ) := ZMod (p ^ 2) × (ZMod p × ZMod p)
abbrev K1 (p : ℕ) := Multiplicative (M1 p)

variable {p x : ℕ} [Fact p.Prime]

/-- Existence of a nontrivial `A`-action on `K1 p`. -/
theorem exists_nontrivial_K1 (hp3 : 3 < p) (hx : x.Prime) (hxdvd : x ∣ p + 1) :
    ∃ ρ : Multiplicative (ZMod x) →* MulAut (K1 p), ρ ≠ 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨d, hd⟩ := exists_nonsquare_zmod (p := p) (prime_ne_two_of_gt_three hp3)
  have hcard : Nat.card (QuadRing (ZMod p) d)ˣ = p ^ 2 - 1 := card_units_quadRing_zmod hd
  have hxdvd' : x ∣ Nat.card (QuadRing (ZMod p) d)ˣ := by
    rw [hcard]
    exact dvd_sq_sub_one_of_dvd_add_one hp hxdvd
  have : Fact x.Prime := ⟨hx⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (QuadRing (ZMod p) d)ˣ) x hxdvd'
  let emb : MulAut (Multiplicative (ZMod p × ZMod p)) →* MulAut (K1 p) :=
    { toFun := fun φ =>
        { toFun := fun g => Multiplicative.ofAdd (g.toAdd.1, (φ (Multiplicative.ofAdd g.toAdd.2)).toAdd)
          invFun := fun g => Multiplicative.ofAdd (g.toAdd.1, (φ.symm (Multiplicative.ofAdd g.toAdd.2)).toAdd)
          left_inv := fun g => by
            apply Multiplicative.toAdd.injective
            ext <;> simp
          right_inv := fun g => by
            apply Multiplicative.toAdd.injective
            ext <;> simp
          map_mul' := fun g₁ g₂ => by
            apply Multiplicative.toAdd.injective
            change (g₁.toAdd.1 + g₂.toAdd.1,
              (φ (Multiplicative.ofAdd (g₁.toAdd.2 + g₂.toAdd.2))).toAdd) =
              (g₁.toAdd.1 + g₂.toAdd.1,
              (φ (Multiplicative.ofAdd g₁.toAdd.2)).toAdd +
              (φ (Multiplicative.ofAdd g₂.toAdd.2)).toAdd)
            rw [ofAdd_add, map_mul, toAdd_mul] }
      map_one' := by
        apply MulEquiv.ext
        intro g
        apply Multiplicative.toAdd.injective
        change (g.toAdd.1, (Multiplicative.ofAdd g.toAdd.2).toAdd) = g.toAdd
        simp
      map_mul' := fun φ₁ φ₂ => by
        apply MulEquiv.ext
        intro g
        apply Multiplicative.toAdd.injective
        change (g.toAdd.1, (φ₁ (φ₂ (Multiplicative.ofAdd g.toAdd.2))).toAdd) =
          (g.toAdd.1, (φ₁ (Multiplicative.ofAdd (φ₂ (Multiplicative.ofAdd g.toAdd.2)).toAdd)).toAdd)
        simp }
  have hemb_inj : Function.Injective emb := by
    intro φ₁ φ₂ h
    apply MulEquiv.ext
    intro w
    have hg := DFunLike.congr_fun h (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w.toAdd))
    have h2 : (φ₁ w).toAdd = (φ₂ w).toAdd := by
      simpa [emb] using congrArg (fun z : K1 p => z.toAdd.2) hg
    exact Multiplicative.toAdd.injective h2
  have hord : orderOf (emb (QuadRing.unitToMulAut u)) = x := by
    rw [orderOf_injective emb hemb_inj,
      orderOf_injective QuadRing.unitToMulAut QuadRing.unitToMulAut_injective u, hu]
  exact exists_nontrivial_hom_of_orderOf hx hord

/-- The `p`-th power subgroup `K1^p` of `K1 p`, of order `p`. -/
def B1Low (p : ℕ) : Subgroup (K1 p) where
  carrier := {g | ∃ h : K1 p, h ^ p = g}
  mul_mem' := by
    rintro _ _ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
    exact ⟨h₁ * h₂, mul_pow h₁ h₂ p⟩
  one_mem' := ⟨1, one_pow p⟩
  inv_mem' := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h⁻¹, inv_pow h p⟩

/-- The `p`-torsion subgroup `K1[p]` of `K1 p`, of order `p^3`. -/
def B1Mid (p : ℕ) : Subgroup (K1 p) where
  carrier := {g | g ^ p = 1}
  mul_mem' := fun {a b} ha hb => by
    change (a * b) ^ p = 1
    rw [mul_pow, ha, hb, one_mul]
  one_mem' := one_pow p
  inv_mem' := fun {a} ha => by
    change a⁻¹ ^ p = 1
    rw [inv_pow, ha, inv_one]

lemma mem_B1Low_iff (g : K1 p) :
    g ∈ B1Low p ↔
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) g.toAdd.1 = 0 ∧ g.toAdd.2 = 0 := by
  have hp : p.Prime := Fact.out
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  constructor
  · rintro ⟨h, rfl⟩
    have h1 : (h ^ p).toAdd.1 = p • h.toAdd.1 := rfl
    have h2 : (h ^ p).toAdd.2 = p • h.toAdd.2 := rfl
    refine ⟨?_, ?_⟩
    · rw [h1, nsmul_eq_mul, map_mul]
      have : π (p : ZMod (p ^ 2)) = 0 := by simp [π]
      rw [this, zero_mul]
    · rw [h2]
      ext <;> simp [nsmul_eq_mul]
  · rintro ⟨h1, h2⟩
    have hcast : π g.toAdd.1 = (g.toAdd.1.val : ZMod p) := by
      simp [π]
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff g.toAdd.1.val p).mp (hcast ▸ h1)
    refine ⟨Multiplicative.ofAdd ((q : ZMod (p ^ 2)), (0, 0)), ?_⟩
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ ?_
    · change p • (q : ZMod (p ^ 2)) = g.toAdd.1
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
    · change p • ((0 : ZMod p), (0 : ZMod p)) = g.toAdd.2
      simp [h2]

lemma mem_B1Mid_iff (g : K1 p) :
    g ∈ B1Mid p ↔ ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) g.toAdd.1 = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  change g ^ p = 1 ↔ π g.toAdd.1 = 0
  have h1 : g ^ p = 1 ↔ p • g.toAdd.1 = 0 := by
    constructor
    · intro hg
      have := congrArg (fun z : K1 p => z.toAdd.1) hg
      exact this
    · intro ha
      apply Multiplicative.toAdd.injective
      refine Prod.ext ha ?_
      change p • g.toAdd.2 = 0
      ext <;> simp [nsmul_eq_mul]
  rw [h1, nsmul_eq_mul]
  have hcast : π g.toAdd.1 = (g.toAdd.1.val : ZMod p) := by
    simp [π]
  rw [hcast, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hpa
    have hmul : ((p * g.toAdd.1.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      simpa [Nat.cast_mul] using hpa
    have hdvd : p ^ 2 ∣ p * g.toAdd.1.val := (ZMod.natCast_eq_zero_iff _ _).mp hmul
    have hp2 : p * p ∣ p * g.toAdd.1.val := by simpa [sq] using hdvd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2
  · rintro ⟨q, hq⟩
    have hmul : ((p * g.toAdd.1.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [hq, ← mul_assoc, ← sq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    simpa [Nat.cast_mul] using hmul

lemma B1Low_le_B1Mid : B1Low p ≤ B1Mid p := by
  intro g hg
  rw [mem_B1Mid_iff]
  exact ((mem_B1Low_iff g).mp hg).1

lemma card_B1Low : Nat.card (B1Low p) = p := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let f : ZMod p → B1Low p := fun u =>
    ⟨Multiplicative.ofAdd (((p * u.val : ℕ) : ZMod (p ^ 2)), (0, 0)), by
      rw [mem_B1Low_iff]
      refine ⟨?_, rfl⟩
      simp⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u₁ u₂ h
      have hv : ((p * u₁.val : ℕ) : ZMod (p ^ 2)).val = ((p * u₂.val : ℕ) : ZMod (p ^ 2)).val :=
        congrArg (fun x => x.val.toAdd.1.val) h
      have hlt : ∀ u : ZMod p, p * u.val < p ^ 2 := fun u => by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_left u.val_lt hp.pos
      rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_natCast_of_lt (hlt _)] at hv
      exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.pos hv)
    · rintro ⟨g, hg⟩
      obtain ⟨h1, h2⟩ := (mem_B1Low_iff g).mp hg
      let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      have hcast : π g.toAdd.1 = (g.toAdd.1.val : ZMod p) := by
        simp [π]
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff g.toAdd.1.val p).mp (hcast ▸ h1)
      have hqlt : q < p := by
        have : p * q < p * p := by rw [← hq, ← sq]; exact g.toAdd.1.val_lt
        exact Nat.lt_of_mul_lt_mul_left this
      refine ⟨(q : ZMod p), Subtype.ext ?_⟩
      apply Multiplicative.toAdd.injective
      refine Prod.ext ?_ h2.symm
      change ((p * (q : ZMod p).val : ℕ) : ZMod (p ^ 2)) = g.toAdd.1
      rw [ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_zmod]

lemma card_B1Mid : Nat.card (B1Mid p) = p ^ 3 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let f : ZMod p × (ZMod p × ZMod p) → B1Mid p := fun x =>
    ⟨Multiplicative.ofAdd (((p * x.1.val : ℕ) : ZMod (p ^ 2)), x.2), by
      rw [mem_B1Mid_iff]
      simp⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ h
      have hv : ((p * x₁.1.val : ℕ) : ZMod (p ^ 2)).val = ((p * x₂.1.val : ℕ) : ZMod (p ^ 2)).val :=
        congrArg (fun z => z.val.toAdd.1.val) h
      have hw : x₁.2 = x₂.2 := congrArg (fun z => z.val.toAdd.2) h
      have hlt : ∀ u : ZMod p, p * u.val < p ^ 2 := fun u => by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_left u.val_lt hp.pos
      rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_natCast_of_lt (hlt _)] at hv
      exact Prod.ext (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.pos hv)) hw
    · rintro ⟨g, hg⟩
      have h1 := (mem_B1Mid_iff g).mp hg
      let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      have hcast : π g.toAdd.1 = (g.toAdd.1.val : ZMod p) := by
        simp [π]
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff g.toAdd.1.val p).mp (hcast ▸ h1)
      have hqlt : q < p := by
        have : p * q < p * p := by rw [← hq, ← sq]; exact g.toAdd.1.val_lt
        exact Nat.lt_of_mul_lt_mul_left this
      refine ⟨((q : ZMod p), g.toAdd.2), Subtype.ext ?_⟩
      apply Multiplicative.toAdd.injective
      refine Prod.ext ?_ rfl
      change ((p * (q : ZMod p).val : ℕ) : ZMod (p ^ 2)) = g.toAdd.1
      rw [ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

omit [Fact p.Prime] in
lemma card_K1 : Nat.card (K1 p) = p ^ 4 := by
  change Nat.card (M1 p) = p ^ 4
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  ring

lemma card_quot_B1Mid : Nat.card (K1 p ⧸ B1Mid p) = p := by
  have hp : p.Prime := Fact.out
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (B1Mid p)
  rw [card_K1, card_B1Mid] at hlag
  have hpow : p ^ 4 = p * p ^ 3 := by ring
  rw [hpow] at hlag
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) hlag.symm

lemma B1Low_stable (τ : MulAut (K1 p)) : (B1Low p).map τ.toMonoidHom = B1Low p := by
  ext g
  constructor
  · rintro ⟨a, ⟨h, rfl⟩, rfl⟩
    exact ⟨τ h, (map_pow τ h p).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(τ.symm h) ^ p, ⟨τ.symm h, rfl⟩, by rw [MulEquiv.coe_toMonoidHom, map_pow, τ.apply_symm_apply]⟩

lemma B1Mid_stable (τ : MulAut (K1 p)) : (B1Mid p).map τ.toMonoidHom = B1Mid p := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    change (τ a) ^ p = 1
    rw [← map_pow, ha, map_one]
  · intro hg
    refine ⟨τ.symm g, ?_, τ.apply_symm_apply g⟩
    change (τ.symm g) ^ p = 1
    rw [← map_pow, hg, map_one]

/-- Action of `MulAut (K1 p)` on the characteristic plane `ZMod p × ZMod p ≃ K1[p] / K1^p`. -/
def rep1 : MulAut (K1 p) →* ((ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) where
  toFun τ :=
    addEquivToZModLinearEquiv
      { toFun := fun w => (τ (Multiplicative.ofAdd (0, w))).toAdd.2
        invFun := fun w => (τ.symm (Multiplicative.ofAdd (0, w))).toAdd.2
        left_inv := fun w => by
          dsimp only
          let m := (τ (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w))).toAdd
          have hm : Multiplicative.ofAdd m ∈ B1Mid p := by
            have h0 : Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w) ∈ B1Mid p := by
              rw [mem_B1Mid_iff]; simp
            rw [← B1Mid_stable τ]
            exact ⟨_, h0, rfl⟩
          have ha_low : Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p))) ∈ B1Low p := by
            rw [mem_B1Low_iff]
            exact ⟨(mem_B1Mid_iff (Multiplicative.ofAdd m)).mp hm, rfl⟩
          have ha_low' : τ.symm (Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p)))) ∈ B1Low p := by
            rw [← B1Low_stable τ.symm]
            exact ⟨_, ha_low, rfl⟩
          have ha_snd : (τ.symm (Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p))))).toAdd.2 = 0 :=
            ((mem_B1Low_iff _).mp ha_low').2
          have hdecomp : Multiplicative.ofAdd m =
              Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p))) *
              Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), m.2) := by
            apply Multiplicative.toAdd.injective
            exact Prod.ext (by simp) (by simp)
          have hEq : Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w) =
              τ.symm (Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p)))) *
              τ.symm (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), m.2)) := by
            rw [← map_mul, ← hdecomp, ofAdd_toAdd, τ.symm_apply_apply]
          have hsnd := congrArg (fun z : K1 p => z.toAdd.2) hEq
          simpa [ha_snd] using hsnd.symm
        right_inv := fun w => by
          dsimp only
          let m := (τ.symm (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w))).toAdd
          have hm : Multiplicative.ofAdd m ∈ B1Mid p := by
            have h0 : Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w) ∈ B1Mid p := by
              rw [mem_B1Mid_iff]; simp
            rw [← B1Mid_stable τ.symm]
            exact ⟨_, h0, rfl⟩
          have ha_low : Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p))) ∈ B1Low p := by
            rw [mem_B1Low_iff]
            exact ⟨(mem_B1Mid_iff (Multiplicative.ofAdd m)).mp hm, rfl⟩
          have ha_low' : τ (Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p)))) ∈ B1Low p := by
            rw [← B1Low_stable τ]
            exact ⟨_, ha_low, rfl⟩
          have ha_snd : (τ (Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p))))).toAdd.2 = 0 :=
            ((mem_B1Low_iff _).mp ha_low').2
          have hdecomp : Multiplicative.ofAdd m =
              Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p))) *
              Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), m.2) := by
            apply Multiplicative.toAdd.injective
            exact Prod.ext (by simp) (by simp)
          have hEq : Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w) =
              τ (Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p)))) *
              τ (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), m.2)) := by
            rw [← map_mul, ← hdecomp, ofAdd_toAdd, τ.apply_symm_apply]
          have hsnd := congrArg (fun z : K1 p => z.toAdd.2) hEq
          simpa [ha_snd] using hsnd.symm
        map_add' := fun w₁ w₂ => by
          have : Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w₁ + w₂) =
              Multiplicative.ofAdd (0, w₁) * Multiplicative.ofAdd (0, w₂) := by
            apply Multiplicative.toAdd.injective
            simp
          rw [this, map_mul, toAdd_mul, Prod.snd_add] }
  map_one' := by ext w <;> rfl
  map_mul' τ₁ τ₂ := by
    apply LinearEquiv.ext
    intro w
    let m := (τ₂ (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w))).toAdd
    have hm : Multiplicative.ofAdd m ∈ B1Mid p := by
      have h0 : Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w) ∈ B1Mid p := by
        rw [mem_B1Mid_iff]; simp
      rw [← B1Mid_stable τ₂]
      exact ⟨_, h0, rfl⟩
    have ha_low : Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p))) ∈ B1Low p := by
      rw [mem_B1Low_iff]
      exact ⟨(mem_B1Mid_iff (Multiplicative.ofAdd m)).mp hm, rfl⟩
    have ha_low' : τ₁ (Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p)))) ∈ B1Low p := by
      rw [← B1Low_stable τ₁]
      exact ⟨_, ha_low, rfl⟩
    have ha_snd : (τ₁ (Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p))))).toAdd.2 = 0 :=
      ((mem_B1Low_iff _).mp ha_low').2
    have hdecomp : τ₂ (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w)) =
        Multiplicative.ofAdd (m.1, ((0 : ZMod p), (0 : ZMod p))) *
        Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), m.2) := by
      apply Multiplicative.toAdd.injective
      exact Prod.ext (by simp [m]) (by simp [m])
    change (τ₁ (τ₂ (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), w)))).toAdd.2 =
      (τ₁ (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), m.2))).toAdd.2
    rw [hdecomp, map_mul, toAdd_mul, Prod.snd_add, ha_snd, zero_add]

lemma no_prime_order_in_ker_rep1 (hx : x.Prime) (hndvd : ¬ x ∣ p * (p - 1)) :
    ∀ τ : MulAut (K1 p), orderOf τ = x → τ ∉ (rep1 (p := p)).ker := by
  have hp : p.Prime := Fact.out
  intro τ hord hker
  have hpow : τ ^ x = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hcop : x.Coprime (p * (p - 1)) := hx.coprime_iff_not_dvd.mpr hndvd
  have hcop_p : x.Coprime p := hcop.coprime_dvd_right (dvd_mul_right p (p - 1))
  -- Step 1: τ fixes B1Low pointwise.
  have hfix_low : ∀ b ∈ B1Low p, τ b = b :=
    SeriesAction.fixed_prime_subgroup (B1Low p) (B1Low_stable τ) hp card_B1Low hpow hcop
  -- Step 2: τ restricts to B1Mid, fixes B1Low ≤ B1Mid, and fixes every coset of B1Low in B1Mid.
  let τMid : MulAut (B1Mid p) :=
    (τ.subgroupMap (B1Mid p)).trans (MulEquiv.subgroupCongr (B1Mid_stable τ))
  have hτMid_val : ∀ g : B1Mid p, (τMid g : K1 p) = τ (g : K1 p) := fun _ => rfl
  have hτMid_pow : τMid ^ x = 1 := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    have hiter : ∀ k : ℕ, ((τMid ^ k) g : K1 p) = (τ ^ k) (g : K1 p) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        calc ((τMid ^ (k + 1)) g : K1 p) = (τMid ((τMid ^ k) g) : K1 p) := by
              rw [pow_succ' τMid k, MulAut.mul_apply]
          _ = τ (((τMid ^ k) g : K1 p)) := hτMid_val _
          _ = τ ((τ ^ k) (g : K1 p)) := by rw [ih]
          _ = (τ ^ (k + 1)) (g : K1 p) := by rw [pow_succ' τ k, MulAut.mul_apply]
    simpa [hpow] using hiter x
  let C : Subgroup (B1Mid p) := (B1Low p).subgroupOf (B1Mid p)
  have hC_card : Nat.card C = p := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (B1Low_le_B1Mid (p := p))).toEquiv, card_B1Low]
  have hC_fix : ∀ c ∈ C, τMid c = c := fun c hc => Subtype.ext (hfix_low c.val hc)
  have hC_coset : ∀ g : B1Mid p, g⁻¹ * τMid g ∈ C := by
    intro g
    change (g : K1 p)⁻¹ * τ (g : K1 p) ∈ B1Low p
    have hg_mid : (g : K1 p) ∈ B1Mid p := g.property
    have hτg_mid : τ (g : K1 p) ∈ B1Mid p := by
      change (τ (g : K1 p)) ^ p = 1
      rw [← map_pow, hg_mid, map_one]
    have ha_low : Multiplicative.ofAdd ((g : K1 p).toAdd.1, ((0 : ZMod p), (0 : ZMod p))) ∈ B1Low p := by
      rw [mem_B1Low_iff]
      exact ⟨(mem_B1Mid_iff (g : K1 p)).mp hg_mid, rfl⟩
    have hdecomp : (g : K1 p) =
        Multiplicative.ofAdd ((g : K1 p).toAdd.1, ((0 : ZMod p), (0 : ZMod p))) *
        Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), (g : K1 p).toAdd.2) := by
      apply Multiplicative.toAdd.injective
      exact Prod.ext (by simp) (by simp)
    have hker_w : (τ (Multiplicative.ofAdd (0, (g : K1 p).toAdd.2))).toAdd.2 = (g : K1 p).toAdd.2 := by
      have h1 := DFunLike.congr_fun (MonoidHom.mem_ker.mp hker) (g : K1 p).toAdd.2
      exact h1
    have hsnd : (τ (g : K1 p)).toAdd.2 = (g : K1 p).toAdd.2 := by
      rw [hdecomp, map_mul, hfix_low _ ha_low, toAdd_mul, Prod.snd_add, hker_w]
      simp
    rw [mem_B1Low_iff]
    refine ⟨?_, ?_⟩
    · have hdiff : ((g : K1 p)⁻¹ * τ (g : K1 p)).toAdd.1 =
          -(g : K1 p).toAdd.1 + (τ (g : K1 p)).toAdd.1 := by simp
      rw [hdiff, map_add, map_neg, (mem_B1Mid_iff _).mp hg_mid, (mem_B1Mid_iff _).mp hτg_mid]
      simp
    · have hdiff : ((g : K1 p)⁻¹ * τ (g : K1 p)).toAdd.2 =
          -(g : K1 p).toAdd.2 + (τ (g : K1 p)).toAdd.2 := by simp
      rw [hdiff, hsnd, neg_add_cancel]
  have hC_cop : x.Coprime (Nat.card C) := by
    rw [hC_card]
    exact hcop_p
  have hτMid1 : τMid = 1 :=
    SeriesAction.eq_one_of_fixed_subgroup_and_cosets C hτMid_pow hC_cop hC_fix hC_coset
  have hfix_mid : ∀ b ∈ B1Mid p, τ b = b := fun b hb => by
    have h := congrArg (fun z : B1Mid p => (z : K1 p)) (DFunLike.congr_fun hτMid1 ⟨b, hb⟩)
    exact h
  -- Step 3: τ fixes K1 / B1Mid pointwise, hence τ = 1.
  have hquot_mid :=
    SeriesAction.fixed_prime_quotient (B1Mid p) (B1Mid_stable τ) hp card_quot_B1Mid hpow hcop
  have hcop_mid : x.Coprime (Nat.card (B1Mid p)) := by
    rw [card_B1Mid]; exact hcop_p.pow_right 3
  have hτ1 : τ = 1 :=
    SeriesAction.eq_one_of_fixed_subgroup_and_quotient (B1Mid p) hpow hcop_mid hfix_mid hquot_mid
  exact hx.ne_one (by simpa [hτ1] using hord.symm)

/-- Uniqueness (single orbit) of nontrivial `A`-actions on `K1 p`. -/
theorem compatible_K1 (hx : x.Prime) (hndvd : ¬ x ∣ p * (p - 1))
    {ρ σ : Multiplicative (ZMod x) →* MulAut (K1 p)} (hρ : ρ ≠ 1) (hσ : σ ≠ 1) :
    ∃ (α : MulAut (K1 p)) (β : MulAut (Multiplicative (ZMod x))), A3.Compatible ρ σ α β := by
  have : Fact x.Prime := ⟨hx⟩
  have : NeZero x := ⟨hx.ne_zero⟩
  have hfree := SeriesAction.free_of_no_prime_order_in_ker hx hndvd (finrank_prod_zmod p)
    (rep1 (p := p)) (no_prime_order_in_ker_rep1 hx hndvd)
  have hchar := SeriesAction.actor_cast_ne_zero (p := p) hx hndvd
  exact PlaneOrbit.compatible (rep1 (p := p)) hfree hchar (natCard_multiplicative_zmod x) hρ hσ

end Model1

/-! ### Part 6: Exact isomorphisms to `AbModel p (P4Count.counts 1)` and `counts 2` -/

section ModelIsos

/-- Exact additive isomorphism `AbModel p (P4Count.counts 1) ≃+ M1 p`. -/
def abModel1Equiv (p : ℕ) : AbModel p (P4Count.counts 1) ≃+ M1 p where
  toFun f :=
    (f ⟨1, ⟨0, by decide⟩⟩,
      ((ZMod.ringEquivCongr (pow_one p)) (f ⟨0, ⟨0, by decide⟩⟩),
       (ZMod.ringEquivCongr (pow_one p)) (f ⟨0, ⟨1, by decide⟩⟩)))
  invFun m := fun ⟨v, i⟩ =>
    match v, i with
    | ⟨0, _⟩, ⟨0, _⟩ => (ZMod.ringEquivCongr (pow_one p)).symm m.2.1
    | ⟨0, _⟩, ⟨1, _⟩ => (ZMod.ringEquivCongr (pow_one p)).symm m.2.2
    | ⟨1, _⟩, ⟨0, _⟩ => m.1
    | ⟨2, _⟩, ⟨_, h⟩ => False.elim (by simp [P4Count.counts] at h)
    | ⟨3, _⟩, ⟨_, h⟩ => False.elim (by simp [P4Count.counts] at h)
  left_inv f := by
    funext ⟨v, i⟩
    fin_cases v
    · fin_cases i
      · simp
      · simp
    · fin_cases i
      · rfl
    · exact False.elim (by have := i.isLt; simp [P4Count.counts] at this)
    · exact False.elim (by have := i.isLt; simp [P4Count.counts] at this)
  right_inv m := by
    rcases m with ⟨a, ⟨u, v⟩⟩
    simp
  map_add' f g := by
    simp

/-- Exact additive isomorphism `AbModel p (P4Count.counts 2) ≃+ M2 p`. -/
def abModel2Equiv (p : ℕ) : AbModel p (P4Count.counts 2) ≃+ M2 p where
  toFun f := (f ⟨1, ⟨0, by decide⟩⟩, f ⟨1, ⟨1, by decide⟩⟩)
  invFun m := fun ⟨v, i⟩ =>
    match v, i with
    | ⟨0, _⟩, ⟨_, h⟩ => False.elim (by simp [P4Count.counts] at h)
    | ⟨1, _⟩, ⟨0, _⟩ => m.1
    | ⟨1, _⟩, ⟨1, _⟩ => m.2
    | ⟨2, _⟩, ⟨_, h⟩ => False.elim (by simp [P4Count.counts] at h)
    | ⟨3, _⟩, ⟨_, h⟩ => False.elim (by simp [P4Count.counts] at h)
  left_inv f := by
    funext ⟨v, i⟩
    fin_cases v
    · exact False.elim (by have := i.isLt; simp [P4Count.counts] at this)
    · fin_cases i <;> rfl
    · exact False.elim (by have := i.isLt; simp [P4Count.counts] at this)
    · exact False.elim (by have := i.isLt; simp [P4Count.counts] at this)
  right_inv m := by
    rcases m with ⟨a, b⟩
    rfl
  map_add' f g := rfl

/-- Exact multiplicative isomorphism from `AbModel p (P4Count.counts 1)` to `K1 p`. -/
def mulAbModel1Equiv (p : ℕ) : Multiplicative (AbModel p (P4Count.counts 1)) ≃* K1 p :=
  (abModel1Equiv p).toMultiplicative

/-- Exact multiplicative isomorphism from `AbModel p (P4Count.counts 2)` to `K2 p`. -/
def mulAbModel2Equiv (p : ℕ) : Multiplicative (AbModel p (P4Count.counts 2)) ≃* K2 p :=
  (abModel2Equiv p).toMultiplicative

end ModelIsos

/-! ### Part 7: Main G11 theorems on the actual `AbModel` / `P4Count` models -/

section MainTheorems

variable (p x : ℕ) [Fact p.Prime]

/-- G11 existence for `counts 1` (`C_(p²) × C_p × C_p`). -/
theorem exists_nontrivial_abModel_counts1 (hp3 : 3 < p) (hx : x.Prime) (hxdvd : x ∣ p + 1) :
    ∃ ρ : Multiplicative (ZMod x) →* MulAut (Multiplicative (AbModel p (P4Count.counts 1))),
      ρ ≠ 1 :=
  exists_nontrivial_hom_of_mulEquiv (mulAbModel1Equiv p) (exists_nontrivial_K1 hp3 hx hxdvd)

/-- G11 uniqueness (single orbit) for `counts 1` (`C_(p²) × C_p × C_p`). -/
theorem compatible_abModel_counts1 (hx : x.Prime) (hndvd : ¬ x ∣ p * (p - 1))
    {ρ σ : Multiplicative (ZMod x) →* MulAut (Multiplicative (AbModel p (P4Count.counts 1)))}
    (hρ : ρ ≠ 1) (hσ : σ ≠ 1) :
    ∃ (α : MulAut (Multiplicative (AbModel p (P4Count.counts 1))))
      (β : MulAut (Multiplicative (ZMod x))), A3.Compatible ρ σ α β :=
  compatible_of_mulEquiv (mulAbModel1Equiv p)
    (fun _ _ hr hs => compatible_K1 hx hndvd hr hs) hρ hσ

/-- G11 existence for `counts 2` (`C_(p²) × C_(p²)`). -/
theorem exists_nontrivial_abModel_counts2 (hp3 : 3 < p) (hx : x.Prime) (hxdvd : x ∣ p + 1) :
    ∃ ρ : Multiplicative (ZMod x) →* MulAut (Multiplicative (AbModel p (P4Count.counts 2))),
      ρ ≠ 1 :=
  exists_nontrivial_hom_of_mulEquiv (mulAbModel2Equiv p) (exists_nontrivial_K2 hp3 hx hxdvd)

/-- G11 uniqueness (single orbit) for `counts 2` (`C_(p²) × C_(p²)`). -/
theorem compatible_abModel_counts2 (hx : x.Prime) (hndvd : ¬ x ∣ p * (p - 1))
    {ρ σ : Multiplicative (ZMod x) →* MulAut (Multiplicative (AbModel p (P4Count.counts 2)))}
    (hρ : ρ ≠ 1) (hσ : σ ≠ 1) :
    ∃ (α : MulAut (Multiplicative (AbModel p (P4Count.counts 2))))
      (β : MulAut (Multiplicative (ZMod x))), A3.Compatible ρ σ α β :=
  compatible_of_mulEquiv (mulAbModel2Equiv p)
    (fun _ _ hr hs => compatible_K2 hx hndvd hr hs) hρ hσ

/-- Combined G11 theorem for `P4Count.model p (.inl 1)` (`C_(p²) × C_p × C_p`). -/
theorem g11_model_counts1 [Fact (3 < p)] (hx : x.Prime) (hxdvd : x ∣ p + 1)
    (hndvd : ¬ x ∣ p * (p - 1)) :
    (∃ ρ : Multiplicative (ZMod x) →* MulAut (P4Count.model p (.inl 1)), ρ ≠ 1) ∧
    (∀ ρ σ : Multiplicative (ZMod x) →* MulAut (P4Count.model p (.inl 1)),
      ρ ≠ 1 → σ ≠ 1 →
      ∃ (α : MulAut (P4Count.model p (.inl 1))) (β : MulAut (Multiplicative (ZMod x))),
        A3.Compatible ρ σ α β) :=
  ⟨exists_nontrivial_abModel_counts1 p x (Fact.out : 3 < p) hx hxdvd,
   fun _ _ hρ hσ => compatible_abModel_counts1 p x hx hndvd hρ hσ⟩

/-- Combined G11 theorem for `P4Count.model p (.inl 2)` (`C_(p²) × C_(p²)`). -/
theorem g11_model_counts2 [Fact (3 < p)] (hx : x.Prime) (hxdvd : x ∣ p + 1)
    (hndvd : ¬ x ∣ p * (p - 1)) :
    (∃ ρ : Multiplicative (ZMod x) →* MulAut (P4Count.model p (.inl 2)), ρ ≠ 1) ∧
    (∀ ρ σ : Multiplicative (ZMod x) →* MulAut (P4Count.model p (.inl 2)),
      ρ ≠ 1 → σ ≠ 1 →
      ∃ (α : MulAut (P4Count.model p (.inl 2))) (β : MulAut (Multiplicative (ZMod x))),
        A3.Compatible ρ σ α β) :=
  ⟨exists_nontrivial_abModel_counts2 p x (Fact.out : 3 < p) hx hxdvd,
   fun _ _ hρ hσ => compatible_abModel_counts2 p x hx hndvd hρ hσ⟩

end MainTheorems

end Kourovka1599.A5.AbelianActorPlanes
