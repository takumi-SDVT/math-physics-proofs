import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Coprime actions on stable series and the fixed-vector hypothesis for A7. -/

namespace Kourovka1599.SeriesAction

private theorem eq_one_of_pow_eq_one_of_coprime_card
    {H : Type*} [Group H] {n : ℕ} {a : H}
    (hpow : a ^ n = 1) (hcop : n.Coprime (Nat.card H)) : a = 1 := by
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_natCard a)
  rwa [Nat.Coprime.gcd_eq_one hcop, Nat.dvd_one, orderOf_eq_one_iff] at hd

section Groups

variable {G : Type*} [Group G] {n p : ℕ} {σ : MulAut G}

/-- A coprime-period automorphism fixing a subgroup and every left coset is trivial.
The membership hypothesis also expresses identity on the quotient when the subgroup is normal. -/
theorem eq_one_of_fixed_subgroup_and_cosets (B : Subgroup G)
    (hpow : σ ^ n = 1) (hcop : n.Coprime (Nat.card B))
    (hfix : ∀ b ∈ B, σ b = b) (hcoset : ∀ g, g⁻¹ * σ g ∈ B) : σ = 1 := by
  ext g
  let b : B := ⟨g⁻¹ * σ g, hcoset g⟩
  have hg : σ g = g * (b : G) := by simp [b]
  have hb : σ (b : G) = b := hfix b b.property
  have hiter (k : ℕ) : (σ ^ k) g = g * (b : G) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hg, hb, pow_succ', mul_assoc]
  have hbn : b ^ n = 1 := by
    have h := hiter n
    rw [hpow] at h
    apply Subtype.ext
    exact mul_left_cancel (show g * (b : G) ^ n = g * 1 by simpa using h.symm)
  have hb1 := congrArg Subtype.val (eq_one_of_pow_eq_one_of_coprime_card hbn hcop)
  simpa [hb1] using hg

/-- Quotient formulation of coprime rigidity. -/
theorem eq_one_of_fixed_subgroup_and_quotient (B : Subgroup G) [B.Normal]
    (hpow : σ ^ n = 1) (hcop : n.Coprime (Nat.card B))
    (hfix : ∀ b ∈ B, σ b = b)
    (hquot : ∀ g, QuotientGroup.mk' B (σ g) = QuotientGroup.mk' B g) : σ = 1 := by
  apply eq_one_of_fixed_subgroup_and_cosets B hpow hcop hfix
  intro g
  obtain ⟨b, hb, he⟩ := (QuotientGroup.mk'_eq_mk' B).mp (hquot g).symm
  simpa [← he] using hb

/-- Every automorphism with period coprime to `p * (p - 1)` is trivial on a group of order `p`. -/
theorem eq_one_of_prime_card [Finite G] (hp : p.Prime) (hcard : Nat.card G = p)
    (hpow : σ ^ n = 1) (hcop : n.Coprime (p * (p - 1))) : σ = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic G := isCyclic_of_prime_card hcard
  apply eq_one_of_pow_eq_one_of_coprime_card hpow
  rw [IsCyclic.card_mulAut G, hcard, Nat.totient_prime hp]
  exact hcop.coprime_dvd_right (dvd_mul_left _ _)

private theorem mulAut_pow_intertwine
    {H : Type*} [Group H] (τ : MulAut H) (f : G → H)
    (hf : ∀ g, f (σ g) = τ (f g)) (k : ℕ) (g : G) :
    f ((σ ^ k) g) = (τ ^ k) (f g) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', MulAut.mul_apply, hf, ih]

private theorem mulAut_pow_eq_one_of_surjective
    {H : Type*} [Group H] (τ : MulAut H) (f : G → H)
    (hf : ∀ g, f (σ g) = τ (f g)) (hsurj : Function.Surjective f)
    (hpow : σ ^ n = 1) : τ ^ n = 1 := by
  ext y
  obtain ⟨g, rfl⟩ := hsurj y
  simpa [hpow] using (mulAut_pow_intertwine τ f hf n g).symm

/-- The quotient action on a stable normal factor of prime order is pointwise trivial. -/
theorem fixed_prime_quotient [Finite G] (B : Subgroup G) [B.Normal]
    (hstable : B.map σ.toMonoidHom = B) (hp : p.Prime) (hcard : Nat.card (G ⧸ B) = p)
    (hpow : σ ^ n = 1) (hcop : n.Coprime (p * (p - 1))) :
    ∀ g, QuotientGroup.mk' B (σ g) = QuotientGroup.mk' B g := by
  let τ : MulAut (G ⧸ B) := QuotientGroup.congr B B σ hstable
  have he (g : G) : QuotientGroup.mk' B (σ g) = τ (QuotientGroup.mk' B g) := rfl
  have hτ := mulAut_pow_eq_one_of_surjective τ (QuotientGroup.mk' B) he
    (QuotientGroup.mk'_surjective B) hpow
  have hτ1 := eq_one_of_prime_card hp hcard hτ hcop
  intro g
  simpa [hτ1] using he g

private def restrictAut (B : Subgroup G) (hstable : B.map σ.toMonoidHom = B) : MulAut B :=
  (σ.subgroupMap B).trans (MulEquiv.subgroupCongr hstable)

private theorem restrictAut_pow (B : Subgroup G) (hstable : B.map σ.toMonoidHom = B)
    (hpow : σ ^ n = 1) : restrictAut B hstable ^ n = 1 := by
  ext b
  have he : ∀ a : B, ((restrictAut B hstable a : B) : G) = σ (a : G) := fun _ => rfl
  simpa [hpow] using mulAut_pow_intertwine σ (fun a : B => (a : G)) he n b

/-- A stable subgroup of order `p` is fixed pointwise under the same coprimality condition. -/
theorem fixed_prime_subgroup [Finite G] (B : Subgroup G)
    (hstable : B.map σ.toMonoidHom = B) (hp : p.Prime) (hcard : Nat.card B = p)
    (hpow : σ ^ n = 1) (hcop : n.Coprime (p * (p - 1))) :
    ∀ b ∈ B, σ b = b := by
  have h := eq_one_of_prime_card hp hcard (restrictAut_pow B hstable hpow) hcop
  intro b hb
  exact congrArg Subtype.val (DFunLike.congr_fun h ⟨b, hb⟩)

/-- Collapse a stable normal series with every consecutive quotient of order `p`.
Normality is only required in the next subgroup. -/
theorem eq_one_of_prime_series [Finite G] (B : ℕ → Subgroup G) (length : ℕ)
    (hbot : B 0 = ⊥) (htop : B length = ⊤)
    (hle : ∀ i < length, B i ≤ B (i + 1))
    (hnormal : ∀ i < length, ((B i).subgroupOf (B (i + 1))).Normal)
    (hcard : ∀ i (hi : i < length), let := hnormal i hi
      Nat.card (B (i + 1) ⧸ (B i).subgroupOf (B (i + 1))) = p)
    (hstable : ∀ i ≤ length, (B i).map σ.toMonoidHom = B i)
    (hp : p.Prime) (hpow : σ ^ n = 1) (hcop : n.Coprime (p * (p - 1))) : σ = 1 := by
  have hcop_p : n.Coprime p := hcop.coprime_dvd_right (dvd_mul_right _ _)
  have segment (i : ℕ) (hi : i ≤ length) :
      n.Coprime (Nat.card (B i)) ∧ ∀ g ∈ B i, σ g = g := by
    induction i with
    | zero =>
      rw [hbot, Subgroup.card_bot]
      exact ⟨Nat.coprime_one_right n, fun g hg => by simp [Subgroup.mem_bot.mp hg]⟩
    | succ i ih =>
      have hil : i < length := Nat.lt_of_succ_le hi
      obtain ⟨hicop, hifix⟩ := ih hil.le
      let C : Subgroup (B (i + 1)) := (B i).subgroupOf (B (i + 1))
      let : C.Normal := hnormal i hil
      have ccard : Nat.card C = Nat.card (B i) :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle i hil)).toEquiv)
      have qcard : Nat.card (B (i + 1) ⧸ C) = p := hcard i hil
      let τ : MulAut (B (i + 1)) := restrictAut (B (i + 1)) (hstable _ hi)
      have htau : τ ^ n = 1 := restrictAut_pow _ _ hpow
      have cfix : ∀ c ∈ C, τ c = c := fun c hc => Subtype.ext (hifix c hc)
      have cstable : C.map τ.toMonoidHom = C := by
        ext c
        constructor
        · rintro ⟨b, hb, rfl⟩
          change τ b ∈ C
          rwa [cfix b hb]
        · intro hc
          exact ⟨c, hc, cfix c hc⟩
      have htau1 : τ = 1 :=
        eq_one_of_fixed_subgroup_and_quotient C htau (ccard ▸ hicop)
          cfix (fixed_prime_quotient C cstable hp qcard htau hcop)
      refine ⟨?_, ?_⟩
      · rw [Subgroup.card_eq_card_quotient_mul_card_subgroup C, qcard, ccard]
        exact hcop_p.mul_right hicop
      · intro g hg
        exact congrArg Subtype.val (DFunLike.congr_fun htau1 ⟨g, hg⟩)
  ext g
  exact (segment length le_rfl).2 g (htop.symm ▸ Subgroup.mem_top g)

/-- Kernel criterion for a quotient representation when order-`n` elements
already fix the subgroup pointwise. -/
theorem no_prime_order_in_ker_of_fixed_subgroup_and_quotient
    {A : Type*} [Group A] (hn : n.Prime) (B : Subgroup G) [B.Normal]
    (π : MulAut G →* A) (hcop : n.Coprime (Nat.card B))
    (hfix : ∀ τ : MulAut G, orderOf τ = n → ∀ b ∈ B, τ b = b)
    (hquot : ∀ τ ∈ π.ker, ∀ g, QuotientGroup.mk' B (τ g) = QuotientGroup.mk' B g) :
    ∀ τ : MulAut G, orderOf τ = n → τ ∉ π.ker := by
  intro τ hord hker
  have hpow : τ ^ n = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hτ := eq_one_of_fixed_subgroup_and_quotient B hpow hcop (hfix τ hord) (hquot τ hker)
  exact hn.ne_one (by simpa [hτ] using hord.symm)

end Groups

section Plane

variable {p x : ℕ} [Fact p.Prime] {W : Type*}
  [AddCommGroup W] [Module (ZMod p) W]

private theorem linear_pow_intertwine
    {U : Type*} [AddCommGroup U] [Module (ZMod p) U]
    (a : W ≃ₗ[ZMod p] W) (b : U ≃ₗ[ZMod p] U) (f : W → U)
    (hf : ∀ w, f (a w) = b (f w)) (k : ℕ) (w : W) :
    f ((a ^ k) w) = (b ^ k) (f w) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', LinearEquiv.mul_apply, hf, ih]

private theorem linear_eq_one_of_finrank_one
    (hrank : Module.finrank (ZMod p) W = 1) (a : W ≃ₗ[ZMod p] W)
    (hpow : a ^ x = 1) (hcop : x.Coprime (p * (p - 1))) : a = 1 := by
  classical
  let : Module.Finite (ZMod p) W := Module.finite_of_finrank_pos (hrank.symm ▸ Nat.one_pos)
  let b : MulAut (Multiplicative W) := a.toAddEquiv.toMultiplicative
  have hbpow : b ^ x = 1 := by
    ext w
    have h (k : ℕ) : (b ^ k) w = Multiplicative.ofAdd ((a ^ k) w.toAdd) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', MulAut.mul_apply, LinearEquiv.mul_apply, ih]
        rfl
    rw [h, hpow]
    rfl
  have hcard : Nat.card (Multiplicative W) = p := by
    change Nat.card W = p
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card,
      ZMod.card, hrank, pow_one]
  let : Finite (Multiplicative W) := Nat.finite_of_card_ne_zero
    (hcard.symm ▸ (Fact.out : p.Prime).ne_zero)
  have hb := eq_one_of_prime_card (Fact.out : p.Prime) hcard hbpow hcop
  ext w
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hb (Multiplicative.ofAdd w))

/-- A periodic automorphism of a plane with coprime period is the identity if it preserves a line. -/
theorem linear_eq_one_of_invariant_line
    (hdim : Module.finrank (ZMod p) W = 2) (a : W ≃ₗ[ZMod p] W)
    (hpow : a ^ x = 1) (hcop : x.Coprime (p * (p - 1)))
    (L : Submodule (ZMod p) W) (hline : Module.finrank (ZMod p) L = 1)
    (hstable : L.map a.toLinearMap = L) : a = 1 := by
  let : Module.Finite (ZMod p) W := Module.finite_of_finrank_pos (hdim.symm ▸ (by decide : 0 < 2))
  have hquotdim : Module.finrank (ZMod p) (W ⧸ L) = 1 := by
    have h := L.finrank_quotient_add_finrank
    omega
  let r := a.ofSubmodules L L hstable
  have hr' (v : L) : ((r v : L) : W) = a (v : W) := rfl
  have hrpow : r ^ x = 1 := by
    ext v
    simpa [hpow] using linear_pow_intertwine r a (fun w : L => (w : W)) hr' x v
  have hr := linear_eq_one_of_finrank_one hline r hrpow hcop
  have hfix (v : W) (hv : v ∈ L) : a v = v := by
    have h := congrArg Subtype.val (DFunLike.congr_fun hr (⟨v, hv⟩ : L))
    exact h
  let q := Submodule.Quotient.equiv L L a hstable
  have hq' (v : W) : L.mkQ (a v) = q (L.mkQ v) := rfl
  have hqpow : q ^ x = 1 := by
    ext z
    obtain ⟨v, rfl⟩ := L.mkQ_surjective z
    simpa [hpow] using (linear_pow_intertwine a q L.mkQ hq' x v).symm
  have hq := linear_eq_one_of_finrank_one hquotdim q hqpow hcop
  have hunip : a ^ p = 1 := by
    ext v
    let d := a v - v
    have hd : d ∈ L := by
      change a v - v ∈ L
      apply (Submodule.Quotient.mk_eq_zero L).mp
      change L.mkQ (a v - v) = 0
      rw [map_sub, hq', hq]
      exact sub_self _
    have hv : a v = v + d := by simp [d]
    have hiter (k : ℕ) : (a ^ k) v = v + k • d := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', LinearEquiv.mul_apply, ih, map_add, map_nsmul, hv, hfix d hd,
          succ_nsmul, add_assoc, add_comm d]
    have hpW : p • d = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
    simpa [hpW] using hiter p
  have hcop_p : x.Coprime p := hcop.coprime_dvd_right (dvd_mul_right _ _)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_of_pow_eq_one hunip)
  rwa [Nat.Coprime.gcd_eq_one hcop_p, Nat.dvd_one, orderOf_eq_one_iff] at hd

/-- The order-`x` element of a two-dimensional action has no nonzero fixed vector. -/
theorem fixed_eq_zero_of_orderOf (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1)) (hdim : Module.finrank (ZMod p) W = 2)
    (a : W ≃ₗ[ZMod p] W) (ha : orderOf a = x) (v : W) (hv : a v = v) : v = 0 := by
  by_contra hne
  let L : Submodule (ZMod p) W := (ZMod p) ∙ v
  have hline : Module.finrank (ZMod p) L = 1 := finrank_span_singleton hne
  have hstable : L.map a.toLinearMap = L := by
    change (Submodule.span (ZMod p) {v}).map a.toLinearMap = Submodule.span (ZMod p) {v}
    rw [Submodule.map_span, Set.image_singleton]
    exact congrArg (fun w => Submodule.span (ZMod p) {w}) hv
  have hpow : a ^ x = 1 := by rw [← ha, pow_orderOf_eq_one]
  have ha1 := linear_eq_one_of_invariant_line hdim a hpow
    (hx.coprime_iff_not_dvd.mpr hndvd) L hline hstable
  exact hx.ne_one (by simpa [ha1] using ha.symm)

/-- The fixed-vector hypothesis consumed by `PlaneOrbit` (A7). -/
theorem free_of_no_prime_order_in_ker {K : Type*} [Group K] (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1)) (hdim : Module.finrank (ZMod p) W = 2)
    (π : K →* (W ≃ₗ[ZMod p] W))
    (hker : ∀ g : K, orderOf g = x → g ∉ π.ker) :
    ∀ g : K, orderOf g = x → ∀ v : W, π g v = v → v = 0 := by
  let : Fact x.Prime := ⟨hx⟩
  intro g hg v hv
  have hpow : (π g) ^ x = 1 := by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have ho : orderOf (π g) = x := orderOf_eq_prime hpow (hker g hg)
  exact fixed_eq_zero_of_orderOf hx hndvd hdim (π g) ho v hv

/-- The characteristic side condition consumed by `PlaneOrbit` (A7). -/
theorem actor_cast_ne_zero (hx : x.Prime) (hndvd : ¬ x ∣ p * (p - 1)) :
    (x : ZMod p) ≠ 0 := by
  intro hz
  have hpx := (ZMod.natCast_eq_zero_iff x p).mp hz
  have hcop := hx.coprime_iff_not_dvd.mpr hndvd
  exact (Fact.out : p.Prime).ne_one
    (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx (dvd_mul_right p (p - 1))))

end Plane

end Kourovka1599.SeriesAction
