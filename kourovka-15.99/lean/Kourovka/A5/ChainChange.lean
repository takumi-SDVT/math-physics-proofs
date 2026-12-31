import Kourovka.A5.SmallCenter
import Kourovka.A5.ChainNorm

/-!
# A15. Frame change law and isomorphism transport for the small-center branch

Given a finite group `G` of order `p^4` with prime `p > 3` and center of order `p`,
any two adapted frames `E, E' : Frame G p` share the intrinsic subgroups
`H = [G, G]` and `D = C_G(H)`. This file derives the nilpotency and exponent
hypotheses (`N^3 = 0` and `p • N = 0`) directly from `Flag`/`Frame`, proves the
`p`-th power normal form via `Kourovka.A5.ChainNorm.norm_pow`, establishes the
exact coordinate transformation equations
- `E'.d = E.d ^ (u^2 * w)` (with `E.d ^ p = 1`),
- `E'.t * u^2 = E.t`,
- `E'.s * u^2 * w = u * E.s + k * E.t` in `ZMod p`,
proves that every second frame has this coordinate form, constructs the converse
frame for any `u, w : (ZMod p)ˣ` and `k : ZMod p`, and transports frames along
group isomorphisms `G ≃* G'`.
-/

noncomputable section

namespace Kourovka1599.A5.ChainChange

open Subgroup QuotientGroup
open Kourovka1599.A5.SmallCenter
open scoped commutatorElement BigOperators

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-! ### Section 0. Units in `ZMod p` for prime `p` -/

private def zmodUnitOfNeZero {x : ZMod p} (hx : x ≠ 0) : (ZMod p)ˣ :=
  have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 =>
    hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
  have hndvd : ¬ p ∣ x.val := Nat.not_dvd_of_pos_of_lt hpos (ZMod.val_lt x)
  have hcop : Nat.Coprime p x.val := hp.out.coprime_iff_not_dvd.mpr hndvd
  let y : ZMod p := (Nat.gcdB p x.val : ZMod p)
  have hmul : x * y = 1 := by
    have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p x.val + (x.val : ℤ) * Nat.gcdB p x.val := by
      have h := Nat.gcd_eq_gcd_ab p x.val
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h
    have hcast := congrArg (Int.cast (R := ZMod p)) hbez
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val] at hcast
    exact hcast.symm
  { val := x
    inv := y
    val_inv := hmul
    inv_val := mul_comm x y ▸ hmul }

private lemma zmodUnitOfNeZero_val {x : ZMod p} (hx : x ≠ 0) :
    ((zmodUnitOfNeZero hx : (ZMod p)ˣ) : ZMod p) = x := rfl

private lemma zmod_mul_right_cancel {a b c : ZMod p} (hc : c ≠ 0) (h : a * c = b * c) :
    a = b := by
  let u := zmodUnitOfNeZero hc
  calc a = a * ((u : ZMod p) * (u⁻¹ : (ZMod p)ˣ)) := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (a * c) * (u⁻¹ : (ZMod p)ˣ) := by rw [← mul_assoc]; rfl
    _ = (b * c) * (u⁻¹ : (ZMod p)ˣ) := by rw [h]
    _ = b * ((u : ZMod p) * (u⁻¹ : (ZMod p)ˣ)) := by rw [mul_assoc]; rfl
    _ = b := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-! ### Section 1. Additive structure on `D` and `ChainNorm` hypotheses from `Flag`/`Frame` -/

/-- Equip `F.D` with a `CommGroup` instance from `F.ab`. -/
@[instance_reducible]
def commGroupD (F : Flag G p) : CommGroup F.D :=
  { (inferInstance : Group F.D) with mul_comm := F.ab.is_comm.comm }

/-- Equip `Additive F.D` with an `AddCommGroup` instance from `F.ab`. -/
@[instance_reducible]
def addCommGroupD (F : Flag G p) : AddCommGroup (Additive F.D) :=
  letI : CommGroup F.D := commGroupD F
  inferInstance

/-- View `F.Nadd` as an element of `AddMonoid.End (Additive F.D)` with respect to
`addCommGroupD F`. -/
def Nend (F : Flag G p) :
    letI : AddCommGroup (Additive F.D) := addCommGroupD F
    AddMonoid.End (Additive F.D) :=
  letI : AddCommGroup (Additive F.D) := addCommGroupD F
  { toFun := F.Nadd
    map_zero' := F.Nadd.map_zero
    map_add' := F.Nadd.map_add }

omit [Finite G] hp in
/-- `Kourovka.A5.ChainNorm.T (Nend F)` agrees with conjugation `F.T` on `Additive F.D`. -/
theorem chainNorm_T_apply (F : Flag G p) (x : Additive F.D) :
    letI : AddCommGroup (Additive F.D) := addCommGroupD F
    Kourovka.A5.ChainNorm.T (Nend F) x = Additive.ofMul (F.T x.toMul) := by
  let _ : AddCommGroup (Additive F.D) := addCommGroupD F
  change x + F.Nadd x = Additive.ofMul (F.T x.toMul)
  rw [F.Nadd_apply, add_sub_cancel]

omit [Finite G] hp in
/-- Natural powers of `ChainNorm.T (Nend F)` agree with powers of `F.T`. -/
theorem chainNorm_T_pow_apply (F : Flag G p) (n : ℕ) (x : Additive F.D) :
    letI : AddCommGroup (Additive F.D) := addCommGroupD F
    ((Kourovka.A5.ChainNorm.T (Nend F)) ^ n) x = Additive.ofMul ((F.T ^ n) x.toMul) := by
  let _ : AddCommGroup (Additive F.D) := addCommGroupD F
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (Kourovka.A5.ChainNorm.T (Nend F)) (((Kourovka.A5.ChainNorm.T (Nend F)) ^ n) x) =
      Additive.ofMul (F.T ((F.T ^ n) x.toMul))
    rw [ih, chainNorm_T_apply F]
    rfl

omit [Finite G] hp in
/-- Action of `F.T ^ n` on `F.D` in the ambient group `G`. -/
theorem T_pow_coe (F : Flag G p) (n : ℕ) (x : F.D) :
    ((F.T ^ n) x : G) = F.a ^ n * (x : G) * (F.a ^ n)⁻¹ := by
  have := F.normalD
  change (((MulAut.conjNormal F.a : MulAut F.D) ^ n) x : G) = F.a ^ n * (x : G) * (F.a ^ n)⁻¹
  rw [← map_pow]
  rfl

/-- `F.N` sends every element of `F.D` into `F.H`. -/
theorem N_mem_H (F : Flag G p) (x : F.D) : (F.N x : G) ∈ F.H := by
  have hx : F.N x ∈ F.N.range := ⟨x, rfl⟩
  rw [F.range_N] at hx
  exact hx

/-- `F.N ∘ F.N` sends every element of `F.D` into `center G`. -/
theorem N_N_mem_center (F : Flag G p) (x : F.D) : (F.N (F.N x) : G) ∈ center G :=
  F.central F.a (F.N x : G) (N_mem_H F x)

omit [Finite G] hp in
/-- `(Nend F) ^ 2` vanishes on `F.H`. -/
theorem Nend_sq_eq_zero_of_mem_H (F : Flag G p) {x : F.D} (hx : (x : G) ∈ F.H) :
    letI : AddCommGroup (Additive F.D) := addCommGroupD F
    ((Nend F) ^ 2) (Additive.ofMul x) = 0 := by
  let _ : AddCommGroup (Additive F.D) := addCommGroupD F
  have h1 : (F.N x : G) ∈ center G := F.central F.a (x : G) hx
  have h2 : F.N x ∈ F.N.ker := by
    rw [F.ker_N]
    exact h1
  rw [pow_two]
  change F.Nadd (F.Nadd (Additive.ofMul x)) = 0
  apply Additive.toMul.injective
  change F.N (F.N x) = 1
  exact h2

/-- Derivation of `N ^ 3 = 0` directly from `Flag` (no added axioms). -/
theorem Nend_pow_three (F : Flag G p) :
    letI : AddCommGroup (Additive F.D) := addCommGroupD F
    (Nend F) ^ 3 = 0 := by
  let _ : AddCommGroup (Additive F.D) := addCommGroupD F
  apply AddMonoidHom.ext
  intro x
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
  change F.Nadd (F.Nadd (F.Nadd x)) = 0
  have h2 : F.N (F.N x.toMul) ∈ F.N.ker := by
    rw [F.ker_N]
    exact N_N_mem_center F x.toMul
  apply Additive.toMul.injective
  change F.N (F.N (F.N x.toMul)) = 1
  exact h2

/-- Derivation of `p • N = 0` directly from `Frame` and `3 < p` (no added axioms). -/
theorem nsmul_Nend_eq_zero (E : Frame G p) (big : 3 < p) :
    letI : AddCommGroup (Additive E.D) := addCommGroupD E.toFlag
    p • Nend E.toFlag = 0 := by
  let _ : AddCommGroup (Additive E.D) := addCommGroupD E.toFlag
  apply AddMonoidHom.ext
  intro x
  change p • (E.toFlag.Nadd x) = 0
  apply Additive.toMul.injective
  apply Subtype.ext
  change (E.toFlag.N x.toMul : G) ^ p = 1
  exact E.elementary big _ (N_mem_H E.toFlag x.toMul)

/-! ### Section 2. Exact `p`-th power normal form via `ChainNorm.norm_pow` -/

omit [Finite G] hp in
/-- General `n`-th power normal form for `v * F.a ^ u` with `v ∈ F.D`. -/
theorem mul_pow_eq_prod_mul_pow (F : Flag G p) (v : F.D) (u n : ℕ) :
    letI : CommGroup F.D := commGroupD F
    ((v : G) * F.a ^ u) ^ n =
      ((∏ i ∈ Finset.range n, (F.T ^ (i * u)) v : F.D) : G) * F.a ^ (n * u) := by
  let _ : CommGroup F.D := commGroupD F
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Finset.prod_range_succ, Subgroup.coe_mul]
    have hconj : F.a ^ (n * u) * (v : G) = ((F.T ^ (n * u)) v : G) * F.a ^ (n * u) := by
      rw [T_pow_coe F, inv_mul_cancel_right]
    rw [mul_assoc _ (F.a ^ (n * u)), ← mul_assoc (F.a ^ (n * u)) (v : G), hconj]
    rw [Nat.add_mul, one_mul, pow_add]
    simp only [mul_assoc]

private lemma ofMul_prod_range {M : Type*} [CommGroup M] (f : ℕ → M) (n : ℕ) :
    Additive.ofMul (∏ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, Additive.ofMul (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ofMul_mul, ih]

/-- Exact `p`-th power normal form `(v * E.a ^ u) ^ p = v ^ p * (E.a ^ p) ^ u` for `v ∈ E.D`,
proved directly from `Kourovka.A5.ChainNorm.norm_pow`. -/
theorem pow_p_mul_pow (E : Frame G p) (big : 3 < p) {v : G} (hv : v ∈ E.D) (u : ℕ) :
    (v * E.a ^ u) ^ p = v ^ p * (E.a ^ p) ^ u := by
  let _ : CommGroup E.D := commGroupD E.toFlag
  let _ : AddCommGroup (Additive E.D) := addCommGroupD E.toFlag
  let vD : E.D := ⟨v, hv⟩
  have hnorm :
      (∏ i ∈ Finset.range p, (E.toFlag.T ^ (i * u)) vD : E.D) = vD ^ p := by
    apply Additive.ofMul.injective
    rw [ofMul_prod_range, ofMul_pow]
    have hsum :
        (∑ i ∈ Finset.range p, Additive.ofMul ((E.toFlag.T ^ (i * u)) vD)) =
          ∑ i ∈ Finset.range p,
            ((Kourovka.A5.ChainNorm.T (Nend E.toFlag)) ^ (i * u)) (Additive.ofMul vD) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (chainNorm_T_pow_apply E.toFlag (i * u) (Additive.ofMul vD)).symm
    rw [hsum]
    exact Kourovka.A5.ChainNorm.norm_pow
      (Nend E.toFlag) (Nend_pow_three E.toFlag) hp.out big
      (nsmul_Nend_eq_zero E big) u (Additive.ofMul vD)
  have hstep := mul_pow_eq_prod_mul_pow E.toFlag vD u p
  rw [hnorm, Subgroup.coe_pow, pow_mul] at hstep
  exact hstep

/-! ### Section 3. Coordinates modulo `p` vs natural lifts on `d` -/

omit [Finite G] hp in
/-- The central generator `E.d` has exact order `p`. -/
theorem orderOf_d (E : Frame G p) : orderOf E.d = p := by
  rw [← Nat.card_zpowers, E.genZ, E.sizeZ]

omit [Finite G] hp in
/-- Equality of powers of `E.d` corresponds exactly to equality in `ZMod p`. -/
theorem d_pow_eq_d_pow_iff (E : Frame G p) (m n : ℕ) :
    E.d ^ m = E.d ^ n ↔ (m : ZMod p) = (n : ZMod p) := by
  rw [pow_eq_pow_iff_modEq, orderOf_d E, ZMod.natCast_eq_natCast_iff]

omit [Finite G] in
/-- Reducing a natural exponent modulo `p` does not change `E.d ^ n`. -/
theorem d_pow_val_natCast (E : Frame G p) (n : ℕ) :
    E.d ^ (n : ZMod p).val = E.d ^ n := by
  rw [d_pow_eq_d_pow_iff E, ZMod.natCast_zmod_val]

omit [Finite G] in
/-- Equality of `E.d ^ x.val` for `x, y : ZMod p` is equivalent to `x = y`. -/
theorem d_pow_val_eq_iff (E : Frame G p) (x y : ZMod p) :
    E.d ^ x.val = E.d ^ y.val ↔ x = y := by
  rw [d_pow_eq_d_pow_iff E, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-! ### Section 4. Intrinsic subgroups and coordinate change equations -/

/-- Any two flags on `G` share the same `H = [G, G]`. -/
theorem flag_H_eq (F F' : Flag G p) : F'.H = F.H := by
  rw [F'.derived, F.derived]

/-- Any two flags on `G` share the same `D = C_G(H)`. -/
theorem flag_D_eq (F F' : Flag G p) : F'.D = F.D := by
  rw [F'.cent, F.cent, flag_H_eq F F']

omit [Finite G] hp in
/-- Conjugation on `F.D` by `v * F.a ^ u` (`v ∈ F.D`) equals `F.T ^ u`. -/
theorem conj_mul_pow_eq_T_pow (F : Flag G p) {v : G} (hv : v ∈ F.D) (u : ℕ) (x : F.D) :
    (v * F.a ^ u) * (x : G) * (v * F.a ^ u)⁻¹ = ((F.T ^ u) x : G) := by
  have hx' : ((F.T ^ u) x : G) ∈ F.D := ((F.T ^ u) x).property
  have h1 : (v * F.a ^ u) * (x : G) * (v * F.a ^ u)⁻¹ = v * ((F.T ^ u) x : G) * v⁻¹ := by
    rw [T_pow_coe F u x, mul_inv_rev]
    simp only [mul_assoc]
  rw [h1, F.commuteD hv hx', mul_inv_cancel_right]

omit [Finite G] hp in
/-- Commutator `[v * F.a ^ u, x]` in `Additive F.D` equals `((T N)^u - 1) x`. -/
theorem commutator_mul_pow_eq (F : Flag G p) {v : G} (hv : v ∈ F.D) (u : ℕ) (x : F.D) :
    letI : AddCommGroup (Additive F.D) := addCommGroupD F
    Additive.ofMul (⟨⁅v * F.a ^ u, (x : G)⁆, by
      rw [commutatorElement_def, conj_mul_pow_eq_T_pow F hv u x]
      exact F.D.mul_mem ((F.T ^ u) x).property (F.D.inv_mem x.property)⟩ : F.D) =
      ((Kourovka.A5.ChainNorm.T (Nend F)) ^ u - 1) (Additive.ofMul x) := by
  let _ : AddCommGroup (Additive F.D) := addCommGroupD F
  change _ = ((Kourovka.A5.ChainNorm.T (Nend F)) ^ u) (Additive.ofMul x) - Additive.ofMul x
  rw [chainNorm_T_pow_apply F, sub_eq_add_neg]
  apply Additive.toMul.injective
  apply Subtype.ext
  change ⁅v * F.a ^ u, (x : G)⁆ = ((F.T ^ u) x : G) * (x : G)⁻¹
  rw [commutatorElement_def, conj_mul_pow_eq_T_pow F hv u x]

/-- Iterated commutator `[v * E.a^u, [v * E.a^u, E.b^w * h']] = E.d ^ (u^2 * w)` for any
natural lifts `u, w : ℕ`, `v ∈ E.D`, and `h' ∈ E.H`. -/
theorem iterated_commutator_eq (E : Frame G p) {v h' : G} (hv : v ∈ E.D) (hh' : h' ∈ E.H)
    (u w : ℕ) :
    ⁅v * E.a ^ u, ⁅v * E.a ^ u, E.b ^ w * h'⁆⁆ = E.d ^ (u ^ 2 * w) := by
  let _ : CommGroup E.D := commGroupD E.toFlag
  let _ : AddCommGroup (Additive E.D) := addCommGroupD E.toFlag
  let a' := v * E.a ^ u
  let b'D : E.D := ⟨E.b ^ w * h', E.D.mul_mem (E.D.pow_mem E.bD w) (E.hd hh')⟩
  let c'D : E.D := ⟨⁅a', (b'D : G)⁆, by
    rw [commutatorElement_def, conj_mul_pow_eq_T_pow E.toFlag hv u b'D]
    exact E.D.mul_mem ((E.toFlag.T ^ u) b'D).property (E.D.inv_mem b'D.property)⟩
  let d'D : E.D := ⟨⁅a', (c'D : G)⁆, by
    rw [commutatorElement_def, conj_mul_pow_eq_T_pow E.toFlag hv u c'D]
    exact E.D.mul_mem ((E.toFlag.T ^ u) c'D).property (E.D.inv_mem c'D.property)⟩
  let M : AddMonoid.End (Additive E.D) := (Kourovka.A5.ChainNorm.T (Nend E.toFlag)) ^ u - 1
  have hc' : Additive.ofMul c'D = M (Additive.ofMul b'D) :=
    commutator_mul_pow_eq E.toFlag hv u b'D
  have hd' : Additive.ofMul d'D = M (Additive.ofMul c'D) :=
    commutator_mul_pow_eq E.toFlag hv u c'D
  have hd'_sq : Additive.ofMul d'D =
      (u ^ 2 • (Nend E.toFlag) ^ 2) (Additive.ofMul b'D) := by
    rw [hd', hc']
    change (M ^ 2) (Additive.ofMul b'D) = _
    rw [show M ^ 2 = u ^ 2 • (Nend E.toFlag) ^ 2 from
      Kourovka.A5.ChainNorm.pow_sub_one_sq (Nend E.toFlag) (Nend_pow_three E.toFlag) u]
  let bD : E.D := ⟨E.b, E.bD⟩
  let h'D : E.D := ⟨h', E.hd hh'⟩
  have hb'D : Additive.ofMul b'D = w • Additive.ofMul bD + Additive.ofMul h'D := by
    apply Additive.toMul.injective
    apply Subtype.ext
    rfl
  obtain ⟨B, C, L, hB, _, hL, hBC, hCL, _, _, _⟩ := E.chain
  have hB_eq : Additive.ofMul bD = B := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact hB.symm
  have hN2B : ((Nend E.toFlag) ^ 2) (Additive.ofMul bD) = L := by
    rw [hB_eq, pow_two]
    change E.toFlag.Nadd (E.toFlag.Nadd B) = L
    rw [hBC, hCL]
  have hN2h' : ((Nend E.toFlag) ^ 2) (Additive.ofMul h'D) = 0 :=
    Nend_sq_eq_zero_of_mem_H E.toFlag hh'
  have hd'_val : Additive.ofMul d'D = (u ^ 2 * w) • L := by
    rw [hd'_sq, hb'D]
    change u ^ 2 • (((Nend E.toFlag) ^ 2) (w • Additive.ofMul bD + Additive.ofMul h'D)) = _
    rw [map_add, map_nsmul, hN2B, hN2h', add_zero, smul_smul]
  have hcoe := congrArg (fun z : Additive E.D => (z.toMul : G)) hd'_val
  simpa only [toMul_ofMul, toMul_nsmul, Subgroup.coe_pow, hL] using hcoe

/-- Exact coordinate change equations for two frames `E, E' : Frame G p` related by
`E'.a = (E.b ^ k * h) * E.a ^ u` and `E'.b = E.b ^ w * h'` with arbitrary natural lifts `u, w, k`. -/
theorem change_equations_nat (E E' : Frame G p) (big : 3 < p)
    {h h' : G} (hh : h ∈ E.H) (hh' : h' ∈ E.H) (u w k : ℕ)
    (ha' : E'.a = (E.b ^ k * h) * E.a ^ u)
    (hb' : E'.b = E.b ^ w * h') :
    E'.d = E.d ^ (u ^ 2 * w) ∧
    E'.d = E.d ^ (((u : ZMod p) ^ 2 * (w : ZMod p)).val) ∧
    E'.t * (u : ZMod p) ^ 2 = E.t ∧
    E'.s * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * E.s + (k : ZMod p) * E.t := by
  have hv : E.b ^ k * h ∈ E.D := E.D.mul_mem (E.D.pow_mem E.bD k) (E.hd hh)
  have hd_nat : E'.d = E.d ^ (u ^ 2 * w) := by
    rw [E'.dc, E'.cb, ha', hb']
    exact iterated_commutator_eq E hv hh' u w
  have hd_mod : E'.d = E.d ^ (((u : ZMod p) ^ 2 * (w : ZMod p)).val) := by
    rw [hd_nat, ← d_pow_val_natCast E (u ^ 2 * w)]
    simp only [Nat.cast_mul, Nat.cast_pow]
  have hdH : E.d ∈ E.H := E.zh (E.genZ ▸ mem_zpowers E.d)
  have hw_ne : (w : ZMod p) ≠ 0 := by
    intro hw0
    have hdvd : p ∣ w := (ZMod.natCast_eq_zero_iff w p).mp hw0
    obtain ⟨q, rfl⟩ := hdvd
    have hbp : E.b ^ (p * q) ∈ E.H := by
      rw [pow_mul, E.pb]
      exact E.H.pow_mem (E.H.pow_mem hdH E.t.val) q
    have hbH : E'.b ∈ E.H := by
      rw [hb']
      exact E.H.mul_mem hbp hh'
    rw [← flag_H_eq E.toFlag E'.toFlag] at hbH
    exact E'.bH hbH
  have hbp' : E'.b ^ p = E.d ^ (E.t.val * w) := by
    have hcomm : Commute (E.b ^ w) h' :=
      E.toFlag.commuteD (E.D.pow_mem E.bD w) (E.hd hh')
    rw [hb', hcomm.mul_pow, E.elementary big h' hh', mul_one, ← pow_mul, mul_comm w p,
      pow_mul, E.pb, ← pow_mul]
  have ht_eq : E'.t * (u : ZMod p) ^ 2 = E.t := by
    have hpow : E.d ^ (u ^ 2 * w * E'.t.val) = E.d ^ (E.t.val * w) := by
      rw [pow_mul, ← hd_nat, ← E'.pb, hbp']
    have hmod := (d_pow_eq_d_pow_iff E _ _).mp hpow
    simp only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] at hmod
    have hmul : (E'.t * (u : ZMod p) ^ 2) * (w : ZMod p) = E.t * (w : ZMod p) := by
      calc (E'.t * (u : ZMod p) ^ 2) * (w : ZMod p)
          = (u : ZMod p) ^ 2 * (w : ZMod p) * E'.t := by ring
        _ = E.t * (w : ZMod p) := hmod
    exact zmod_mul_right_cancel hw_ne hmul
  have hap' : E'.a ^ p = E.d ^ (E.t.val * k + E.s.val * u) := by
    rw [ha', pow_p_mul_pow E big hv u]
    have hcomm : Commute (E.b ^ k) h :=
      E.toFlag.commuteD (E.D.pow_mem E.bD k) (E.hd hh)
    rw [hcomm.mul_pow, E.elementary big h hh, mul_one, ← pow_mul, mul_comm k p, pow_mul,
      E.pb, E.pa, ← pow_mul, ← pow_mul, ← pow_add]
  have hs_eq : E'.s * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * E.s + (k : ZMod p) * E.t := by
    have hpow : E.d ^ (u ^ 2 * w * E'.s.val) = E.d ^ (E.t.val * k + E.s.val * u) := by
      rw [pow_mul, ← hd_nat, ← E'.pa, hap']
    have hmod := (d_pow_eq_d_pow_iff E _ _).mp hpow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] at hmod
    calc E'.s * (u : ZMod p) ^ 2 * (w : ZMod p)
        = (u : ZMod p) ^ 2 * (w : ZMod p) * E'.s := by ring
      _ = E.t * (k : ZMod p) + E.s * (u : ZMod p) := hmod
      _ = (u : ZMod p) * E.s + (k : ZMod p) * E.t := by ring
  exact ⟨hd_nat, hd_mod, ht_eq, hs_eq⟩

/-- Coordinate change equations stated with `ZMod p` units `u, w : (ZMod p)ˣ` and `k : ZMod p`. -/
theorem change_equations (E E' : Frame G p) (big : 3 < p)
    {h h' : G} (hh : h ∈ E.H) (hh' : h' ∈ E.H)
    (u w : (ZMod p)ˣ) (k : ZMod p)
    (ha' : E'.a = (E.b ^ k.val * h) * E.a ^ (u : ZMod p).val)
    (hb' : E'.b = E.b ^ (w : ZMod p).val * h') :
    E'.d = E.d ^ (((u : ZMod p) ^ 2 * (w : ZMod p)).val) ∧
    E'.t * (u : ZMod p) ^ 2 = E.t ∧
    E'.s * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * E.s + k * E.t := by
  have hres := change_equations_nat E E' big hh hh' (u : ZMod p).val (w : ZMod p).val k.val ha' hb'
  simp only [ZMod.natCast_zmod_val] at hres
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-! ### Section 5. Arbitrary second frame has this coordinate form -/

private lemma qcard_local (U : Subgroup G) {m : ℕ} (e : Nat.card G = m * Nat.card U) :
    Nat.card (G ⧸ U) = m :=
  Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((card_eq_card_quotient_mul_card_subgroup U).symm.trans e)

private lemma stepGen_local {U V : Subgroup G} (uv : U ≤ V)
    (size : Nat.card V = Nat.card U * p) {x : G} (hx : x ∈ V) (out : x ∉ U) :
    U ⊔ zpowers x = V := by
  let W := U ⊔ zpowers x
  have l : U ≤ W := le_sup_left
  have r : W ≤ V := sup_le uv (zpowers_le.mpr hx)
  obtain ⟨n, hn⟩ := card_dvd_of_le l
  have dn : n ∣ p := by
    have e := card_dvd_of_le r
    rw [hn, size] at e
    exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp e
  rcases (Nat.dvd_prime hp.out).mp dn with h | h
  · have eq := eq_of_le_of_card_ge l (by rw [hn, h, mul_one])
    exact False.elim (out (eq.symm ▸ (show x ∈ W from
      (le_sup_right : zpowers x ≤ W) (mem_zpowers x))))
  · exact eq_of_le_of_card_ge r (by rw [hn, h, size])

private lemma map_zpowers_eq {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (f : H₁ →* H₂) (x : H₁) :
    (zpowers x).map f = zpowers (f x) := by
  ext y
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (map_zpow f x n).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨x ^ n, ⟨n, rfl⟩, map_zpow f x n⟩

/-- Order of `F.a` modulo `F.D` is `p`. -/
theorem orderOf_mk_a (F : Flag G p) :
    letI := F.normalD
    orderOf (mk' F.D F.a) = p := by
  let _ := F.normalD
  have hq : Nat.card (G ⧸ F.D) = p := qcard_local F.D (by rw [F.sizeG, F.sizeD]; ring)
  have hne : mk' F.D F.a ≠ 1 := fun h => F.out ((eq_one_iff F.a).mp h)
  have hdvd : orderOf (mk' F.D F.a) ∣ p := by
    have h := _root_.orderOf_dvd_natCard (mk' F.D F.a)
    rwa [hq] at h
  exact ((Nat.dvd_prime hp.out).mp hdvd).resolve_left (fun h => hne (orderOf_eq_one_iff.mp h))

/-- Every element `x : G` has the form `v * F.a ^ u.val` with `v ∈ F.D` and `u : ZMod p`. -/
theorem exists_decomp_a (F : Flag G p) (x : G) :
    ∃ (v : G) (u : ZMod p), v ∈ F.D ∧ x = v * F.a ^ u.val := by
  classical
  let _ := F.normalD
  have hq : Nat.card (G ⧸ F.D) = p := qcard_local F.D (by rw [F.sizeG, F.sizeD]; ring)
  have hord : orderOf (mk' F.D F.a) = p := orderOf_mk_a F
  have htop : zpowers (mk' F.D F.a) = ⊤ :=
    eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hq])
  have hx : mk' F.D x ∈ zpowers (mk' F.D F.a) := by rw [htop]; exact mem_top _
  rw [(isOfFinOrder_of_finite (mk' F.D F.a)).mem_zpowers_iff_mem_range_orderOf] at hx
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hx
  have hlt : i < p := by rw [← hord]; exact Finset.mem_range.mp hi
  have hmem : x * (F.a ^ i)⁻¹ ∈ F.D := by
    apply (eq_one_iff _).mp
    change mk' F.D (x * (F.a ^ i)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, heq, mul_inv_cancel]
  refine ⟨x * (F.a ^ i)⁻¹, (i : ZMod p), hmem, ?_⟩
  rw [ZMod.val_natCast_of_lt hlt, inv_mul_cancel_right]

omit [Finite G] in
/-- Order of `E.b` modulo `E.H` is `p`. -/
theorem orderOf_mk_b (E : Frame G p) :
    letI := E.norm
    orderOf (mk' E.H E.b) = p := by
  let _ := E.norm
  have hne : mk' E.H E.b ≠ 1 := fun h => E.bH ((eq_one_iff E.b).mp h)
  have hpow : (mk' E.H E.b) ^ p = 1 := by
    rw [← map_pow, E.pb]
    exact (eq_one_iff _).mpr (E.H.pow_mem (E.zh (E.genZ ▸ mem_zpowers E.d)) _)
  have hdvd : orderOf (mk' E.H E.b) ∣ p := orderOf_dvd_of_pow_eq_one hpow
  exact ((Nat.dvd_prime hp.out).mp hdvd).resolve_left (fun h => hne (orderOf_eq_one_iff.mp h))

/-- Every element `y ∈ E.D` has the form `E.b ^ k.val * h` with `k : ZMod p` and `h ∈ E.H`. -/
theorem exists_decomp_D (E : Frame G p) {y : G} (hy : y ∈ E.D) :
    ∃ (k : ZMod p) (h : G), h ∈ E.H ∧ y = E.b ^ k.val * h := by
  classical
  let _ := E.norm
  have hord : orderOf (mk' E.H E.b) = p := orderOf_mk_b E
  have hmap : E.D.map (mk' E.H) = zpowers (mk' E.H E.b) := by
    rw [← E.genD, Subgroup.map_sup, map_zpowers_eq]
    have hHbot : E.H.map (mk' E.H) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨z, hz, rfl⟩
      exact mem_bot.mpr ((eq_one_iff z).mpr hz)
    rw [hHbot, bot_sup_eq]
  have hy' : mk' E.H y ∈ zpowers (mk' E.H E.b) := by
    rw [← hmap]
    exact ⟨y, hy, rfl⟩
  rw [(isOfFinOrder_of_finite (mk' E.H E.b)).mem_zpowers_iff_mem_range_orderOf] at hy'
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hy'
  have hlt : j < p := by rw [← hord]; exact Finset.mem_range.mp hj
  have hmem : (E.b ^ j)⁻¹ * y ∈ E.H := by
    apply (eq_one_iff _).mp
    change mk' E.H ((E.b ^ j)⁻¹ * y) = 1
    rw [map_mul, map_inv, map_pow, heq, inv_mul_cancel]
  refine ⟨(j : ZMod p), (E.b ^ j)⁻¹ * y, hmem, ?_⟩
  rw [ZMod.val_natCast_of_lt hlt, mul_inv_cancel_left]

/-- Every second frame `E' : Frame G p` has the exact coordinate form
`E'.a = (E.b ^ k.val * h) * E.a ^ u.val` and `E'.b = E.b ^ w.val * h'` with
`u, w : (ZMod p)ˣ`, `k : ZMod p`, and `h, h' ∈ E.H`. -/
theorem exists_coordinate_form (E E' : Frame G p) :
    ∃ (u w : (ZMod p)ˣ) (k : ZMod p) (h h' : G),
      h ∈ E.H ∧ h' ∈ E.H ∧
      E'.a = (E.b ^ k.val * h) * E.a ^ (u : ZMod p).val ∧
      E'.b = E.b ^ (w : ZMod p).val * h' := by
  obtain ⟨v, u0, hv, ha'⟩ := exists_decomp_a E.toFlag E'.a
  have hu0 : u0 ≠ 0 := by
    intro h0
    rw [h0, ZMod.val_zero, pow_zero, mul_one] at ha'
    rw [← flag_D_eq E.toFlag E'.toFlag] at hv
    exact E'.out (ha'.symm ▸ hv)
  obtain ⟨k, h, hh, hv_eq⟩ := exists_decomp_D E hv
  have hb'D : E'.b ∈ E.D := by
    rw [← flag_D_eq E.toFlag E'.toFlag]
    exact E'.bD
  obtain ⟨w0, h', hh', hb'⟩ := exists_decomp_D E hb'D
  have hw0 : w0 ≠ 0 := by
    intro h0
    rw [h0, ZMod.val_zero, pow_zero, one_mul] at hb'
    rw [← flag_H_eq E.toFlag E'.toFlag] at hh'
    exact E'.bH (hb'.symm ▸ hh')
  refine ⟨zmodUnitOfNeZero hu0, zmodUnitOfNeZero hw0, k, h, h', hh, hh', ?_, ?_⟩
  · simpa only [zmodUnitOfNeZero_val, hv_eq] using ha'
  · simpa only [zmodUnitOfNeZero_val] using hb'

/-- Forward direction for an arbitrary second frame `E'`: there exist `u, w : (ZMod p)ˣ` and
`k : ZMod p` realizing the transformation equations and `E'.d = E.d ^ (u^2 * w).val`. -/
theorem change_of_frames (E E' : Frame G p) (big : 3 < p) :
    ∃ (u w : (ZMod p)ˣ) (k : ZMod p),
      E'.d = E.d ^ (((u : ZMod p) ^ 2 * (w : ZMod p)).val) ∧
      E'.t * (u : ZMod p) ^ 2 = E.t ∧
      E'.s * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * E.s + k * E.t := by
  obtain ⟨u, w, k, h, h', hh, hh', ha', hb'⟩ := exists_coordinate_form E E'
  obtain ⟨hd, ht, hs⟩ := change_equations E E' big hh hh' u w k ha' hb'
  exact ⟨u, w, k, hd, ht, hs⟩

/-! ### Section 6. Converse construction and full `iff` -/

/-- Converse construction: given `E : Frame G p`, `u, w : (ZMod p)ˣ`, `k : ZMod p`, and
`h, h' ∈ E.H`, there exists a frame `E' : Frame G p` with
`E'.a = (E.b ^ k.val * h) * E.a ^ u.val`, `E'.b = E.b ^ w.val * h'`, and the exact
transformed invariants `d'`, `t'`, `s'`. -/
theorem construct_changed_frame (E : Frame G p) (big : 3 < p)
    (u w : (ZMod p)ˣ) (k : ZMod p) {h h' : G} (hh : h ∈ E.H) (hh' : h' ∈ E.H) :
    ∃ E' : Frame G p,
      E'.a = (E.b ^ k.val * h) * E.a ^ (u : ZMod p).val ∧
      E'.b = E.b ^ (w : ZMod p).val * h' ∧
      E'.d = E.d ^ (((u : ZMod p) ^ 2 * (w : ZMod p)).val) ∧
      E'.t * (u : ZMod p) ^ 2 = E.t ∧
      E'.s * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * E.s + k * E.t := by
  let _ := E.toFlag.normalD
  let _ := E.norm
  let a' := (E.b ^ k.val * h) * E.a ^ (u : ZMod p).val
  let b' := E.b ^ (w : ZMod p).val * h'
  have hv : E.b ^ k.val * h ∈ E.D := E.D.mul_mem (E.D.pow_mem E.bD _) (E.hd hh)
  have ha'_out : a' ∉ E.D := by
    intro hmem
    have hpow : E.a ^ (u : ZMod p).val ∈ E.D := by
      have := E.D.mul_mem (E.D.inv_mem hv) hmem
      simpa only [a', inv_mul_cancel_left] using this
    have hq1 : (mk' E.D E.a) ^ (u : ZMod p).val = 1 := by
      rw [← map_pow]
      exact (eq_one_iff _).mpr hpow
    have hdvd : p ∣ (u : ZMod p).val := by
      have h1 := orderOf_dvd_of_pow_eq_one hq1
      rwa [orderOf_mk_a E.toFlag] at h1
    have hu0 : (u : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val (u : ZMod p)]
      exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    exact u.ne_zero hu0
  have ha'_gen : E.D ⊔ zpowers a' = ⊤ :=
    stepGen_local le_top (by rw [card_top, E.sizeG, E.sizeD, pow_succ p 3]) (mem_top a') ha'_out
  let F' : Flag G p :=
    { E.toFlag with
      a := a'
      out := ha'_out
      gen := ha'_gen }
  have hb'_D : b' ∈ F'.D := E.D.mul_mem (E.D.pow_mem E.bD _) (E.hd hh')
  have hb'_out : b' ∉ F'.H := by
    intro hmem
    have hpow : E.b ^ (w : ZMod p).val ∈ E.H := by
      have := E.H.mul_mem hmem (E.H.inv_mem hh')
      simpa only [b', mul_inv_cancel_right] using this
    have hq1 : (mk' E.H E.b) ^ (w : ZMod p).val = 1 := by
      rw [← map_pow]
      exact (eq_one_iff _).mpr hpow
    have hdvd : p ∣ (w : ZMod p).val := by
      have h1 := orderOf_dvd_of_pow_eq_one hq1
      rwa [orderOf_mk_b E] at h1
    have hw0 : (w : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val (w : ZMod p)]
      exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    exact w.ne_zero hw0
  obtain ⟨E', hF', hb'eq⟩ := F'.adapt big b' hb'_D hb'_out
  have ha'eq : E'.a = a' := congrArg Flag.a hF'
  obtain ⟨hd, ht, hs⟩ := change_equations E E' big hh hh' u w k ha'eq hb'eq
  exact ⟨E', ha'eq, hb'eq, hd, ht, hs⟩

private lemma cancel_unit_right {R : Type*} [CommRing R] (u : Rˣ) {a b : R}
    (h : a * (u : R) = b * (u : R)) : a = b := by
  calc a = a * ((u : R) * (u⁻¹ : Rˣ)) := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (a * (u : R)) * (u⁻¹ : Rˣ) := by rw [← mul_assoc]
    _ = (b * (u : R)) * (u⁻¹ : Rˣ) := by rw [h]
    _ = b * ((u : R) * (u⁻¹ : Rˣ)) := by rw [mul_assoc]
    _ = b := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- Complete characterization of achievable `(s', t')` frame parameters on `G`. -/
theorem exists_frame_iff (E : Frame G p) (big : 3 < p) (s' t' : ZMod p) :
    (∃ E' : Frame G p, E'.s = s' ∧ E'.t = t') ↔
      ∃ (u w : (ZMod p)ˣ) (k : ZMod p),
        t' * (u : ZMod p) ^ 2 = E.t ∧
        s' * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * E.s + k * E.t := by
  constructor
  · rintro ⟨E', rfl, rfl⟩
    obtain ⟨u, w, k, _, ht, hs⟩ := change_of_frames E E' big
    exact ⟨u, w, k, ht, hs⟩
  · rintro ⟨u, w, k, ht, hs⟩
    obtain ⟨E', _, _, _, ht', hs'⟩ :=
      construct_changed_frame E big u w k E.H.one_mem E.H.one_mem
    refine ⟨E', ?_, ?_⟩
    · apply cancel_unit_right (u ^ 2 * w)
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      rw [← mul_assoc, hs', ← hs, mul_assoc]
    · apply cancel_unit_right (u ^ 2)
      simp only [Units.val_pow_eq_pow_val]
      rw [ht', ht]

/-! ### Section 7. Transport of flags and frames under group isomorphisms -/

section Transport

variable {G' : Type*} [Group G']

omit [Finite G] in
private lemma map_center_eq (e : G ≃* G') : (center G).map e.toMonoidHom = center G' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_center_iff] at hx
    rw [mem_center_iff]
    intro g'
    obtain ⟨g, rfl⟩ := e.surjective g'
    change e g * e x = e x * e g
    rw [← map_mul, ← map_mul, hx g]
  · intro hy
    rw [mem_center_iff] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [SetLike.mem_coe, mem_center_iff]
    intro g
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hy (e g)

omit [Finite G] in
private lemma map_centralizer_eq (e : G ≃* G') (K : Subgroup G) :
    (centralizer (K : Set G)).map e.toMonoidHom =
      centralizer ((K.map e.toMonoidHom : Subgroup G') : Set G') := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_centralizer_iff] at hx
    rw [mem_centralizer_iff]
    rintro _ ⟨k, hk, rfl⟩
    change e k * e x = e x * e k
    rw [← map_mul, ← map_mul, hx k hk]
  · intro hy
    rw [mem_centralizer_iff] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [SetLike.mem_coe, mem_centralizer_iff]
    intro k hk
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hy (e k) ⟨k, hk, rfl⟩

omit [Finite G] in
private lemma card_map_eq (e : G ≃* G') (K : Subgroup G) :
    Nat.card (K.map e.toMonoidHom) = Nat.card K :=
  (Nat.card_congr (e.subgroupMap K).toEquiv).symm

omit [Finite G] in
private lemma map_zpowers_equiv (e : G ≃* G') (x : G) :
    (zpowers x).map e.toMonoidHom = zpowers (e x) :=
  map_zpowers_eq e.toMonoidHom x

omit [Finite G] hp in
/-- Transport a `Flag G p` along a group isomorphism `e : G ≃* G'`. -/
def mapFlag (e : G ≃* G') (F : Flag G p) : Flag G' p where
  H := F.H.map e.toMonoidHom
  D := F.D.map e.toMonoidHom
  h := e F.h
  a := e F.a
  sizeG := by rw [← Nat.card_congr e.toEquiv, F.sizeG]
  sizeZ := by rw [← map_center_eq e, card_map_eq, F.sizeZ]
  sizeH := by rw [card_map_eq, F.sizeH]
  sizeD := by rw [card_map_eq, F.sizeD]
  zh := by rw [← map_center_eq e]; exact Subgroup.map_mono F.zh
  hd := Subgroup.map_mono F.hd
  norm := by
    have := F.norm
    constructor
    rintro _ ⟨x, hx, rfl⟩ g'
    obtain ⟨g, rfl⟩ := e.surjective g'
    refine ⟨g * x * g⁻¹, F.norm.conj_mem x hx g, ?_⟩
    simp [map_mul, map_inv]
  central := by
    rintro x' _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective x'
    rw [← map_center_eq e]
    exact ⟨⁅x, y⁆, F.central x y hy, map_commutatorElement e.toMonoidHom x y⟩
  liftGen := by
    rw [← map_center_eq e, ← map_zpowers_equiv e, ← Subgroup.map_sup, F.liftGen]
  hH := ⟨F.h, F.hH, rfl⟩
  hZ := by
    rw [← map_center_eq e]
    rintro ⟨x, hx, hxe⟩
    exact F.hZ (e.injective hxe ▸ hx)
  onto := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ (center G).map e.toMonoidHom := by rwa [map_center_eq e]
    obtain ⟨z, hz, rfl⟩ := hy'
    obtain ⟨x, hx⟩ := F.onto ⟨z, hz⟩
    have hxval : ⁅x, F.h⁆ = z := congrArg Subtype.val hx
    refine ⟨e x, Subtype.ext ?_⟩
    change ⁅e x, e F.h⁆ = e z
    rw [← map_commutatorElement, hxval]
  kernel := by
    ext y
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change ⁅y, e F.h⁆ = 1 ↔ y ∈ F.D.map e.toMonoidHom
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_commutatorElement]
    constructor
    · intro h1
      have h1' : ⁅x, F.h⁆ = 1 := e.injective (by rw [h1, map_one])
      have hx : x ∈ F.D := by
        rw [← F.kernel]
        exact Subtype.ext h1'
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x', hx', hxe⟩
      have hxx : x' = x := e.injective hxe
      subst hxx
      have h1' : ⁅x', F.h⁆ = 1 := by
        rw [← F.kernel] at hx'
        exact congrArg Subtype.val hx'
      rw [h1', map_one]
  cent := by rw [F.cent, map_centralizer_eq e]
  ab := by
    refine IsMulCommutative.of_comm fun x y => ?_
    rcases x with ⟨_, ⟨x0, hx0, rfl⟩⟩
    rcases y with ⟨_, ⟨y0, hy0, rfl⟩⟩
    apply Subtype.ext
    change e x0 * e y0 = e y0 * e x0
    rw [← map_mul, ← map_mul, F.commuteD hx0 hy0]
  out := by
    rintro ⟨x, hx, hxe⟩
    exact F.out (e.injective hxe ▸ hx)
  gen := by
    rw [← map_zpowers_equiv e, ← Subgroup.map_sup, F.gen]
    exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective

omit [Finite G] hp in
/-- Transport a `Frame G p` along a group isomorphism `e : G ≃* G'`, preserving `s` and `t`. -/
def mapFrame (e : G ≃* G') (E : Frame G p) : Frame G' p where
  toFlag := mapFlag e E.toFlag
  b := e E.b
  c := e E.c
  d := e E.d
  s := E.s
  t := E.t
  bD := ⟨E.b, E.bD, rfl⟩
  bH := by
    rintro ⟨x, hx, hxe⟩
    exact E.bH (e.injective hxe ▸ hx)
  cb := by change e E.c = ⁅e E.a, e E.b⁆; rw [← map_commutatorElement, E.cb]
  dc := by change e E.d = ⁅e E.a, e E.c⁆; rw [← map_commutatorElement, E.dc]
  genD := by
    change E.H.map e.toMonoidHom ⊔ zpowers (e E.b) = E.D.map e.toMonoidHom
    rw [← map_zpowers_equiv e, ← Subgroup.map_sup, E.genD]
  genH := by
    change center G' ⊔ zpowers (e E.c) = E.H.map e.toMonoidHom
    rw [← map_center_eq e, ← map_zpowers_equiv e, ← Subgroup.map_sup, E.genH]
  genZ := by
    rw [← map_center_eq e, ← map_zpowers_equiv e, E.genZ]
  pc := by rw [← map_pow, E.pc, map_one]
  pd := by rw [← map_pow, E.pd, map_one]
  pb := by rw [← map_pow, ← map_pow, E.pb]
  pa := by change e E.a ^ p = e E.d ^ E.s.val; rw [← map_pow, ← map_pow, E.pa]

omit [Finite G] hp in
@[simp] theorem mapFrame_s (e : G ≃* G') (E : Frame G p) : (mapFrame e E).s = E.s := rfl

omit [Finite G] hp in
@[simp] theorem mapFrame_t (e : G ≃* G') (E : Frame G p) : (mapFrame e E).t = E.t := rfl

omit [Finite G] in
/-- Frame parameter transformation under any group isomorphism `e : G ≃* G'`. -/
theorem change_of_frames_iso [Finite G'] (e : G ≃* G')
    (E : Frame G p) (E' : Frame G' p) (big : 3 < p) :
    ∃ (u w : (ZMod p)ˣ) (k : ZMod p),
      E'.d = e E.d ^ (((u : ZMod p) ^ 2 * (w : ZMod p)).val) ∧
      E'.t * (u : ZMod p) ^ 2 = E.t ∧
      E'.s * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * E.s + k * E.t :=
  change_of_frames (mapFrame e E) E' big

end Transport

end Kourovka1599.A5.ChainChange
