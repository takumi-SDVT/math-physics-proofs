import Kourovka.Analytic.APDensityCRT
import Mathlib.Data.Nat.Prime.Basic

/-! Additive-character cancellation on unit/AP residue sets via a
prime-power translation. This provides the zero-support mechanism for
the reduced major-arc coefficients, with explicit divisibility conditions. -/
namespace Kourovka.Analytic.FiniteFourier
open scoped BigOperators
variable {q : ℕ} [NeZero q]

theorem sum_cancel_shift (s : Finset (ZMod q)) (k z : ZMod q)
    (hs : ∀ r, r ∈ s ↔ r+z ∈ s) (hz : k*z ≠ 0) :
    ∑ r ∈ s, ZMod.stdAddChar (k*r) = 0 := by
  classical
  have hsum : (∑ r ∈ s, ZMod.stdAddChar (k*(r+z))) =
      ∑ r ∈ s, ZMod.stdAddChar (k*r) := by
    apply Finset.sum_bij (fun r _ => r+z)
    · intro r hr
      exact (hs r).mp hr
    · intro a ha b hb hab
      exact add_right_cancel hab
    · intro b hb
      refine ⟨b-z, (hs (b-z)).mpr (by simpa using hb), by simp⟩
    · intro r hr
      rfl
  simp only [mul_add, AddChar.map_add_eq_mul, ← Finset.sum_mul] at hsum
  have hc : ZMod.stdAddChar (k*z) ≠ 1 := by
    intro h
    apply hz
    apply ZMod.injective_stdAddChar
    simpa using h
  have hz' : (∑ r ∈ s, ZMod.stdAddChar (k*r)) * (ZMod.stdAddChar (k*z)-1)=0 := by
    rw [mul_sub,mul_one,hsum,sub_self]
  exact (mul_eq_zero.mp hz').resolve_right (sub_ne_zero.mpr hc)

theorem isUnit_iff_val_coprime (r : ZMod q) :
    IsUnit r ↔ r.val.Coprime q := by
  calc
    IsUnit r ↔ IsUnit (r.val : ZMod q) := by rw [ZMod.natCast_zmod_val]
    _ ↔ _ := ZMod.isUnit_iff_coprime _ _

theorem shift_preserves_unit (r : ZMod q) (z : ℕ)
    (hz : ∀ p, p.Prime → p ∣ q → p ∣ z) :
    IsUnit (r+(z:ZMod q)) ↔ IsUnit r := by
  have hv : (r+(z:ZMod q)).val = (r.val+z)%q := by
    calc
      _ = ((r.val:ZMod q)+(z:ZMod q)).val := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [← Nat.cast_add, ZMod.val_natCast]
  rw [isUnit_iff_val_coprime, isUnit_iff_val_coprime, hv]
  have hbad : ¬((r.val+z)%q).Coprime q ↔ ¬r.val.Coprime q := by
    rw [Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
    constructor
    · rintro ⟨p,hp,ha,hq⟩
      exact ⟨p,hp,(Nat.dvd_add_iff_left (hz p hp hq)).mpr ((Nat.dvd_mod_iff hq).mp ha),hq⟩
    · rintro ⟨p,hp,ha,hq⟩
      exact ⟨p,hp,(Nat.dvd_mod_iff hq).mpr ((Nat.dvd_add_iff_left (hz p hp hq)).mp ha),hq⟩
  simpa using not_congr hbad

theorem shift_preserves_ap (r : ZMod q) (z a : ℕ)
    (hz : q.gcd a ∣ z) :
    Nat.ModEq (q.gcd a) (r+(z:ZMod q)).val 1 ↔
      Nat.ModEq (q.gcd a) r.val 1 := by
  have hv : (r+(z:ZMod q)).val = (r.val+z)%q := by
    calc
      _ = ((r.val:ZMod q)+(z:ZMod q)).val := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [← Nat.cast_add, ZMod.val_natCast]
  rw [hv]
  have hmod : Nat.ModEq (q.gcd a) ((r.val+z)%q) (r.val+z) :=
    (Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_left _ _)
  have hadd : Nat.ModEq (q.gcd a) (r.val+z) r.val := by
    simpa using (Nat.ModEq.refl r.val).add (Nat.modEq_zero_iff_dvd.mpr hz)
  have hr := hmod.trans hadd
  exact ⟨fun hh => hr.symm.trans hh, fun hh => hr.trans hh⟩

/-- For p²|q, every prime dividing q also divides q/p. -/
theorem primes_dvd_div_of_sq_dvd {p : ℕ} (hp : p.Prime) (hsq : p^2 ∣ q)
    {l : ℕ} (hl : l.Prime) (hld : l ∣ q) : l ∣ q/p := by
  have hpd : p ∣ q := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  have hq : (q/p)*p=q := Nat.div_mul_cancel hpd
  have hh : l ∣ (q/p)*p := by simpa only [hq] using hld
  rcases hl.dvd_mul.mp hh with h|h
  · exact h
  · have he : l=p := (Nat.prime_dvd_prime_iff_eq hl hp).mp h
    subst l
    exact Nat.dvd_div_of_mul_dvd (by simpa [pow_two] using hsq)

/-- Vanishing of an AP/unit additive sum at a prime-square component
when the shift q/p still preserves the congruence and frequency is not
a multiple of p. -/
theorem prime_square_ap_sum_zero {p : ℕ} (hp : p.Prime) (hsq : p^2 ∣ q)
    (a k : ℕ) (hap : q.gcd a ∣ q/p) (hk : ¬ p ∣ k) :
    ∑ r ∈ apAllowed q (fun _ : Unit => a) (), ZMod.stdAddChar ((k:ZMod q)*r)=0 := by
  classical
  have hd : p ∣ q := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  have hz : ((k:ZMod q)*((q/p:ℕ):ZMod q)) ≠ 0 := by
    intro hzero
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hzero
    have hh : p*(q/p) ∣ k*(q/p) := by
      simpa only [Nat.mul_div_cancel' hd] using hzero
    apply hk
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd) hp.pos) hh
  apply sum_cancel_shift _ (k:ZMod q) ((q/p:ℕ):ZMod q) _ hz
  intro r
  rw [mem_apAllowed, mem_apAllowed, shift_preserves_unit r _ (fun l hl hld =>
    primes_dvd_div_of_sq_dvd hp hsq hl hld), shift_preserves_ap r _ a hap]

#print axioms sum_cancel_shift
#print axioms shift_preserves_unit
#print axioms shift_preserves_ap
#print axioms prime_square_ap_sum_zero
end Kourovka.Analytic.FiniteFourier
