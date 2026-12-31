import Kourovka.FrattiniCoprime

/-!
Duet draft (local fact L3, degree-4 part). Counting fixed points of a coprime `x`-group action:
on a group of order `R^r` the fixed subgroup has order `R^w` and `x ∣ R^r - R^w`.
Consequence: if `x ∤ R^j - 1` for `1 ≤ j < n`, a group of order `R^n` with `Φ(P) ≠ 1`
admits no nontrivial action of an `x`-group (F5: `n = 4`, `ord_x R = 4`; low side: `n = 3`,
`ord_x R = 3`).
-/

namespace Kourovka1599

open Subgroup

variable {P Q : Type*} [Group P] [Finite P] [Group Q] [Finite Q] [MulDistribMulAction Q P]

/-- The induced action on `P ⧸ Φ(P)`, as a homomorphism to `MulAut`. -/
noncomputable def frattiniQuotHom : Q →* MulAut (P ⧸ frattini P) where
  toFun q := QuotientGroup.congr (frattini P) (frattini P) (MulDistribMulAction.toMulAut Q P q)
    ((characteristic_iff_map_eq.mp inferInstance) _)
  map_one' := by
    ext v
    induction v using QuotientGroup.induction_on
    simp
  map_mul' q₁ q₂ := by
    ext v
    induction v using QuotientGroup.induction_on
    simp [mul_smul]

theorem frattiniQuotHom_mk (q : Q) (g : P) :
    frattiniQuotHom q (QuotientGroup.mk g : P ⧸ frattini P) = QuotientGroup.mk (q • g) := by
  simp [frattiniQuotHom]

theorem card_eq_prime_pow_of_dvd {R n m : ℕ} (hR : R.Prime) (h : m ∣ R ^ n) : ∃ k ≤ n, m = R ^ k :=
  (Nat.dvd_prime_pow hR).mp h

/-- Fixed-point count for a coprime `x`-group action on a group of order `R^r`. -/
theorem fixed_card_dvd {V : Type*} [Group V] [Finite V] [MulDistribMulAction Q V]
    {x R r : ℕ} [Fact x.Prime] (hR : R.Prime) (hQ : IsPGroup x Q) (hV : Nat.card V = R ^ r) :
    ∃ w ≤ r, Nat.card (FixedPoints.subgroup Q V) = R ^ w ∧ x ∣ R ^ r - R ^ w := by
  obtain ⟨w, hw, hW⟩ := card_eq_prime_pow_of_dvd hR
    (hV ▸ card_subgroup_dvd_card (FixedPoints.subgroup Q V))
  refine ⟨w, hw, hW, ?_⟩
  have hmod := hQ.card_modEq_card_fixedPoints V
  have hfix : Nat.card (MulAction.fixedPoints Q V) = R ^ w := hW
  rw [hV, hfix] at hmod
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hR.pos hw)).mp hmod.symm

theorem prime_dvd_pow_sub_one_of {x R r w : ℕ} (hx : x.Prime) (hR : R.Prime) (hxR : x ≠ R)
    (hw : w ≤ r) (h : x ∣ R ^ r - R ^ w) : x ∣ R ^ (r - w) - 1 := by
  have e : R ^ r - R ^ w = R ^ w * (R ^ (r - w) - 1) := by
    rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hw]
  rw [e] at h
  have hc : x.Coprime (R ^ w) := ((Nat.coprime_primes hx hR).mpr hxR).pow_right w
  exact hc.dvd_of_dvd_mul_left h

/-- L3, degree ≥ 4 part: on a group of order `R^4` with `Φ(P) ≠ 1`, an `x`-group with
`x ∤ R^j - 1` (`1 ≤ j ≤ 3`) acts trivially. -/
theorem action_trivial_of_deg_ge {x R n : ℕ} [hx : Fact x.Prime] (hR : R.Prime) (hxR : x ≠ R)
    (hQ : IsPGroup x Q) (hP : Nat.card P = R ^ n) (hΦ : frattini P ≠ ⊥)
    (hdeg : ∀ j, 1 ≤ j → j < n → ¬ x ∣ R ^ j - 1) : ∀ (q : Q) (g : P), q • g = g := by
  -- `x ∤ |Φ(P)|`
  obtain ⟨k, hk, hΦc⟩ := card_eq_prime_pow_of_dvd hR (hP ▸ card_subgroup_dvd_card (frattini P))
  have hxΦ : ¬ x ∣ Nat.card (frattini P) := by
    rw [hΦc]; intro h
    exact hxR ((Nat.prime_dvd_prime_iff_eq hx.out hR).mp (hx.out.dvd_of_dvd_pow h))
  apply trivial_of_trivial_on_frattini (P := P) hQ hxΦ
  -- the induced action on `V = P ⧸ Φ(P)`
  let _ : MulDistribMulAction Q (P ⧸ frattini P) :=
    MulDistribMulAction.compHom (P ⧸ frattini P) (frattiniQuotHom (P := P) (Q := Q))
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (Subgroup.eq_bot_of_card_eq _ (by simpa using hΦc)) hΦ
    · exact h
  have hVc : Nat.card (P ⧸ frattini P) = R ^ (n - k) := by
    have h := card_eq_card_quotient_mul_card_subgroup (frattini P)
    rw [hP, hΦc] at h
    have : R ^ n = R ^ (n - k) * R ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [this] at h
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hR.pos k) h).symm
  obtain ⟨w, hw, hWc, hdvd⟩ := fixed_card_dvd (Q := Q) hR hQ hVc
  by_cases hWtop : w = n - k
  · -- the fixed subgroup is everything: the action on `V` is trivial
    have hW : FixedPoints.subgroup Q (P ⧸ frattini P) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [hWc, hVc, hWtop]
    intro q g
    have hmem : (QuotientGroup.mk g : P ⧸ frattini P) ∈ FixedPoints.subgroup Q (P ⧸ frattini P) :=
      hW ▸ mem_top _
    have := hmem q
    change frattiniQuotHom q (QuotientGroup.mk g) = QuotientGroup.mk g at this
    rw [frattiniQuotHom_mk] at this
    exact QuotientGroup.eq.mp this.symm
  · exfalso
    have hlt : w < n - k := lt_of_le_of_ne hw hWtop
    have := prime_dvd_pow_sub_one_of hx.out hR hxR hw hdvd
    exact hdeg (n - k - w) (by omega) (by omega) this

/-- The case used in F5: order `R^4`, `x ∤ R^j - 1` for `j = 1, 2, 3` (e.g. `ord_x R = 4`). -/
theorem action_trivial_of_deg_gt_three {x R : ℕ} [Fact x.Prime] (hR : R.Prime) (hxR : x ≠ R)
    (hQ : IsPGroup x Q) (hP : Nat.card P = R ^ 4) (hΦ : frattini P ≠ ⊥)
    (hdeg : ∀ j, 1 ≤ j → j ≤ 3 → ¬ x ∣ R ^ j - 1) : ∀ (q : Q) (g : P), q • g = g :=
  action_trivial_of_deg_ge hR hxR hQ hP hΦ (fun j h1 h2 => hdeg j h1 (by omega))

#print axioms action_trivial_of_deg_ge
#print axioms action_trivial_of_deg_gt_three

end Kourovka1599
