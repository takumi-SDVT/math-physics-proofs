import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SchurZassenhaus
import Kourovka.HeisenbergPlane
import Kourovka.ComplementConjAbelian
import Kourovka.SemidirectIso
import Kourovka.ActorCoordinates

/-!
# Fixed-Actor Compatibility Bridge for Actual Heisenberg Actions (W1599-17 G20)

For an odd prime `p` (in particular `p > 3`) and an integer `x` coprime to `p`
(in particular a prime `x ≠ p`), this file works directly on the actual vendored model
`H = P3Group.HeisenbergGroup p` (`Kourovka1599.P3.oddModels p 3`), with cyclic actor
`C = ActorCoordinates.C x`, quotient plane `P = Kourovka1599.HeisenbergPlane.Plane p`,
projection `pi : MulAut H →* (P ≃ₗ[ZMod p] P)`, and its existing group-homomorphic section
`lift : (P ≃ₗ[ZMod p] P) →* MulAut H`.

Main results:
* `liftAction` and `pi_comp_liftAction`: every linear action `τ : C →* (P ≃ₗ[ZMod p] P)`
  lifts via `HeisenbergPlane.lift` to an actual action `C →* MulAut H` whose projected
  action is `τ`.
* `pi_comp_eq_one_iff`, `pi_comp_ne_one_iff`, `pi_injective_on_range`,
  `injective_of_ne_one`: prime-to-`p` kernel separation, distinguishing trivial vs.
  nontrivial actions via `(pi p).ker` and showing `pi p` is injective on `ρ.range`.
* `exists_ker_conj_of_same_projection`: two actions `ρ, σ : C →* MulAut H` with identical
  projection `(pi p).comp ρ = (pi p).comp σ` are pointwise conjugate by an element
  `k ∈ (pi p).ker`, proved via `Kourovka1599.complements_conj_of_abelian`.
* `fixedBeta_compatible_iff` (and `fixedBeta_compatible_iff_of_prime`,
  `fixedBeta_compatible_iff_intertwine`, `fixedBeta_compatible_iff_oddModels`): for any
  `ρ, σ : C →* MulAut H` and any **specified** `β : MulAut C`,
  `(∃ α : MulAut H, A3.Compatible ρ σ α β) ↔
    (∃ E : P ≃ₗ[ZMod p] P, ∀ a : C, pi p (σ (β a)) = (E.symm.trans (pi p (ρ a))).trans E)`,
  together with the exact equivalence to the pointwise intertwining formulation.
-/

namespace Kourovka1599.HeisenbergFixedActor

open P3Group
open Kourovka1599.HeisenbergPlane
open ActorCoordinates

section PlaneOrientation

variable {p : ℕ}

/-- Conjugation in `Plane p ≃ₗ[ZMod p] Plane p` matches `.trans` orientation:
`(E.symm.trans T).trans E = E * T * E⁻¹`. -/
theorem linearEquiv_conj_eq_mul (E T : Plane p ≃ₗ[ZMod p] Plane p) :
    (E.symm.trans T).trans E = E * T * E⁻¹ :=
  LinearEquiv.ext fun _ => rfl

/-- Pointwise intertwining equivalence for plane automorphisms with the actual `A3.Compatible`
orientation. -/
theorem plane_conj_iff_intertwine (E T T' : Plane p ≃ₗ[ZMod p] Plane p) :
    T' = (E.symm.trans T).trans E ↔ ∀ v : Plane p, T' (E v) = E (T v) := by
  constructor
  · intro h v
    rw [h]
    simp
  · intro h
    apply LinearEquiv.ext
    intro v
    have hv := h (E.symm v)
    simp only [LinearEquiv.apply_symm_apply] at hv
    exact hv

/-- Equivalence between the fixed-`β` plane conjugation condition and its pointwise
intertwining formulation. -/
theorem plane_compatible_iff_intertwine [Fact p.Prime] {x : ℕ}
    (ρ σ : C x →* MulAut (HeisenbergGroup p)) (β : MulAut (C x))
    (E : Plane p ≃ₗ[ZMod p] Plane p) :
    (∀ a : C x, pi p (σ (β a)) = (E.symm.trans (pi p (ρ a))).trans E) ↔
      (∀ a : C x, ∀ v : Plane p, pi p (σ (β a)) (E v) = E (pi p (ρ a) v)) :=
  forall_congr' fun a => plane_conj_iff_intertwine E (pi p (ρ a)) (pi p (σ (β a)))

end PlaneOrientation

section LiftingLinearActions

variable (p : ℕ) [Fact p.Prime] {x : ℕ}

/-- Actual Heisenberg action lifting a linear plane action `τ : C x →* (Plane p ≃ₗ[ZMod p] Plane p)`
via the existing group-homomorphic section `HeisenbergPlane.lift`. -/
def liftAction (hodd : p ≠ 2) (τ : C x →* (Plane p ≃ₗ[ZMod p] Plane p)) :
    C x →* MulAut (HeisenbergGroup p) :=
  (lift p hodd).comp τ

/-- The projected action of `liftAction p hodd τ` is exactly `τ`. -/
theorem pi_comp_liftAction (hodd : p ≠ 2) (τ : C x →* (Plane p ≃ₗ[ZMod p] Plane p)) :
    (pi p).comp (liftAction p hodd τ) = τ := by
  rw [liftAction, ← MonoidHom.comp_assoc, pi_comp_lift p hodd, MonoidHom.id_comp]

/-- Pointwise projection of `liftAction`. -/
@[simp] theorem pi_liftAction (hodd : p ≠ 2) (τ : C x →* (Plane p ≃ₗ[ZMod p] Plane p))
    (a : C x) : pi p (liftAction p hodd τ a) = τ a :=
  DFunLike.congr_fun (pi_comp_liftAction p hodd τ) a

/-- Every linear action `τ : C x →* (Plane p ≃ₗ[ZMod p] Plane p)` lifts to an actual
action on `HeisenbergGroup p` with projected action `τ`. -/
theorem exists_lift_of_linearAction (hodd : p ≠ 2)
    (τ : C x →* (Plane p ≃ₗ[ZMod p] Plane p)) :
    ∃ ρ : C x →* MulAut (HeisenbergGroup p), (pi p).comp ρ = τ :=
  ⟨liftAction p hodd τ, pi_comp_liftAction p hodd τ⟩

end LiftingLinearActions

section KernelSeparation

variable (p : ℕ) [hp : Fact p.Prime] {x : ℕ}

/-- If `p` and `x` are coprime, any element in the image of `C x →* MulAut (HeisenbergGroup p)`
that lies in `(pi p).ker` must be `1`. -/
theorem eq_one_of_pi_eq_one (hcop : p.Coprime x)
    (ρ : C x →* MulAut (HeisenbergGroup p)) {a : C x} (ha : pi p (ρ a) = 1) :
    ρ a = 1 := by
  have hker : ρ a ∈ (pi p).ker := MonoidHom.mem_ker.mpr ha
  have hpowp : (ρ a) ^ p = 1 := ker_pow_p p hker
  have hpowx : (ρ a) ^ x = 1 := by
    rw [← map_pow, ActorCoordinates.pow_card_eq_one x a, map_one]
  have hdvd_p : orderOf (ρ a) ∣ p := orderOf_dvd_of_pow_eq_one hpowp
  have hdvd_x : orderOf (ρ a) ∣ x := orderOf_dvd_of_pow_eq_one hpowx
  have hord1 : orderOf (ρ a) = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_p hdvd_x)
  exact orderOf_eq_one_iff.mp hord1

/-- The projection `pi p` is injective on the image of any action `ρ : C x →* MulAut H`
when `p.Coprime x`. -/
theorem pi_injective_on_range (hcop : p.Coprime x)
    (ρ : C x →* MulAut (HeisenbergGroup p)) {a b : C x}
    (h : pi p (ρ a) = pi p (ρ b)) : ρ a = ρ b := by
  have h1 : pi p (ρ (a * b⁻¹)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_inv, h, mul_inv_cancel]
  have h2 : ρ (a * b⁻¹) = 1 := eq_one_of_pi_eq_one p hcop ρ h1
  rw [map_mul, map_inv, mul_inv_eq_one] at h2
  exact h2

/-- Kernel equality `((pi p).comp ρ).ker = ρ.ker` for `p.Coprime x`. -/
theorem ker_pi_comp (hcop : p.Coprime x) (ρ : C x →* MulAut (HeisenbergGroup p)) :
    ((pi p).comp ρ).ker = ρ.ker := by
  ext a
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
  exact ⟨eq_one_of_pi_eq_one p hcop ρ, fun h => by rw [h, map_one]⟩

/-- Triviality of an actual Heisenberg action is detected exactly by its projection. -/
theorem pi_comp_eq_one_iff (hcop : p.Coprime x) (ρ : C x →* MulAut (HeisenbergGroup p)) :
    (pi p).comp ρ = 1 ↔ ρ = 1 := by
  constructor
  · intro h
    exact MonoidHom.ext fun a => eq_one_of_pi_eq_one p hcop ρ (DFunLike.congr_fun h a)
  · rintro rfl
    exact MonoidHom.ext fun a => by simp

/-- Nontriviality of an actual Heisenberg action is detected exactly by its projection. -/
theorem pi_comp_ne_one_iff (hcop : p.Coprime x) (ρ : C x →* MulAut (HeisenbergGroup p)) :
    (pi p).comp ρ ≠ 1 ↔ ρ ≠ 1 :=
  not_congr (pi_comp_eq_one_iff p hcop ρ)

/-- For prime `x ≠ p`, any nontrivial action `ρ : C x →* MulAut H` and its projection
`(pi p).comp ρ` are both injective. -/
theorem injective_of_ne_one (hx : x.Prime) (hxp : x ≠ p)
    (ρ : C x →* MulAut (HeisenbergGroup p)) (hρ : ρ ≠ 1) :
    Function.Injective ρ ∧ Function.Injective ((pi p).comp ρ) := by
  have : NeZero x := ⟨hx.ne_zero⟩
  have hcop : p.Coprime x := (Nat.coprime_primes hp.out hx).mpr hxp.symm
  have hcardC : Nat.card (C x) = x := by
    change Nat.card (ZMod x) = x
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hker_bot : ρ.ker = ⊥ := by
    have hdvd : Nat.card ρ.ker ∣ x := by
      have h := Subgroup.card_subgroup_dvd_card ρ.ker
      rwa [hcardC] at h
    rcases hx.eq_one_or_self_of_dvd _ hdvd with h1 | hx'
    · exact Subgroup.eq_bot_of_card_eq ρ.ker h1
    · exfalso
      have htop : ρ.ker = ⊤ :=
        Subgroup.eq_top_of_card_eq ρ.ker (hx'.trans hcardC.symm)
      apply hρ
      exact MonoidHom.ext fun a => by
        have ha : a ∈ ρ.ker := htop ▸ Subgroup.mem_top a
        exact MonoidHom.mem_ker.mp ha
  have hinj_ρ : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp hker_bot
  have hinj_pi : Function.Injective ((pi p).comp ρ) := by
    rw [← MonoidHom.ker_eq_bot_iff, ker_pi_comp p hcop ρ, hker_bot]
  exact ⟨hinj_ρ, hinj_pi⟩

end KernelSeparation

section SameProjectionConjugacy

variable (p : ℕ) [hp : Fact p.Prime] {x : ℕ}

private lemma finite_mulAut_heisenberg : Finite (MulAut (HeisenbergGroup p)) :=
  Finite.of_injective (fun f : MulAut (HeisenbergGroup p) => (f : HeisenbergGroup p → HeisenbergGroup p))
    DFunLike.coe_injective

/-- **Same-projection conjugacy lemma**: if `ρ, σ : C x →* MulAut (HeisenbergGroup p)` have
the same projection `(pi p).comp ρ = (pi p).comp σ` and `p.Coprime x`, then they are
pointwise conjugate by an element `k ∈ (pi p).ker`. -/
theorem exists_ker_conj_of_same_projection [NeZero x] (hcop : p.Coprime x)
    (ρ σ : C x →* MulAut (HeisenbergGroup p))
    (hproj : (pi p).comp ρ = (pi p).comp σ) :
    ∃ k ∈ (pi p).ker, ∀ a : C x, σ a = (k.symm.trans (ρ a)).trans k := by
  have : Finite (MulAut (HeisenbergGroup p)) := finite_mulAut_heisenberg p
  set τ : C x →* (Plane p ≃ₗ[ZMod p] Plane p) := (pi p).comp ρ
  have hproj_σ : (pi p).comp σ = τ := hproj.symm
  set Q : Subgroup (Plane p ≃ₗ[ZMod p] Plane p) := τ.range
  set G : Subgroup (MulAut (HeisenbergGroup p)) := Q.comap (pi p)
  have hker_le : (pi p).ker ≤ G := by
    intro g hg
    change pi p g ∈ Q
    rw [MonoidHom.mem_ker.mp hg]
    exact Q.one_mem
  have hρ_le : ρ.range ≤ G := by
    rintro g ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  have hσ_le : σ.range ≤ G := by
    rintro g ⟨a, rfl⟩
    exact ⟨a, DFunLike.congr_fun hproj a⟩
  -- Pull back `ker`, `ρ.range`, `σ.range` into `G`.
  set N : Subgroup G := (pi p).ker.subgroupOf G
  set K₁ : Subgroup G := ρ.range.subgroupOf G
  set K₂ : Subgroup G := σ.range.subgroupOf G
  -- `N` is normal in `G`.
  have hN_normal : N.Normal := inferInstance
  -- `N` is isomorphic to `(pi p).ker`, hence abelian of order `p ^ 2`.
  let eN : N ≃* (pi p).ker := Subgroup.subgroupOfEquivOfLe hker_le
  have hN_comm : IsMulCommutative N := by
    let eComm : N ≃* Multiplicative (Plane p) := eN.trans (kerEquiv p)
    refine ⟨⟨fun u v => eComm.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm]
  have hcard_N : Nat.card N = p ^ 2 := by
    rw [Nat.card_congr eN.toEquiv, card_ker p]
  -- Restricted projection `G →* Q` is surjective with kernel `N`, so `N.index = Nat.card Q`.
  let πG : G →* Q :=
    { toFun := fun g => ⟨pi p g.1, g.2⟩
      map_one' := Subtype.ext (map_one (pi p))
      map_mul' := fun g₁ g₂ => Subtype.ext (map_mul (pi p) g₁.1 g₂.1) }
  have hπG_surj : Function.Surjective πG := by
    rintro ⟨q, ⟨a, rfl⟩⟩
    exact ⟨⟨ρ a, hρ_le ⟨a, rfl⟩⟩, Subtype.ext rfl⟩
  have hπG_ker : πG.ker = N := by
    ext g
    simp [πG, N, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
  have hindex_N : N.index = Nat.card Q := by
    rw [Subgroup.index_eq_card]
    let eQ : (G ⧸ N) ≃* Q :=
      (QuotientGroup.quotientMulEquivOfEq hπG_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective πG hπG_surj)
    exact Nat.card_congr eQ.toEquiv
  -- `Nat.card Q ∣ x`, so `(Nat.card N).Coprime N.index`.
  have hcard_Q_dvd : Nat.card Q ∣ x := by
    have hcardC : Nat.card (C x) = x := by
      change Nat.card (ZMod x) = x
      rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [← hcardC]
    exact Subgroup.card_range_dvd τ
  have hcop_N : (Nat.card N).Coprime N.index := by
    rw [hcard_N, hindex_N]
    exact (hcop.pow_left 2).coprime_dvd_right hcard_Q_dvd
  -- Helper: any action `f` with `(pi p).comp f = τ` gives a complement `f.range.subgroupOf G` of `N`.
  have mk_compl : ∀ (f : C x →* MulAut (HeisenbergGroup p)) (hf : (pi p).comp f = τ)
      (hf_le : f.range ≤ G), Subgroup.IsComplement' N (f.range.subgroupOf G) := by
    intro f hf hf_le
    rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique]
    intro g
    obtain ⟨a, ha⟩ := g.2
    have hfa : pi p (f a) = pi p g.1 := by
      change ((pi p).comp f) a = pi p g.1
      rw [hf]
      exact ha
    let kG : f.range.subgroupOf G := ⟨⟨f a, hf_le ⟨a, rfl⟩⟩, ⟨a, rfl⟩⟩
    let nG : N := ⟨g * kG.1⁻¹, by
      change pi p (g.1 * (f a)⁻¹) = 1
      rw [map_mul, map_inv, hfa, mul_inv_cancel]⟩
    refine ⟨(nG, kG), ?_, ?_⟩
    · simp [nG, kG]
    · rintro ⟨n', k'⟩ hnk
      obtain ⟨b, hb⟩ := k'.2
      have hpi_eq : pi p (f b) = pi p (f a) := by
        have h1 : pi p g.1 = pi p n'.1.1 * pi p k'.1.1 := by
          have := congrArg (fun u : G => pi p u.1) hnk
          simpa only [Subgroup.coe_mul, map_mul] using this.symm
        have hn' : pi p n'.1.1 = 1 := MonoidHom.mem_ker.mp n'.2
        rw [hn', one_mul] at h1
        change pi p (f b) = pi p (f a)
        rw [hb]
        change pi p k'.1.1 = pi p (f a)
        rw [← h1, hfa]
      have hfb_eq : f b = f a := pi_injective_on_range p hcop f hpi_eq
      have hk'_eq : k' = kG := by
        apply Subtype.ext
        apply Subtype.ext
        exact hb.symm.trans hfb_eq
      have hn'_eq : n' = nG := by
        apply Subtype.ext
        have h1 : n'.1 * kG.1 = g := by simpa [hk'_eq] using hnk
        exact eq_mul_inv_of_mul_eq h1
      exact Prod.ext hn'_eq hk'_eq
  have hK₁ : Subgroup.IsComplement' N K₁ := mk_compl ρ rfl hρ_le
  have hK₂ : Subgroup.IsComplement' N K₂ := mk_compl σ hproj_σ hσ_le
  -- Apply `Kourovka1599.complements_conj_of_abelian`.
  obtain ⟨n, hnN, hconj⟩ := Kourovka1599.complements_conj_of_abelian N hcop_N hK₁ hK₂
  refine ⟨n.1, hnN, ?_⟩
  intro a
  have hmem₁ : (⟨ρ a, hρ_le ⟨a, rfl⟩⟩ : G) ∈ K₁ := ⟨a, rfl⟩
  have hmem₂ : n * ⟨ρ a, hρ_le ⟨a, rfl⟩⟩ * n⁻¹ ∈ K₂ := by
    rw [hconj]
    exact ⟨⟨ρ a, hρ_le ⟨a, rfl⟩⟩, hmem₁, rfl⟩
  obtain ⟨b, hb⟩ := hmem₂
  have hval : σ b = n.1 * ρ a * n.1⁻¹ := hb
  have hnker : pi p n.1 = 1 := MonoidHom.mem_ker.mp hnN
  have hpi_ab : pi p (σ b) = pi p (σ a) := by
    rw [hval, map_mul, map_mul, map_inv, hnker, one_mul, inv_one, mul_one]
    exact DFunLike.congr_fun hproj a
  have hσ_eq : σ b = σ a := pi_injective_on_range p hcop σ hpi_ab
  rw [← hσ_eq, hval]
  rfl

end SameProjectionConjugacy

section FixedBetaBridge

variable (p : ℕ) [hp : Fact p.Prime] {x : ℕ}

/-- **Fixed-`β` compatibility bridge (general odd prime `p ≠ 2`, coprime `x`)**:
for any `ρ, σ : C x →* MulAut (HeisenbergGroup p)` and any **specified** `β : MulAut (C x)`,
compatibility on the actual Heisenberg group with fixed `β` is equivalent to plane-level
conjugation with the same `β` and the actual `A3.Compatible` orientation. -/
theorem fixedBeta_compatible_iff [NeZero x] (hodd : p ≠ 2) (hcop : p.Coprime x)
    (ρ σ : C x →* MulAut (HeisenbergGroup p)) (β : MulAut (C x)) :
    (∃ α : MulAut (HeisenbergGroup p), A3.Compatible ρ σ α β) ↔
      (∃ E : Plane p ≃ₗ[ZMod p] Plane p,
        ∀ a : C x, pi p (σ (β a)) = (E.symm.trans (pi p (ρ a))).trans E) := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨pi p α, ?_⟩
    intro a
    rw [linearEquiv_conj_eq_mul, hα a, ActorCoordinates.conj_eq_mul, map_mul, map_mul, map_inv]
  · rintro ⟨E, hE⟩
    let α₀ : MulAut (HeisenbergGroup p) := lift p hodd E
    let ρ₁ : C x →* MulAut (HeisenbergGroup p) := (MulAut.conj α₀).toMonoidHom.comp ρ
    let σ₁ : C x →* MulAut (HeisenbergGroup p) := σ.comp β.toMonoidHom
    have hproj : (pi p).comp ρ₁ = (pi p).comp σ₁ := by
      apply MonoidHom.ext
      intro a
      have ha := hE a
      rw [linearEquiv_conj_eq_mul] at ha
      change pi p (α₀ * ρ a * α₀⁻¹) = pi p (σ (β a))
      rw [map_mul, map_mul, map_inv, pi_lift p hodd E, ha]
    obtain ⟨k, _, hk⟩ := exists_ker_conj_of_same_projection p hcop ρ₁ σ₁ hproj
    refine ⟨k * α₀, ?_⟩
    intro a
    have hka := hk a
    rw [ActorCoordinates.conj_eq_mul] at hka ⊢
    change σ (β a) = k * (α₀ * ρ a * α₀⁻¹) * k⁻¹ at hka
    rw [hka]
    group

/-- **Fixed-`β` compatibility bridge for prime `p > 3` and prime `x ≠ p`** on
`P3Group.HeisenbergGroup p`. -/
theorem fixedBeta_compatible_iff_of_prime (hp3 : 3 < p) {x : ℕ} (hx : x.Prime) (hxp : x ≠ p)
    (ρ σ : C x →* MulAut (HeisenbergGroup p)) (β : MulAut (C x)) :
    (∃ α : MulAut (HeisenbergGroup p), A3.Compatible ρ σ α β) ↔
      (∃ E : Plane p ≃ₗ[ZMod p] Plane p,
        ∀ a : C x, pi p (σ (β a)) = (E.symm.trans (pi p (ρ a))).trans E) := by
  have : NeZero x := ⟨hx.ne_zero⟩
  have hodd : p ≠ 2 := ne_two_of_three_lt hp3
  have hcop : p.Coprime x := (Nat.coprime_primes hp.out hx).mpr hxp.symm
  exact fixedBeta_compatible_iff p hodd hcop ρ σ β

/-- **Fixed-`β` compatibility bridge with pointwise intertwining formulation** for prime
`p > 3` and prime `x ≠ p`. -/
theorem fixedBeta_compatible_iff_intertwine (hp3 : 3 < p) {x : ℕ} (hx : x.Prime) (hxp : x ≠ p)
    (ρ σ : C x →* MulAut (HeisenbergGroup p)) (β : MulAut (C x)) :
    (∃ α : MulAut (HeisenbergGroup p), A3.Compatible ρ σ α β) ↔
      (∃ E : Plane p ≃ₗ[ZMod p] Plane p,
        ∀ a : C x, ∀ v : Plane p, pi p (σ (β a)) (E v) = E (pi p (ρ a) v)) := by
  rw [fixedBeta_compatible_iff_of_prime p hp3 hx hxp ρ σ β]
  exact exists_congr fun E => plane_compatible_iff_intertwine ρ σ β E

/-- **Fixed-`β` compatibility bridge directly typed on `Kourovka1599.P3.oddModels p 3`**
for prime `p > 3` and prime `x ≠ p`. -/
theorem fixedBeta_compatible_iff_oddModels (hp3 : 3 < p) {x : ℕ} (hx : x.Prime) (hxp : x ≠ p)
    (ρ σ : C x →* MulAut (Kourovka1599.P3.oddModels p 3)) (β : MulAut (C x)) :
    (∃ α : MulAut (Kourovka1599.P3.oddModels p 3), A3.Compatible ρ σ α β) ↔
      (∃ E : Plane p ≃ₗ[ZMod p] Plane p,
        ∀ a : C x, pi p (σ (β a)) = (E.symm.trans (pi p (ρ a))).trans E) :=
  fixedBeta_compatible_iff_of_prime p hp3 hx hxp ρ σ β

end FixedBetaBridge

end Kourovka1599.HeisenbergFixedActor
