import Kourovka.F5GroupOrbit
import Kourovka.TowerStructure
import Kourovka.P3Count

/-! The (4,3,3) tower's exact isomorphism-class orbit correspondence,
adapted from G17 using the checked p³ and p⁴ model catalogues. -/
noncomputable section
namespace Kourovka1599.R23GroupOrbit
open Subgroup SemidirectProduct
open Kourovka1599 Kourovka1599.A5 Kourovka1599.F5GroupOrbit
abbrev R23TagTriple := P4Count.Tag × Fin 5 × Fin 5

/-- The concrete product kernel `K_t = model R1 t.1 × model R2 t.2.1 × model R3 t.2.2`
using the actual `P4Count.model` types and group instances. -/
abbrev R23Kernel (R1 R2 R3 : ℕ)
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (t : R23TagTriple) : Type :=
  P4Count.model R1 t.1 × P3.oddModels R2 t.2.1 × P3.oddModels R3 t.2.2

theorem r23Kernel_card (R1 R2 R3 : ℕ)
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (t : R23TagTriple) :
    Nat.card (R23Kernel R1 R2 R3 t) = R1 ^ 4 * R2 ^ 3 * R3 ^ 3 := by
  simp only [Nat.card_prod, P4Count.model_card, P3.card_oddModels, mul_assoc]

theorem r23Kernel_finite (R1 R2 R3 : ℕ)
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (t : R23TagTriple) :
    Finite (R23Kernel R1 R2 R3 t) := by
  have h1 : 0 < R1 ^ 4 := pow_pos (Fact.out : R1.Prime).pos 4
  have h2 : 0 < R2 ^ 3 := pow_pos (Fact.out : R2.Prime).pos 3
  have h3 : 0 < R3 ^ 3 := pow_pos (Fact.out : R3.Prime).pos 3
  exact Nat.finite_of_card_ne_zero (by rw [r23Kernel_card]; positivity)

/-- Every `P4Count.model p tag` is a finite `p`-group and hence nilpotent. -/
theorem p3Model_isNilpotent (p : ℕ) [Fact p.Prime] (tag : Fin 5) :
    Group.IsNilpotent (P3.oddModels p tag) := by
  have : Finite (P3.oddModels p tag) :=
    Nat.finite_of_card_ne_zero (by rw [P3.card_oddModels]; exact pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)
  exact (IsPGroup.of_card (P3.card_oddModels p tag)).isNilpotent

/-- Every F5 product kernel `K_t` is nilpotent (product of three finite `p`-groups). -/
theorem r23Kernel_isNilpotent (R1 R2 R3 : ℕ)
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (t : R23TagTriple) :
    Group.IsNilpotent (R23Kernel R1 R2 R3 t) := by
  have : Group.IsNilpotent (P4Count.model R1 t.1) := p4Model_isNilpotent R1 t.1
  have : Group.IsNilpotent (P3.oddModels R2 t.2.1) := p3Model_isNilpotent R2 t.2.1
  have : Group.IsNilpotent (P3.oddModels R3 t.2.2) := p3Model_isNilpotent R3 t.2.2
  infer_instance

private theorem sylow_card_of_three_primes {K : Type*} [Group K] [Finite K]
    {p q r e1 e2 e3 : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hcard : Nat.card K = p ^ e1 * q ^ e2 * r ^ e3)
    (P : Sylow p K) :
    Nat.card P = p ^ e1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [P.card_eq_multiplicity, hcard]
  have hfac : (p ^ e1 * q ^ e2 * r ^ e3).factorization p = e1 := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero e1 hp.ne_zero) (pow_ne_zero e2 hq.ne_zero))
      (pow_ne_zero e3 hr.ne_zero),
      Nat.factorization_mul (pow_ne_zero e1 hp.ne_zero) (pow_ne_zero e2 hq.ne_zero)]
    simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, hq.factorization_pow,
      hr.factorization_pow, Finsupp.single_apply]
    simp [hpq.symm, hpr.symm]
  rw [hfac]

private theorem coprime_prime_pow_of_lt {A p : ℕ} (e : ℕ) (hA : 0 < A) (hp : p.Prime) (hlt : A < p) :
    Nat.Coprime (p ^ e) A := by
  have hndvd : ¬ p ∣ A := Nat.not_dvd_of_pos_of_lt hA hlt
  exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e

/-- Helper: transport `GroupTable.ofGroup eq` back to `G` as a `MulEquiv`. -/
private def tcarrierOfGroupEquiv {n : ℕ} {G : Type} [Group G] (e : G ≃ Fin n) :
    TCarrier (GroupTable.ofGroup e) ≃* G where
  toEquiv := e.symm
  map_mul' a b := by
    show e.symm (e (e.symm a * e.symm b)) = e.symm a * e.symm b
    rw [Equiv.symm_apply_apply]

/-! ## Section 7: F5 Decomposition, Tag Uniqueness, and Global Equivalence -/

section R23Main

variable {A R1 R2 R3 : ℕ}

/-- Every group `G : Type` of F5 order `A * R1 ^ 4 * R2 ^ 3 * R3 ^ 3` is isomorphic to a
semidirect product `R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A` for some tag triple `t`
and cyclic action `ρ`. -/
theorem r23_exists_model_semidirect
    (hR1 : R1.Prime) (hR2 : R2.Prime) (hR3 : R3.Prime)
    (hR1_gt3 : 3 < R1) (hR2_gt3 : 3 < R2) (hR3_gt3 : 3 < R3)
    (h1 : A < R1) (h2 : A * R1 ^ 4 < R2) (h3 : A * R1 ^ 4 * R2 ^ 3 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a ≤ 3 → b ≤ 3 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a ≤ 4 → b ≤ 3 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2])
    (G : Type) [Group G] (hcard : Nat.card G = A * R1 ^ 4 * R2 ^ 3 * R3 ^ 3) :
    letI : Fact R1.Prime := ⟨hR1⟩
    letI : Fact (3 < R1) := ⟨hR1_gt3⟩
    letI : Fact R2.Prime := ⟨hR2⟩
    letI : Fact (3 < R2) := ⟨hR2_gt3⟩
    letI : Fact R3.Prime := ⟨hR3⟩
    letI : Fact (3 < R3) := ⟨hR3_gt3⟩
    ∃ (t : R23TagTriple) (ρ : ActorCoordinates.C A →* MulAut (R23Kernel R1 R2 R3 t)),
      Nonempty (G ≃* R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := by
  have : Fact R1.Prime := ⟨hR1⟩
  have : Fact (3 < R1) := ⟨hR1_gt3⟩
  have : Fact R2.Prime := ⟨hR2⟩
  have : Fact (3 < R2) := ⟨hR2_gt3⟩
  have : Fact R3.Prime := ⟨hR3⟩
  have : Fact (3 < R3) := ⟨hR3_gt3⟩
  have hA : 0 < A := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
  have hNpos : 0 < A * R1 ^ 4 * R2 ^ 3 * R3 ^ 3 := by
    have := hR1.pos; have := hR2.pos; have := hR3.pos; positivity
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hNpos.ne')
  have r12 : R1 < R2 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow (by norm_num) R1) (Nat.le_mul_of_pos_left _ hA)) h2
  have r23 : R2 < R3 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow (by norm_num) R2) (Nat.le_mul_of_pos_left _ (by
      have := hR1.pos; positivity))) h3
  have r13 : R1 < R3 := r12.trans r23
  obtain ⟨K, H, hKn, hK, hH, hcyc, hc, ⟨eSD⟩, hP1n, hP2n, hP3n⟩ :=
    tower_structure (e1:=4) (e2:=3) (e3:=3) (by decide) (by decide) hR1 hR2 hR3 hcard h1 h2 h3 hsq hcop hc1 hc2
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
    sylow_card_of_three_primes (e1:=4) (e2:=3) (e3:=3) hR1 hR2 hR3 r12.ne r13.ne (by rw [hK]; ring) P1
  have hP2c : Nat.card (P2 : Subgroup K) = R2 ^ 3 :=
    sylow_card_of_three_primes (e1:=3) (e2:=4) (e3:=3) hR2 hR1 hR3 r12.ne' r23.ne (by rw [hK]; ring) P2
  have hP3c : Nat.card (P3 : Subgroup K) = R3 ^ 3 :=
    sylow_card_of_three_primes (e1:=3) (e2:=4) (e3:=3) hR3 hR1 hR2 r13.ne' r23.ne' (by rw [hK]; ring) P3
  have h12cop : Nat.Coprime (Nat.card (P1 : Subgroup K)) (Nat.card (P2 : Subgroup K)) := by
    rw [hP1c, hP2c]
    exact ((Nat.coprime_primes hR1 hR2).mpr r12.ne).pow 4 3
  have h13cop : Nat.Coprime (Nat.card (P1 : Subgroup K)) (Nat.card (P3 : Subgroup K)) := by
    rw [hP1c, hP3c]
    exact ((Nat.coprime_primes hR1 hR3).mpr r13.ne).pow 4 3
  have h23cop : Nat.Coprime (Nat.card (P2 : Subgroup K)) (Nat.card (P3 : Subgroup K)) := by
    rw [hP2c, hP3c]
    exact ((Nat.coprime_primes hR2 hR3).mpr r23.ne).pow 3 3
  obtain ⟨eKprod⟩ := mulEquiv_prod3_of_normal h12cop h13cop h23cop (by
    rw [hK, hP1c, hP2c, hP3c]; ring)
  -- Classify each Sylow factor using P4Count.model_complete
  obtain ⟨t1, ⟨e1⟩⟩ := P4Count.model_complete R1 (P1 : Subgroup K) hP1c
  obtain ⟨t2, ⟨e2⟩⟩ := Kourovka1599.P3.exists_model_odd R2 (by omega) (P2 : Subgroup K) hP2c
  obtain ⟨t3, ⟨e3⟩⟩ := Kourovka1599.P3.exists_model_odd R3 (by omega) (P3 : Subgroup K) hP3c
  let t : R23TagTriple := (t1, t2, t3)
  let eK : K ≃* R23Kernel R1 R2 R3 t :=
    eKprod.trans (KernelProductAut.prod3Congr e1 e2 e3)
  -- Identify cyclic H with ActorCoordinates.C A
  obtain ⟨eH⟩ := mulEquiv_actorC_of_isCyclic hA hH
  -- Transport the semidirect product action
  let φ : H →* MulAut K :=
    (K.normalizerMonoidHom).comp (inclusion (K.normalizer_eq_top ▸ le_top))
  let ρ : ActorCoordinates.C A →* MulAut (R23Kernel R1 R2 R3 t) :=
    transportAction φ eK eH
  let eFinal : G ≃* R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A :=
    eSD.symm.trans (semidirectTransportIso φ eK eH)
  exact ⟨t, ρ, ⟨eFinal⟩⟩

/-- Cross-tag isomorphism rigidity: if two F5 semidirect products over `R23Kernel R1 R2 R3 t`
and `R23Kernel R1 R2 R3 t'` are isomorphic, then `t = t'`. -/
theorem r23_tag_eq_of_semidirectIso
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (hA : 0 < A) (h1 : A < R1) (h12 : R1 < R2) (h23 : R2 < R3)
    {t t' : R23TagTriple}
    {ρ : ActorCoordinates.C A →* MulAut (R23Kernel R1 R2 R3 t)}
    {ρ' : ActorCoordinates.C A →* MulAut (R23Kernel R1 R2 R3 t')}
    (e : R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A ≃*
         R23Kernel R1 R2 R3 t' ⋊[ρ'] ActorCoordinates.C A) :
    t = t' := by
  have : NeZero A := ⟨hA.ne'⟩
  have : Finite (R23Kernel R1 R2 R3 t) := r23Kernel_finite R1 R2 R3 t
  have : Finite (R23Kernel R1 R2 R3 t') := r23Kernel_finite R1 R2 R3 t'
  have hR1 : R1.Prime := Fact.out
  have hR2 : R2.Prime := Fact.out
  have hR3 : R3.Prime := Fact.out
  have h13 : R1 < R3 := h12.trans h23
  have hcopK : Nat.Coprime (Nat.card (R23Kernel R1 R2 R3 t)) (Nat.card (ActorCoordinates.C A)) := by
    rw [r23Kernel_card, actorC_card]
    exact ((coprime_prime_pow_of_lt 4 hA hR1 h1).mul_left
      (coprime_prime_pow_of_lt 3 hA hR2 (h1.trans h12))).mul_left
      (coprime_prime_pow_of_lt 3 hA hR3 (h1.trans h13))
  have hcopK' : Nat.Coprime (Nat.card (R23Kernel R1 R2 R3 t')) (Nat.card (ActorCoordinates.C A)) := by
    rw [r23Kernel_card, actorC_card]
    exact ((coprime_prime_pow_of_lt 4 hA hR1 h1).mul_left
      (coprime_prime_pow_of_lt 3 hA hR2 (h1.trans h12))).mul_left
      (coprime_prime_pow_of_lt 3 hA hR3 (h1.trans h13))
  obtain ⟨u⟩ := kernelIso_of_semidirectIso hcopK hcopK' e
  have hc1 : Nat.card (P4Count.model R1 t.1) = Nat.card (P4Count.model R1 t'.1) := by
    simp only [P4Count.model_card, P3.card_oddModels]
  have hc2 : Nat.card (P3.oddModels R2 t.2.1) = Nat.card (P3.oddModels R2 t'.2.1) := by
    simp only [P4Count.model_card, P3.card_oddModels]
  have hc3 : Nat.card (P3.oddModels R3 t.2.2) = Nat.card (P3.oddModels R3 t'.2.2) := by
    simp only [P4Count.model_card, P3.card_oddModels]
  have hcop12 : Nat.Coprime (Nat.card (P4Count.model R1 t.1)) (Nat.card (P3.oddModels R2 t.2.1)) := by
    simp only [P4Count.model_card, P3.card_oddModels]
    exact ((Nat.coprime_primes hR1 hR2).mpr h12.ne).pow 4 3
  have hcop13 : Nat.Coprime (Nat.card (P4Count.model R1 t.1)) (Nat.card (P3.oddModels R3 t.2.2)) := by
    simp only [P4Count.model_card, P3.card_oddModels]
    exact ((Nat.coprime_primes hR1 hR3).mpr h13.ne).pow 4 3
  have hcop23 : Nat.Coprime (Nat.card (P3.oddModels R2 t.2.1)) (Nat.card (P3.oddModels R3 t.2.2)) := by
    simp only [P4Count.model_card, P3.card_oddModels]
    exact ((Nat.coprime_primes hR2 hR3).mpr h23.ne).pow 3 3
  have : Finite (P4Count.model R1 t.1) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR1.ne_zero)
  have : Finite (P3.oddModels R2 t.2.1) :=
    Nat.finite_of_card_ne_zero (by rw [P3.card_oddModels]; exact pow_ne_zero 3 hR2.ne_zero)
  have : Finite (P3.oddModels R3 t.2.2) :=
    Nat.finite_of_card_ne_zero (by rw [P3.card_oddModels]; exact pow_ne_zero 3 hR3.ne_zero)
  have : Finite (P4Count.model R1 t'.1) :=
    Nat.finite_of_card_ne_zero (by rw [P4Count.model_card]; exact pow_ne_zero 4 hR1.ne_zero)
  have : Finite (P3.oddModels R2 t'.2.1) :=
    Nat.finite_of_card_ne_zero (by rw [P3.card_oddModels]; exact pow_ne_zero 3 hR2.ne_zero)
  have : Finite (P3.oddModels R3 t'.2.2) :=
    Nat.finite_of_card_ne_zero (by rw [P3.card_oddModels]; exact pow_ne_zero 3 hR3.ne_zero)
  let trip := KernelProductAut.prod3MulEquivEquiv hc1 hc2 hc3 hcop12 hcop13 hcop23 u
  have ht1 : t.1 = t'.1 := P4Count.model_distinct R1 t.1 t'.1 trip.1
  have ht2 : t.2.1 = t'.2.1 := P3.odd_distinct R2 (by have := (Fact.out : 3<R2); omega) t.2.1 t'.2.1 ⟨trip.2.1⟩
  have ht3 : t.2.2 = t'.2.2 := P3.odd_distinct R3 (by have := (Fact.out : 3<R3); omega) t.2.2 t'.2.2 ⟨trip.2.2⟩
  rcases t with ⟨a1, a2, a3⟩
  rcases t' with ⟨b1, b2, b3⟩
  simp only at ht1 ht2 ht3
  subst ht1; subst ht2; subst ht3
  rfl

def r23_groupClasses_equiv
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (h1 : A < R1) (h2 : A * R1 ^ 4 < R2) (h3 : A * R1 ^ 4 * R2 ^ 3 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a ≤ 3 → b ≤ 3 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a ≤ 4 → b ≤ 3 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2]) :
    GroupClasses (A * R1 ^ 4 * R2 ^ 3 * R3 ^ 3) ≃
      (Σ t : R23TagTriple,
        Quotient (ActionOrbitSetoid (R23Kernel R1 R2 R3 t) (ActorCoordinates.C A))) := by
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
  let N := A * R1 ^ 4 * R2 ^ 3 * R3 ^ 3
  -- Cardinality of any F5 semidirect product model equals N
  have hsd_card : ∀ (t : R23TagTriple) (ρ : ActorCoordinates.C A →* MulAut (R23Kernel R1 R2 R3 t)),
      Nat.card (R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) = N := by
    intro t ρ
    rw [SemidirectProduct.card, r23Kernel_card, actorC_card]
    dsimp [N]
    ring
  have hsd_fin : ∀ (t : R23TagTriple) (ρ : ActorCoordinates.C A →* MulAut (R23Kernel R1 R2 R3 t)),
      Finite (R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := by
    intro t ρ
    have hNpos : 0 < N := by
      dsimp [N]; have := hR1.pos; have := hR2.pos; have := hR3.pos; positivity
    exact Nat.finite_of_card_ne_zero (by rw [hsd_card t ρ]; exact hNpos.ne')
  -- Build the concrete GroupTable N from a representative (t, ρ)
  let mkTable (t : R23TagTriple) (ρ : ActorCoordinates.C A →* MulAut (R23Kernel R1 R2 R3 t)) :
      GroupTable N :=
    have : Finite (R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := hsd_fin t ρ
    let eq : (R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) ≃ Fin N :=
      (Finite.equivFin _).trans (finCongr (hsd_card t ρ))
    GroupTable.ofGroup eq
  have hmkEquiv : ∀ (t : R23TagTriple) (ρ : ActorCoordinates.C A →* MulAut (R23Kernel R1 R2 R3 t)),
      Nonempty (TCarrier (mkTable t ρ) ≃* R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := by
    intro t ρ
    have : Finite (R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) := hsd_fin t ρ
    let eq : (R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A) ≃ Fin N :=
      (Finite.equivFin _).trans (finCongr (hsd_card t ρ))
    exact ⟨tcarrierOfGroupEquiv eq⟩
  -- Backward map from OrbitSpace to GroupClasses N
  let toGC :
      (Σ t : R23TagTriple,
        Quotient (ActionOrbitSetoid (R23Kernel R1 R2 R3 t) (ActorCoordinates.C A))) →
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
      let eSD : R23Kernel R1 R2 R3 t ⋊[ρ] ActorCoordinates.C A ≃*
                R23Kernel R1 R2 R3 t' ⋊[ρ'] ActorCoordinates.C A :=
        (e₁.symm.trans (mulEquiv_of_tableIso eTab heTab)).trans e₂
      have ht : t = t' := r23_tag_eq_of_semidirectIso hA h1 r12 r23 eSD
      subst ht
      have : Finite (R23Kernel R1 R2 R3 t) := r23Kernel_finite R1 R2 R3 t
      have : Group.IsNilpotent (R23Kernel R1 R2 R3 t) := r23Kernel_isNilpotent R1 R2 R3 t
      have hcopK : Nat.Coprime (Nat.card (R23Kernel R1 R2 R3 t))
          (Nat.card (ActorCoordinates.C A)) := by
        rw [r23Kernel_card, actorC_card]
        exact ((coprime_prime_pow_of_lt 4 hA hR1 h1).mul_left
          (coprime_prime_pow_of_lt 3 hA hR2 (h1.trans r12))).mul_left
          (coprime_prime_pow_of_lt 3 hA hR3 (h1.trans r13))
      have hrel : ActionOrbitRel ρ ρ' :=
        (iso_iff_orbit_nilpotent hcopK ρ ρ').mp ⟨eSD⟩
      exact congrArg (Sigma.mk t) (Quotient.sound hrel)
    · -- Surjectivity
      intro x
      induction x using Quotient.inductionOn
      rename_i T
      obtain ⟨t, ρ, ⟨eG⟩⟩ :=
        r23_exists_model_semidirect hR1 hR2 hR3 hR1_gt3 hR2_gt3 hR3_gt3
          h1 h2 h3 hsq hcop hc1 hc2 (TCarrier T) (Nat.card_fin N)
      refine ⟨⟨t, Quotient.mk (ActionOrbitSetoid (R23Kernel R1 R2 R3 t) (ActorCoordinates.C A)) ρ⟩,
        ?_⟩
      obtain ⟨e₁⟩ := hmkEquiv t ρ
      exact Quotient.sound (tableIso_of_mulEquiv (e₁.trans eG.symm))
  exact (Equiv.ofBijective toGC hbij).symm

/-- Exact `gnu` cardinality identity following immediately from `r23_groupClasses_equiv`. -/
theorem r23_gnu_eq_card_sigma
    [Fact R1.Prime] [Fact (3 < R1)]
    [Fact R2.Prime] [Fact (3 < R2)]
    [Fact R3.Prime] [Fact (3 < R3)]
    (h1 : A < R1) (h2 : A * R1 ^ 4 < R2) (h3 : A * R1 ^ 4 * R2 ^ 3 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a ≤ 3 → b ≤ 3 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a ≤ 4 → b ≤ 3 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2]) :
    gnu (A * R1 ^ 4 * R2 ^ 3 * R3 ^ 3) =
      Nat.card (Σ t : R23TagTriple,
        Quotient (ActionOrbitSetoid (R23Kernel R1 R2 R3 t) (ActorCoordinates.C A))) := by
  unfold gnu
  exact Nat.card_congr (r23_groupClasses_equiv h1 h2 h3 hsq hcop hc1 hc2)


end R23Main
#print axioms r23_exists_model_semidirect
#print axioms r23_tag_eq_of_semidirectIso
#print axioms r23_groupClasses_equiv
#print axioms r23_gnu_eq_card_sigma
end Kourovka1599.R23GroupOrbit
