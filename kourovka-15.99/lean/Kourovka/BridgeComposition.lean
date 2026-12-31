import Kourovka.Statement
import Kourovka.BridgeIntervals
import Kourovka.BridgePrimeActors
import Kourovka.BridgeBasePairs

/-!
The logical finite-bridge assembly. The finite data obligations are explicit:
each lane must supply a robust cluster on the incoming common interval, and
the seed must provide a noncrossing pair for each residual. No certificate
or seed count is assumed proved merely from the external PASS logs.
-/
namespace Kourovka1599.Bridge

structure ClusterOffer (X P m c modulus residue t A H K : Nat) where
  values : List Nat
  nodup : values.Nodup
  count : K ≤ values.length
  prime : ∀ p ∈ values, Nat.Prime p
  large : ∀ p ∈ values, 2*X ≤ p
  upper : ∀ p ∈ values, p ≤ P
  width : ∀ p ∈ values, ∀ p' ∈ values, p ≤ p' → p'-p < X
  predecessor : ∀ p ∈ values, ∃ a x : Nat, p = m*a+1 ∧
    a % modulus = residue ∧ A ≤ x ∧ x ≤ H ∧ t = x+c*a

-- The remaining base-pair interface isolates the verified seed and exclusion lemma.
-- This is not an axiom; a proof will be required for any concrete invocation.
def BaseOffer (X P1 P4 P5 U V : Nat) : Prop :=
  ∀ R p1 p4 p5 : Nat, U ≤ R → R ≤ V →
    2*X ≤ p1 → p1 ≤ P1 → 2*X ≤ p4 → p4 ≤ P4 → 2*X ≤ p5 → p5 ≤ P5 →
    ∃ a2 a3 : Nat, 2*a2+a3 = R ∧
      primeOK (6*a2+1) ∧ primeOK (12*a3+1) ∧
      actorOK p1 (6*a2+1) ∧ actorOK p1 (12*a3+1) ∧
      actorOK (6*a2+1) (12*a3+1) ∧
      actorOK (6*a2+1) p4 ∧ actorOK (6*a2+1) p5 ∧
      actorOK (12*a3+1) p4 ∧ actorOK (12*a3+1) p5

theorem cluster_offer_forbidden {X P m c M r t A H K : Nat}
    (C : ClusterOffer X P m c M r t A H K) (hX : 20 ≤ X)
    {q : Nat} (hqX : X ≤ q) (hq : 1 < q) (hcap : q < X^3) :
    (actorForbidden C.values q).length ≤ 4 := by
  apply prime_actor_forbidden_bound X q C.values (by omega) hqX hq hcap
    C.nodup C.prime _ C.width
  intro p hp
  have := C.large p hp
  omega

theorem cluster_offer_primeOK {X P m c M r t A H K : Nat}
    (C : ClusterOffer X P m c M r t A H K) (hX : 20 ≤ X)
    {p : Nat} (hp : p ∈ C.values) : primeOK p := by
  exact ⟨C.prime p hp, by have := C.large p hp; omega⟩

/-- Reverse selection of p5, p4, p1, then the base pair.
The only data obligations left at this level are the three robust lane offers
and BaseOffer, all explicit rather than declared axioms. -/
theorem bridge_representation
    (X P1 P4 P5 U V A1 H1 A2 H2 A3 H3 y : Nat)
    (hX : 20 ≤ X) (hP4 : P4 < X^3) (hP5 : P5 < X^3)
    (hyL : A3 ≤ y) (hyH : y ≤ H3)
    (h5 : ∀ t : Nat, A3 ≤ t → t ≤ H3 → ∀ b : Fin 4,
      Nonempty (ClusterOffer X P5 4 68 19 (bResidue b) t A2 H2 1))
    (h4 : ∀ t : Nat, A2 ≤ t → t ≤ H2 → ∀ a : Fin 5,
      Nonempty (ClusterOffer X P4 12 136 19 a.val t A1 H1 5))
    (h1 : ∀ t : Nat, A1 ≤ t → t ≤ H1 → ∀ e : Fin 2,
      Nonempty (ClusterOffer X P1 4 323 2 e.val t (38*U) (38*V) 9))
    (hbase : BaseOffer X P1 P4 P5 U V) :
    ∃ a1 a2 a3 a4 a5 : Nat, F5Inputs a1 a2 a3 a4 a5 ∧
      y = 323*a1+76*a2+38*a3+136*a4+68*a5 := by
  let res : Fin 38 := ⟨y%38, Nat.mod_lt _ (by decide)⟩
  obtain ⟨e,a,b,hres⟩ := mod38_cover res
  have hres' : (323*e.val+136*a.val+68*bResidue b)%38 = y%38 := hres
  obtain ⟨C5⟩ := h5 y hyL hyH b
  have h5len : 0 < C5.values.length := by have := C5.count; omega
  let p5 := C5.values[0]
  have hp5 : p5 ∈ C5.values := List.getElem_mem (by exact h5len)
  obtain ⟨a5,t2,he5,hm5,ht2L,ht2H,ht2eq⟩ := C5.predecessor p5 hp5
  have hp5L := C5.large p5 hp5
  have hp5H := C5.upper p5 hp5
  have hp5OK := cluster_offer_primeOK C5 hX hp5
  have ht2res : t2 % 38 = (323*e.val+136*a.val)%38 := by omega
  obtain ⟨C4⟩ := h4 t2 ht2L ht2H a
  have hF45 := cluster_offer_forbidden C4 hX
    (by omega : X ≤ p5) (by omega : 1 < p5) (by omega : p5 < X^3)
  obtain ⟨p4,hp4,h45⟩ := choose_five_against_one C4.values p5 C4.nodup C4.count hF45
  obtain ⟨a4,t1,he4,hm4,ht1L,ht1H,ht1eq⟩ := C4.predecessor p4 hp4
  have hp4L := C4.large p4 hp4
  have hp4H := C4.upper p4 hp4
  have hp4OK := cluster_offer_primeOK C4 hX hp4
  have ht1res : t1 % 38 = (323*e.val)%38 := by omega
  obtain ⟨C1⟩ := h1 t1 ht1L ht1H e
  have hF14 := cluster_offer_forbidden C1 hX
    (by omega : X ≤ p4) (by omega : 1 < p4) (by omega : p4 < X^3)
  have hF15 := cluster_offer_forbidden C1 hX
    (by omega : X ≤ p5) (by omega : 1 < p5) (by omega : p5 < X^3)
  obtain ⟨p1,hp1,h14,h15⟩ := choose_nine_against_two C1.values p4 p5 C1.nodup C1.count hF14 hF15
  obtain ⟨a1,t0,he1,hm1,ht0L,ht0H,ht0eq⟩ := C1.predecessor p1 hp1
  have hp1L := C1.large p1 hp1
  have hp1H := C1.upper p1 hp1
  have hp1OK := cluster_offer_primeOK C1 hX hp1
  have ht0res : t0 % 38 = 0 := by omega
  let R := t0/38
  have hRL : U ≤ R := by dsimp [R]; omega
  have hRH : R ≤ V := by dsimp [R]; omega
  obtain ⟨a2,a3,hR,hp2OK,hp3OK,h12,h13,h23,h24,h25,h34,h35⟩ :=
    hbase R p1 p4 p5 hRL hRH hp1L hp1H hp4L hp4H hp5L hp5H
  refine ⟨a1,a2,a3,a4,a5,?_,?_⟩
  · unfold F5Inputs
    dsimp
    rw [←he1,←he4,←he5]
    exact ⟨hp1OK,hp2OK,hp3OK,hp4OK,hp5OK,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45⟩
  · dsimp [R] at hR
    omega

/-- The concrete interval reported by the certificate, assuming the actual
lane and seed obligations have been discharged. -/
theorem finite_bridge_from_offers
    (hF : F5Statement)
    (h5 : ∀ t : Nat, 71036178721 ≤ t → t ≤ 2040005559820223545005553 → ∀ b : Fin 4,
      Nonempty (ClusterOffer 300000000 120000000000000000000000 4 68 19 (bResidue b)
        t 60836151385 7706771649447389981 1))
    (h4 : ∀ t : Nat, 60836151385 ≤ t → t ≤ 7706771649447389981 → ∀ a : Fin 5,
      Nonempty (ClusterOffer 300000000 680000000000000000 12 136 19 a.val
        t 54036062985 161506493353797 5))
    (h1 : ∀ t : Nat, 54036062985 ≤ t → t ≤ 161506493353797 → ∀ e : Fin 2,
      Nonempty (ClusterOffer 300000000 2000000000000 4 323 2 e.val
        t (38*147000000) (38*213000000) 9))
    (hbase : BaseOffer 300000000 2000000000000 680000000000000000
      120000000000000000000000 147000000 213000000) :
    FiniteCoverage 113341017634 (2*10^24-1) := by
  intro k hkL hkH
  obtain ⟨a1,a2,a3,a4,a5,hp,hy⟩ :=
    bridge_representation 300000000 2000000000000 680000000000000000
      120000000000000000000000 147000000 213000000
      54036062985 161506493353797 60836151385 7706771649447389981
      71036178721 2040005559820223545005553 (k-9410)
      (by decide) (by decide) (by decide) (by omega) (by omega) h5 h4 h1 hbase
  obtain ⟨n,hn,ho,he⟩ := hF a1 a2 a3 a4 a5 hp
  refine ⟨n,hn,ho,he.trans ?_⟩
  unfold F5Value
  omega

#print axioms cluster_offer_forbidden
#print axioms cluster_offer_primeOK
#print axioms bridge_representation
#print axioms finite_bridge_from_offers

end Kourovka1599.Bridge
