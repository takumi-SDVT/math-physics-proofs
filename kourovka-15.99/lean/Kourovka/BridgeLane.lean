import Kourovka.BridgeComposition

/-! A certificate lane supplies robust cluster offers once its concrete prime
certificates, cluster bounds, interval chain, and endpoints are proved. -/
namespace Kourovka1599.Bridge

structure CertifiedCluster (X P m M r K : Nat) where
  values : List Nat
  bounds : Band
  nodup : values.Nodup
  count : K ≤ values.length
  prime : ∀ p ∈ values, Nat.Prime p
  large : ∀ p ∈ values, 2*X ≤ p
  upper : ∀ p ∈ values, p ≤ P
  width : ∀ p ∈ values, ∀ p' ∈ values, p ≤ p' → p'-p < X
  coefficient : ∀ p ∈ values, ∃ a : Nat,
    p=m*a+1 ∧ a%M=r ∧ bounds.lo≤a ∧ a≤bounds.hi

theorem lane_certificate_offer
    {X P m M r K A H c lo hi : Nat}
    (first : CertifiedCluster X P m M r K)
    (rest : List (CertifiedCluster X P m M r K))
    (hc : chainFrom (shiftedBand A H c first.bounds)
      ((rest.map CertifiedCluster.bounds).map (shiftedBand A H c)))
    (hl : (shiftedBand A H c first.bounds).lo ≤ lo)
    (hu : hi ≤ (lastBand (shiftedBand A H c first.bounds)
      ((rest.map CertifiedCluster.bounds).map (shiftedBand A H c))).hi) :
    ∀ t : Nat, lo≤t → t≤hi → Nonempty (ClusterOffer X P m c M r t A H K) := by
  intro t htL htH
  obtain ⟨B,hB,hrobust⟩ :=
    cluster_chain_predecessors A H c t first.bounds (rest.map CertifiedCluster.bounds)
      hc (by omega) (by omega)
  have hm : B ∈ (first::rest).map CertifiedCluster.bounds := hB
  obtain ⟨C,hC,he⟩ := List.mem_map.mp hm
  refine ⟨{
    values:=C.values
    nodup:=C.nodup
    count:=C.count
    prime:=C.prime
    large:=C.large
    upper:=C.upper
    width:=C.width
    predecessor:=?_ }⟩
  intro p hp
  obtain ⟨a,hpEq,hr,hlow,hhigh⟩ := C.coefficient p hp
  have hlow' : B.lo≤a := he ▸ hlow
  have hhigh' : a≤B.hi := he ▸ hhigh
  obtain ⟨x,hxL,hxH,hxEq⟩ := hrobust a hlow' hhigh'
  exact ⟨a,x,hpEq,hr,hxL,hxH,hxEq⟩

/-- Store only certified cluster bands with an explicit chain; the caller may
derive this data by checking all actual rows. -/
structure CertifiedLane (X P m M r K A H c lo hi : Nat) where
  first : CertifiedCluster X P m M r K
  rest : List (CertifiedCluster X P m M r K)
  chain : chainFrom (shiftedBand A H c first.bounds)
    ((rest.map CertifiedCluster.bounds).map (shiftedBand A H c))
  lower : (shiftedBand A H c first.bounds).lo ≤ lo
  upper : hi ≤ (lastBand (shiftedBand A H c first.bounds)
    ((rest.map CertifiedCluster.bounds).map (shiftedBand A H c))).hi

theorem CertifiedLane.offer {X P m M r K A H c lo hi : Nat}
    (L : CertifiedLane X P m M r K A H c lo hi) :
    ∀ t : Nat, lo≤t → t≤hi → Nonempty (ClusterOffer X P m c M r t A H K) :=
  lane_certificate_offer L.first L.rest L.chain L.lower L.upper

#print axioms lane_certificate_offer
#print axioms CertifiedLane.offer

end Kourovka1599.Bridge
