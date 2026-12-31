import Kourovka.BridgeComposition

/-! Exact joins of the actual arithmetic coverage ranges.
The finite certificate obligations remain explicit; the lower endpoint is the
actual A3+9410, not the older more restrictive interface endpoint. -/
namespace Kourovka1599

theorem bridge_extended_from_offers
    (hF : F5Statement)
    (h5 : ∀ t : Nat, 71036178721 ≤ t → t ≤ 2040005559820223545005553 → ∀ b : Fin 4,
      Nonempty (Bridge.ClusterOffer 300000000 120000000000000000000000 4 68 19 (Bridge.bResidue b)
        t 60836151385 7706771649447389981 1))
    (h4 : ∀ t : Nat, 60836151385 ≤ t → t ≤ 7706771649447389981 → ∀ a : Fin 5,
      Nonempty (Bridge.ClusterOffer 300000000 680000000000000000 12 136 19 a.val
        t 54036062985 161506493353797 5))
    (h1 : ∀ t : Nat, 54036062985 ≤ t → t ≤ 161506493353797 → ∀ e : Fin 2,
      Nonempty (Bridge.ClusterOffer 300000000 2000000000000 4 323 2 e.val
        t (38*147000000) (38*213000000) 9))
    (hbase : Bridge.BaseOffer 300000000 2000000000000 680000000000000000
      120000000000000000000000 147000000 213000000) :
    FiniteCoverage 71036188131 (2*10^24-1) := by
  intro k hkL hkH
  obtain ⟨a1,a2,a3,a4,a5,hp,hy⟩ :=
    Bridge.bridge_representation 300000000 2000000000000 680000000000000000
      120000000000000000000000 147000000 213000000
      54036062985 161506493353797 60836151385 7706771649447389981
      71036178721 2040005559820223545005553 (k-9410)
      (by decide) (by decide) (by decide) (by omega) (by omega) h5 h4 h1 hbase
  obtain ⟨n,hn,ho,he⟩ := hF a1 a2 a3 a4 a5 hp
  refine ⟨n,hn,ho,he.trans ?_⟩
  unfold F5Value
  omega

/-- Exactly the R8, R4, R7, F5 finite bridge, and analytic tail
intervals. The latter overlaps finite coverage without any gap. -/
theorem original_of_actual_ranges
    (h8 : FiniteCoverage 1 1621131)
    (h4 : FiniteCoverage 1621132 16214113)
    (h7 : FiniteCoverage 16182384 71036606203)
    (hB : FiniteCoverage 71036188131 (2*10^24-1))
    (hF : F5Statement) (hA : AnalyticStatement) : OriginalStatement := by
  apply oddOrder_implies_original
  intro k hk
  by_cases h₈ : k≤1621131
  · exact h8 k (by omega) h₈
  by_cases h₄ : k≤16214113
  · exact h4 k (by omega) h₄
  by_cases h₇ : k≤71036606203
  · exact h7 k (by omega) h₇
  by_cases hb : k<2*10^24
  · exact hB k (by omega) (by omega)
  · exact tail_from_F5 hF hA k (by omega)

#print axioms bridge_extended_from_offers
#print axioms original_of_actual_ranges
end Kourovka1599
