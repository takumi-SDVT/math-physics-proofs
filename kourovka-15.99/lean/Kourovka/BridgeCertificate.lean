import Kourovka.BridgeSeed
import Kourovka.BridgeLane

/-!
Exact production instance of the finite bridge interface. This is a soundness
theorem for a future Lean-certified data object, not that object itself.
-/
namespace Kourovka1599.Bridge

structure ProductionBridgeCertificate where
  stage1 : ∀ e : Fin 2,
    CertifiedLane 300000000 2000000000000 4 2 e.val 9
      (38*147000000) (38*213000000) 323 54036062985 161506493353797
  stage2 : ∀ a : Fin 5,
    CertifiedLane 300000000 680000000000000000 12 19 a.val 5
      54036062985 161506493353797 136 60836151385 7706771649447389981
  stage3 : ∀ b : Fin 4,
    CertifiedLane 300000000 120000000000000000000000 4 19 (bResidue b) 1
      60836151385 7706771649447389981 68 71036178721 2040005559820223545005553
  seed : SeedData 300000000 147000000 213000000

theorem finite_bridge_of_certificate (hF : F5Statement) (C : ProductionBridgeCertificate) :
    FiniteCoverage 113341017634 (2*10^24-1) := by
  apply finite_bridge_from_offers hF
  · intro t hl hu b
    exact (C.stage3 b).offer t hl hu
  · intro t hl hu a
    exact (C.stage2 a).offer t hl hu
  · intro t hl hu e
    exact (C.stage1 e).offer t hl hu
  · exact seed_data_to_base_offer 300000000 2000000000000 680000000000000000
      120000000000000000000000 147000000 213000000 (by decide) (by decide)
      (by decide) (by decide) C.seed

/-- Entire chain with four explicit mathematical inputs: low side coverage,
F5 classification, analytic representation theorem, and a Lean-certified
production data object. In particular an external PASS log cannot construct
the certificate object on its own. -/
theorem original_of_certificate (hL : FiniteCoverage 1 113341017633)
    (hF : F5Statement) (hA : AnalyticStatement) (C : ProductionBridgeCertificate) :
    OriginalStatement :=
  whole_argument_interface hL (finite_bridge_of_certificate hF C) hF hA

#print axioms finite_bridge_of_certificate
#print axioms original_of_certificate

end Kourovka1599.Bridge
