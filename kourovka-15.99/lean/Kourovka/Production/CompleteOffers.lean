import Kourovka.BridgeChunk
import Kourovka.Production.ProdS1L1Complete
import Kourovka.Production.ProdS1L5Complete
import Kourovka.Production.ProdS2L1Complete
import Kourovka.Production.ProdS2L13Complete
import Kourovka.Production.ProdS2L25Complete
import Kourovka.Production.ProdS2L37Complete
import Kourovka.Production.ProdS2L49Complete
import Kourovka.Production.ProdS3L1Complete
import Kourovka.Production.ProdS3L5Complete
import Kourovka.Production.ProdS3L41Complete
import Kourovka.Production.ProdS3L45Complete
namespace Kourovka1599.Bridge

theorem production_stage1 : ∀ e : Fin 2, LaneOffers 300000000 2000000000000 4 2 e.val 9 (38*147000000) (38*213000000) 323 54036062985 161506493353797 := by
  intro e
  fin_cases e
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS1L1Complete.whole
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS1L5Complete.whole
theorem production_stage2 : ∀ a : Fin 5, LaneOffers 300000000 680000000000000000 12 19 a.val 5 54036062985 161506493353797 136 60836151385 7706771649447389981 := by
  intro a
  fin_cases a
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS2L1Complete.whole
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS2L13Complete.whole
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS2L25Complete.whole
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS2L37Complete.whole
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS2L49Complete.whole
theorem production_stage3 : ∀ b : Fin 4, LaneOffers 300000000 120000000000000000000000 4 19 (bResidue b) 1 60836151385 7706771649447389981 68 71036178721 2040005559820223545005553 := by
  intro b
  fin_cases b
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS3L1Complete.whole
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS3L5Complete.whole
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS3L41Complete.whole
  · exact lane_offers_subinterval (by decide) (by decide) Kourovka1599.Bridge.ProdS3L45Complete.whole
theorem productionOffers (seed : SeedData 300000000 147000000 213000000) : ProductionBridgeOffers :=
  ⟨production_stage1,production_stage2,production_stage3,seed⟩
#print axioms production_stage1
#print axioms production_stage2
#print axioms production_stage3
#print axioms productionOffers
end Kourovka1599.Bridge
