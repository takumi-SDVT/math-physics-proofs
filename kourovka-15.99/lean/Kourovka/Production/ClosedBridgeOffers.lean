import Kourovka.Production.CompleteOffers
import Kourovka.CompleteSeed
namespace Kourovka1599.Bridge
theorem closedBridgeOffers : ProductionBridgeOffers :=
  productionOffers CompleteSeed.completeSeedData
#print axioms closedBridgeOffers
end Kourovka1599.Bridge
