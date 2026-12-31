import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC1000 : batch (testB C) 1000 100 = true := by decide +kernel
#print axioms rowC1000
theorem rowC1100 : batch (testB C) 1100 100 = true := by decide +kernel
#print axioms rowC1100
end Cert
