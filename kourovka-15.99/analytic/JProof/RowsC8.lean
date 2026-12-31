import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC1600 : batch (testB C) 1600 100 = true := by decide +kernel
#print axioms rowC1600
theorem rowC1700 : batch (testB C) 1700 100 = true := by decide +kernel
#print axioms rowC1700
end Cert
