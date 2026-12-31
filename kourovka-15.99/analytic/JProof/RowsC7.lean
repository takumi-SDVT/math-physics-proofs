import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC1400 : batch (testB C) 1400 100 = true := by decide +kernel
#print axioms rowC1400
theorem rowC1500 : batch (testB C) 1500 100 = true := by decide +kernel
#print axioms rowC1500
end Cert
