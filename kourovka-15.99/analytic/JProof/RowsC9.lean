import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC1800 : batch (testB C) 1800 100 = true := by decide +kernel
#print axioms rowC1800
theorem rowC1900 : batch (testB C) 1900 100 = true := by decide +kernel
#print axioms rowC1900
end Cert
