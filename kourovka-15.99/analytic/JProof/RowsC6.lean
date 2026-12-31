import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC1200 : batch (testB C) 1200 100 = true := by decide +kernel
#print axioms rowC1200
theorem rowC1300 : batch (testB C) 1300 100 = true := by decide +kernel
#print axioms rowC1300
end Cert
