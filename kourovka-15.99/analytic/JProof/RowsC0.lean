import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC0 : batch (testB C) 0 100 = true := by decide +kernel
#print axioms rowC0
theorem rowC100 : batch (testB C) 100 100 = true := by decide +kernel
#print axioms rowC100
end Cert
