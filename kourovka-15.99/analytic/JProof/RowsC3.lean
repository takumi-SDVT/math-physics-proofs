import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC600 : batch (testB C) 600 100 = true := by decide +kernel
#print axioms rowC600
theorem rowC700 : batch (testB C) 700 100 = true := by decide +kernel
#print axioms rowC700
end Cert
