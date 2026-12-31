import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC800 : batch (testB C) 800 100 = true := by decide +kernel
#print axioms rowC800
theorem rowC900 : batch (testB C) 900 100 = true := by decide +kernel
#print axioms rowC900
end Cert
