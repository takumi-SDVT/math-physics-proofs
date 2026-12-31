import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC400 : batch (testB C) 400 100 = true := by decide +kernel
#print axioms rowC400
theorem rowC500 : batch (testB C) 500 100 = true := by decide +kernel
#print axioms rowC500
end Cert
