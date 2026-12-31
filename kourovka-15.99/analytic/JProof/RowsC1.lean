import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowC200 : batch (testB C) 200 100 = true := by decide +kernel
#print axioms rowC200
theorem rowC300 : batch (testB C) 300 100 = true := by decide +kernel
#print axioms rowC300
end Cert
