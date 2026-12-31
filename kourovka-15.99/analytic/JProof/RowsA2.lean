import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowA400 : batch (testS W 12 A) 400 20 = true := by decide +kernel
#print axioms rowA400
theorem rowA420 : batch (testS W 12 A) 420 20 = true := by decide +kernel
#print axioms rowA420
theorem rowA440 : batch (testS W 12 A) 440 20 = true := by decide +kernel
#print axioms rowA440
theorem rowA460 : batch (testS W 12 A) 460 20 = true := by decide +kernel
#print axioms rowA460
theorem rowA480 : batch (testS W 12 A) 480 20 = true := by decide +kernel
#print axioms rowA480
theorem rowA500 : batch (testS W 12 A) 500 20 = true := by decide +kernel
#print axioms rowA500
theorem rowA520 : batch (testS W 12 A) 520 20 = true := by decide +kernel
#print axioms rowA520
theorem rowA540 : batch (testS W 12 A) 540 20 = true := by decide +kernel
#print axioms rowA540
theorem rowA560 : batch (testS W 12 A) 560 20 = true := by decide +kernel
#print axioms rowA560
theorem rowA580 : batch (testS W 12 A) 580 20 = true := by decide +kernel
#print axioms rowA580
end Cert
