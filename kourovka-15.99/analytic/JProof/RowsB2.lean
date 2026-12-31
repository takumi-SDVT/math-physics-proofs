import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowB400 : batch (testS W 7 B) 400 20 = true := by decide +kernel
#print axioms rowB400
theorem rowB420 : batch (testS W 7 B) 420 20 = true := by decide +kernel
#print axioms rowB420
theorem rowB440 : batch (testS W 7 B) 440 20 = true := by decide +kernel
#print axioms rowB440
theorem rowB460 : batch (testS W 7 B) 460 20 = true := by decide +kernel
#print axioms rowB460
theorem rowB480 : batch (testS W 7 B) 480 20 = true := by decide +kernel
#print axioms rowB480
theorem rowB500 : batch (testS W 7 B) 500 20 = true := by decide +kernel
#print axioms rowB500
theorem rowB520 : batch (testS W 7 B) 520 20 = true := by decide +kernel
#print axioms rowB520
theorem rowB540 : batch (testS W 7 B) 540 20 = true := by decide +kernel
#print axioms rowB540
theorem rowB560 : batch (testS W 7 B) 560 20 = true := by decide +kernel
#print axioms rowB560
theorem rowB580 : batch (testS W 7 B) 580 20 = true := by decide +kernel
#print axioms rowB580
end Cert
