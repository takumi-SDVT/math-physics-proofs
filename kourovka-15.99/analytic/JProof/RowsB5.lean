import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowB1000 : batch (testS W 7 B) 1000 20 = true := by decide +kernel
#print axioms rowB1000
theorem rowB1020 : batch (testS W 7 B) 1020 20 = true := by decide +kernel
#print axioms rowB1020
theorem rowB1040 : batch (testS W 7 B) 1040 20 = true := by decide +kernel
#print axioms rowB1040
theorem rowB1060 : batch (testS W 7 B) 1060 20 = true := by decide +kernel
#print axioms rowB1060
theorem rowB1080 : batch (testS W 7 B) 1080 20 = true := by decide +kernel
#print axioms rowB1080
theorem rowB1100 : batch (testS W 7 B) 1100 20 = true := by decide +kernel
#print axioms rowB1100
theorem rowB1120 : batch (testS W 7 B) 1120 20 = true := by decide +kernel
#print axioms rowB1120
theorem rowB1140 : batch (testS W 7 B) 1140 20 = true := by decide +kernel
#print axioms rowB1140
theorem rowB1160 : batch (testS W 7 B) 1160 20 = true := by decide +kernel
#print axioms rowB1160
theorem rowB1180 : batch (testS W 7 B) 1180 20 = true := by decide +kernel
#print axioms rowB1180
end Cert
