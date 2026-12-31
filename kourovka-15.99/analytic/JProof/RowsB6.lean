import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowB1200 : batch (testS W 7 B) 1200 20 = true := by decide +kernel
#print axioms rowB1200
theorem rowB1220 : batch (testS W 7 B) 1220 20 = true := by decide +kernel
#print axioms rowB1220
theorem rowB1240 : batch (testS W 7 B) 1240 20 = true := by decide +kernel
#print axioms rowB1240
theorem rowB1260 : batch (testS W 7 B) 1260 20 = true := by decide +kernel
#print axioms rowB1260
theorem rowB1280 : batch (testS W 7 B) 1280 20 = true := by decide +kernel
#print axioms rowB1280
theorem rowB1300 : batch (testS W 7 B) 1300 20 = true := by decide +kernel
#print axioms rowB1300
theorem rowB1320 : batch (testS W 7 B) 1320 20 = true := by decide +kernel
#print axioms rowB1320
theorem rowB1340 : batch (testS W 7 B) 1340 20 = true := by decide +kernel
#print axioms rowB1340
theorem rowB1360 : batch (testS W 7 B) 1360 20 = true := by decide +kernel
#print axioms rowB1360
theorem rowB1380 : batch (testS W 7 B) 1380 20 = true := by decide +kernel
#print axioms rowB1380
end Cert
