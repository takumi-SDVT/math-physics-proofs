import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowB200 : batch (testS W 7 B) 200 20 = true := by decide +kernel
#print axioms rowB200
theorem rowB220 : batch (testS W 7 B) 220 20 = true := by decide +kernel
#print axioms rowB220
theorem rowB240 : batch (testS W 7 B) 240 20 = true := by decide +kernel
#print axioms rowB240
theorem rowB260 : batch (testS W 7 B) 260 20 = true := by decide +kernel
#print axioms rowB260
theorem rowB280 : batch (testS W 7 B) 280 20 = true := by decide +kernel
#print axioms rowB280
theorem rowB300 : batch (testS W 7 B) 300 20 = true := by decide +kernel
#print axioms rowB300
theorem rowB320 : batch (testS W 7 B) 320 20 = true := by decide +kernel
#print axioms rowB320
theorem rowB340 : batch (testS W 7 B) 340 20 = true := by decide +kernel
#print axioms rowB340
theorem rowB360 : batch (testS W 7 B) 360 20 = true := by decide +kernel
#print axioms rowB360
theorem rowB380 : batch (testS W 7 B) 380 20 = true := by decide +kernel
#print axioms rowB380
end Cert
