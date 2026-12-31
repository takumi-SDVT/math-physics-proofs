import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowA1200 : batch (testS W 12 A) 1200 20 = true := by decide +kernel
#print axioms rowA1200
theorem rowA1220 : batch (testS W 12 A) 1220 20 = true := by decide +kernel
#print axioms rowA1220
theorem rowA1240 : batch (testS W 12 A) 1240 20 = true := by decide +kernel
#print axioms rowA1240
theorem rowA1260 : batch (testS W 12 A) 1260 20 = true := by decide +kernel
#print axioms rowA1260
theorem rowA1280 : batch (testS W 12 A) 1280 20 = true := by decide +kernel
#print axioms rowA1280
theorem rowA1300 : batch (testS W 12 A) 1300 20 = true := by decide +kernel
#print axioms rowA1300
theorem rowA1320 : batch (testS W 12 A) 1320 20 = true := by decide +kernel
#print axioms rowA1320
theorem rowA1340 : batch (testS W 12 A) 1340 20 = true := by decide +kernel
#print axioms rowA1340
theorem rowA1360 : batch (testS W 12 A) 1360 20 = true := by decide +kernel
#print axioms rowA1360
theorem rowA1380 : batch (testS W 12 A) 1380 20 = true := by decide +kernel
#print axioms rowA1380
end Cert
