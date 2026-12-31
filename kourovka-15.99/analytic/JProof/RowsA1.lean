import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowA200 : batch (testS W 12 A) 200 20 = true := by decide +kernel
#print axioms rowA200
theorem rowA220 : batch (testS W 12 A) 220 20 = true := by decide +kernel
#print axioms rowA220
theorem rowA240 : batch (testS W 12 A) 240 20 = true := by decide +kernel
#print axioms rowA240
theorem rowA260 : batch (testS W 12 A) 260 20 = true := by decide +kernel
#print axioms rowA260
theorem rowA280 : batch (testS W 12 A) 280 20 = true := by decide +kernel
#print axioms rowA280
theorem rowA300 : batch (testS W 12 A) 300 20 = true := by decide +kernel
#print axioms rowA300
theorem rowA320 : batch (testS W 12 A) 320 20 = true := by decide +kernel
#print axioms rowA320
theorem rowA340 : batch (testS W 12 A) 340 20 = true := by decide +kernel
#print axioms rowA340
theorem rowA360 : batch (testS W 12 A) 360 20 = true := by decide +kernel
#print axioms rowA360
theorem rowA380 : batch (testS W 12 A) 380 20 = true := by decide +kernel
#print axioms rowA380
end Cert
