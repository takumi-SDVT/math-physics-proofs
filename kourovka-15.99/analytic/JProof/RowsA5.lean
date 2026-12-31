import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowA1000 : batch (testS W 12 A) 1000 20 = true := by decide +kernel
#print axioms rowA1000
theorem rowA1020 : batch (testS W 12 A) 1020 20 = true := by decide +kernel
#print axioms rowA1020
theorem rowA1040 : batch (testS W 12 A) 1040 20 = true := by decide +kernel
#print axioms rowA1040
theorem rowA1060 : batch (testS W 12 A) 1060 20 = true := by decide +kernel
#print axioms rowA1060
theorem rowA1080 : batch (testS W 12 A) 1080 20 = true := by decide +kernel
#print axioms rowA1080
theorem rowA1100 : batch (testS W 12 A) 1100 20 = true := by decide +kernel
#print axioms rowA1100
theorem rowA1120 : batch (testS W 12 A) 1120 20 = true := by decide +kernel
#print axioms rowA1120
theorem rowA1140 : batch (testS W 12 A) 1140 20 = true := by decide +kernel
#print axioms rowA1140
theorem rowA1160 : batch (testS W 12 A) 1160 20 = true := by decide +kernel
#print axioms rowA1160
theorem rowA1180 : batch (testS W 12 A) 1180 20 = true := by decide +kernel
#print axioms rowA1180
end Cert
