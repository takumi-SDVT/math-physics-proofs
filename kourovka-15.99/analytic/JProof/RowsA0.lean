import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowA0 : batch (testS W 12 A) 0 20 = true := by decide +kernel
#print axioms rowA0
theorem rowA20 : batch (testS W 12 A) 20 20 = true := by decide +kernel
#print axioms rowA20
theorem rowA40 : batch (testS W 12 A) 40 20 = true := by decide +kernel
#print axioms rowA40
theorem rowA60 : batch (testS W 12 A) 60 20 = true := by decide +kernel
#print axioms rowA60
theorem rowA80 : batch (testS W 12 A) 80 20 = true := by decide +kernel
#print axioms rowA80
theorem rowA100 : batch (testS W 12 A) 100 20 = true := by decide +kernel
#print axioms rowA100
theorem rowA120 : batch (testS W 12 A) 120 20 = true := by decide +kernel
#print axioms rowA120
theorem rowA140 : batch (testS W 12 A) 140 20 = true := by decide +kernel
#print axioms rowA140
theorem rowA160 : batch (testS W 12 A) 160 20 = true := by decide +kernel
#print axioms rowA160
theorem rowA180 : batch (testS W 12 A) 180 20 = true := by decide +kernel
#print axioms rowA180
end Cert
