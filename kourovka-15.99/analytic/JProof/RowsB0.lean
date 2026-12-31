import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowB0 : batch (testS W 7 B) 0 20 = true := by decide +kernel
#print axioms rowB0
theorem rowB20 : batch (testS W 7 B) 20 20 = true := by decide +kernel
#print axioms rowB20
theorem rowB40 : batch (testS W 7 B) 40 20 = true := by decide +kernel
#print axioms rowB40
theorem rowB60 : batch (testS W 7 B) 60 20 = true := by decide +kernel
#print axioms rowB60
theorem rowB80 : batch (testS W 7 B) 80 20 = true := by decide +kernel
#print axioms rowB80
theorem rowB100 : batch (testS W 7 B) 100 20 = true := by decide +kernel
#print axioms rowB100
theorem rowB120 : batch (testS W 7 B) 120 20 = true := by decide +kernel
#print axioms rowB120
theorem rowB140 : batch (testS W 7 B) 140 20 = true := by decide +kernel
#print axioms rowB140
theorem rowB160 : batch (testS W 7 B) 160 20 = true := by decide +kernel
#print axioms rowB160
theorem rowB180 : batch (testS W 7 B) 180 20 = true := by decide +kernel
#print axioms rowB180
end Cert
