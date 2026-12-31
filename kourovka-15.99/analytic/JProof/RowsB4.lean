import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowB800 : batch (testS W 7 B) 800 20 = true := by decide +kernel
#print axioms rowB800
theorem rowB820 : batch (testS W 7 B) 820 20 = true := by decide +kernel
#print axioms rowB820
theorem rowB840 : batch (testS W 7 B) 840 20 = true := by decide +kernel
#print axioms rowB840
theorem rowB860 : batch (testS W 7 B) 860 20 = true := by decide +kernel
#print axioms rowB860
theorem rowB880 : batch (testS W 7 B) 880 20 = true := by decide +kernel
#print axioms rowB880
theorem rowB900 : batch (testS W 7 B) 900 20 = true := by decide +kernel
#print axioms rowB900
theorem rowB920 : batch (testS W 7 B) 920 20 = true := by decide +kernel
#print axioms rowB920
theorem rowB940 : batch (testS W 7 B) 940 20 = true := by decide +kernel
#print axioms rowB940
theorem rowB960 : batch (testS W 7 B) 960 20 = true := by decide +kernel
#print axioms rowB960
theorem rowB980 : batch (testS W 7 B) 980 20 = true := by decide +kernel
#print axioms rowB980
end Cert
