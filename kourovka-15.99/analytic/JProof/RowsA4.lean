import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowA800 : batch (testS W 12 A) 800 20 = true := by decide +kernel
#print axioms rowA800
theorem rowA820 : batch (testS W 12 A) 820 20 = true := by decide +kernel
#print axioms rowA820
theorem rowA840 : batch (testS W 12 A) 840 20 = true := by decide +kernel
#print axioms rowA840
theorem rowA860 : batch (testS W 12 A) 860 20 = true := by decide +kernel
#print axioms rowA860
theorem rowA880 : batch (testS W 12 A) 880 20 = true := by decide +kernel
#print axioms rowA880
theorem rowA900 : batch (testS W 12 A) 900 20 = true := by decide +kernel
#print axioms rowA900
theorem rowA920 : batch (testS W 12 A) 920 20 = true := by decide +kernel
#print axioms rowA920
theorem rowA940 : batch (testS W 12 A) 940 20 = true := by decide +kernel
#print axioms rowA940
theorem rowA960 : batch (testS W 12 A) 960 20 = true := by decide +kernel
#print axioms rowA960
theorem rowA980 : batch (testS W 12 A) 980 20 = true := by decide +kernel
#print axioms rowA980
end Cert
