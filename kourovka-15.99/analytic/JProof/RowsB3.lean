import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowB600 : batch (testS W 7 B) 600 20 = true := by decide +kernel
#print axioms rowB600
theorem rowB620 : batch (testS W 7 B) 620 20 = true := by decide +kernel
#print axioms rowB620
theorem rowB640 : batch (testS W 7 B) 640 20 = true := by decide +kernel
#print axioms rowB640
theorem rowB660 : batch (testS W 7 B) 660 20 = true := by decide +kernel
#print axioms rowB660
theorem rowB680 : batch (testS W 7 B) 680 20 = true := by decide +kernel
#print axioms rowB680
theorem rowB700 : batch (testS W 7 B) 700 20 = true := by decide +kernel
#print axioms rowB700
theorem rowB720 : batch (testS W 7 B) 720 20 = true := by decide +kernel
#print axioms rowB720
theorem rowB740 : batch (testS W 7 B) 740 20 = true := by decide +kernel
#print axioms rowB740
theorem rowB760 : batch (testS W 7 B) 760 20 = true := by decide +kernel
#print axioms rowB760
theorem rowB780 : batch (testS W 7 B) 780 20 = true := by decide +kernel
#print axioms rowB780
end Cert
