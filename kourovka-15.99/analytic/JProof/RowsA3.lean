import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowA600 : batch (testS W 12 A) 600 20 = true := by decide +kernel
#print axioms rowA600
theorem rowA620 : batch (testS W 12 A) 620 20 = true := by decide +kernel
#print axioms rowA620
theorem rowA640 : batch (testS W 12 A) 640 20 = true := by decide +kernel
#print axioms rowA640
theorem rowA660 : batch (testS W 12 A) 660 20 = true := by decide +kernel
#print axioms rowA660
theorem rowA680 : batch (testS W 12 A) 680 20 = true := by decide +kernel
#print axioms rowA680
theorem rowA700 : batch (testS W 12 A) 700 20 = true := by decide +kernel
#print axioms rowA700
theorem rowA720 : batch (testS W 12 A) 720 20 = true := by decide +kernel
#print axioms rowA720
theorem rowA740 : batch (testS W 12 A) 740 20 = true := by decide +kernel
#print axioms rowA740
theorem rowA760 : batch (testS W 12 A) 760 20 = true := by decide +kernel
#print axioms rowA760
theorem rowA780 : batch (testS W 12 A) 780 20 = true := by decide +kernel
#print axioms rowA780
end Cert
