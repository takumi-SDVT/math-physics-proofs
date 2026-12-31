import JProof.WeightData
namespace Cert
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem rowA1600 : batch (testS W 12 A) 1600 20 = true := by decide +kernel
#print axioms rowA1600
theorem rowA1620 : batch (testS W 12 A) 1620 20 = true := by decide +kernel
#print axioms rowA1620
theorem rowA1640 : batch (testS W 12 A) 1640 20 = true := by decide +kernel
#print axioms rowA1640
theorem rowA1660 : batch (testS W 12 A) 1660 20 = true := by decide +kernel
#print axioms rowA1660
theorem rowA1680 : batch (testS W 12 A) 1680 20 = true := by decide +kernel
#print axioms rowA1680
theorem rowA1700 : batch (testS W 12 A) 1700 20 = true := by decide +kernel
#print axioms rowA1700
theorem rowA1720 : batch (testS W 12 A) 1720 20 = true := by decide +kernel
#print axioms rowA1720
theorem rowA1740 : batch (testS W 12 A) 1740 20 = true := by decide +kernel
#print axioms rowA1740
theorem rowA1760 : batch (testS W 12 A) 1760 20 = true := by decide +kernel
#print axioms rowA1760
theorem rowA1780 : batch (testS W 12 A) 1780 20 = true := by decide +kernel
#print axioms rowA1780
end Cert
