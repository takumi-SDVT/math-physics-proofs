import Kourovka.R4Arithmetic
import Kourovka.R23ArithmeticBridge

/-! Join the actual certified R4 arithmetic range to the real group model
theorem. Every integer in the interval has an odd order GNU witness. -/
namespace Kourovka1599.R4Coverage
theorem covered : FiniteCoverage 1621132 16214113 :=
  R23ArithmeticBridge.coverage_of_arithmetic (by decide : 5<100000) R4Arithmetic.covered
#print axioms covered
end Kourovka1599.R4Coverage
