import InfiniteNumericSeam
import G42.Final

noncomputable section
namespace Kourovka.Analytic
open Real Tool2
set_option maxHeartbeats 1000000

/-- Exact scalar expression of the actual infinite estimate equals the
verified G42 numerical certificate, including all 1000 mesh differences. -/
theorem actual_infinite_numeric :
    213.221*(infLayerBudget+EInf Rinf0*(log Ninf+0.4))<0.976 := by
  rw [←g42_total_eq]
  convert G42.g42_infinite_range_bound_0976 using 1 <;> norm_num

/-- The full original analytic representation theorem, without any
finite/infinite envelope, numerical certificate, or layer-cake premises.
The six upstream theorem interfaces must still be instantiated. -/
theorem r12_analytic_statement (major : A17.R12Major) (hnp : A22.NonprimeCumulative)
    (ψ : PsiInput) (pp : PointwiseInput) (tz : TotientInput) (sieve : SieveInput) :
    Kourovka1599.AnalyticStatement :=
  analytic_of_numeric major hnp ψ pp tz sieve actual_infinite_numeric

#print axioms actual_infinite_numeric
#print axioms r12_analytic_statement
#check r12_analytic_statement
end Kourovka.Analytic
