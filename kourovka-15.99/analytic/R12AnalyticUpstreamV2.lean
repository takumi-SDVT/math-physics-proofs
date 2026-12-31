import R12InfiniteUpstreamJoinV2
import R12AnalyticComplete

-- Final joint-build adapter. This source must be checked in the actual
-- pinned upstream TG 2301f04 + GRH 72fead1 combined environment.
theorem r12_analytic_unconditional : Kourovka1599.AnalyticStatement :=
  Kourovka.Analytic.r12_analytic_statement
    r12_major_local r12_nonprime_cumulative r12_psi_local
    r12_pointwise_local r12_totient_local r12_sieve_local

#print axioms r12_analytic_unconditional
#check r12_analytic_unconditional
