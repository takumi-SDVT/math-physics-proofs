import Kourovka.Analytic.MajorCertCore
import Kourovka.Analytic.AbsoluteTail

namespace Kourovka.Analytic
open ReducedDenominator
open scoped BigOperators

theorem totient_dMod_of_support {m c Q : ℕ} (hm : 0<m) (hQ : 0<Q)
    (hs : normSupport m c Q) :
    (dMod m c Q).totient = m.totient *
      ∏ p ∈ (qMod c Q).primeFactors \ m.primeFactors, (p-1) := by
  classical
  let b := qMod c Q
  let d := dMod m c Q
  have hb : 0<b := qMod_pos c hQ
  have hd : 0<d := dMod_pos hm c hQ
  have hdf (p : ℕ) : d.factorization p = max (m.factorization p) (b.factorization p) := by
    change (Nat.lcm m b).factorization p = _
    rw [Nat.factorization_lcm hm.ne' hb.ne',Finsupp.sup_apply]
  have hset : d.primeFactors = m.primeFactors ∪ (b.primeFactors \ m.primeFactors) := by
    ext p
    simp only [← Nat.support_factorization,Finsupp.mem_support_iff,Finset.mem_union,Finset.mem_sdiff,hdf]
    omega
  have hdis : Disjoint m.primeFactors (b.primeFactors \ m.primeFactors) :=
    Finset.disjoint_left.mpr (fun p hp hp' => (Finset.mem_sdiff.mp hp').2 hp)
  have hmf (p : ℕ) (hp : p∈m.primeFactors) : d.factorization p = m.factorization p := by
    have hmp : 0<m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hbp := hs p (Nat.mem_primeFactors.mp hp).1
    change b.factorization p ≤ max 1 (m.factorization p) at hbp
    rw [hdf]
    omega
  have hbf (p : ℕ) (hp : p∈b.primeFactors \ m.primeFactors) : d.factorization p = 1 := by
    obtain ⟨hbp,hmp⟩ := Finset.mem_sdiff.mp hp
    have hbpos : 0<b.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hbp)
    have hmzero : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hmp
    have hcap := hs p (Nat.mem_primeFactors.mp hbp).1
    change b.factorization p ≤ max 1 (m.factorization p) at hcap
    rw [hdf,hmzero]
    omega
  change d.totient = m.totient * ∏ p∈b.primeFactors \ m.primeFactors, (p-1)
  rw [Nat.totient_eq_prod_factorization hd.ne',Nat.totient_eq_prod_factorization hm.ne']
  simp only [Finsupp.prod,Nat.support_factorization,hset,Finset.prod_union hdis]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [hmf p hp]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [hbf p hp]
    simp

/-- Exact equality between Gemini's certified arithmetic surrogate and the
previously proved norm of the actual local coefficient. -/
theorem normCoeffRat_eq_cj {m c Q : ℕ} (hm : 0<m) (hQ : 0<Q) :
    normCoeffRat m c Q = MajorCert.cj Q c m := by
  classical
  have hs := normSupport_iff_finset m c Q hQ
  unfold normCoeffRat MajorCert.cj
  change (if (∀ p∈(qMod c Q).primeFactors, (qMod c Q).factorization p ≤ max 1 (m.factorization p))
      then 1 / ((dMod m c Q).totient:ℚ) else 0) =
    (if ∃ p∈(qMod c Q).primeFactors, max (m.factorization p) 1 < (qMod c Q).factorization p
      then 0 else 1 / ((m.totient * ∏ p∈(qMod c Q).primeFactors \ m.primeFactors, (p-1):ℕ):ℚ))
  by_cases h : normSupport m c Q
  · rw [if_pos (hs.mp h),if_neg]
    · rw [totient_dMod_of_support hm hQ h]
    · rintro ⟨p,hp,hlt⟩
      have hh := hs.mp h p hp
      omega
  · rw [if_neg (fun hh => h (hs.mpr hh)),if_pos]
    unfold normSupport at h
    push_neg at h
    obtain ⟨p,hp,hgt⟩ := h
    refine ⟨p,?_ ,?_⟩
    · rw [← Nat.support_factorization]
      apply Finsupp.mem_support_iff.mpr
      omega
    · omega

theorem actual_coeff_norm_cj {m c A Q : ℕ} (hm : 0<m) (hQ : 0<Q)
    (hA : A.Coprime Q) :
    ‖localCoeff m c A Q‖ = (MajorCert.cj Q c m : ℝ) := by
  rw [actual_coeff_norm_rat hm hQ hA,normCoeffRat_eq_cj hm hQ]

#print axioms normCoeffRat_eq_cj
#print axioms actual_coeff_norm_cj
end Kourovka.Analytic
