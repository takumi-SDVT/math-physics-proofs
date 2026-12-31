import Kourovka.R23KernelChoice

/-! Prime-order and valuation-one residue classes for the R8 forest.
The rank is at most four, so an elementary binomial identity suffices
to avoid the exceptional lift modulo p². -/
namespace Kourovka1599.R8PrimeChoice
open scoped BigOperators

theorem lift_expansion (p v d : ℕ) (hd : 0<d) (hd4 : d≤4) :
    ∃ w : ℕ,(v+p)^d=v^d+p*(d*v^(d-1))+p^2*w := by
  interval_cases d
  · exact ⟨0,by simp⟩
  · exact ⟨1,by norm_num; ring⟩
  · exact ⟨3*v+p,by norm_num; ring⟩
  · exact ⟨6*v^2+4*v*p+p^2,by norm_num; ring⟩

theorem lift_order_valuation_one (p d : ℕ) [Fact p.Prime] (hp : 17<p)
    (hd : 0<d) (hd4 : d≤4) (hdp : d∣p-1) :
    ∃ v : ℕ, ¬p∣v ∧ orderOf (v : ZMod p)=d ∧ ¬p^2∣v^d-1 := by
  obtain ⟨v,hv,ho⟩ := R23KernelChoice.residue_of_order_general p d hd hdp
  by_cases hgood : ¬p^2∣v^d-1
  · exact ⟨v,hv,ho,hgood⟩
  · have hbad : p^2∣v^d-1 := not_not.mp hgood
    have hvpos : 0<v := Nat.pos_of_ne_zero (fun he=>hv (he ▸ dvd_zero p))
    have hv' : 1≤v^d := Nat.one_le_pow _ _ hvpos
    have hs : 1≤(v+p)^d := Nat.one_le_pow _ _ (by omega)
    obtain ⟨w,hw⟩ := lift_expansion p v d hd hd4
    have hnew : ¬p^2∣(v+p)^d-1 := by
      intro hbad'
      have hdiff : p^2∣(v+p)^d-1-(v^d-1) := Nat.dvd_sub hbad' hbad
      have he : (v+p)^d-1-(v^d-1)=p*(d*v^(d-1))+p^2*w := by omega
      rw [he] at hdiff
      have hsmall : p^2∣p*(d*v^(d-1)) := by
        have hh := Nat.dvd_sub hdiff (dvd_mul_right (p^2) w)
        simpa using hh
      have hmul : p∣d*v^(d-1) := by
        apply Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos
        simpa [pow_two] using hsmall
      rcases ((Fact.out : p.Prime).dvd_mul).mp hmul with h|h
      · exact (Nat.le_of_dvd hd h).not_gt (by omega)
      · exact hv ((Fact.out : p.Prime).dvd_of_dvd_pow h)
    have hvp : (↑(v+p) : ZMod p) = v := by simp
    refine ⟨v+p,?_,hvp ▸ ho,hnew⟩
    rw [← ZMod.natCast_eq_zero_iff,hvp,ZMod.natCast_eq_zero_iff]
    exact hv

theorem crt_squares (S : Finset ℕ) (v : ℕ→ℕ)
    (hp : ∀ p∈S,p.Prime) (hc : ∀ p∈S,¬p∣v p) :
    ∃ z : ℕ,z.Coprime (∏ p∈S,p^2) ∧ ∀ p∈S,z≡v p [MOD p^2] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert p S hpS ih =>
    have hpp := hp p (Finset.mem_insert_self _ _)
    obtain ⟨x,hx,hxmod⟩ := ih
      (fun q hq=>hp q (Finset.mem_insert_of_mem hq))
      (fun q hq=>hc q (Finset.mem_insert_of_mem hq))
    have hcop : (p^2).Coprime (∏ q∈S,q^2) :=
      Nat.Coprime.prod_right (fun q hq=>
        ((Nat.coprime_primes hpp (hp q (Finset.mem_insert_of_mem hq))).mpr
          (fun e=>hpS (e.symm ▸ hq))).pow 2 2)
    have hv : (v p).Coprime (p^2) :=
      ((hpp.coprime_iff_not_dvd.mpr (hc p (Finset.mem_insert_self _ _))).symm).pow_right 2
    obtain ⟨z,hzp,hzx⟩ := Nat.chineseRemainder hcop (v p) x
    refine ⟨z,?_,?_⟩
    · rw [Finset.prod_insert hpS,Nat.coprime_mul_iff_right]
      exact ⟨by change z.gcd (p^2)=1; rw [hzp.gcd_eq]; exact hv,
        by change z.gcd (∏ q∈S,q^2)=1; rw [hzx.gcd_eq]; exact hx⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact hzp
      · exact (hzx.of_dvd (Finset.dvd_prod_of_mem _ hq)).trans (hxmod q hq)

/-- All prescribed edge and nonedge residues, including the no-p² lift,
can be imposed at once, with arbitrary lower bound. -/
theorem exists_next_prime (S : Finset ℕ) (children : Finset ℕ) (B d : ℕ)
    (hp : ∀ p∈S,p.Prime) (hgt : ∀ p∈S,17<p)
    (h12 : ∀ p∈S,12∣p-1) (hd : 0<d) (hd4 : d≤4) :
    ∃ q>B,q.Prime ∧ 17<q ∧ 12∣q-1 ∧
      ∀ p∈S, if p∈children then
        orderOf (q : ZMod p)=d ∧ ¬p^2∣q^d-1
      else 4<orderOf (q : ZMod p) := by
  classical
  have hd12 : d∣12 := by interval_cases d <;> decide
  have hr : ∀ p∈S,∃ v : ℕ,¬p∣v ∧
      (if p∈children then orderOf (v : ZMod p)=d ∧ ¬p^2∣v^d-1
      else 4<orderOf (v : ZMod p)) := by
    intro p h
    letI : Fact p.Prime := ⟨hp p h⟩
    by_cases hc : p∈children
    · obtain ⟨v,hv,ho,hv2⟩ := lift_order_valuation_one p d (hgt p h) hd hd4 (hd12.trans (h12 p h))
      exact ⟨v,hv,by simp [hc,ho,hv2]⟩
    · refine ⟨2,?_,by simpa [hc] using R23KernelChoice.order_two_gt_four_17 p (hgt p h)⟩
      intro h2
      have hle := Nat.le_of_dvd (by decide : 0<2) h2
      have := hgt p h
      omega
  choose v hv using hr
  let res : ℕ→ℕ := fun p=>if h:p∈S then v p h else 1
  have hres (p : ℕ) (h : p∈S) : res p = v p h := dif_pos h
  obtain ⟨z,hz,hmod⟩ := crt_squares S res hp (fun p h=>by rw [hres p h]; exact (hv p h).1)
  let M := ∏ p∈S,p^2
  have hMpos : 0<M := Finset.prod_pos (fun p h=>pow_pos (hp p h).pos _)
  have hcop : M.Coprime 12 := by
    apply Nat.Coprime.prod_left
    intro p h
    apply Nat.Coprime.pow_left
    exact (hp p h).coprime_iff_not_dvd.mpr
      (fun hdiv=> (Nat.le_of_dvd (by decide : 0<12) hdiv).not_gt (by have := hgt p h; omega))
  obtain ⟨q,hq,hqp,hqz,hq12⟩ := exists_f5_prime_crt (max B 17) hMpos.ne' (by decide : 12≠0)
    hcop hz (by decide : Nat.Coprime 1 12)
  have hqgt : 17<q := (le_max_right B 17).trans_lt hq
  refine ⟨q,(le_max_left B 17).trans_lt hq,hqp,hqgt,?_,?_⟩
  · exact (Nat.modEq_iff_dvd' (by omega : 1≤q)).mp hq12.symm
  · intro p h
    have hqs := (hqz.of_dvd (Finset.dvd_prod_of_mem (fun p=>p^2) h)).trans (hmod p h)
    rw [hres p h] at hqs
    have hqmod : q≡v p h [MOD p] := hqs.of_dvd (dvd_pow_self p (by decide : 2≠0))
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hqmod
    rw [he]
    by_cases hc : p∈children
    · rw [if_pos hc]
      have hv2 := (hv p h).2
      rw [if_pos hc] at hv2
      refine ⟨hv2.1,?_⟩
      intro hbad
      have heq := (Nat.modEq_iff_dvd' (Nat.one_le_pow d q hqp.pos)).mpr hbad
      have hm := heq.trans (hqs.pow d)
      have hpos : 0<v p h := Nat.pos_of_ne_zero (fun e=>(hv p h).1 (e ▸ dvd_zero p))
      exact hv2.2 ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hpos)).mp hm)
    · rw [if_neg hc]
      simpa [hc] using (hv p h).2

#print axioms crt_squares
#print axioms exists_next_prime
#print axioms lift_expansion
#print axioms lift_order_valuation_one
end Kourovka1599.R8PrimeChoice
