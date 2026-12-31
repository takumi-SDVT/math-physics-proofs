import Kourovka.R23GnuFormula
import Kourovka.A8.F5KernelChoice

/-! Choose all three lower tower primes by the previously proved strong
CRT/Dirichlet construction. The stronger 4,4 exponent constraints imply
the required 4,3,3 ones. Actor primes may be as small as 7; a primitive root handles blanks. -/
noncomputable section
namespace Kourovka1599.R23KernelChoice
open R23OrbitPolynomial R23RowTable R23ActualSupport R23GnuFormula
open Kourovka.A8.F5PrimeChoice
open scoped BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem order_two_gt_four_17 (q : ℕ) [Fact q.Prime] (hq : 17<q) :
    4<orderOf (2 : ZMod q) := by
  by_contra hn
  have h2nz : (2 : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega)
  let u : (ZMod q)ˣ := (isUnit_iff_ne_zero.mpr h2nz).unit
  have hu : (u : ZMod q)=2 := (isUnit_iff_ne_zero.mpr h2nz).unit_spec
  have hpos : 0<orderOf (2 : ZMod q) := by rw [← hu,orderOf_units]; exact orderOf_pos u
  have hle : orderOf (2 : ZMod q) ≤ 4 := by omega
  have he := pow_orderOf_eq_one (2 : ZMod q)
  clear hn
  generalize hz : orderOf (2 : ZMod q) = d at hpos hle he
  have hmod : 2^d ≡ 1 [MOD q] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using he)
  change 2^d % q = 1 % q at hmod
  rw [Nat.mod_eq_of_lt (by interval_cases d <;> norm_num <;> omega),
    Nat.mod_eq_of_lt (by omega)] at hmod
  interval_cases d <;> norm_num at hmod

theorem residue_of_order_general (q d : ℕ) [Fact q.Prime] (hd : 0<d)
    (hdiv : d∣q-1) : ∃ v : ℕ, ¬q∣v ∧ orderOf (v : ZMod q)=d := by
  have hq := (Fact.out : q.Prime).one_lt
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ZMod q)ˣ)
  have hgord : orderOf g=q-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,ZMod.card_units]
  let x := g^((q-1)/d)
  let v := (x : ZMod q).val
  have hv : (v : ZMod q)=(x : ZMod q) := ZMod.natCast_zmod_val _
  refine ⟨v,?_,?_⟩
  · rw [← ZMod.natCast_eq_zero_iff,hv]
    exact Units.ne_zero _
  · rw [hv,orderOf_units]
    change orderOf (g^((q-1)/d))=d
    rw [orderOf_pow,hgord,Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdiv),
      Nat.div_div_self hdiv (by omega)]

variable (p : Fin 3→ℕ) (hp : ∀ i,(p i).Prime) (hgt : ∀ i,5<p i)
variable (hinj : Function.Injective p) (hn : ∀ i j,i≠j → ¬p i∣p j-1)
variable (a b c : ℕ) (p0 : p 0=6*a+1) (p1 : p 1=4*b+1) (p2 : p 2=6*c+1)
variable (m : Mode)

include p0 p1 p2 in
theorem row_entry_dvd (r i : Fin 3) (hd : entry m r i≤4) : entry m r i∣p i-1 := by
  cases m <;> fin_cases r <;> fin_cases i
  all_goals norm_num [entry] at hd
  all_goals norm_num [entry]
  all_goals omega

include hp hgt p0 p1 p2 in
theorem residue_exists (r i : Fin 3) : ∃ v : ℕ, ¬p i∣v ∧
    (if entry m r i≤4 then orderOf (v : ZMod (p i))=entry m r i else 4<orderOf (v : ZMod (p i))) := by
  letI : Fact (p i).Prime := ⟨hp i⟩
  by_cases hd : entry m r i≤4
  · have hpos : 0<entry m r i := by have := entry_gt_half m r i; omega
    obtain ⟨v,hv,hord⟩ := residue_of_order_general (p i) (entry m r i) hpos
      (row_entry_dvd p a b c p0 p1 p2 m r i hd)
    exact ⟨v,hv,by rw [if_pos hd]; exact hord⟩
  · obtain ⟨v,hv,hord⟩ := residue_of_order_general (p i) (p i-1) (by have := hgt i; omega) dvd_rfl
    exact ⟨v,hv,by rw [if_neg hd,hord]; have := hgt i; omega⟩

include hp hgt hinj hn p0 p1 p2 in
theorem exists_kernel_primes :
    let A := ∏ i,p i
    ∃ R1 R2 R3 : ℕ,
      R1.Prime ∧ R2.Prime ∧ R3.Prime ∧ 3<R1 ∧ 3<R2 ∧ 3<R3 ∧
      R1<R2 ∧ R2<R3 ∧ A<R1 ∧ A*R1^4<R2 ∧ A*R1^4*R2^3<R3 ∧
      Squarefree A ∧ A.Coprime A.totient ∧
      Nat.Coprime R1 A ∧ Nat.Coprime R2 A ∧ Nat.Coprime R3 A ∧
      RowHyp m 0 R1 p ∧ RowHyp m 1 R2 p ∧ RowHyp m 2 R3 p ∧
      (∀ a b : ℕ, a≤3 → b≤3 → a+b≠0 → ¬R2^a*R3^b≡1 [MOD R1]) ∧
      (∀ a b : ℕ, a≤4 → b≤3 → a+b≠0 → ¬R1^a*R3^b≡1 [MOD R2]) := by
  classical
  let S := Finset.univ.image p
  let A := ∏ i,p i
  have hA : (∏ v∈S,v)=A := Finset.prod_image hinj.injOn
  have hpS : ∀ v∈S,v.Prime := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact hp i
  have hSnd : ∀ v∈S,∀ w∈S,v≠w → ¬v∣w-1 := by
    intro v hv w hw e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact hn i j (fun h=>e (congrArg p h))
  have hsq : Squarefree A := hA ▸ (prime_finset_products S hpS).1
  have hcop : A.Coprime A.totient := hA ▸ actor_product_coprime hpS hSnd
  have hApos : 0<A := Finset.prod_pos (fun i _ => (hp i).pos)
  have hAbi : 5<A := (hgt 0).trans_le (Nat.le_of_dvd hApos (Finset.dvd_prod_of_mem p (Finset.mem_univ 0)))
  choose v hv using residue_exists p hp hgt a b c p0 p1 p2 m
  let res : Fin 3→ℕ→ℕ := fun r q=>v r (Function.invFun p q)
  have hleft := Function.leftInverse_invFun hinj
  have res_spec (r i : Fin 3) : res r (p i)=v r i := by simp [res,hleft i]
  have hres : ∀ r,∀ q∈S, ¬q∣res r q := by
    intro r q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    rw [res_spec]
    exact (hv r i).1
  obtain ⟨R1,R2,R3,g,t,hR1,hR2,hR3,h1,h2,h3,hmod,_,_,_,_,_,hc1,hc2⟩ :=
    exists_f5_auxiliary_primes S (res 0) (res 1) (res 2) hpS
      (hres 0) (hres 1) (hres 2)
  rw [hA] at h1 h2 h3
  have h12 : R1<R2 := (Nat.le_self_pow (by decide : 4≠0) R1).trans_lt
    ((Nat.le_mul_of_pos_left _ hApos).trans_lt h2)
  have hAR1 : 0<A*R1^4 := Nat.mul_pos hApos (pow_pos hR1.pos _)
  have h23 : R2<R3 := (Nat.le_self_pow (by decide : 4≠0) R2).trans_lt
    ((Nat.le_mul_of_pos_left _ hAR1).trans_lt h3)
  have h3' : A*R1^4*R2^3<R3 := (Nat.mul_le_mul_left (A*R1^4)
    (Nat.pow_le_pow_right hR2.one_lt.le (by decide : 3≤4))).trans_lt h3
  have hcA1 : R1.Coprime A := hR1.coprime_iff_not_dvd.mpr (fun hd=>(Nat.le_of_dvd hApos hd).not_gt h1)
  have hcA2 : R2.Coprime A := hR2.coprime_iff_not_dvd.mpr (fun hd=>(Nat.le_of_dvd hApos hd).not_gt (h1.trans h12))
  have hcA3 : R3.Coprime A := hR3.coprime_iff_not_dvd.mpr (fun hd=>(Nat.le_of_dvd hApos hd).not_gt (h1.trans (h12.trans h23)))
  have hrow1 : RowHyp m 0 R1 p := by
    intro i
    have e := (hmod (p i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).1
    rw [res_spec] at e
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
    rw [eq]; exact (hv 0 i).2
  have hrow2 : RowHyp m 1 R2 p := by
    intro i
    have e := (hmod (p i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).2.1
    rw [res_spec] at e
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
    rw [eq]; exact (hv 1 i).2
  have hrow3 : RowHyp m 2 R3 p := by
    intro i
    have e := (hmod (p i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).2.2
    rw [res_spec] at e
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
    rw [eq]; exact (hv 2 i).2
  refine ⟨R1,R2,R3,hR1,hR2,hR3,by omega,by omega,by omega,h12,h23,h1,h2,h3',hsq,hcop,
    hcA1,hcA2,hcA3,hrow1,hrow2,hrow3,?_,?_⟩
  · intro a b ha hb hne
    exact hc1 a b (by omega) (by omega) hne
  · intro a b ha hb hne
    exact hc2 a b ha (by omega) hne

include hp hgt hinj hn p0 p1 p2 in
theorem r23_exists :
    ∃ n : ℕ, 0<n ∧ Odd n ∧ gnu n=(if m=.odd then 1039 else 1030)+16*a+16*b+34*c := by
  obtain ⟨R1,R2,R3,hR1,hR2,hR3,hR1gt,hR2gt,hR3gt,h12,h23,h1,h2,h3,hs,hcop,hcA1,hcA2,hcA3,
    hr1,hr2,hr3,hc1,hc2⟩ := exists_kernel_primes p hp hgt hinj hn a b c p0 p1 p2 m
  let A := ∏ i,p i
  have hApos : 0<A := Finset.prod_pos (fun i _ => (hp i).pos)
  letI : NeZero A := ⟨hApos.ne'⟩
  letI : Fact R1.Prime := ⟨hR1⟩
  letI : Fact R2.Prime := ⟨hR2⟩
  letI : Fact R3.Prime := ⟨hR3⟩
  letI : Fact (3<R1) := ⟨hR1gt⟩
  letI : Fact (3<R2) := ⟨hR2gt⟩
  letI : Fact (3<R3) := ⟨hR3gt⟩
  have hc : ∀ r,Nat.Coprime (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) A := by
    intro r; fin_cases r
    · exact hcA1
    · exact hcA2
    · exact hcA3
  have hr : ∀ r,RowHyp m r (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) p := by
    intro r; fin_cases r
    · exact hr1
    · exact hr2
    · exact hr3
  have hAodd : Odd A := Kourovka.A8.F5KernelChoice.odd_prod Finset.univ p
    (fun i _ => (hp i).odd_of_ne_two (by have := hgt i; omega))
  have ho1 := hR1.odd_of_ne_two (by omega)
  have ho2 := hR2.odd_of_ne_two (by omega)
  have ho3 := hR3.odd_of_ne_two (by omega)
  refine ⟨A*R1^4*R2^3*R3^3,by positivity,((hAodd.mul ho1.pow).mul ho2.pow).mul ho3.pow,?_⟩
  exact gnu_r23_exact hp hinj rfl hc m hr h12 h23 h1 h2 h3 hs hcop hc1 hc2 a b c p0 p1 p2

#print axioms order_two_gt_four_17
#print axioms residue_of_order_general
#print axioms exists_kernel_primes
#print axioms r23_exists
end Kourovka1599.R23KernelChoice
