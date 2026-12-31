import Kourovka.A8.F5PrimeChoice

/-! Feed the actual actor graph to the proved enhanced CRT prime
constructor, then apply the exact gnu theorem. -/
noncomputable section
namespace Kourovka.A8.F5KernelChoice
open Kourovka1599 RowShapes F5GnuFormula F5PrimeChoice
open scoped BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

variable (p : Fin 6→ℕ) (hp : ∀ i,(p i).Prime) (hgt : ∀ i,19<p i)
variable (hinj : Function.Injective p) (hn : ∀ i j,i≠j → ¬p i∣p j-1)
variable (a1 a2 a3 a4 a5 : ℕ)
variable (p1 : p 0=4*a1+1) (p2 : p 1=6*a2+1) (p3 : p 2=12*a3+1)
variable (p4 : p 3=12*a4+1) (p5 : p 4=4*a5+1) (p6 : 3∣p 5-1)

include p1 p2 p3 p4 p5 p6 in
theorem row_entry_dvd (r : F5Row) (i : Fin 6) (hd : r.entry i≤4) :
    r.entry i∣p i-1 := by
  cases r <;> fin_cases i
  all_goals norm_num [F5Row.entry,F5Row.table,F5OrbitPolynomial.row1,F5OrbitPolynomial.row2,F5OrbitPolynomial.row3] at hd
  all_goals norm_num [F5Row.entry,F5Row.table,F5OrbitPolynomial.row1,F5OrbitPolynomial.row2,F5OrbitPolynomial.row3]
  all_goals first | exact p6 | omega

include hp hgt p1 p2 p3 p4 p5 p6 in
theorem residue_exists (r : F5Row) (i : Fin 6) :
    ∃ v : ℕ, ¬p i∣v ∧
      (if r.entry i≤4 then orderOf (v : ZMod (p i))=r.entry i else 4<orderOf (v : ZMod (p i))) := by
  letI : Fact (p i).Prime := ⟨hp i⟩
  by_cases hd : r.entry i≤4
  · obtain ⟨v,hv,hord⟩ := residue_of_order (p i) (r.entry i) (hgt i) (by have := r.two_le_entry i; omega)
      (row_entry_dvd p a1 a2 a3 a4 a5 p1 p2 p3 p4 p5 p6 r i hd)
    exact ⟨v,hv,by rw [if_pos hd]; exact hord⟩
  · exact ⟨2,fun h=>by have := Nat.le_of_dvd (by decide : 0<2) h; have := hgt i; omega,
      by rw [if_neg hd]; exact order_two_gt_four (p i) (hgt i)⟩

include hp hgt hinj hn p1 p2 p3 p4 p5 p6 in
theorem exists_kernel_primes :
    let A := ∏ i,p i
    ∃ R1 R2 R3 : ℕ,
      R1.Prime ∧ R2.Prime ∧ R3.Prime ∧ 3<R1 ∧ 3<R2 ∧ 3<R3 ∧
      R1<R2 ∧ R2<R3 ∧ A<R1 ∧ A*R1^4<R2 ∧ A*R1^4*R2^4<R3 ∧
      Squarefree A ∧ A.Coprime A.totient ∧
      Nat.Coprime R1 A ∧ Nat.Coprime R2 A ∧ Nat.Coprime R3 A ∧
      RowOrderHyp .row1 R1 p ∧ RowOrderHyp .row2 R2 p ∧ RowOrderHyp .row3 R3 p ∧
      (∀ a b : ℕ, a≤4 → b≤4 → a+b≠0 → ¬R2^a*R3^b≡1 [MOD R1]) ∧
      (∀ a b : ℕ, a≤4 → b≤4 → a+b≠0 → ¬R1^a*R3^b≡1 [MOD R2]) := by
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
    exact hn i j (fun h=> e (congrArg p h))
  have hsq : Squarefree A := hA ▸ (prime_finset_products S hpS).1
  have hcop : A.Coprime A.totient := hA ▸ actor_product_coprime hpS hSnd
  have hApos : 0<A := Finset.prod_pos (fun i _ => (hp i).pos)
  have hAbi : 19<A := (hgt 0).trans_le (Nat.le_of_dvd hApos (Finset.dvd_prod_of_mem p (Finset.mem_univ 0)))
  choose v hv using residue_exists p hp hgt a1 a2 a3 a4 a5 p1 p2 p3 p4 p5 p6
  let res : F5Row→ℕ→ℕ := fun r q => v r (Function.invFun p q)
  have hleft := Function.leftInverse_invFun hinj
  have res_spec (r : F5Row) (i : Fin 6) :
      res r (p i)=v r i := by simp [res,hleft i]
  have hres : ∀ r,∀ q∈S, ¬q∣res r q := by
    intro r q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    rw [res_spec]
    exact (hv r i).1
  obtain ⟨R1,R2,R3,g,t,hR1,hR2,hR3,h1,h2,h3,hmod,_,_,_,_,_,hc1,hc2⟩ :=
    exists_f5_auxiliary_primes S (res .row1) (res .row2) (res .row3) hpS
      (hres .row1) (hres .row2) (hres .row3)
  rw [hA] at h1 h2 h3
  have h12 : R1<R2 := (Nat.le_self_pow (by decide : 4≠0) R1).trans_lt
    ((Nat.le_mul_of_pos_left _ hApos).trans_lt h2)
  have hAR1 : 0<A*R1^4 := Nat.mul_pos hApos (pow_pos hR1.pos _)
  have h23 : R2<R3 := (Nat.le_self_pow (by decide : 4≠0) R2).trans_lt
    ((Nat.le_mul_of_pos_left _ hAR1).trans_lt h3)
  have hcA1 : R1.Coprime A := hR1.coprime_iff_not_dvd.mpr (fun hd=> (Nat.le_of_dvd hApos hd).not_gt h1)
  have hcA2 : R2.Coprime A := hR2.coprime_iff_not_dvd.mpr (fun hd=> (Nat.le_of_dvd hApos hd).not_gt (h1.trans h12))
  have hcA3 : R3.Coprime A := hR3.coprime_iff_not_dvd.mpr (fun hd=> (Nat.le_of_dvd hApos hd).not_gt (h1.trans (h12.trans h23)))
  have hrow1 : RowOrderHyp .row1 R1 p := by
    intro i
    have e := (hmod (p i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).1
    rw [res_spec] at e
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
    rw [eq]
    exact (hv .row1 i).2
  have hrow2 : RowOrderHyp .row2 R2 p := by
    intro i
    have e := (hmod (p i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).2.1
    rw [res_spec] at e
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
    rw [eq]
    exact (hv .row2 i).2
  have hrow3 : RowOrderHyp .row3 R3 p := by
    intro i
    have e := (hmod (p i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).2.2
    rw [res_spec] at e
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
    rw [eq]
    exact (hv .row3 i).2
  exact ⟨R1,R2,R3,hR1,hR2,hR3,by omega,by omega,by omega,h12,h23,h1,h2,h3,hsq,hcop,
    hcA1,hcA2,hcA3,hrow1,hrow2,hrow3,hc1,hc2⟩

theorem odd_prod {ι : Type*} (S : Finset ι) (f : ι→ℕ)
    (h : ∀ i∈S, Odd (f i)) : Odd (∏ i∈S,f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem f5_statement : F5Statement := by
  intro a1 a2 a3 a4 a5 h
  obtain ⟨p,hp,hgt,hinj,hn,p1,p2,p3,p4,p5,p6⟩ := actor_vector a1 a2 a3 a4 a5 h
  obtain ⟨R1,R2,R3,hR1,hR2,hR3,hR1gt,hR2gt,hR3gt,h12,h23,h1,h2,h3,hs,hcop,hcA1,hcA2,hcA3,
    hr1,hr2,hr3,hc1,hc2⟩ := exists_kernel_primes p hp hgt hinj hn a1 a2 a3 a4 a5 p1 p2 p3 p4 p5 p6
  let A := ∏ i,p i
  let R : F5Row→ℕ := fun r => match r with
    | .row1 => R1
    | .row2 => R2
    | .row3 => R3
  have hApos : 0<A := Finset.prod_pos (fun i _ => (hp i).pos)
  letI : NeZero A := ⟨hApos.ne'⟩
  letI : ∀ r, Fact (R r).Prime := fun r => match r with
    | .row1 => ⟨hR1⟩
    | .row2 => ⟨hR2⟩
    | .row3 => ⟨hR3⟩
  letI : ∀ r, Fact (3<R r) := fun r => match r with
    | .row1 => ⟨hR1gt⟩
    | .row2 => ⟨hR2gt⟩
    | .row3 => ⟨hR3gt⟩
  have hc : ∀ r, Nat.Coprime (R r) A := fun r => match r with
    | .row1 => hcA1
    | .row2 => hcA2
    | .row3 => hcA3
  have hr : ∀ r, RowOrderHyp r (R r) p := fun r => match r with
    | .row1 => hr1
    | .row2 => hr2
    | .row3 => hr3
  have ha1 : 0<a1 := by have := hgt 0; omega
  have hAodd : Odd A := odd_prod Finset.univ p (fun i _ => (hp i).odd_of_ne_two (by have := hgt i; omega))
  have ho1 := hR1.odd_of_ne_two (by omega)
  have ho2 := hR2.odd_of_ne_two (by omega)
  have ho3 := hR3.odd_of_ne_two (by omega)
  refine ⟨A*R1^4*R2^4*R3^4,by positivity,((hAodd.mul ho1.pow).mul ho2.pow).mul ho3.pow,?_⟩
  exact gnu_f5_exact R h12 h23 hp hinj rfl hc hr h1 h2 h3 hs hcop hc1 hc2
    a1 a2 a3 a4 a5 ha1 p1 p2 p3 p4 p5

#print axioms f5_statement
#print axioms row_entry_dvd
#print axioms exists_kernel_primes
end Kourovka.A8.F5KernelChoice
