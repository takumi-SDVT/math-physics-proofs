import Kourovka.A8.F5GnuFormula
import Kourovka.F5AuxiliaryCRT

/-! Actual construction of the six actor primes and prescribed kernel
residues, compatible with the strengthened Sylow conditions. -/
noncomputable section
namespace Kourovka.A8.F5PrimeChoice
open Kourovka1599 RowShapes F5GnuFormula
open scoped BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem exists_large_aux_actor (p : Fin 5 → ℕ) (hp : ∀ i,(p i).Prime)
    (hgt : ∀ i,19<p i) :
    ∃ u, u.Prime ∧ (∀ i,19<p i ∧ p i<u) ∧ 3∣u-1 ∧ ∀ i, ¬p i∣u-1 ∧ ¬u∣p i-1 := by
  classical
  let S := insert 3 (Finset.univ.image p)
  let r : ℕ→ℕ := fun v => if v=3 then 1 else 2
  have hS : ∀ v∈S, v.Prime := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · decide
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact hp i
  have hr : ∀ v∈S, ¬v∣r v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · decide
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      have hn : p i≠3 := by have := hgt i; omega
      simp [r,hn]
      intro hd
      have := Nat.le_of_dvd (by decide : 0<2) hd
      have := hgt i
      omega
  obtain ⟨z,hz,hres⟩ := exists_f5_actor_residue S r hS hr
  have hpos : 0 < ∏ v∈S,v := Finset.prod_pos (fun v hv => (hS v hv).pos)
  let B := (∑ i,p i)+19
  obtain ⟨u,huB,hu,huz⟩ := Nat.forall_exists_prime_gt_and_modEq B hpos.ne' hz
  have hu_large : ∀ i, p i<u := by
    intro i
    have hi : p i ≤ ∑ j,p j := Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i)
    dsimp [B] at huB
    omega
  have hu19 : 19<u := by dsimp [B] at huB; omega
  have hu3 : u ≡ 1 [MOD 3] := by
    have hmem : 3∈S := Finset.mem_insert_self _ _
    have hh := (huz.of_dvd (Finset.dvd_prod_of_mem (fun v=>v) hmem)).trans (hres 3 hmem)
    simpa [r] using hh
  refine ⟨u,hu,fun i=>⟨hgt i,hu_large i⟩,Nat.modEq_zero_iff_dvd.mp
    (hu3.sub (by omega) (by decide) (Nat.ModEq.refl 1)),?_⟩
  intro i
  have hmem : p i∈S := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hne : p i≠3 := by have := hgt i; omega
  have hmod : u ≡ 2 [MOD p i] := by
    have hh := (huz.of_dvd (Finset.dvd_prod_of_mem (fun v=>v) hmem)).trans (hres (p i) hmem)
    simpa [r,hne] using hh
  refine ⟨?_,?_⟩
  · intro hd
    have e := (hmod.sub (by omega) (by decide) (Nat.ModEq.refl 1)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    change 1 % p i = 0 % p i at e
    rw [Nat.mod_eq_of_lt (by have := hgt i; omega),Nat.zero_mod] at e
    omega
  · intro hd
    have hpos : 0<p i-1 := by have := hgt i; omega
    exact (Nat.le_of_dvd hpos hd).not_gt (by have := hu_large i; omega)

theorem prime_finset_products (S : Finset ℕ) (hp : ∀ v∈S,v.Prime) :
    Squarefree (∏ v∈S,v) ∧ (∏ v∈S,v).totient=∏ v∈S,(v-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    have hprime := hp v (Finset.mem_insert_self _ _)
    have hp' := fun w hw => hp w (Finset.mem_insert_of_mem hw)
    have hcop : Nat.Coprime v (∏ w∈S,w) := Nat.Coprime.prod_right (fun w hw =>
      (Nat.coprime_primes hprime (hp' w hw)).mpr (fun e=>hv (e ▸ hw)))
    obtain ⟨hsq,htot⟩ := ih hp'
    rw [Finset.prod_insert hv,Finset.prod_insert hv,Nat.totient_mul hcop,Nat.totient_prime hprime,htot]
    exact ⟨(Nat.squarefree_mul hcop).mpr ⟨hprime.prime.squarefree,hsq⟩,rfl⟩

theorem actor_product_coprime {S : Finset ℕ} (hp : ∀ v∈S,v.Prime)
    (hn : ∀ v∈S,∀ w∈S, v≠w → ¬v∣w-1) :
    (∏ v∈S,v).Coprime (∏ v∈S,v).totient := by
  rw [(prime_finset_products S hp).2]
  apply Nat.Coprime.prod_left
  intro v hv
  apply Nat.Coprime.prod_right
  intro w hw
  apply (hp v hv).coprime_iff_not_dvd.mpr
  by_cases he : v=w
  · subst w
    intro hd
    have hv1 := (hp v hv).one_lt
    have h := Nat.le_of_dvd (by omega : 0<v-1) hd
    omega
  · exact hn v hv w hw he

theorem order_two_gt_four (q : ℕ) [Fact q.Prime] (hq : 19<q) :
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

theorem residue_of_order (q d : ℕ) [Fact q.Prime] (hq : 19<q) (hd : 0<d)
    (hdiv : d∣q-1) : ∃ v : ℕ, ¬q∣v ∧ orderOf (v : ZMod q)=d := by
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

#print axioms exists_large_aux_actor
#print axioms actor_product_coprime
#print axioms order_two_gt_four
#print axioms residue_of_order
end Kourovka.A8.F5PrimeChoice
