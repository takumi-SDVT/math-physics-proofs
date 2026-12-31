import Kourovka.Analytic.APDensityCRT
import Mathlib.Data.Nat.Squarefree

/-! Finite CRT factorization of additive-character sums and exact norm
of a primitive character summed over units of a squarefree modulus. -/
namespace Kourovka.Analytic.FiniteFourier
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]

def leftEmbed (h : m.Coprime n) : ZMod m →+ ZMod (m*n) where
  toFun x := (ZMod.chineseRemainder h).symm (x,0)
  map_zero' := by simp
  map_add' x y := by
    rw [← map_add]; congr 1; simp

def rightEmbed (h : m.Coprime n) : ZMod n →+ ZMod (m*n) where
  toFun y := (ZMod.chineseRemainder h).symm (0,y)
  map_zero' := by simp
  map_add' x y := by
    rw [← map_add]; congr 1; simp

theorem leftEmbed_injective (h : m.Coprime n) :
    Function.Injective (leftEmbed h) := by
  intro a b hab
  have hh := (ZMod.chineseRemainder h).symm.injective hab
  exact congrArg Prod.fst hh

theorem rightEmbed_injective (h : m.Coprime n) :
    Function.Injective (rightEmbed h) := by
  intro a b hab
  have hh := (ZMod.chineseRemainder h).symm.injective hab
  exact congrArg Prod.snd hh

theorem char_sum_crt (h : m.Coprime n) (ψ : AddChar (ZMod (m*n)) ℂ)
    (S : Finset (ZMod m)) (T : Finset (ZMod n)) :
    (∑ r ∈ joinedAllowed h (fun _ : Unit => S) (fun _ : Unit => T) (), ψ r) =
      (∑ x ∈ S, ψ (leftEmbed h x)) * (∑ y ∈ T, ψ (rightEmbed h y)) := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product S T (fun x => ψ (leftEmbed h x.1) * ψ (rightEmbed h x.2))]
  let e := ZMod.chineseRemainder h
  apply Finset.sum_bij (fun r _ => e r)
  · intro r hr
    exact Finset.mem_product.mpr ((mem_joinedAllowed h _ _ () _).mp hr)
  · intro r hr s hs hrs
    exact e.injective hrs
  · intro b hb
    refine ⟨e.symm b, (mem_joinedAllowed h _ _ () _).mpr ?_, e.apply_symm_apply b⟩
    simpa [fstCRT,sndCRT,e] using Finset.mem_product.mp hb
  · intro r hr
    change ψ r = ψ (leftEmbed h (e r).1) * ψ (rightEmbed h (e r).2)
    rw [← AddChar.map_add_eq_mul]
    congr 1
    change r = e.symm ((e r).1,0)+e.symm (0,(e r).2)
    rw [← map_add]
    simp

noncomputable def unitSet (q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical
  exact Finset.univ.filter IsUnit

theorem unitSet_crt (h : m.Coprime n) :
    unitSet (m*n) = joinedAllowed h (fun _ : Unit => unitSet m)
      (fun _ : Unit => unitSet n) () := by
  classical
  ext x
  rw [mem_joinedAllowed]
  simpa [unitSet] using isUnit_crt_iff h x

theorem unit_sum_crt (h : m.Coprime n) (ψ : AddChar (ZMod (m*n)) ℂ) :
    (∑ r ∈ unitSet (m*n), ψ r) =
      (∑ x ∈ unitSet m, ψ (leftEmbed h x)) *
      (∑ y ∈ unitSet n, ψ (rightEmbed h y)) := by
  rw [unitSet_crt h]
  exact char_sum_crt h ψ _ _

theorem prime_unit_sum {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)
    (hinj : Function.Injective ψ) :
    (∑ r ∈ unitSet p, ψ r) = -1 := by
  classical
  have hne : ψ ≠ 1 := by
    intro h
    have h10 : ψ 1 = ψ 0 := by rw [h]; simp
    exact one_ne_zero (hinj h10)
  have hsum := AddChar.sum_eq_zero_of_ne_one hne
  have hset : unitSet p = (Finset.univ : Finset (ZMod p)).erase 0 := by
    ext r
    simp [unitSet,isUnit_iff_ne_zero]
  rw [hset]
  have h := Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) ψ (a:=0) (Finset.mem_univ _)
  rw [ψ.map_zero_eq_one,hsum] at h
  linear_combination h

theorem squarefree_unit_sum_norm (q : ℕ) :
    ∀ [NeZero q], Squarefree q → ∀ ψ : AddChar (ZMod q) ℂ,
      Function.Injective ψ → ‖∑ r ∈ unitSet q, ψ r‖ = 1 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro inst hsq ψ hinj
    by_cases h1 : q = 1
    · subst q
      have hu : unitSet 1 = {0} := by
        ext x
        have hx : x=0 := Subsingleton.elim _ _
        have h10 : (1:ZMod 1) = 0 := Subsingleton.elim _ _
        subst x
        have hzero : IsUnit (0:ZMod 1) := h10 ▸ isUnit_one
        simp only [unitSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun _ => trivial,fun _ => hzero⟩
      rw [hu,Finset.sum_singleton,ψ.map_zero_eq_one,norm_one]
    · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨d,rfl⟩ := hpd
      have hd : 0<d := by
        have hq : 0<p*d := NeZero.pos _
        exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hq.ne')
      letI : Fact p.Prime := ⟨hp⟩
      letI : NeZero d := ⟨hd.ne'⟩
      have hcop := Nat.coprime_of_squarefree_mul hsq
      rw [unit_sum_crt hcop,norm_mul]
      have hleft := prime_unit_sum (ψ.compAddMonoidHom (leftEmbed hcop))
        (hinj.comp (leftEmbed_injective hcop))
      have hright := ih d (by nlinarith [hp.two_le])
        (Squarefree.of_mul_right hsq) (ψ.compAddMonoidHom (rightEmbed hcop))
        (hinj.comp (rightEmbed_injective hcop))
      change (∑ x ∈ unitSet p, ψ (leftEmbed hcop x)) = -1 at hleft
      change ‖∑ y ∈ unitSet d, ψ (rightEmbed hcop y)‖=1 at hright
      rw [hleft,hright,norm_neg,norm_one,mul_one]

#print axioms char_sum_crt
#print axioms prime_unit_sum
#print axioms squarefree_unit_sum_norm
end Kourovka.Analytic.FiniteFourier
