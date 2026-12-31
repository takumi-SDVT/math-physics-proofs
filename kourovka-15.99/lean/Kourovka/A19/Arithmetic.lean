import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement

namespace Kourovka.A19
variable {p q d : ℕ}

theorem divides (hq : q.Prime) (ho : orderOf (q : ZMod p) = d) :
    p ∣ q^d - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq.pos),
      Nat.cast_one,Nat.cast_pow,← ho,pow_orderOf_eq_one,sub_self]

theorem matrixBound [hq : Fact q.Prime] (hp : p.Prime) (hd : 0 < d)
    (ho : orderOf (q : ZMod p) = d) (hs : ¬ p^2 ∣ q^d - 1) :
    ¬ p^2 ∣ Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod q)) := by
  have : NeZero d := ⟨hd.ne'⟩
  let f (i : Fin d) := q^d - q^i.val
  have hc : p.Coprime (∏ i ∈ Finset.univ.erase (0 : Fin d), f i) := by
    apply Nat.Coprime.prod_right
    intro i hi
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
    unfold f at hz
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq.out.pos i.isLt.le),
        Nat.cast_pow,Nat.cast_pow,sub_eq_zero] at hz
    have he : (q : ZMod p)^i.val = 1 := hz.symm.trans (by rw [← ho,pow_orderOf_eq_one])
    have hi' : 0 < i.val := Nat.pos_of_ne_zero fun he =>
      (Finset.mem_erase.mp hi).1 (Fin.ext he)
    exact (Nat.not_le_of_lt i.isLt) (Nat.le_of_dvd hi' (ho.symm.dvd.trans (orderOf_dvd_of_pow_eq_one he)))
  rw [Matrix.card_GL_field,ZMod.card]
  change ¬ p^2 ∣ ∏ i, f i
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ 0)]
  intro h
  exact hs (by simpa [f] using (hc.pow_left 2).dvd_of_dvd_mul_right h)
end Kourovka.A19
