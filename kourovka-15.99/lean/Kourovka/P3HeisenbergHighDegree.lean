import Kourovka.HeisenbergPlane
import Kourovka.A5.HighDegreeExclusion
import Kourovka.CoprimeOrderBound

/-! An actual p³ Heisenberg kernel admits no prime-order actor of
multiplicative degree at least 3. A nontrivial coprime actor acts freely on
the nonzero vectors in its two-dimensional quotient plane. -/
noncomputable section
namespace Kourovka1599.P3HeisenbergHighDegree
open P3Group HeisenbergPlane Subgroup
open Kourovka1599.A5.HighDegreeExclusion
variable {p x : ℕ} [Fact p.Prime] [Fact x.Prime] [Fact (3<p)]

theorem high_no_order (hxp : x≠p) (hdeg : 3≤orderOf (p : ZMod x))
    (σ : MulAut (HeisenbergGroup p)) : orderOf σ≠x := by
  intro hord
  have hx : x.Prime := Fact.out
  have hp : p.Prime := Fact.out
  have hn (j : ℕ) (hj : 0<j) (hj' : j<orderOf (p : ZMod x)) : ¬x∣p^j-1 := by
    intro h
    exact (Nat.not_le_of_lt hj') (Nat.le_of_dvd hj ((dvd_pow_sub_one_iff j).mp h))
  have hx1 : ¬x∣p-1 := by simpa using hn 1 (by decide) (by omega)
  have hxmul : ¬x∣p*(p-1) := by
    intro h
    rcases hx.dvd_mul.mp h with h|h
    · exact hxp ((Nat.prime_dvd_prime_iff_eq hx hp).mp h)
    · exact hx1 h
  let Q := zpowers σ
  have hQ : Nat.card Q=x := (Nat.card_zpowers σ).trans hord
  letI : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; exact hx.ne_zero)
  have hPg : IsPGroup x Q := IsPGroup.of_card (n:=1) (by rwa [pow_one])
  letI : MulAction Q (Plane p) := MulAction.compHom (Plane p) ((pi p).comp Q.subtype)
  let F := MulAction.fixedPoints Q (Plane p)
  have hfixed (v : F) : v.1=0 := by
    have hv := v.2 ⟨σ,mem_zpowers σ⟩
    change pi p σ v.1=v.1 at hv
    exact fixed_eq_zero_of_orderOf_mulAut p hx hxmul σ hord v.1 hv
  letI : Unique F :=
    ⟨⟨⟨0,fun q => by change pi p q.1 0=0; simp⟩⟩,fun v => Subtype.ext (hfixed v)⟩
  have hcard : Nat.card (Plane p)=p^2 := by
    rw [Nat.card_prod,Nat.card_zmod,pow_two]
  have hmod := hPg.card_modEq_card_fixedPoints (Plane p)
  rw [hcard,show Nat.card (MulAction.fixedPoints Q (Plane p))=1 from Nat.card_unique] at hmod
  have hd : x∣p^2-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp hmod.symm
  exact hn 2 (by decide) (by omega) hd

#print axioms high_no_order
end Kourovka1599.P3HeisenbergHighDegree
