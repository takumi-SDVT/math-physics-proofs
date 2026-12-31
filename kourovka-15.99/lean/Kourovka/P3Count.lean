import Kourovka.GnuCount
import P3Group.Classification

/-!
Duet. L5: for every prime `p`, `gnu (p ^ 3) = 5`, in the sense of `Statement.lean`
(isomorphism classes of group tables on `Fin (p ^ 3)`). Uses the vendored classification of
groups of order p³ (Li Xiang, Apache 2.0, see vendor/p3group) for existence, and proves the
five models pairwise non-isomorphic and of order p³.
-/

namespace Kourovka1599.P3

open P3Group P3Group.HeisenbergGroup P3Group.SemidirectP2P Monoid

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

/-- Commutativity transfers along an isomorphism. -/
theorem comm_iff_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (∀ a b : G, a * b = b * a) ↔ (∀ a b : H, a * b = b * a) := by
  constructor
  · intro h a b
    apply e.symm.injective
    simp [map_mul, h]
  · intro h a b
    apply e.injective
    simp [map_mul, h]

abbrev M1 := Multiplicative (CyclicP3 p)
abbrev M2 := Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)
abbrev M3 := Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p)

/-- The five models for odd `p`. -/
noncomputable def oddModels : Fin 5 → GModel :=
  ![⟨M1 p⟩, ⟨M2 p⟩, ⟨M3 p⟩, ⟨HeisenbergGroup p⟩, ⟨SemidirectP2P p⟩]

/-- The five models for `p = 2`. -/
noncomputable def twoModels : Fin 5 → GModel :=
  ![⟨M1 2⟩, ⟨M2 2⟩, ⟨M3 2⟩, ⟨DihedralGroup 4⟩, ⟨QuaternionGroup 2⟩]

theorem exp_M1 : exponent (M1 p) = p ^ 3 := by
  rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card]
  simp [CyclicP3]

theorem card_oddModels (i : Fin 5) : Nat.card (oddModels p i) = p ^ 3 := by
  fin_cases i
  · exact card_cyclicP3 p
  · exact card_abelianP2P p
  · exact card_elementaryP3 p
  · exact card_heisenberg p
  · exact card_semidirectP2P p

theorem card_twoModels (i : Fin 5) : Nat.card (twoModels i) = 2 ^ 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  fin_cases i
  · exact card_cyclicP3 2
  · exact card_abelianP2P 2
  · exact card_elementaryP3 2
  · exact card_dihedral4
  · exact card_quaternion8

theorem odd_comm_iff (i : Fin 5) :
    (∀ a b : oddModels p i, a * b = b * a) ↔ i.val < 3 := by
  fin_cases i
  · exact iff_of_true (fun a b => @mul_comm (M1 p) _ a b) (by decide)
  · exact iff_of_true (fun a b => @mul_comm (M2 p) _ a b) (by decide)
  · exact iff_of_true (fun a b => @mul_comm (M3 p) _ a b) (by decide)
  · exact iff_of_false (heisenberg_nonabelian p) (by decide)
  · exact iff_of_false (semidirectP2P_nonabelian p) (by decide)

theorem odd_exp (hodd : p ≠ 2) (i : Fin 5) :
    exponent (oddModels p i) = ![p ^ 3, p ^ 2, p, p, p ^ 2] i := by
  fin_cases i
  · exact exp_M1 p
  · exact abelianP2P_exponent p
  · exact elementaryP3_exponent p
  · exact heisenberg_exponent p hodd
  · exact semidirectP2P_exponent p

theorem pow_facts : p ≠ p ^ 2 ∧ p ≠ p ^ 3 ∧ p ^ 2 ≠ p ^ 3 := by
  have h1 := hp.out.one_lt
  refine ⟨?_, ?_, ?_⟩
  · intro h; nlinarith
  · intro h; nlinarith [pow_pos (by omega : 0 < p) 2]
  · intro h
    have : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right h1 (by norm_num)
    omega

theorem odd_distinct (hodd : p ≠ 2) (i j : Fin 5)
    (h : Nonempty (oddModels p i ≃* oddModels p j)) : i = j := by
  obtain ⟨e⟩ := h
  have hc := (odd_comm_iff p i).symm.trans ((comm_iff_of_mulEquiv e).trans (odd_comm_iff p j))
  have he := (odd_exp p hodd i).symm.trans ((exponent_eq_of_mulEquiv e).trans (odd_exp p hodd j))
  obtain ⟨f1, f2, f3⟩ := pow_facts p
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem two_comm_iff (i : Fin 5) :
    (∀ a b : twoModels i, a * b = b * a) ↔ i.val < 3 := by
  fin_cases i
  · exact iff_of_true (fun a b => @mul_comm (M1 2) _ a b) (by decide)
  · exact iff_of_true (fun a b => @mul_comm (M2 2) _ a b) (by decide)
  · exact iff_of_true (fun a b => @mul_comm (M3 2) _ a b) (by decide)
  · exact iff_of_false dihedral4_nonabelian (by decide)
  · exact iff_of_false quaternion8_nonabelian (by decide)

theorem two_exp_abelian (i : Fin 5) (hi : i.val < 3) :
    exponent (twoModels i) = ![8, 4, 2, 0, 0] i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  fin_cases i
  · exact exp_M1 2
  · exact abelianP2P_exponent 2
  · exact elementaryP3_exponent 2
  all_goals simp at hi

theorem two_distinct (i j : Fin 5)
    (h : Nonempty (twoModels i ≃* twoModels j)) : i = j := by
  obtain ⟨e⟩ := h
  have hc := (two_comm_iff i).symm.trans ((comm_iff_of_mulEquiv e).trans (two_comm_iff j))
  have hex := exponent_eq_of_mulEquiv e
  have key : i.val < 3 → j.val < 3 → (![8, 4, 2, 0, 0] : Fin 5 → ℕ) i = ![8, 4, 2, 0, 0] j :=
    fun hi hj => (two_exp_abelian i hi).symm.trans (hex.trans (two_exp_abelian j hj))
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (simp at hc; done)
    | (simp at key; done)
    | exact (dihedral4_not_iso_quaternion8.false e).elim
    | exact (dihedral4_not_iso_quaternion8.false e.symm).elim

/-- Every group of order p³ (p odd) is isomorphic to one of the five odd models. -/
theorem exists_model_odd (h2 : p ≠ 2) (G : Type) [Group G] (hG : Nat.card G = p ^ 3) :
    ∃ i, Nonempty (G ≃* oddModels p i) := by
  have hpos : 0 < Nat.card G := by rw [hG]; exact pow_pos hp.out.pos 3
  haveI : Finite G := Nat.finite_of_card_ne_zero hpos.ne'
  letI : Fintype G := Fintype.ofFinite G
  rcases classification p G hG with h | h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact absurd h h2
  · exact absurd h h2

/-- Every group of order 8 is isomorphic to one of the five models for `p = 2`. -/
theorem exists_model_two (G : Type) [Group G] (hG : Nat.card G = 2 ^ 3) :
    ∃ i, Nonempty (G ≃* twoModels i) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < Nat.card G := by rw [hG]; norm_num
  have : Finite G := Nat.finite_of_card_ne_zero hpos.ne'
  letI : Fintype G := Fintype.ofFinite G
  rcases classification 2 G hG with h | h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact absurd rfl h
  · exact absurd rfl h
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩

/-- **L5.** For every prime `p`, there are exactly five isomorphism classes of group tables on
`Fin (p ^ 3)`. -/
theorem gnu_prime_cube : gnu (p ^ 3) = 5 := by
  have hpos : 0 < p ^ 3 := pow_pos hp.out.pos 3
  by_cases h2 : p = 2
  · subst h2
    refine gnu_eq_of_models hpos twoModels (card_twoModels) two_distinct ?_
    intro G _ hG
    exact exists_model_two G hG
  · refine gnu_eq_of_models hpos (oddModels p) (card_oddModels p) (odd_distinct p h2) ?_
    intro G _ hG
    exact exists_model_odd p h2 G hG

end Kourovka1599.P3

#print axioms Kourovka1599.P3.gnu_prime_cube
