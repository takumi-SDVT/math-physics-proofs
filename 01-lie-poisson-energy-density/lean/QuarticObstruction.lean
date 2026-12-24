import EnergyDensity
import Mathlib.Analysis.Complex.Polynomial.Basic

open Finset MvPolynomial

namespace EnergyDensity

variable {L : ℕ} [NeZero L] {N : ℕ}

/-- Local energy with a quartic interaction:
`½|p_j|² + ½|q_{j+1} - q_j|² + (mu/2)|q_j|² + lam |q_j|⁴`. The real number `mu` is the squared
mass; negative `mu` is allowed (double well). -/
noncomputable def energy4 (N : ℕ) (mu lam : ℝ) (j : ZMod L) : Obs L N :=
  energy N 0 j + C (mu/2) * ∑ a, X (Sum.inl j, a) ^ 2
    + C lam * (∑ a, X (Sum.inl j, a) ^ 2) ^ 2

/-! ## The shift-invariant quadratic part is generated for every on-site potential

The proofs repeat those of `EnergyDensity.lean`; only two facts about the energies are used, and
both hold with any on-site potential, because `|q_j|²` and its powers commute with `d j` and
`p (j+1)`. -/

section core
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  {dot : V L →ₗ[ℝ] V L →ₗ[ℝ] M} {B : M →ₗ[ℝ] M →ₗ[ℝ] M}
variable (hsym : ∀ u v, dot u v = dot v u) (hB : BracketFormula dot B) (hL : 3 ≤ L)
  {S : Submodule ℝ M} (hS : ∀ f ∈ S, ∀ g ∈ S, B f g ∈ S)
  (hc : ∀ j, dot (d j) (p (j + 1)) ∈ S)
  (hY : ∀ j, dot (d j) (d j) + dot (p j) (p (j + 1)) ∈ S)

include hB hL hS hc hY in
/-- Products `d j · p k` with `k ≠ j`, by transport around the ring. -/
lemma dp_mem_aux' (j : ZMod L) (k : ℕ) (hk : 1 ≤ k) (hk' : k < L) :
    dot (d j) (p (j + k)) ∈ S := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hc j
  | succ k hk ih =>
    have h1 := one_ne hL
    have hk0 : (k : ZMod L) ≠ 0 := natCast_ne hL (by omega) (by omega)
    have hk1 : ((k + 1 : ℕ) : ZMod L) ≠ 0 := natCast_ne hL (by omega) hk'
    push_cast at hk1
    have e1 : j + 1 ≠ j + k + 1 := by
      intro h; apply hk0
      have : (j + 1) + k = (j + 1) + 0 := by rw [add_zero]; nth_rewrite 2 [h]; ring
      exact add_left_cancel this
    have e2 : j ≠ j + k + 1 := by
      intro h; apply hk1
      have : j + (k + 1) = j + 0 := by rw [add_zero]; nth_rewrite 2 [h]; ring
      exact add_left_cancel this
    have key : B (dot (d j) (p (j + k))) (dot (d (j + k)) (p (j + k + 1)))
        = dot (d j) (p (j + (k + 1 : ℕ))) := by
      rw [hB]
      push_cast
      rw [← add_assoc]
      simp only [d, om_sub_left, om_sub_right, om_q_q, om_p_p, om_q_p, om_p_q]
      simp [h1, e1, e2]
    rw [← key]
    exact hS _ (ih (by omega)) _ (hc _)

include hB hL hS hc hY in
lemma dp_mem' (j k : ZMod L) : dot (d j) (p k) ∈ S := by
  have ne_case : ∀ j k : ZMod L, k ≠ j → dot (d j) (p k) ∈ S := by
    intro j k hjk
    have h := dp_mem_aux' hB hL hS hc hY j (k - j).val
      (Nat.one_le_iff_ne_zero.2 (by rw [Ne, ZMod.val_eq_zero]; exact sub_ne_zero.2 hjk))
      (ZMod.val_lt _)
    simpa using h
  by_cases hjk : k = j
  · subst hjk
    have h0 : ∑ i, dot (d i) (p k) = 0 := by
      rw [← LinearMap.sum_apply, ← map_sum, sum_d]; simp
    rw [← add_sum_erase _ _ (mem_univ k)] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact S.neg_mem (S.sum_mem fun i hi => ne_case i k (ne_of_mem_erase hi).symm)
  · exact ne_case j k hjk

include hB hL hS hc hY in
lemma xp_mem' (i j k : ZMod L) : dot (q i - q j) (p k) ∈ S :=
  q_sub_mem (P := fun u => dot u (p k) ∈ S) (by simp)
    (fun u v hu hv => by rw [map_add, LinearMap.add_apply]; exact S.add_mem hu hv) (fun j => dp_mem' hB hL hS hc hY j k) i j

include hsym hB hL hS hc hY in
lemma pp_mem' (j k : ZMod L) : dot (p j) (p k) ∈ S := by
  have h1 := one_ne hL
  have h2 := two_ne hL
  have e0 : j + 1 ≠ j := by simpa using h1
  have e2 : j + 2 ≠ j := by simpa using h2
  have e3 : j + 2 ≠ j + 1 := by
    intro h; apply h1
    have : j + 1 + 1 = j + 1 + 0 := by rw [add_zero, add_assoc, one_add_one_eq_two, h]
    exact add_left_cancel this
  -- first pair: `p j · p (j+2)`
  have a1 : dot (p j) (p (j + 2)) ∈ S := by
    have key : B (dot (q (j + 2) - q (j + 1)) (p (j + 2)))
        (dot (d j) (d j) + dot (p j) (p (j + 1))) = - dot (p j) (p (j + 2)) := by
      rw [map_add, hB, hB, hsym (p (j + 2)) (p j)]
      simp only [d, om_sub_left, om_sub_right, om_q_q, om_p_p, om_q_p, om_p_q]
      simp [e0, e2, e3, e2.symm]
    have := hS _ (xp_mem' hB hL hS hc hY (j + 2) (j + 1) (j + 2)) _ (hY j)
    rw [key] at this
    simpa using this
  have key : B (dot (q (j + 2) - q (j + 1)) (p k)) (dot (p j) (p (j + 2))) = dot (p j) (p k) := by
    rw [hB, hsym (p k) (p j)]
    simp only [om_sub_left, om_q_p, om_p_p]
    simp [e0, e2, e3.symm]
  rw [← key]; exact hS _ (xp_mem' hB hL hS hc hY _ _ _) _ a1

include hsym hB hL hS hc hY in
lemma xx_mem' (i j k l : ZMod L) : dot (q i - q j) (q k - q l) ∈ S := by
  have h1 := one_ne hL
  refine q_sub_mem (P := fun u => dot (q i - q j) u ∈ S) (by simp)
    (fun u v hu hv => by rw [map_add]; exact S.add_mem hu hv) (fun a => ?_) k l
  have dd : dot (d a) (d a) ∈ S := by
    have := S.sub_mem (hY a) (pp_mem' hsym hB hL hS hc hY a (a + 1))
    simpa using this
  have key : B (dot (q i - q j) (p a)) (dot (d a) (d a)) = (2:ℝ) • dot (q i - q j) (d a) := by
    rw [hB]
    have : om (p a) (d a) = (1:ℝ) := by simp [d, om_sub_right, h1]
    have h0 : om (q i - q j) (d a) = (0:ℝ) := by simp [d, om_sub_right, om_sub_left]
    rw [this, h0]; module
  have := hS _ (xp_mem' hB hL hS hc hY i j a) _ dd
  rw [key] at this
  simpa using S.smul_mem (1/2:ℝ) this

include hsym hB hL hS hc hY in
theorem shift_mem {u v : V L} (hu : u ∈ shiftInv L) (hv : v ∈ shiftInv L) : dot u v ∈ S := by
  rw [expand_shift hu, expand_shift hv]
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  have a1 := xx_mem' hsym hB hL hS hc hY
  have a2 := xp_mem' hB hL hS hc hY
  have a3 := pp_mem' hsym hB hL hS hc hY
  have a4 : ∀ i j k, dot (p k) (q i - q j) ∈ S := fun i j k => hsym _ _ ▸ a2 i j k
  refine S.add_mem (S.sum_mem fun i _ => S.smul_mem _ (S.add_mem ?_ ?_))
    (S.sum_mem fun i _ => S.smul_mem _ (S.add_mem ?_ ?_)) <;>
    refine S.sum_mem fun j _ => S.smul_mem _ ?_
  all_goals first | exact a1 _ _ _ _ | exact a2 _ _ _ | exact a3 _ _ | exact a4 _ _ _

end core

lemma energy4_eq (mu lam : ℝ) (j : ZMod L) :
    energy4 N mu lam j = H (dotP L N) 0 j + (mu/2) • dotP L N (q j) (q j)
      + lam • (dotP L N (q j) (q j) * dotP L N (q j) (q j)) := by
  rw [energy4, energy_eq, smul_eq_C_mul, smul_eq_C_mul, dotP_apply]; simp only [form_q, sq]

/-- `{h_j, h_{j+1}} = d_j · p_{j+1}`, whatever `mu` and `lam` are. -/
lemma current4 (hL : 3 ≤ L) (mu lam : ℝ) (j : ZMod L) :
    poisson (energy4 N mu lam j) (energy4 N mu lam (j + 1)) = dotP L N (d j) (p (j + 1)) := by
  have h1 := one_ne hL
  have h2 := two_ne hL
  have e1 : j + 1 + 1 ≠ j := by
    intro h; apply h2
    have : j + 2 = j + 0 := by rw [add_zero, ← one_add_one_eq_two, ← add_assoc, h]
    exact add_left_cancel this
  have e2 : j ≠ j + 1 + 1 := e1.symm
  simp only [energy4_eq, H, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    poisson_mul_left, poisson_mul_right, bracketFormula _ _ _ _]
  simp only [d, om_sub_left, om_sub_right, om_q_q, om_p_p, om_q_p, om_p_q]
  simp [h1, e2]
  module

/-- `{h_j, d_j · p_{j+1}} = d_j · d_j + p_j · p_{j+1}`, whatever `mu` and `lam` are. -/
lemma y4 (hL : 3 ≤ L) (mu lam : ℝ) (j : ZMod L) :
    poisson (energy4 N mu lam j) (dotP L N (d j) (p (j + 1)))
      = dotP L N (d j) (d j) + dotP L N (p j) (p (j + 1)) := by
  have h1 := one_ne hL
  simp only [energy4_eq, H, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    poisson_mul_left, bracketFormula _ _ _ _]
  simp only [d, om_sub_left, om_sub_right, om_q_q, om_p_p, om_q_p, om_p_q]
  simp [h1]
  module

/-- **The shift-invariant quadratics are generated** for every mass and every coupling. -/
theorem shift_products_generated (hL : 3 ≤ L) (N : ℕ) (mu lam : ℝ) :
    products (dotP L N) (shiftInv L) ≤ generated (Set.range (energy4 (L := L) N mu lam)) := by
  refine le_sInf ?_
  rintro S ⟨h1, h2⟩
  have hE : ∀ j, energy4 (L := L) N mu lam j ∈ S := fun j => h1 ⟨j, rfl⟩
  have hc : ∀ j, dotP L N (d j) (p (j + 1)) ∈ S := fun j => by
    rw [← current4 hL mu lam j]; exact h2 _ (hE _) _ (hE _)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact shift_mem (fun u v => by simp only [dotP_apply, mul_comm]) bracketFormula hL h2 hc
    (fun j => by rw [← y4 hL mu lam j]; exact h2 _ (hE _) _ (hc _)) hu hv

/-- The uniform configuration `q_j = n`, `p_j = 0`, with complex entries. -/
def uniform (n : Fin N → ℂ) : Var L N → ℂ := fun x => Sum.elim (fun _ => n x.2) (fun _ => 0) x.1

/-- All first derivatives of `f` vanish at `z`. -/
def CriticalAt (z : Var L N → ℂ) (f : Obs L N) : Prop := ∀ x, aeval z (pderiv x f) = 0

/-- Being critical at a point survives sums, multiples and Poisson brackets. -/
lemma generated_critical {s : Set (Obs L N)} {z : Var L N → ℂ} (hs : ∀ f ∈ s, CriticalAt z f) :
    ∀ f ∈ generated s, CriticalAt z f := by
  intro f hf
  let S : Submodule ℝ (Obs L N) :=
    { carrier := {f | CriticalAt z f}
      add_mem' := fun ha hb x => by rw [map_add, map_add, ha x, hb x, add_zero]
      zero_mem' := fun x => by simp
      smul_mem' := fun c a ha x => by
        rw [Derivation.map_smul, map_smul, ha x, smul_zero] }
  have : generated s ≤ S := sInf_le ⟨hs, fun f hf g hg x => by
    simp only [poisson_apply, map_sum, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      hf _, hg _, mul_zero, zero_mul, add_zero, sub_zero, sum_const_zero]⟩
  exact this hf

/-- At `n·n = -mu/(4 lam)` every local energy is critical. -/
lemma energy4_critical (mu lam : ℝ) (n : Fin N → ℂ) (hn : (mu:ℂ) + 4 * lam * ∑ a, n a ^ 2 = 0)
    (j : ZMod L) : CriticalAt (uniform n) (energy4 N mu lam j) := by
  rintro ⟨i, b⟩
  have hq : ∀ (k : ZMod L), aeval (uniform (L := L) n)
      (pderiv (i, b) (∑ a, X (Sum.inl k, a) ^ 2 : Obs L N))
      = if i = Sum.inl k then 2 * n b else 0 := by
    intro k
    simp only [map_sum, sq, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X]
    by_cases h : i = Sum.inl k
    · subst h
      rw [if_pos rfl, Finset.sum_eq_single b]
      · simp [uniform]; ring
      · intro a _ ha; simp [ha]
      · simp
    · rw [if_neg h]
      refine sum_eq_zero fun a _ => ?_
      simp [Ne.symm h]
  have hp : aeval (uniform (L := L) n)
      (pderiv (i, b) (∑ a, X (Sum.inr j, a) ^ 2 : Obs L N)) = 0 := by
    simp only [map_sum, sq, Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X]
    refine sum_eq_zero fun a _ => ?_
    simp [uniform]
  have hd : aeval (uniform (L := L) n)
      (pderiv (i, b) (∑ a, (X (Sum.inl (j+1), a) - X (Sum.inl j, a)) ^ 2 : Obs L N)) = 0 := by
    simp only [map_sum, sq, Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sub, aeval_X]
    refine sum_eq_zero fun a _ => ?_
    simp [uniform]
  have hv : aeval (uniform (L := L) n) (∑ a, X (Sum.inl j, a) ^ 2 : Obs L N) = ∑ a, n a ^ 2 := by
    simp [uniform]
  simp only [energy4, energy, map_add, map_mul, hp, hd, hq, sq (∑ a, _),
    Derivation.leibniz, smul_eq_mul, hv, aeval_C, pderiv_C, map_zero, mul_zero, add_zero]
  split_ifs with h
  · have e : ∀ r : ℝ, algebraMap ℝ ℂ r = (r : ℂ) := fun _ => rfl
    simp only [e]
    push_cast
    linear_combination n b * hn
  · simp

/-- **The mass term alone is never generated.**  For `mu ≠ 0`, `lam ≠ 0` and at least one field,
`|q_j|²` is not in the Lie algebra generated by the interacting local energies. -/
theorem mass_term_not_generated (hN : 0 < N) {mu lam : ℝ} (hm : mu ≠ 0) (hl : lam ≠ 0) (j : ZMod L) :
    (∑ a, X (Sum.inl j, a) ^ 2 : Obs L N) ∉ generated (Set.range (energy4 (L := L) N mu lam)) := by
  intro hmem
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(mu:ℂ) / (4 * lam)) (n := 2) (by norm_num)
  have hl' : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
  have hm' : (mu : ℂ) ≠ 0 := by exact_mod_cast hm
  let a₀ : Fin N := ⟨0, hN⟩
  let n : Fin N → ℂ := Pi.single a₀ c
  have hs : ∑ a, n a ^ 2 = c ^ 2 := by
    rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [n, ha]) (by simp)]; simp [n]
  have hn : (mu:ℂ) + 4 * lam * ∑ a, n a ^ 2 = 0 := by rw [hs, hc]; field_simp; ring
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : -(mu:ℂ) / (4 * lam) = 0 := by rw [← hc]; simp
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact hm' (by simpa using h)
    · exact hl' (by simpa using h)
  have key := generated_critical (s := Set.range (energy4 (L := L) N mu lam))
    (by rintro _ ⟨k, rfl⟩; exact energy4_critical mu lam n hn k) _ hmem (Sum.inl j, a₀)
  simp only [map_sum, sq, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X]
    at key
  rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [ha]) (by simp)] at key
  simp [uniform, n, hc0] at key

end EnergyDensity
#print axioms EnergyDensity.mass_term_not_generated
#print axioms EnergyDensity.shift_products_generated
