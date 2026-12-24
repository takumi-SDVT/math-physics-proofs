import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

open Finset

namespace EnergyDensity

/-! ## Linear forms in `q` and `p`, and their symplectic form -/

/-- Coefficient vectors of linear forms `∑ u.1 j * q j + u.2 j * p j`. -/
abbrev V (L : ℕ) := (ZMod L → ℝ) × (ZMod L → ℝ)

variable {L : ℕ} [NeZero L]

/-- Poisson bracket of two linear forms. -/
def om (u v : V L) : ℝ := ∑ j, (u.1 j * v.2 j - u.2 j * v.1 j)

def q (j : ZMod L) : V L := (Pi.single j 1, 0)
def p (j : ZMod L) : V L := (0, Pi.single j 1)
/-- Difference of neighbouring fields. -/
def d (j : ZMod L) : V L := q (j + 1) - q j

lemma om_sub_left (u v w : V L) : om (u - v) w = om u w - om v w := by
  simp only [om, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
  simp; ring
lemma om_sub_right (u v w : V L) : om u (v - w) = om u v - om u w := by
  simp only [om, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
  simp; ring
@[simp] lemma om_q_q (i j : ZMod L) : om (q i) (q j) = 0 := by simp [om, q]
@[simp] lemma om_p_p (i j : ZMod L) : om (p i) (p j) = 0 := by simp [om, p]
@[simp] lemma om_q_p (i j : ZMod L) : om (q i) (p j) = if i = j then 1 else 0 := by
  simp [om, q, p, Pi.single_apply, eq_comm]
@[simp] lemma om_p_q (i j : ZMod L) : om (p i) (q j) = -if i = j then 1 else 0 := by
  simp [om, q, p, Pi.single_apply, eq_comm]

/-! ## The algebraic core -/

section core
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  (dot : V L →ₗ[ℝ] V L →ₗ[ℝ] M) (B : M →ₗ[ℝ] M →ₗ[ℝ] M)

/-- The bracket formula for products of linear forms. -/
def BracketFormula : Prop := ∀ u v w x, B (dot u v) (dot w x)
  = om u w • dot v x + om u x • dot v w + om v w • dot u x + om v x • dot u w

/-- Local energy at site `j`. -/
noncomputable def H (m : ℝ) (j : ZMod L) : M :=
  (1/2:ℝ) • dot (p j) (p j) + (m^2/2) • dot (q j) (q j) + (1/2:ℝ) • dot (d j) (d j)

variable {dot B}
variable (hsym : ∀ u v, dot u v = dot v u) (hB : BracketFormula dot B) (hL : 3 ≤ L)
  {S : Submodule ℝ M} (hS : ∀ f ∈ S, ∀ g ∈ S, B f g ∈ S) {m : ℝ} (hH : ∀ j, H dot m j ∈ S)

omit [NeZero L] in
include hL in
lemma natCast_ne {k : ℕ} (h0 : 0 < k) (h1 : k < L) : (k : ZMod L) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (not_le.2 h1)

include hL in
lemma one_ne : (1 : ZMod L) ≠ 0 := by simpa using natCast_ne hL (k := 1) (by omega) (by omega)
include hL in
lemma two_ne : (2 : ZMod L) ≠ 0 := by
  simpa using natCast_ne hL (k := 2) (by omega) (by omega)

include hB hL hS hH in
/-- Neighbouring energies give the energy current `d j · p (j+1)`. -/
lemma current_mem (j : ZMod L) : dot (d j) (p (j + 1)) ∈ S := by
  have h1 := one_ne hL
  have h2 := two_ne hL
  have key : B (H dot m j) (H dot m (j + 1)) = dot (d j) (p (j + 1)) := by
    have e1 : j + 1 + 1 ≠ j := by
      intro h; apply h2
      have : j + 2 = j + 0 := by rw [add_zero, ← one_add_one_eq_two, ← add_assoc, h]
      exact add_left_cancel this
    have e2 : j ≠ j + 1 + 1 := e1.symm
    simp only [H, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB _ _ _ _]
    simp only [d, om_sub_left, om_sub_right, om_q_q, om_p_p, om_q_p, om_p_q]
    simp [h1, e2]
    module
  rw [← key]; exact hS _ (hH _) _ (hH _)

include hB hL hS hH in
/-- Products `d j · p k` with `k ≠ j`, by transport around the ring. -/
lemma dp_mem_aux (j : ZMod L) (k : ℕ) (hk : 1 ≤ k) (hk' : k < L) :
    dot (d j) (p (j + k)) ∈ S := by
  induction k, hk using Nat.le_induction with
  | base => simpa using current_mem hB hL hS hH j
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
    exact hS _ (ih (by omega)) _ (current_mem hB hL hS hH _)

lemma sum_d : ∑ j : ZMod L, d j = (0 : V L) := by
  simp only [d, sum_sub_distrib]
  exact sub_eq_zero.2 (_root_.Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) q)

include hB hL hS hH in
lemma dp_mem (j k : ZMod L) : dot (d j) (p k) ∈ S := by
  have ne_case : ∀ j k : ZMod L, k ≠ j → dot (d j) (p k) ∈ S := by
    intro j k hjk
    have h := dp_mem_aux hB hL hS hH j (k - j).val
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

/-- Differences `q i - q j` are sums of neighbouring differences. -/
lemma q_sub_mem {P : V L → Prop} (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hd : ∀ j, P (d j)) (i j : ZMod L) : P (q i - q j) := by
  have : ∀ k : ℕ, P (q (j + (k : ZMod L)) - q j) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := hadd _ _ (hd (j + (k : ZMod L))) ih
      convert this using 1
      simp only [d]; push_cast; rw [← add_assoc]; abel
  simpa using this (i - j).val

include hB hL hS hH in
lemma xp_mem (i j k : ZMod L) : dot (q i - q j) (p k) ∈ S :=
  q_sub_mem (P := fun u => dot u (p k) ∈ S) (by simp)
    (fun u v hu hv => by rw [map_add, LinearMap.add_apply]; exact S.add_mem hu hv) (fun j => dp_mem hB hL hS hH j k) i j

include hsym hB hL hS hH in
lemma y_mem (j : ZMod L) : dot (d j) (d j) + dot (p j) (p (j + 1)) ∈ S := by
  have h1 := one_ne hL
  have key : B (H dot m j) (dot (d j) (p (j + 1))) = dot (d j) (d j) + dot (p j) (p (j + 1)) := by
    simp only [H, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB _ _ _ _]
    simp only [d, om_sub_left, om_sub_right, om_q_q, om_p_p, om_q_p, om_p_q]
    simp [h1]
    module
  rw [← key]; exact hS _ (hH _) _ (dp_mem hB hL hS hH _ _)

include hsym hB hL hS hH in
lemma pp_mem (j k : ZMod L) : dot (p j) (p k) ∈ S := by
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
    have := hS _ (xp_mem hB hL hS hH (j + 2) (j + 1) (j + 2)) _ (y_mem hsym hB hL hS hH j)
    rw [key] at this
    simpa using this
  have key : B (dot (q (j + 2) - q (j + 1)) (p k)) (dot (p j) (p (j + 2))) = dot (p j) (p k) := by
    rw [hB, hsym (p k) (p j)]
    simp only [om_sub_left, om_q_p, om_p_p]
    simp [e0, e2, e3.symm]
  rw [← key]; exact hS _ (xp_mem hB hL hS hH _ _ _) _ a1

include hsym hB hL hS hH in
lemma xx_mem (i j k l : ZMod L) : dot (q i - q j) (q k - q l) ∈ S := by
  have h1 := one_ne hL
  refine q_sub_mem (P := fun u => dot (q i - q j) u ∈ S) (by simp)
    (fun u v hu hv => by rw [map_add]; exact S.add_mem hu hv) (fun a => ?_) k l
  have dd : dot (d a) (d a) ∈ S := by
    have := S.sub_mem (y_mem hsym hB hL hS hH a) (pp_mem hsym hB hL hS hH a (a + 1))
    simpa using this
  have key : B (dot (q i - q j) (p a)) (dot (d a) (d a)) = (2:ℝ) • dot (q i - q j) (d a) := by
    rw [hB]
    have : om (p a) (d a) = (1:ℝ) := by simp [d, om_sub_right, h1]
    have h0 : om (q i - q j) (d a) = (0:ℝ) := by simp [d, om_sub_right, om_sub_left]
    rw [this, h0]; module
  have := hS _ (xp_mem hB hL hS hH i j a) _ dd
  rw [key] at this
  simpa using S.smul_mem (1/2:ℝ) this

include hsym hB hL hS hH in
lemma qq_self_mem (hm : m ≠ 0) (j : ZMod L) : dot (q j) (q j) ∈ S := by
  have dd := xx_mem hsym hB hL hS hH (j + 1) j (j + 1) j
  have h := S.sub_mem (S.sub_mem (hH j) (S.smul_mem (1/2:ℝ) (pp_mem hsym hB hL hS hH j j)))
    (S.smul_mem (1/2:ℝ) dd)
  have e : H dot m j - (1/2:ℝ) • dot (p j) (p j)
      - (1/2:ℝ) • dot (q (j + 1) - q j) (q (j + 1) - q j) = (m^2/2) • dot (q j) (q j) := by
    simp only [H, d]; abel
  rw [e] at h
  have hm2 : m^2/2 ≠ 0 := by positivity
  have h3 := S.smul_mem (m^2/2)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hm2, one_smul] at h3

include hsym hB hL hS hH in
lemma qp_mem (hm : m ≠ 0) (j k : ZMod L) : dot (q j) (p k) ∈ S := by
  have h := hS _ (qq_self_mem hsym hB hL hS hH hm j) _ (pp_mem hsym hB hL hS hH j k)
  rw [hB] at h
  by_cases hjk : j = k
  · subst hjk
    have : dot (q j) (p j) = (1/4:ℝ) • (om (q j) (p j) • dot (q j) (p j)
      + om (q j) (p j) • dot (q j) (p j) + om (q j) (p j) • dot (q j) (p j)
      + om (q j) (p j) • dot (q j) (p j)) := by simp; module
    rw [this]; exact S.smul_mem _ h
  · have : dot (q j) (p k) = (1/2:ℝ) • (om (q j) (p j) • dot (q j) (p k)
      + om (q j) (p k) • dot (q j) (p j) + om (q j) (p j) • dot (q j) (p k)
      + om (q j) (p k) • dot (q j) (p j)) := by simp [hjk]; module
    rw [this]; exact S.smul_mem _ h

include hsym hB hL hS hH in
lemma qq_mem (hm : m ≠ 0) (j k : ZMod L) : dot (q j) (q k) ∈ S := by
  have h := hS _ (qq_self_mem hsym hB hL hS hH hm j) _ (qp_mem hsym hB hL hS hH hm k j)
  rw [hB] at h
  have : dot (q j) (q k) = (1/2:ℝ) • (om (q j) (q k) • dot (q j) (p j)
      + om (q j) (p j) • dot (q j) (q k) + om (q j) (q k) • dot (q j) (p j)
      + om (q j) (p j) • dot (q j) (q k)) := by simp; module
  rw [this]; exact S.smul_mem _ h

/-- Linear forms that do not change under `q → q + c`. -/
def shiftInv (L : ℕ) [NeZero L] : Submodule ℝ (V L) where
  carrier := {u | ∑ j, u.1 j = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Pi.add_apply, sum_add_distrib] at *
    rw [hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c u hu := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ← mul_sum] at *
    rw [hu, mul_zero]

/-- The linear forms that the energies can see: all of them if `m ≠ 0`, the shift-invariant ones
if `m = 0`. -/
noncomputable def visible (L : ℕ) [NeZero L] (m : ℝ) : Submodule ℝ (V L) :=
  if m = 0 then shiftInv L else ⊤

lemma expand (u : V L) : u = ∑ j, u.1 j • q j + ∑ j, u.2 j • p j := by
  ext i <;> simp [q, p, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

lemma expand_shift {u : V L} (hu : u ∈ shiftInv L) :
    u = ∑ j, u.1 j • (q j - q 0) + ∑ j, u.2 j • p j := by
  have h : ∑ j, u.1 j = 0 := hu
  conv_lhs => rw [expand u]
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, h, zero_smul, sub_zero]

include hsym hB hL hS hH in
/-- Every product of visible forms is generated. -/
theorem visible_mem {u v : V L} (hu : u ∈ visible L m) (hv : v ∈ visible L m) :
    dot u v ∈ S := by
  by_cases hm : m = 0
  · rw [visible, if_pos hm] at hu hv
    rw [expand_shift hu, expand_shift hv]
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
    have a1 := xx_mem hsym hB hL hS hH
    have a2 := xp_mem hB hL hS hH
    have a3 := pp_mem hsym hB hL hS hH
    have a4 : ∀ i j k, dot (p k) (q i - q j) ∈ S := fun i j k => hsym _ _ ▸ a2 i j k
    refine S.add_mem (S.sum_mem fun i _ => S.smul_mem _ (S.add_mem ?_ ?_))
      (S.sum_mem fun i _ => S.smul_mem _ (S.add_mem ?_ ?_)) <;>
      refine S.sum_mem fun j _ => S.smul_mem _ ?_
    all_goals first | exact a1 _ _ _ _ | exact a2 _ _ _ | exact a3 _ _ | exact a4 _ _ _
  · rw [expand u, expand v]
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
    have a1 := qq_mem hsym hB hL hS hH hm
    have a2 := qp_mem hsym hB hL hS hH hm
    have a3 := pp_mem hsym hB hL hS hH
    have a4 : ∀ i k, dot (p k) (q i) ∈ S := fun i k => hsym _ _ ▸ a2 i k
    refine S.add_mem (S.sum_mem fun i _ => S.smul_mem _ (S.add_mem ?_ ?_))
      (S.sum_mem fun i _ => S.smul_mem _ (S.add_mem ?_ ?_)) <;>
      refine S.sum_mem fun j _ => S.smul_mem _ ?_
    all_goals first | exact a1 _ _ | exact a2 _ _ | exact a3 _ _ | exact a4 _ _

/-- Span of the products of two forms in `W`. -/
def products (dot : V L →ₗ[ℝ] V L →ₗ[ℝ] M) (W : Submodule ℝ (V L)) : Submodule ℝ M :=
  Submodule.span ℝ {x | ∃ u ∈ W, ∃ v ∈ W, x = dot u v}

include hB in
lemma products_closed (W : Submodule ℝ (V L)) :
    ∀ f ∈ products dot W, ∀ g ∈ products dot W, B f g ∈ products dot W := by
  intro f hf g hg
  have mem : ∀ u ∈ W, ∀ v ∈ W, dot u v ∈ products dot W := fun u hu v hv =>
    Submodule.subset_span ⟨u, hu, v, hv, rfl⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨w, hw, x, hx, rfl⟩ := hg
      rw [hB]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (mem _ ‹_› _ ‹_›)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

lemma H_mem (m : ℝ) (j : ZMod L) : H dot m j ∈ products dot (visible L m) := by
  have hp : p j ∈ visible L m := by
    unfold visible; split
    · simp [shiftInv, p]
    · trivial
  have hd : d j ∈ visible L m := by
    unfold visible; split
    · simp [shiftInv, d, q, Pi.single_apply]
    · trivial
  have mem : ∀ u ∈ visible L m, dot u u ∈ products dot (visible L m) := fun u hu =>
    Submodule.subset_span ⟨u, hu, u, hu, rfl⟩
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mem _ hp)) ?_)
    (Submodule.smul_mem _ _ (mem _ hd))
  by_cases hm : m = 0
  · simp [hm]
  · exact Submodule.smul_mem _ _ (mem _ (by simp [visible, hm]))

end core

/-! ## The concrete statement: polynomials with the canonical Poisson bracket -/

section concrete
open MvPolynomial

/-- Variables: `(inl j, a)` is `q_{j,a}` and `(inr j, a)` is `p_{j,a}`. -/
abbrev Var (L N : ℕ) := (ZMod L ⊕ ZMod L) × Fin N
abbrev Obs (L N : ℕ) := MvPolynomial (Var L N) ℝ

variable {N : ℕ}

/-- Canonical Poisson bracket `∑ (∂f/∂q ∂g/∂p - ∂f/∂p ∂g/∂q)`. -/
noncomputable def poisson : Obs L N →ₗ[ℝ] Obs L N →ₗ[ℝ] Obs L N :=
  LinearMap.mk₂ ℝ (fun f g => ∑ j, ∑ a, (pderiv (Sum.inl j, a) f * pderiv (Sum.inr j, a) g
      - pderiv (Sum.inr j, a) f * pderiv (Sum.inl j, a) g))
    (fun f f' g => by simp only [map_add, add_mul, ← sum_add_distrib]
                      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    (fun c f g => by simp only [Derivation.map_smul, smul_mul_assoc, smul_sum, smul_sub])
    (fun f g g' => by simp only [map_add, mul_add, ← sum_add_distrib]
                      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    (fun c f g => by simp only [Derivation.map_smul, mul_smul_comm, smul_sum, smul_sub])

lemma poisson_apply (f g : Obs L N) : poisson f g =
    ∑ j, ∑ a, (pderiv (Sum.inl j, a) f * pderiv (Sum.inr j, a) g
      - pderiv (Sum.inr j, a) f * pderiv (Sum.inl j, a) g) := rfl

/-- Energy at site `j`: `½|p_j|² + ½m²|q_j|² + ½|q_{j+1} - q_j|²`. -/
noncomputable def energy (N : ℕ) (m : ℝ) (j : ZMod L) : Obs L N :=
  C (1/2) * ∑ a, X (Sum.inr j, a) ^ 2 + C (m^2/2) * ∑ a, X (Sum.inl j, a) ^ 2
    + C (1/2) * ∑ a, (X (Sum.inl (j + 1), a) - X (Sum.inl j, a)) ^ 2

/-- The smallest linear space that contains `s` and is closed under the Poisson bracket. -/
noncomputable def generated (s : Set (Obs L N)) : Submodule ℝ (Obs L N) :=
  sInf {S | s ⊆ S ∧ ∀ f ∈ S, ∀ g ∈ S, poisson f g ∈ S}

/-- Component `a` of the linear form with coefficients `u`. -/
noncomputable def form (a : Fin N) : V L →ₗ[ℝ] Obs L N where
  toFun u := ∑ j, (u.1 j • X (Sum.inl j, a) + u.2 j • X (Sum.inr j, a))
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by abel
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum,
      smul_add, RingHom.id_apply]

lemma form_apply (a : Fin N) (u : V L) : form a u =
    ∑ j, (u.1 j • X (Sum.inl j, a) + u.2 j • X (Sum.inr j, a) : Obs L N) := rfl

/-- `u · v = ∑ₐ uₐ vₐ`. -/
noncomputable def dotP (L N : ℕ) [NeZero L] : V L →ₗ[ℝ] V L →ₗ[ℝ] Obs L N :=
  LinearMap.mk₂ ℝ (fun u v => ∑ a, form a u * form a v)
    (fun u u' v => by simp only [map_add, add_mul, sum_add_distrib])
    (fun c u v => by simp only [map_smul, smul_mul_assoc, smul_sum])
    (fun u v v' => by simp only [map_add, mul_add, sum_add_distrib])
    (fun c u v => by simp only [map_smul, mul_smul_comm, smul_sum])

lemma dotP_apply (u v : V L) : dotP L N u v = ∑ a, form a u * form a v := rfl

lemma form_q (a : Fin N) (j : ZMod L) : form a (q j) = (X (Sum.inl j, a) : Obs L N) := by
  simp [form_apply, q, Pi.single_apply, ite_smul]
lemma form_p (a : Fin N) (j : ZMod L) : form a (p j) = (X (Sum.inr j, a) : Obs L N) := by
  simp [form_apply, p, Pi.single_apply, ite_smul]

lemma energy_eq (m : ℝ) (j : ZMod L) : energy N m j = H (dotP L N) m j := by
  have h : dotP L N (d j) (d j) = ∑ a, (X (Sum.inl (j + 1), a) - X (Sum.inl j, a)) ^ 2 := by
    rw [dotP_apply]; simp only [d, map_sub, form_q, sq]
  rw [energy, H, h]
  simp only [dotP_apply, form_q, form_p, smul_eq_C_mul, sq]

lemma pderiv_inl_form (a b : Fin N) (j : ZMod L) (u : V L) :
    pderiv (Sum.inl j, b) (form a u) = (if a = b then C (u.1 j) else 0 : Obs L N) := by
  simp only [form_apply, map_sum, map_add, smul_eq_C_mul, pderiv_C_mul, pderiv_X]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_apply, hi, hi.symm]
    · simp
  · refine (sum_eq_zero fun i _ => ?_).trans (if_neg h).symm
    simp [Pi.single_apply, h, Ne.symm h]

lemma pderiv_inr_form (a b : Fin N) (j : ZMod L) (u : V L) :
    pderiv (Sum.inr j, b) (form a u) = (if a = b then C (u.2 j) else 0 : Obs L N) := by
  simp only [form_apply, map_sum, map_add, smul_eq_C_mul, pderiv_C_mul, pderiv_X]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_apply, hi, hi.symm]
    · simp
  · refine (sum_eq_zero fun i _ => ?_).trans (if_neg h).symm
    simp [Pi.single_apply, h, Ne.symm h]

lemma poisson_form (a b : Fin N) (u v : V L) :
    poisson (form a u) (form b v) = (if a = b then C (om u v) else 0 : Obs L N) := by
  simp only [poisson_apply, pderiv_inl_form, pderiv_inr_form]
  split_ifs with h
  · subst h
    simp only [om, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp
  · refine sum_eq_zero fun j _ => sum_eq_zero fun c _ => ?_
    by_cases hc : a = c
    · subst hc; simp [Ne.symm h]
    · simp [hc]

lemma poisson_mul_left (f g h : Obs L N) :
    poisson (f * g) h = f * poisson g h + g * poisson f h := by
  simp only [poisson_apply, mul_sum, ← sum_add_distrib, Derivation.leibniz, smul_eq_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma poisson_mul_right (f g h : Obs L N) :
    poisson h (f * g) = f * poisson h g + g * poisson h f := by
  simp only [poisson_apply, mul_sum, ← sum_add_distrib, Derivation.leibniz, smul_eq_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma bracketFormula : BracketFormula (dotP L N) poisson := by
  intro u v w x
  have key : ∀ a : Fin N, ∑ b, poisson (form a u * form a v) (form b w * form b x)
      = C (om u w) * (form a v * form a x) + C (om u x) * (form a v * form a w)
        + C (om v w) * (form a u * form a x) + C (om v x) * (form a u * form a w) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [poisson_mul_left, poisson_mul_right, poisson_form, if_true]; ring
    · intro b _ hb
      simp only [poisson_mul_left, poisson_mul_right, poisson_form, if_neg hb.symm]; ring
    · simp
  simp only [dotP_apply, map_sum, LinearMap.sum_apply, smul_eq_C_mul, mul_sum]
  rw [Finset.sum_comm]
  simp only [key, sum_add_distrib]

/-- **What the energy density generates.** For `L ≥ 3` sites on a ring and any number `N` of
fields, the local energies generate, under Poisson brackets, exactly the span of the products
`u · v` of linear forms: all forms if `m ≠ 0`, the shift-invariant ones if `m = 0`. -/
theorem generated_energy (hL : 3 ≤ L) (N : ℕ) (m : ℝ) :
    generated (Set.range (energy (L := L) N m)) = products (dotP L N) (visible L m) := by
  apply le_antisymm
  · refine sInf_le ⟨?_, products_closed bracketFormula _⟩
    rintro _ ⟨j, rfl⟩
    rw [energy_eq]; exact H_mem m j
  · refine le_sInf ?_
    rintro S ⟨h1, h2⟩
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact visible_mem (fun u v => by simp only [dotP_apply, mul_comm]) bracketFormula hL h2
      (fun j => energy_eq (N := N) m j ▸ h1 ⟨j, rfl⟩) hu hv

/-! ### Dimension -/

/-- Pairing of a linear form with a point `y`. -/
def pair (u y : V L) : ℝ := ∑ j, (u.1 j * y.1 j + u.2 j * y.2 j)

/-- The point with field component `a₀` equal to `y` and all others zero. -/
def pt (a₀ : Fin N) (y : V L) : Var L N → ℝ :=
  fun s => if s.2 = a₀ then Sum.elim y.1 y.2 s.1 else 0

lemma eval_form (a₀ a : Fin N) (u y : V L) :
    eval (pt a₀ y) (form a u) = if a = a₀ then pair u y else 0 := by
  simp only [form_apply, map_sum, map_add, smul_eval, eval_X, pt, pair]
  split_ifs with h <;> simp

lemma eval_dotP (a₀ : Fin N) (u v y : V L) :
    eval (pt a₀ y) (dotP L N u v) = pair u y * pair v y := by
  simp only [dotP_apply, map_sum, map_mul, eval_form]
  rw [Finset.sum_eq_single a₀ (fun b _ hb => by simp [hb]) (by simp)]; simp

/-- Values of independent forms can be prescribed. -/
lemma exists_point {ι : Type*} {W : Submodule ℝ (V L)} (b : Module.Basis ι ℝ W) (t : ι → ℝ) :
    ∃ y : V L, ∀ i, pair (b i : V L) y = t i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.constr ℝ t)
  refine ⟨(fun j => g (q j), fun j => g (p j)), fun i => ?_⟩
  have h1 : g (b i : V L) = t i := by
    have := LinearMap.congr_fun hg (b i)
    simpa [Module.Basis.constr_basis] using this
  rw [← h1]
  conv_rhs => rw [expand (b i : V L)]
  simp [pair, sum_add_distrib]

/-- Product of two basis forms, as a function on unordered pairs. -/
noncomputable def sqp {ι : Type*} (N : ℕ) (b : ι → V L) : Sym2 ι → Obs L N :=
  Sym2.lift ⟨fun i j => dotP L N (b i) (b j), fun i j => by simp only [dotP_apply, mul_comm]⟩

lemma sqp_mk {ι : Type*} (b : ι → V L) (i j : ι) :
    sqp N b s(i, j) = dotP L N (b i) (b j) := rfl

lemma sqp_independent {ι : Type*} [Fintype ι] [DecidableEq ι] (hN : 0 < N)
    {W : Submodule ℝ (V L)} (b : Module.Basis ι ℝ W) :
    LinearIndependent ℝ (sqp N fun i => (b i : V L)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let T : (ι → ℝ) → Sym2 ι → ℝ := fun t => Sym2.lift ⟨fun i j => t i * t j, fun i j => mul_comm _ _⟩
  have hT : ∀ t, ∑ s, c s * T t s = 0 := by
    intro t
    obtain ⟨y, hy⟩ := exists_point b t
    have := congrArg (eval (pt ⟨0, hN⟩ y)) hc
    rw [map_sum, map_zero] at this
    rw [← this]
    refine sum_congr rfl fun s _ => ?_
    induction s using Sym2.ind with
    | _ i j => simp only [smul_eval, sqp_mk, eval_dotP, hy]; rfl
  intro s
  induction s using Sym2.ind with
  | _ i j =>
    let ei : ι → ℝ := Pi.single i 1
    let ej : ι → ℝ := Pi.single j 1
    have h3 : ∑ s, c s * (T (ei + ej) s - T ei s - T ej s) = 0 := by
      simp only [mul_sub, sum_sub_distrib, hT, sub_zero]
    rw [Finset.sum_eq_single s(i, j)] at h3
    · have : T (ei + ej) s(i, j) - T ei s(i, j) - T ej s(i, j) ≠ 0 := by
        change (ei i + ej i) * (ei j + ej j) - ei i * ei j - ej i * ej j ≠ 0
        by_cases hij : i = j
        · subst hij; simp [ei, ej]; norm_num
        · simp [ei, ej, Pi.single_apply, hij, Ne.symm hij]
      exact (mul_eq_zero.1 h3).resolve_right this
    · intro s _ hs
      induction s using Sym2.ind with
      | _ k l =>
        have : T (ei + ej) s(k, l) - T ei s(k, l) - T ej s(k, l) = ei k * ej l + ej k * ei l := by
          change (ei k + ej k) * (ei l + ej l) - ei k * ei l - ej k * ej l = _
          ring
        rw [this]
        rw [Ne, Sym2.eq_iff, not_or, not_and, not_and] at hs
        simp only [ei, ej, Pi.single_apply]
        by_cases h1 : k = i <;> by_cases h2 : l = j <;> by_cases h3 : k = j <;> by_cases h4 : l = i <;>
          simp_all
    · simp

lemma finrank_products (hN : 0 < N) (W : Submodule ℝ (V L)) :
    Module.finrank ℝ (products (dotP L N) W)
      = (Module.finrank ℝ W + 1).choose 2 := by
  let b := Module.finBasis ℝ W
  have hspan : products (dotP L N) W = Submodule.span ℝ (Set.range (sqp N fun i => (b i : V L))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have eu : u = ∑ i, b.repr ⟨u, hu⟩ i • (b i : V L) := by
        have := congrArg W.subtype (b.sum_repr ⟨u, hu⟩)
        rw [map_sum] at this
        exact this.symm
      have ev : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : V L) := by
        have := congrArg W.subtype (b.sum_repr ⟨v, hv⟩)
        rw [map_sum] at this
        exact this.symm
      rw [eu, ev]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s(j, i), rfl⟩))
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      induction s using Sym2.ind with
      | _ i j => exact Submodule.subset_span ⟨_, (b i).2, _, (b j).2, rfl⟩
  rw [hspan, finrank_span_eq_card (sqp_independent hN b), Sym2.card, Fintype.card_fin]

lemma finrank_V : Module.finrank ℝ (V L) = 2 * L := by
  simp [V, Module.finrank_prod, ZMod.card]; ring

lemma finrank_shiftInv : Module.finrank ℝ (shiftInv L) = 2 * L - 1 := by
  let φ : V L →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑ j, u.1 j
      map_add' := fun u v => by simp [sum_add_distrib]
      map_smul' := fun c u => by simp [mul_sum] }
  have hk : shiftInv L = LinearMap.ker φ := by ext u; rfl
  have hr : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun x => ⟨x • q 0, ?_⟩
    change ∑ j, (x • q 0 : V L).1 j = x
    simp [q, Pi.single_apply]
  have := LinearMap.finrank_range_add_finrank_ker φ
  rw [hr, finrank_top, Module.finrank_self, finrank_V] at this
  rw [hk]; omega

/-- Massive case: dimension `L (2L + 1)`. -/
theorem finrank_generated_massive (hL : 3 ≤ L) (hN : 0 < N) {m : ℝ} (hm : m ≠ 0) :
    Module.finrank ℝ (generated (Set.range (energy (L := L) N m))) = L * (2 * L + 1) := by
  rw [generated_energy hL, finrank_products hN, visible, if_neg hm, finrank_top, finrank_V,
    Nat.choose_two_right]
  rw [Nat.add_sub_cancel, show (2 * L + 1) * (2 * L) = (L * (2 * L + 1)) * 2 by ring]
  exact Nat.mul_div_cancel _ (by norm_num)

/-- Massless case: dimension `L (2L - 1)`. -/
theorem finrank_generated_massless (hL : 3 ≤ L) (hN : 0 < N) :
    Module.finrank ℝ (generated (Set.range (energy (L := L) N 0))) = L * (2 * L - 1) := by
  rw [generated_energy hL, finrank_products hN, visible, if_pos rfl, finrank_shiftInv,
    Nat.choose_two_right, Nat.add_sub_cancel, show 2 * L - 1 + 1 = 2 * L by omega,
    show 2 * L * (2 * L - 1) = (L * (2 * L - 1)) * 2 by ring]
  exact Nat.mul_div_cancel _ (by norm_num)

/-! ### Symmetry: the massive case gives every `O(N)`-invariant quadratic polynomial -/

/-- Rotation of the `N` fields by a matrix `A`. -/
noncomputable def rot (A : Matrix (Fin N) (Fin N) ℝ) : Obs L N →ₐ[ℝ] Obs L N :=
  aeval fun s => ∑ b, C (A s.2 b) * X (s.1, b)

lemma rot_form (A : Matrix (Fin N) (Fin N) ℝ) (a : Fin N) (u : V L) :
    rot A (form a u) = ∑ b, C (A a b) * form b u := by
  have h : ∀ j, rot A (u.1 j • X (Sum.inl j, a) + u.2 j • X (Sum.inr j, a) : Obs L N)
      = ∑ b, C (A a b) * (u.1 j • X (Sum.inl j, b) + u.2 j • X (Sum.inr j, b)) := by
    intro j
    simp only [map_add, map_smul, rot, aeval_X, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [smul_eq_C_mul]; ring
  rw [form_apply, map_sum, sum_congr rfl fun j _ => h j, Finset.sum_comm]
  exact sum_congr rfl fun b _ => by rw [form_apply, mul_sum]

lemma rot_dotP {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.transpose * A = 1) (u v : V L) :
    rot A (dotP L N u v) = dotP L N u v := by
  simp only [dotP_apply, map_sum, map_mul, rot_form]
  have h : ∀ b c, ∑ a, A a b * A a c = if b = c then 1 else 0 := fun b c => by
    have := congrFun (congrFun hA b) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ a, (∑ b, C (A a b) * form b u) * ∑ c, C (A a c) * form c v
      = ∑ b, ∑ c, C (∑ a, A a b * A a c) * (form b u * form c v) := by
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_mul_sum _ _ _ _, Finset.sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [map_sum, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [C_mul]; ring
    _ = ∑ b, form b u * form b v := by simp [h]

/-- Basis form attached to a variable. -/
def E (z : ZMod L ⊕ ZMod L) : V L := Sum.elim q p z

lemma form_E (a : Fin N) (z : ZMod L ⊕ ZMod L) : form a (E z) = (X (z, a) : Obs L N) := by
  rcases z with j | j
  · exact form_q a j
  · exact form_p a j

/-- Action of `A` on points. -/
def act (A : Matrix (Fin N) (Fin N) ℝ) (x : Var L N → ℝ) : Var L N → ℝ :=
  fun s => ∑ b, A s.2 b * x (s.1, b)

lemma eval_rot (A : Matrix (Fin N) (Fin N) ℝ) (x : Var L N → ℝ) (f : Obs L N) :
    eval x (rot A f) = eval (act A x) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [rot]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f s hf => rw [map_mul, map_mul, map_mul, hf]; simp [rot, act]

/-- A homogeneous quadratic polynomial has a symmetric coefficient matrix. -/
lemma quadratic_form {f : Obs L N} (hf : f.IsHomogeneous 2) :
    ∃ K : Var L N → Var L N → ℝ, (∀ s t, K s t = K t s) ∧
      f = C (1/2) * ∑ s, ∑ t, C (K s t) * (X s * X t) := by
  have h0 : ∀ s t, ∃ c : ℝ, pderiv t (pderiv s f) = C c := by
    intro s t
    have h1 : (pderiv t (pderiv s f)).IsHomogeneous 0 := (hf.pderiv (i := s)).pderiv (i := t)
    exact ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 h1)⟩
  choose c hc using h0
  have e1 : ∀ s, pderiv s f = ∑ t, X t * C (c s t) := by
    intro s
    have := (hf.pderiv (i := s)).sum_X_mul_pderiv
    simp only [hc] at this
    simpa using this.symm
  have e2 : (2:ℕ) • f = ∑ s, X s * ∑ t, X t * C (c s t) := by
    rw [← hf.sum_X_mul_pderiv]; exact sum_congr rfl fun s _ => by rw [e1]
  refine ⟨fun s t => (c s t + c t s) / 2, fun s t => by simp only [add_comm], ?_⟩
  have e3 : ∑ s, ∑ t, (C (c t s) * (X s * X t) : Obs L N)
      = ∑ s, ∑ t, C (c s t) * (X s * X t) := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e4 : ∑ s, ∑ t, (C ((c s t + c t s) / 2) * (X s * X t) : Obs L N)
      = C (1/2) * (∑ s, ∑ t, C (c s t) * (X s * X t) + ∑ s, ∑ t, C (c t s) * (X s * X t)) := by
    simp only [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [show ∀ a b : ℝ, (a + b) / 2 = 1/2 * (a + b) from fun a b => by ring, C_mul, C_add]; ring
  have e5 : ∑ s, X s * ∑ t, X t * C (c s t) = ∑ s, ∑ t, (C (c s t) * (X s * X t) : Obs L N) := by
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e4, e3, ← e5, ← e2]
  have : (C (1/2) * (C (1/2) * (2 • f + 2 • f)) : Obs L N) = C (1/2 * (1/2) * 4) * f := by
    rw [C_mul, C_mul, show (C (4:ℝ) : Obs L N) = 4 from map_ofNat C 4]; ring
  rw [this]; norm_num

/-- **Massive case, symmetry form.** The span of all products `u · v` is the space of quadratic
polynomials that no rotation or reflection of the `N` fields changes. -/
theorem mem_products_top_iff (f : Obs L N) :
    f ∈ products (dotP L N) (⊤ : Submodule ℝ (V L)) ↔
      f.IsHomogeneous 2 ∧ ∀ A ∈ Matrix.orthogonalGroup (Fin N) ℝ, rot A f = f := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨u, -, v, -, rfl⟩ := hf
      refine ⟨?_, fun A hA => rot_dotP (by simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).1 hA) u v⟩
      have h1 : ∀ (a : Fin N) (u : V L), (form a u : Obs L N).IsHomogeneous 1 := by
        intro a u
        rw [form_apply]
        refine IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.add ?_ ?_ <;>
          · rw [smul_eq_C_mul]
            simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X ℝ _)
      rw [dotP_apply]
      exact IsHomogeneous.sum _ _ _ fun a _ => (h1 a u).mul (h1 a v)
    | zero => exact ⟨isHomogeneous_zero _ _ _, fun _ _ => map_zero _⟩
    | add f g _ _ hf hg =>
      exact ⟨hf.1.add hg.1, fun A hA => by rw [map_add, hf.2 A hA, hg.2 A hA]⟩
    | smul c f _ hf =>
      refine ⟨?_, fun A hA => by rw [map_smul, hf.2 A hA]⟩
      rw [smul_eq_C_mul]; simpa using (isHomogeneous_C _ c).mul hf.1
  · rintro ⟨h2, hinv⟩
    obtain ⟨K, hK, hf⟩ := quadratic_form h2
    -- polarisation
    let β : (Var L N → ℝ) → (Var L N → ℝ) → ℝ := fun x y => ∑ s, ∑ t, K s t * (x s * y t)
    have hQ : ∀ x, eval x f = 1/2 * β x x := by
      intro x; conv_lhs => rw [hf]
      simp [β]
    have hsymm : ∀ x y, β x y = β y x := by
      intro x y
      change ∑ s, ∑ t, K s t * (x s * y t) = ∑ s, ∑ t, K s t * (y s * x t)
      rw [Finset.sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hK]; ring
    have hadd : ∀ x y, β (x + y) (x + y) = β x x + β y y + 2 * β x y := by
      intro x y
      have : β (x + y) (x + y) = β x x + β y y + β x y + β y x := by
        simp only [β, ← sum_add_distrib, Pi.add_apply]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [this, hsymm y x]; ring
    have hβ : ∀ A ∈ Matrix.orthogonalGroup (Fin N) ℝ, ∀ x y, β (act A x) (act A y) = β x y := by
      intro A hA x y
      have h1 : ∀ x, β (act A x) (act A x) = β x x := by
        intro x
        have a := hQ (act A x)
        rw [← eval_rot, hinv A hA, hQ x] at a
        linarith
      have h3 : act A (x + y) = act A x + act A y := by
        ext s; simp [act, mul_add, sum_add_distrib]
      have := h1 (x + y)
      rw [h3, hadd, hadd, h1, h1] at this
      linarith
    have hbasis : ∀ s t, β (Pi.single s 1) (Pi.single t 1) = K s t := by
      intro s t
      simp only [β]
      rw [Finset.sum_eq_single s (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp),
        Finset.sum_eq_single t (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
      simp
    -- signed permutations of the fields
    let sp : Equiv.Perm (Fin N) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
      fun σ ε => Matrix.of fun i j => if σ i = j then ε i else 0
    have hsp : ∀ σ ε, (∀ i, ε i * ε i = 1) → sp σ ε ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
      intro σ ε hε
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [sp, Matrix.mul_apply, Matrix.star_eq_conjTranspose, hε]
      · simp [sp, Matrix.mul_apply, Matrix.star_eq_conjTranspose, hij, Matrix.one_apply,
          Ne.symm hij]
    have hact : ∀ (σ : Equiv.Perm (Fin N)) ε z a,
        act (sp σ ε) (Pi.single (z, σ a) 1) = ε a • (Pi.single (z, a) 1 : Var L N → ℝ) := by
      intro σ ε z a
      ext ⟨w, b⟩
      by_cases hz : w = z <;> by_cases hb : b = a <;>
        simp [act, sp, Pi.single_apply, hz, hb]
    have hsmul : ∀ (c e : ℝ) x y, β (c • x) (e • y) = c * e * β x y := by
      intro c e x y
      simp only [β, mul_sum, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have hgen : ∀ (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℝ), (∀ i, ε i * ε i = 1) →
        ∀ z w a b, K (z, σ a) (w, σ b) = ε a * ε b * K (z, a) (w, b) := by
      intro σ ε hε z w a b
      rw [← hbasis (z, σ a), ← hβ _ (hsp σ ε hε), hact, hact, hsmul, hbasis]
    have off : ∀ z w a b, a ≠ b → K (z, a) (w, b) = 0 := by
      intro z w a b hab
      have := hgen 1 (fun i => if i = a then -1 else 1) (fun i => by split_ifs <;> norm_num) z w a b
      simp [Ne.symm hab] at this
      linarith
    have diag : ∀ z w a b, K (z, a) (w, a) = K (z, b) (w, b) := by
      intro z w a b
      have := hgen (Equiv.swap a b) (fun _ => 1) (fun _ => by norm_num) z w b b
      simpa using this
    have hsum : f = C (1/2) * ∑ z, ∑ w, ∑ a, C (K (z, a) (w, a)) * (X (z, a) * X (w, a)) := by
      conv_lhs => rw [hf]
      congr 1
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · intro b _ hb; rw [off _ _ _ _ (Ne.symm hb)]; simp
      · simp
    rw [hsum, ← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z _ => Submodule.sum_mem _ fun w _ => ?_)
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp
    · have : ∑ a, C (K (z, a) (w, a)) * (X (z, a) * X (w, a))
          = K (z, ⟨0, hN⟩) (w, ⟨0, hN⟩) • dotP L N (E z) (E w) := by
        rw [dotP_apply, smul_eq_C_mul, mul_sum]
        exact sum_congr rfl fun a _ => by rw [form_E, form_E, diag z w a ⟨0, hN⟩]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩)

/-- For `m ≠ 0`, the energies generate exactly the `O(N)`-invariant quadratic polynomials. -/
theorem generated_massive_iff (hL : 3 ≤ L) {m : ℝ} (hm : m ≠ 0) (f : Obs L N) :
    f ∈ generated (Set.range (energy (L := L) N m)) ↔
      f.IsHomogeneous 2 ∧ ∀ A ∈ Matrix.orthogonalGroup (Fin N) ℝ, rot A f = f := by
  rw [generated_energy hL, visible, if_neg hm, mem_products_top_iff]

end concrete
end EnergyDensity

#print axioms EnergyDensity.generated_energy
#print axioms EnergyDensity.finrank_generated_massive
#print axioms EnergyDensity.finrank_generated_massless
#print axioms EnergyDensity.generated_massive_iff
