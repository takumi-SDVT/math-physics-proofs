import Lattice
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Complete reducibility via the Fischer inner product, and the main theorem for `sp(2L)`

`F f g = ∑ₘ m! fₘ gₘ`. Multiplication by a variable is adjoint to differentiation, so the space of
quadratics is closed under adjoints and invariant subspaces have invariant complements. -/

open Finset MvPolynomial PoissonCore

namespace EnergyDensity

variable {L : ℕ} [NeZero L] {N : ℕ}

/-- `m! = ∏ᵢ (mᵢ)!`. -/
noncomputable def wt (m : Var L N →₀ ℕ) : ℝ := ∏ i, ((m i).factorial : ℝ)

lemma wt_pos (m : Var L N →₀ ℕ) : 0 < wt m := prod_pos fun _ _ => by positivity

lemma wt_succ (m : Var L N →₀ ℕ) (i : Var L N) :
    wt (m + Finsupp.single i 1) = (m i + 1) * wt m := by
  classical
  rw [wt, wt, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ← mul_assoc]
  congr 1
  · simp [Nat.factorial_succ]
  · refine prod_congr rfl fun j hj => ?_
    simp [Finsupp.single_apply, (ne_of_mem_erase hj).symm]

/-- The Fischer inner product. -/
noncomputable def F : Obs L N →ₗ[ℝ] Obs L N →ₗ[ℝ] ℝ :=
  (basisMonomials (Var L N) ℝ).constr ℝ fun m => wt m • lcoeff ℝ m

lemma F_monomial (m : Var L N →₀ ℕ) (a : ℝ) (g : Obs L N) :
    F (monomial m a) g = a * (wt m * g.coeff m) := by
  have h : (monomial m a : Obs L N) = a • basisMonomials (Var L N) ℝ m := by
    simp [smul_monomial]
  rw [h, map_smul, F, Module.Basis.constr_basis]
  simp [lcoeff_apply]

lemma F_symm (f g : Obs L N) : F f g = F g f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    induction g using MvPolynomial.induction_on' with
    | monomial n b =>
      classical
      rw [F_monomial, F_monomial, coeff_monomial, coeff_monomial]
      by_cases h : m = n
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq]
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq]

lemma F_self (f : Obs L N) : F f f = ∑ m ∈ f.support, wt m * f.coeff m ^ 2 := by
  have h : F f f = F (∑ m ∈ f.support, monomial m (f.coeff m)) f := by rw [← f.as_sum]
  rw [h, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [F_monomial]; ring

lemma F_pos {f : Obs L N} (h : F f f = 0) : f = 0 := by
  rw [F_self, sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg (wt_pos m).le (sq_nonneg _)] at h
  ext m
  by_cases hm : m ∈ f.support
  · have := h m hm
    simpa [(wt_pos m).ne'] using this
  · simpa using hm

lemma F_X (i : Var L N) (f g : Obs L N) : F (X i * f) g = F f (pderiv i g) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [X, monomial_mul, one_mul, add_comm, F_monomial, F_monomial, wt_succ, coeff_pderiv]
    ring
  | add p q hp hq => rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]

/-- The rotation `(q,p) ↦ (-p,q)` on linear forms. -/
def rotJ (u : V L) : V L := (-u.2, u.1)

lemma F_form (a : Fin N) (u : V L) (f g : Obs L N) :
    F (form a u * f) g = - F f (poisson (form a (rotJ u)) g) := by
  have e : poisson (form a (rotJ u)) g
      = - ∑ j, (u.1 j • pderiv (Sum.inl j, a) g + u.2 j • pderiv (Sum.inr j, a) g) := by
    rw [poisson_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [pderiv_inl_form, pderiv_inr_form, rotJ]
    rw [sum_eq_single a (fun b _ hb => by simp [hb.symm]) (by simp)]
    simp only [if_true, Pi.neg_apply, smul_eq_C_mul, map_neg]; ring
  rw [e, map_neg, neg_neg, form_apply, sum_mul]
  simp only [map_sum, LinearMap.sum_apply, add_mul, smul_mul_assoc, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, F_X]

lemma F_form' (a : Fin N) (u : V L) (f g : Obs L N) :
    F (poisson (form a u) f) g = F f (form a (rotJ u) * g) := by
  have : rotJ (rotJ u) = -u := by ext <;> simp [rotJ]
  rw [F_symm f, F_form, this, map_neg, map_neg, LinearMap.neg_apply, map_neg, neg_neg, F_symm]

/-- The adjoint of `{u·v, ·}` is `-{Ju·Jv, ·}`. -/
lemma F_dot (u v : V L) (f g : Obs L N) :
    F (poisson (dotP L N u v) f) g = - F f (poisson (dotP L N (rotJ u) (rotJ v)) g) := by
  simp only [dotP_apply, map_sum, LinearMap.sum_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [poisson_mul_left, map_add, LinearMap.add_apply]
  rw [F_form, F_form, F_form', F_form']
  ring

/-! ## Invariant complements -/

lemma G_homog : G (dotP L N) ≤ homogeneousSubmodule (Var L N) ℝ 2 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, rfl⟩
  have h1 : ∀ (a : Fin N) (u : V L), (form a u).IsHomogeneous 1 := by
    intro a u
    rw [form_apply]
    refine IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.add ?_ ?_ <;>
    · rw [smul_eq_C_mul]; simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X ℝ _)
  exact IsHomogeneous.sum _ _ _ fun a _ => (h1 a u).mul (h1 a v)

lemma pow_homog (k : ℕ) : G (dotP L N) ^ k ≤ homogeneousSubmodule (Var L N) ℝ (2 * k) := by
  induction k with
  | zero =>
    rw [pow_zero, Submodule.one_le]; exact isHomogeneous_one _ _
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one]
    exact (mul_le_mul' ih G_homog).trans (homogeneousSubmodule_mul _ _)

instance (k : ℕ) : FiniteDimensional ℝ (J (dotP L N) k) := by
  have h : FiniteDimensional ℝ (homogeneousSubmodule (Var L N) ℝ (2 * (k + 1 + 1))) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ _)
  exact Submodule.finiteDimensional_of_le ((J_le_pow setup k).trans (pow_homog _))

/-- Invariant finite-dimensional spaces split into brackets and central elements. -/
lemma split_invariant (X : Submodule ℝ (Obs L N)) [FiniteDimensional ℝ X]
    (hX : ∀ g ∈ G (dotP L N), ∀ x ∈ X, poisson g x ∈ X) :
    X ≤ ad poisson (dotP L N) X ⊔ Z poisson (dotP L N) := by
  intro y hy
  have hU : ad poisson (dotP L N) X ≤ X := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, x, hx, rfl⟩; exact hX g hg x hx
  let Fx : LinearMap.BilinForm ℝ X := LinearMap.BilinForm.restrict F X
  let U : Submodule ℝ X := (ad poisson (dotP L N) X).comap X.subtype
  have refl : Fx.IsRefl := fun a b h => by
    change F (b : Obs L N) a = 0; rw [F_symm]; exact h
  have nd : (Fx.restrict U).Nondegenerate := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
      exact Subtype.ext (Subtype.ext (F_pos (hx x)))
  have c := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl nd
  obtain ⟨a, ha, z', hz, e⟩ := Submodule.mem_sup.1
    (c.sup_eq_top ▸ Submodule.mem_top (x := (⟨y, hy⟩ : X)))
  obtain ⟨z, hzX⟩ := z'
  have hy' : (a : Obs L N) + z = y := congrArg Subtype.val e
  rw [← hy']
  have horth : ∀ n ∈ ad poisson (dotP L N) X, F n z = 0 := fun n hn =>
    (LinearMap.BilinForm.mem_orthogonal_iff.1 hz) ⟨n, hU hn⟩ hn
  refine add_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right ?_)
  have key : ∀ u v, poisson (dotP L N u v) z = 0 := by
    intro u v
    refine F_pos ?_
    rw [F_dot, F_symm]
    have h : poisson (dotP L N (rotJ u) (rotJ v)) (poisson (dotP L N u v) z)
        ∈ ad poisson (dotP L N) X :=
      Submodule.subset_span ⟨_, dot_mem _ _, _, hX _ (dot_mem _ _) z hzX, rfl⟩
    rw [horth _ h, neg_zero]
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => obtain ⟨u, v, rfl⟩ := hx; exact key u v
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul r x _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]

lemma reducible : Reducible (poisson (L := L) (N := N)) (dotP L N) :=
  fun k => split_invariant _ (G_J setup k)

/-- **Quadratics and one kind of quartic.** For any number `N` of fields, the Lie algebra generated
under Poisson brackets by all `u·v` and all `(u·u)²` is `G + ∑ₖ {G, Jₖ}`, where `G` is the span of
the `u·v` and `Jₖ = P₂ Gᵏ` is the part of degree `2k+4` of the ideal generated by the `(u·u)²` in the
algebra generated by `G`. -/
theorem generated_quadratics_and_quartic (L N : ℕ) [NeZero L] :
    generated (bigSet L N)
      = G (dotP L N) ⊔ ⨆ k, ad poisson (dotP L N) (J (dotP L N) k) := by
  have h := generated_eq (setup (L := L) (N := N)) reducible
  rw [T] at h
  rw [← h, generated]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, G, P2, Submodule.span_le, bigSet, Set.union_subset_iff]

end EnergyDensity
#print axioms EnergyDensity.generated_quadratics_and_quartic
