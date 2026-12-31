import Kourovka.R8KernelRestriction
import Mathlib.Tactic.Group

/-! An activated irreducible root has no outgoing invariant hom:
its whole kernel consists of commutators with the activating actor.
This lemma is abstract and independent of the free-root orbit count. -/
namespace Kourovka1599.R8BlockedActor
variable {K B : Type*} [Group K] [Finite K] [Group B]
theorem difference_surjective (s : MulAut K) (h : ∀ g : K,s g=g → g=1) :
    Function.Surjective (fun g : K => s g*g⁻¹) := by
  apply Finite.surjective_of_injective
  intro a b hab
  have he : s a * a⁻¹ = s b * b⁻¹ := hab
  have hf : s (b⁻¹*a)=b⁻¹*a := by
    rw [map_mul,map_inv]
    calc
      (s b)⁻¹*s a = (s b)⁻¹*(s a*a⁻¹)*a := by group
      _ = (s b)⁻¹*(s b*b⁻¹)*a := by rw [he]
      _ = b⁻¹*a := by group
  have hh := h _ hf
  exact inv_mul_eq_one.mp hh |>.symm

theorem invariant_hom_trivial (s : MulAut K) (h : ∀ g : K,s g=g → g=1)
    (f : K →* B) (hf : ∀ k : K,f (s k)=f k) : f=1 := by
  ext k
  obtain ⟨g,hg⟩ := difference_surjective s h k
  rw [← hg,map_mul,map_inv,hf,mul_inv_cancel]
  rfl

#print axioms difference_surjective
#print axioms invariant_hom_trivial
end Kourovka1599.R8BlockedActor
