import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
Duet draft (local fact L2). A finite `x`-group `Q` acting on a finite group `P` by automorphisms,
with `x ∤ |Φ(P)|`, acts trivially on `P` as soon as it acts trivially on `P / Φ(P)`.
(Coprime case of Burnside's basis theorem; proof: every coset of `Φ(P)` contains a fixed point,
so the fixed subgroup together with `Φ(P)` generates `P`, and `Φ(P)` is non-generating.)
-/

namespace Kourovka1599

open Subgroup

variable {P Q : Type*} [Group P] [Finite P] [Group Q] [Finite Q] [MulDistribMulAction Q P]

theorem smul_mem_frattini (q : Q) {f : P} (hf : f ∈ frattini P) : q • f ∈ frattini P := by
  have h := (inferInstance : (frattini P).Characteristic).fixed
    (MulDistribMulAction.toMulAut Q P q)
  rw [← h] at hf
  exact hf

/-- The twisted action of `Q` on `Φ(P)` attached to `g`, when every `q` fixes the coset `gΦ`. -/
def twistAction (g : P) (hg : ∀ q : Q, g⁻¹ * (q • g) ∈ frattini P) :
    MulAction Q (frattini P) where
  smul q f := ⟨g⁻¹ * (q • (g * f)), by
    rw [smul_mul', ← mul_assoc]
    exact mul_mem (hg q) (smul_mem_frattini q f.2)⟩
  one_smul f := by
    apply Subtype.ext
    show g⁻¹ * ((1 : Q) • (g * f)) = f
    rw [one_smul, inv_mul_cancel_left]
  mul_smul q₁ q₂ f := by
    apply Subtype.ext
    show g⁻¹ * ((q₁ * q₂) • (g * f)) = g⁻¹ * (q₁ • (g * (g⁻¹ * (q₂ • (g * f)))))
    rw [mul_inv_cancel_left, mul_smul]

theorem trivial_of_trivial_on_frattini {x : ℕ} [Fact x.Prime] (hQ : IsPGroup x Q)
    (hΦ : ¬ x ∣ Nat.card (frattini P))
    (h : ∀ (q : Q) (g : P), g⁻¹ * (q • g) ∈ frattini P) :
    ∀ (q : Q) (g : P), q • g = g := by
  -- the fixed-point subgroup
  set F : Subgroup P := FixedPoints.subgroup Q P
  have hF : F ⊔ frattini P = ⊤ := by
    rw [eq_top_iff]
    intro g _
    let _ := twistAction (Q := Q) g (h · g)
    obtain ⟨f, hf⟩ := hQ.nonempty_fixed_point_of_prime_not_dvd_card (frattini P) hΦ
    have hfix : g * f ∈ F := by
      intro q
      have := congrArg Subtype.val (hf q)
      change g⁻¹ * (q • (g * f)) = f at this
      calc q • (g * (f : P)) = g * (g⁻¹ * (q • (g * f))) := by rw [mul_inv_cancel_left]
        _ = g * f := by rw [this]
    have : g = (g * f) * (f : P)⁻¹ := by rw [mul_inv_cancel_right]
    rw [this]
    exact mul_mem (mem_sup_left hfix) (mem_sup_right (inv_mem f.2))
  have hFtop : F = ⊤ := frattini_nongenerating hF
  intro q g
  have : g ∈ F := hFtop ▸ mem_top g
  exact this q

#print axioms trivial_of_trivial_on_frattini

end Kourovka1599
