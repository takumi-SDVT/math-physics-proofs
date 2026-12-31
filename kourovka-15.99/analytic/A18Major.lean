import Final
import A18APBase
open A17 Real FourierTransform
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace A18
variable {m d : ℕ} [NeZero m] [NeZero d] {X δ T β : ℝ}
def hat (δ : ℝ) := 𝓕 (fun u => (b u : ℂ)) (-δ)
def E (h : m ∣ d) (β T X δ : ℝ) :=
  B d + ∑ χ : Ch d, ‖coef h (phase h β) χ‖ * (B d + Raw.err932N χ.conductor T δ X * X)
theorem schar (χ : Ch d) (X γ : ℝ) :
    (∑' n, tw χ X γ n) = Schar χ (fun n => ((Λ n * phi (n / X) : ℝ) : ℂ)) γ := by
  apply tsum_congr
  intro n
  unfold tw w W K phi
  ring_nf
open scoped Classical in
theorem primitive (major : R12Major) (hx : 1 ≤ X) (ht : max (10*π*|δ|) 50 ≤ T)
    (χ : Ch d) :
    ‖(∑' n, tw χ X (δ/X) n) - (if χ = 1 then hat δ * X else 0)‖ ≤
      B d + Raw.err932N χ.conductor T δ X * X := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have g := major hx δ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive ht
  simp only [← schar, ← DirichletCharacter.eq_one_iff_conductor_eq_one] at g
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (correction (by linarith : 0 < X) χ (δ/X)) g)
theorem majorB (major : R12Major) (h : m ∣ d) (hp : ∃ k : ℕ, (d:ℝ)*β = k)
    (hx : 1 ≤ X) (ht : max (10*π*|δ|) 50 ≤ T) :
    ‖S m b X (β+δ/X) - X * C h β * hat δ‖ ≤ E h β T X δ := by
  classical
  have xp : 0 < X := by linarith
  have eb := bound xp (en xp m d (β+δ/X))
  let a := coef h (phase h β)
  let M := fun χ : Ch d => if χ = 1 then hat δ * X else 0
  let F := fun χ : Ch d => ∑' n, tw χ X (δ/X) n
  have z : ∑ χ, a χ * M χ = X * C h β * hat δ := by
    simp [M, mul_ite, a, principal]
    <;> ring
  rw [expansion h xp hp, ← z, add_comm, add_sub_assoc, ← Finset.sum_sub_distrib]
  apply (norm_add_le _ _).trans
  apply add_le_add eb
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
  change ‖a χ * F χ - a χ * M χ‖ ≤ _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (primitive major hx ht χ) (norm_nonneg _)
theorem dpos (m c Q : ℕ) [NeZero m] (hq : 0 < Q) : NeZero (D m c Q) := by
  exact ⟨(Nat.lcm_pos (NeZero.pos m) (Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left Q c))
    (Nat.gcd_pos_of_pos_left c hq))).ne'⟩
theorem rationalB (major : R12Major) (c A Q : ℕ) (hq : 0 < Q)
    (hx : 1 ≤ X) (ht : max (10*π*|δ|) 50 ≤ T) :
    letI := dpos m c Q hq
    let h : m ∣ D m c Q := Nat.dvd_lcm_left _ _
    let β := c * (A:ℝ) / Q
    ‖S m b X (β+δ/X) - X * C h β * hat δ‖ ≤ E h β T X δ := by
  letI := dpos m c Q hq
  exact majorB (d:=D m c Q) major (Nat.dvd_lcm_left _ _) (period c A Q hq) hx ht
#print axioms schar
#print axioms primitive
#print axioms majorB
#print axioms rationalB
end A18
