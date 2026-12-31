import Kourovka.Analytic.CharacterNormBound
import Kourovka.Analytic.ActualCoeffBound

namespace Kourovka.Analytic.FiniteFourier
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]

theorem apAllowed_self (q : ℕ) [NeZero q] :
    apAllowed q (fun _ : Unit => q) () = {1} := by
  classical
  ext r
  rw [mem_apAllowed,Finset.mem_singleton,Nat.gcd_self,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,Nat.cast_one]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ isUnit_one,h⟩⟩

theorem normalized_char_ap_exact (h : m.Coprime n) (hsq : Squarefree n)
    (k : ℕ) (hk : k.Coprime n) :
    ‖(((m*n).totient : ℂ)⁻¹ * ∑ r ∈ apAllowed (m*n) (fun _ : Unit => m) (),
      ZMod.stdAddChar ((k : ZMod (m*n))*r))‖ = ((m*n).totient : ℝ)⁻¹ := by
  classical
  have hright : apAllowed n (fun _ : Unit => m) () = unitSet n := by
    ext r
    rw [mem_apAllowed]
    simp [unitSet,h.symm.gcd_eq_one,Nat.modEq_one]
  let kk : ZMod (m*n) := k
  let km : ZMod (m*n) →+ ZMod (m*n) := {
    toFun := fun r => kk*r
    map_zero' := mul_zero _
    map_add' := fun x y => mul_add _ _ _ }
  let ψ := ZMod.stdAddChar.compAddMonoidHom km
  change ‖(((m*n).totient : ℂ)⁻¹ * ∑ r ∈ apAllowed (m*n) (fun _ : Unit => m) (), ψ r)‖ = _
  rw [apAllowed_crt h]
  have hlfun : apAllowed m (fun _ : Unit => m) = (fun _ : Unit => ({1} : Finset (ZMod m))) := by
    funext u; cases u; exact apAllowed_self m
  have hrfun : apAllowed n (fun _ : Unit => m) = (fun _ : Unit => unitSet n) := by
    funext u; cases u; exact hright
  rw [hlfun,hrfun,char_sum_crt h ψ,norm_mul,norm_inv,Complex.norm_natCast,norm_mul,Finset.sum_singleton]
  have hinj : Function.Injective (ψ.compAddMonoidHom (rightEmbed h)) := by
    intro x y he
    have he' : kk * rightEmbed h x = kk * rightEmbed h y := ZMod.injective_stdAddChar he
    have hr := congrArg (sndCRT h) he'
    simp only [map_mul] at hr
    have hh (z : ZMod n) : sndCRT h (rightEmbed h z) = z := by simp [sndCRT,rightEmbed]
    rw [hh,hh] at hr
    have hu : IsUnit (sndCRT h kk) := by
      unfold kk
      rw [map_natCast]
      exact (ZMod.isUnit_iff_coprime k n).mpr hk
    exact hu.mul_left_cancel hr
  have hr := squarefree_unit_sum_norm n hsq (ψ.compAddMonoidHom (rightEmbed h)) hinj
  change ‖∑ y ∈ unitSet n, ψ (rightEmbed h y)‖ = 1 at hr
  rw [hr]
  simp [ψ,km,norm_stdAddChar]

#print axioms normalized_char_ap_exact
end Kourovka.Analytic.FiniteFourier
