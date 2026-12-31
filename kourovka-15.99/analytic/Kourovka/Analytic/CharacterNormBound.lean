import Kourovka.Analytic.CharacterCRT
import Kourovka.Analytic.ReducedDenominator

namespace Kourovka.Analytic.FiniteFourier
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]

theorem unitSet_card (q : ℕ) [NeZero q] :
    (unitSet q).card = q.totient := by
  classical
  rw [← ZMod.card_units_eq_totient]
  let e : {x : ZMod q // IsUnit x} ≃ (ZMod q)ˣ :=
    (Equiv.ofBijective (fun u : (ZMod q)ˣ => (⟨u.val,u.isUnit⟩ : {x : ZMod q // IsUnit x}))
      ⟨fun a b h => Units.ext (congrArg Subtype.val h), fun x => by
        obtain ⟨u,hu⟩ := x.property
        exact ⟨u,Subtype.ext hu⟩⟩).symm
  rw [← Fintype.card_congr e]
  simp [unitSet,Fintype.card_subtype]

theorem norm_stdAddChar (q : ℕ) [NeZero q] (x : ZMod q) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  simp

theorem char_ap_split_bound (h : m.Coprime n) (hsq : Squarefree n)
    (S : Finset (ZMod m)) (hS : S ⊆ unitSet m)
    (k : ZMod (m*n)) (hk : IsUnit (sndCRT h k)) :
    ‖∑ r ∈ joinedAllowed h (fun _ : Unit => S) (fun _ : Unit => unitSet n) (),
      ZMod.stdAddChar (k*r)‖ ≤ (m.totient : ℝ) := by
  let km : ZMod (m*n) →+ ZMod (m*n) := {
    toFun := fun r => k*r
    map_zero' := mul_zero _
    map_add' := fun x y => mul_add _ _ _ }
  let ψ := ZMod.stdAddChar.compAddMonoidHom km
  change ‖∑ r ∈ _, ψ r‖ ≤ _
  rw [char_sum_crt h ψ S (unitSet n),norm_mul]
  have hinj : Function.Injective (ψ.compAddMonoidHom (rightEmbed h)) := by
    intro x y he
    have he' : k * rightEmbed h x = k * rightEmbed h y :=
      ZMod.injective_stdAddChar he
    have hr := congrArg (sndCRT h) he'
    simp only [map_mul] at hr
    have hh (z : ZMod n) : sndCRT h (rightEmbed h z) = z := by
      simp [sndCRT,rightEmbed]
    rw [hh,hh] at hr
    exact hk.mul_left_cancel hr
  have hr := squarefree_unit_sum_norm n hsq (ψ.compAddMonoidHom (rightEmbed h)) hinj
  change ‖∑ y ∈ unitSet n, ψ (rightEmbed h y)‖ = 1 at hr
  rw [hr,mul_one]
  calc
    _ ≤ ∑ x ∈ S, ‖ψ (leftEmbed h x)‖ := norm_sum_le _ _
    _ = S.card := by simp [ψ,km,norm_stdAddChar]
    _ ≤ (m.totient : ℝ) := by exact_mod_cast (unitSet_card m ▸ Finset.card_le_card hS)

theorem normalized_char_ap_bound (h : m.Coprime n) (hsq : Squarefree n)
    (m₀ k : ℕ) (hmod : m₀∣m) (hk : k.Coprime n) :
    ‖(((m*n).totient : ℂ)⁻¹ * ∑ r ∈ apAllowed (m*n) (fun _ : Unit => m₀) (),
      ZMod.stdAddChar ((k : ZMod (m*n))*r))‖ ≤ (n.totient : ℝ)⁻¹ := by
  classical
  have hgm := Nat.gcd_eq_right hmod
  have hgn := (h.symm.of_dvd_right hmod).gcd_eq_one
  have hright : apAllowed n (fun _ : Unit => m₀) () = unitSet n := by
    ext r
    rw [mem_apAllowed]
    simp [unitSet,hgn,Nat.modEq_one]
  have hleft : apAllowed m (fun _ : Unit => m₀) () ⊆ unitSet m := by
    intro r hr
    simpa [unitSet] using ((mem_apAllowed _ _ _).mp hr).1
  have hunit : IsUnit (sndCRT h (k : ZMod (m*n))) := by
    rw [map_natCast]
    exact (ZMod.isUnit_iff_coprime k n).mpr hk
  rw [apAllowed_crt h]
  have hb := char_ap_split_bound h hsq _ hleft (k : ZMod (m*n)) hunit
  have hrfun : apAllowed n (fun _ : Unit => m₀) = (fun _ : Unit => unitSet n) := by
    funext u; cases u; exact hright
  have hlfun : apAllowed m (fun _ : Unit => m₀) = (fun _ : Unit => apAllowed m (fun _ : Unit => m₀) ()) := by
    funext u; cases u; rfl
  rw [hrfun] at ⊢
  rw [← hlfun] at hb
  rw [norm_mul,norm_inv,Complex.norm_natCast,Nat.totient_mul h,Nat.cast_mul]
  calc
    _ ≤ ((m.totient : ℝ) * (n.totient : ℝ))⁻¹ * (m.totient : ℝ) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (by positivity))
    _ = (n.totient : ℝ)⁻¹ := by
      have hm : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
      have hn : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
      field_simp

#print axioms normalized_char_ap_bound
#print axioms char_ap_split_bound
end Kourovka.Analytic.FiniteFourier
