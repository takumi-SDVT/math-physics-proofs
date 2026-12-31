import A18Projection
import Local
open A17Local
noncomputable section
namespace A18
variable {m d : ℕ} [NeZero d] [NeZero m] (h : m ∣ d)
def phase (β : ℝ) (r : H h) := e ((val h r).val * β)
def C (β : ℝ) := (d.totient : ℂ)⁻¹ * ∑ r : H h, e ((val h r).val * β)
theorem principal (β : ℝ) : coef h (phase h β) 1 = C h β := by
  simp [coef, val, phase, C, MulChar.one_apply_coe, div_eq_inv_mul]
theorem multiplier (β : ℝ) :
    ∑ χ : Ch d, ‖coef h (phase h β) χ‖ ≤ Real.sqrt ((d.totient : ℝ) / m.totient) :=
  l1 h _ (fun _ => norm_e _)
def D (m c Q : ℕ) := Nat.lcm m (Q / Q.gcd c)
theorem period (c A Q : ℕ) (hq : 0 < Q) :
    ∃ k : ℕ, (D m c Q : ℝ) * (c * (A:ℝ) / Q) = k := by
  obtain ⟨u,hu⟩ := Nat.dvd_lcm_right m (Q / Q.gcd c)
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right Q c
  have eq : D m c Q * c = Q * (u*v) := by
    unfold D
    rw [hu]
    calc
      _ = (Q / Q.gcd c * u) * (Q.gcd c * v) := by rw [← hv]
      _ = Q / Q.gcd c * Q.gcd c * (u*v) := by ring
      _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left Q c)]
  refine ⟨u*v*A, ?_⟩
  have er : (D m c Q : ℝ) * c = Q * ((u:ℝ)*v) := by exact_mod_cast eq
  push_cast
  rw [← mul_div_assoc, ← mul_assoc, er]
  field_simp
theorem phase_val {β : ℝ} (hp : ∃ k : ℕ, (d:ℝ)*β = k) (n : ℕ) :
    e (((n : ZMod d).val : ℝ)*β) = e (n*β) := by
  obtain ⟨k,hk⟩ := hp
  have hn : (n:ℝ)*β = (n%d : ℕ)*β + ((n/d*k : ℕ):ℝ) := by
    have t : ((n%d:ℕ):ℝ) + d*((n/d:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n d
    rw [Nat.cast_mul, ← hk]
    linear_combination -β*t
  rw [ZMod.val_natCast, hn, e_add]
  have en (a : ℕ) : e a = 1 := by
    rw [e, Complex.ofReal_natCast, mul_comm, Complex.exp_nat_mul_two_pi_mul_I]
  rw [en, mul_one]
theorem membership (r : H h) (n : ℕ) (he : val h r = (n : ZMod d)) :
    (n : ZMod m) = 1 := by
  have a : ZMod.unitsMap h r.val = 1 := r.property
  have b := congrArg Units.val a
  rw [ZMod.unitsMap_val, Units.val_one] at b
  change (ZMod.cast (val h r) : ZMod m) = 1 at b
  rwa [he, ZMod.cast_natCast h] at b
theorem project {β : ℝ} (hp : ∃ k : ℕ, (d:ℝ)*β = k) (n : ℕ) :
    ∑ χ : Ch d, coef h (phase h β) χ * χ (n : ZMod d) =
      if n.Coprime d ∧ (n : ZMod m) = 1 then e (n*β) else 0 := by
  rw [invert]
  split
  · rename_i p
    let u := ((ZMod.isUnit_iff_coprime n d).mpr p.1).unit
    have hu : (u : ZMod d) = n := rfl
    have uh : ZMod.unitsMap h u = 1 := by
      apply Units.ext
      rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast h, p.2, Units.val_one]
    let r : H h := ⟨u,uh⟩
    have hr : val h r = n := hu
    rw [Finset.sum_eq_single r, if_pos hr, phase, hr, phase_val hp]
    · intro s _ hs
      exact if_neg (fun e => hs (inj h (e.trans hr.symm)))
    · simp
  · rename_i p
    exact Finset.sum_eq_zero fun r _ => if_neg fun (he : val h r = (n : ZMod d)) =>
      p ⟨(ZMod.isUnit_iff_coprime n d).mp (he ▸ show IsUnit (val h r) from r.val.isUnit),
        membership h r n he⟩
#print axioms principal
#print axioms multiplier
#print axioms period
#print axioms project
end A18
