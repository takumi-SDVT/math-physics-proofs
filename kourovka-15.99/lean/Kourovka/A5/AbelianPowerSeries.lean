import Kourovka.A5.P4Count
import Kourovka.A5.SeriesAction

/-! Elementary kernel cardinality tools and characteristic power series. -/
namespace Kourovka1599.A5.AbelianPowerSeries
open Subgroup
open Kourovka1599.SeriesAction
open P4Count

theorem card_zmod_pow_torsion_general {p e d : ℕ} (hp : p.Prime) :
    Nat.card {y : ZMod (p ^ e) // p^d • y = 0} = p ^ min d e := by
  classical
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hde : d ≤ e
  · rw [min_eq_left hde]
    have heq : p^d * p^(e-d) = p^e := by rw [← pow_add]; congr 1; omega
    apply le_antisymm
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsAddCyclic.card_nsmul_eq_zero_le (pow_pos hp.pos _)
    · let φ : Fin (p^d) → {y : ZMod (p^e) // p^d • y = 0} := fun j =>
        ⟨((j.val * p^(e-d) : ℕ) : ZMod (p^e)), by
          rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          refine ⟨j.val, ?_⟩
          rw [← heq]
          ring⟩
      have hlt (j : Fin (p^d)) : j.val * p^(e-d) < p^e := by
        rw [← heq]
        exact Nat.mul_lt_mul_of_pos_right j.2 (pow_pos hp.pos _)
      have hinj : Function.Injective φ := by
        intro a b hab
        have h := congrArg Subtype.val hab
        simp only [φ] at h
        rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (hlt a),Nat.mod_eq_of_lt (hlt b)] at h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h)
      simpa using Nat.card_le_card_of_injective φ hinj
  · rw [min_eq_right (by omega : e ≤ d)]
    have hh (y : ZMod (p^e)) : p^d • y = 0 := by
      have h : p^d = p^e * p^(d-e) := by rw [← pow_add]; congr 1; omega
      rw [h,mul_nsmul]
      have hy : p^e • y = 0 := by
        simpa only [Nat.card_zmod] using (card_nsmul_eq_zero' (x := y))
      rw [hy,nsmul_zero]
    let f : ZMod (p^e) ≃ {y : ZMod (p^e) // p^d • y = 0} :=
      ⟨fun y => ⟨y,hh y⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    rw [← Nat.card_congr f, Nat.card_zmod]

theorem card_abModel_pow_torsion {p : ℕ} (hp : p.Prime) (c : Fin 4 → ℕ) (d : ℕ) :
    Nat.card {y : AbModel p c // p^d • y = 0} =
      p ^ (∑ i : Fin 4, min d (i.val+1) * c i) := by
  classical
  have e : {y : AbModel p c // p^d • y = 0} ≃
      ((i : Σ v : Fin 4, Fin (c v)) →
         {y : ZMod (p^(i.1.val+1)) // p^d • y = 0}) := by
    refine (Equiv.subtypeEquivRight ?_).trans Equiv.subtypePiEquivPi
    intro y
    constructor
    · intro h i; exact congrFun h i
    · intro h; funext i; exact h i
  rw [Nat.card_congr e,Nat.card_pi]
  rw [Finset.prod_congr rfl (fun i _ => card_zmod_pow_torsion_general hp)]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]

section Groups
variable {G : Type*} [CommGroup G] [Finite G] {p x : ℕ} [Fact p.Prime]

def powerHom (n : ℕ) : G →* G where
  toFun g := g^n
  map_one' := one_pow _
  map_mul' := fun g h => mul_pow g h n

theorem ker_power_char (n : ℕ) : (powerHom (G:=G) n).ker.Characteristic := by
  apply characteristic_iff_comap_eq.mpr
  intro σ
  ext g
  change σ g ^ n = 1 ↔ g ^ n = 1
  rw [← map_pow,map_eq_one_iff σ σ.injective]

theorem range_power_char (n : ℕ) : (powerHom (G:=G) n).range.Characteristic := by
  apply characteristic_iff_map_eq.mpr
  intro σ
  ext g
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨σ y,(map_pow σ y n).symm⟩
  · rintro ⟨y,rfl⟩
    refine ⟨(σ.symm y)^n,⟨σ.symm y,rfl⟩, ?_⟩
    change σ ((σ.symm y)^n) = y^n
    rw [map_pow,σ.apply_symm_apply]

/-- A characteristic chain of exact consecutive p-power sizes rules out
all nontrivial coprime-period automorphisms. -/
theorem action_trivial_of_characteristic_chain (B : ℕ → Subgroup G)
    (hbot : B 0 = ⊥) (htop : B 4 = ⊤)
    (hle : ∀ i < 4, B i ≤ B (i+1))
    (hchar : ∀ i ≤ 4, (B i).Characteristic)
    (hc : ∀ i ≤ 4, Nat.card (B i) = p^i)
    (σ : MulAut G) (hpow : σ^x=1) (hcop : x.Coprime (p*(p-1))) : σ=1 := by
  have hn (i : ℕ) (hi : i < 4) : ((B i).subgroupOf (B (i+1))).Normal := inferInstance
  have hq (i : ℕ) (hi : i < 4) :
      let := hn i hi
      Nat.card (B (i+1) ⧸ (B i).subgroupOf (B (i+1))) = p := by
    letI := hn i hi
    have h := card_eq_card_quotient_mul_card_subgroup ((B i).subgroupOf (B (i+1)))
    rw [Nat.card_congr (subgroupOfEquivOfLe (hle i hi)).toEquiv,
      hc i hi.le,hc (i+1) (by omega),pow_succ'] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _) h.symm
  exact eq_one_of_prime_series B 4 hbot htop hle hn hq
    (fun i hi => characteristic_iff_map_eq.mp (hchar i hi) σ)
    (Fact.out : p.Prime) hpow hcop
end Groups
#print axioms card_zmod_pow_torsion_general
#print axioms card_abModel_pow_torsion
#print axioms action_trivial_of_characteristic_chain
end Kourovka1599.A5.AbelianPowerSeries
