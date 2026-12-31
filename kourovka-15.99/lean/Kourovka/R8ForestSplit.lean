import Kourovka.F5NormalHall
import Kourovka.R8BlockedActor
import Kourovka.A3Align
import Kourovka.R8KernelRestriction
import Kourovka.KernelProductAut

/-! Structural lemmas for the weighted forest. A largest-prime node is
a normal Hall Sylow with a complement; a hom is null if its Sylow
restrictions are null. These are actual group statements, not a
recurrence of numbers. -/
namespace Kourovka1599.R8ForestSplit
open Subgroup
variable {G H : Type*} [Group G] [Finite G] [Group H]

theorem largest_split {q d m : ℕ} (hq : q.Prime) (hm : 0<m) (hbig : m<q)
    (hG : Nat.card G=q^d*m) :
    ∃ (K C : Subgroup G) (_ : K.Normal), Nat.card K=q^d ∧ Nat.card C=m ∧
      IsPGroup q K ∧ IsComplement' K C ∧
      Nonempty (K ⋊[(K.normalizerMonoidHom).comp
        (inclusion (K.normalizer_eq_top ▸ le_top))] C ≃* G) := by
  letI : Fact q.Prime := ⟨hq⟩
  let P : Sylow q G := Classical.choice inferInstance
  have hnd : ¬q∣m := not_dvd_of_lt_prime hq hm hbig
  have hcard : Nat.card (P : Subgroup G)=q^d := by
    rw [P.card_eq_multiplicity,hG,Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm.ne',
      hq.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  have hi : P.index=m := by
    have h := (P : Subgroup G).card_mul_index
    rw [hcard,hG] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) h
  have hPn : (P : Subgroup G).Normal := sylow_normal_of_index_lt P (hi ▸ hbig)
  have hc : (Nat.card (P : Subgroup G)).Coprime P.index := by
    rw [hcard,hi]
    exact (hq.coprime_pow_of_not_dvd hnd).symm
  obtain ⟨C,hC⟩ := exists_right_complement'_of_coprime hc
  have hCc : Nat.card C=m := by rw [← hi]; exact hC.card_right
  exact ⟨P,C,hPn,hcard,hCc,P.isPGroup',hC,⟨SemidirectProduct.mulEquivSubgroup hC⟩⟩

theorem hom_eq_one_of_sylows (f : G →* H)
    (h : ∀ (p : ℕ) (_ : p.Prime) (_ : p∣Nat.card G) (P : Sylow p G),
      ∀ g ∈ (P : Subgroup G), f g=1) : f=1 := by
  have hi : f.ker.index=1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hd
    letI : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := Classical.choice inferInstance
    have hdG : p∣Nat.card G := hd.trans f.ker.index_dvd_card
    have hle : (P : Subgroup G)≤f.ker := fun g hg=>h p hp hdG P g hg
    exact P.not_dvd_index (hd.trans (index_dvd_of_le hle))
  ext g
  exact (index_eq_one.mp hi).ge (mem_top g)

/-- A hom on a semidirect product is determined by its restrictions to
the two factors. In particular an invariant map on an activated kernel
must be trivial if it has no nonzero fixed element and the target is
abelian. -/
theorem hom_apply_split {K C B : Type*} [Group K] [Group C] [Group B]
    (ρ : C →* MulAut K) (f : K ⋊[ρ] C →* B) (g : K ⋊[ρ] C) :
    f g = f (SemidirectProduct.inl g.left) * f (SemidirectProduct.inr g.right) := by
  rw [← map_mul]
  congr 1
  ext <;> simp

theorem hom_kills_activated_root {K C B : Type*} [Group K] [Finite K] [Group C] [CommGroup B]
    (ρ : C →* MulAut K) (c : C) (hf : ∀ k : K,ρ c k=k → k=1)
    (f : K ⋊[ρ] C →* B) :
    f.comp SemidirectProduct.inl = 1 := by
  apply R8BlockedActor.invariant_hom_trivial (ρ c) hf
  intro k
  change f (SemidirectProduct.inl (ρ c k)) = f (SemidirectProduct.inl k)
  rw [SemidirectProduct.inl_aut,map_mul,map_mul,map_inv SemidirectProduct.inr,map_inv f]
  rw [mul_comm (f (SemidirectProduct.inr c)) (f (SemidirectProduct.inl k)),mul_inv_cancel_right]

theorem hom_factors_of_activated_root {K C B : Type*} [Group K] [Finite K] [Group C] [CommGroup B]
    (ρ : C →* MulAut K) (c : C) (hf : ∀ k : K,ρ c k=k → k=1)
    (f : K ⋊[ρ] C →* B) :
    f=(f.comp SemidirectProduct.inr).comp SemidirectProduct.rightHom := by
  have hk := hom_kills_activated_root ρ c hf f
  ext g
  rw [hom_apply_split ρ f g]
  have h := DFunLike.congr_fun hk g.left
  change f (SemidirectProduct.inl g.left)=1 at h
  rw [h,one_mul]
  rfl

#print axioms hom_kills_activated_root
#print axioms hom_factors_of_activated_root
#print axioms largest_split
#print axioms hom_eq_one_of_sylows
#print axioms hom_apply_split
end Kourovka1599.R8ForestSplit
