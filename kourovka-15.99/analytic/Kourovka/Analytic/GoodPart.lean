import Kourovka.Analytic.SingularSupportCofinal
import Mathlib.Data.Nat.Squarefree

namespace Kourovka.Analytic.SingularSupportCofinal
open scoped BigOperators

def specialPart (Q : ℕ) := Q.gcd 3876
def goodPart (Q : ℕ) := Q / specialPart Q

theorem specialPart_dvd (Q : ℕ) : specialPart Q ∣ 3876 :=
  Nat.gcd_dvd_right _ _

theorem special_mul_good (Q : ℕ) : specialPart Q * goodPart Q = Q := by
  unfold goodPart specialPart
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem goodPart_factorization (Q : ℕ) (hQ : Q ≠ 0) (p : ℕ) :
    (goodPart Q).factorization p = Q.factorization p - min (Q.factorization p) ((3876:ℕ).factorization p) := by
  unfold goodPart specialPart
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd hQ (by decide)]
  rfl

theorem base_factorization_le {p : ℕ} (hp : p.Prime) (hpd : p∣3876) :
    (if p=2 then 2 else 1) ≤ (3876:ℕ).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (by decide : (3876:ℕ)≠0)).mp
  by_cases h : p=2
  · subst p; decide
  · simpa [h] using hpd

theorem goodPart_properties {Q : ℕ} {N : ℤ} (hnz : singularTerm Q N ≠ 0) :
    0 < goodPart Q ∧ (goodPart Q).Coprime 3876 ∧ Squarefree (goodPart Q) ∧
      (∀ p, p.Prime → p∣goodPart Q → 5≤p) := by
  have hQ : Q ≠ 0 := fun h => hnz (h ▸ term_zero_zero N)
  have he := special_mul_good Q
  have hn : goodPart Q ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact hQ he.symm
  have hzero : ∀ p, p.Prime → p∣3876 → (goodPart Q).factorization p = 0 := by
    intro p hp hd
    rw [goodPart_factorization Q hQ p]
    have hQb := term_nonzero_factor_exp (Nat.pos_of_ne_zero hQ) hp hnz
    have hBb := base_factorization_le hp hd
    rw [min_eq_left (hQb.trans hBb),Nat.sub_self]
  have hcop : (goodPart Q).Coprime 3876 := by
    by_contra h
    obtain ⟨p,hp,hpn,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.factorization_eq_zero_iff _ _).mp (hzero p hp hpb) |>.elim
      (fun h => h hp) (fun h => h.elim (fun h => h hpn) (fun h => hn h))
  refine ⟨Nat.pos_of_ne_zero hn,hcop,?_ ,?_⟩
  · apply (Nat.squarefree_iff_factorization_le_one hn).mpr
    intro p
    by_cases hp : p.Prime
    · by_cases hpd : p∣3876
      · simp [hzero p hp hpd]
      · have h2 : p≠2 := fun h => hpd (h ▸ (by decide : 2∣3876))
        have hf := term_nonzero_factor_exp (Nat.pos_of_ne_zero hQ) hp hnz
        rw [if_neg h2] at hf
        rw [goodPart_factorization Q hQ p]
        exact (Nat.sub_le _ _).trans hf
    · simp [(Nat.factorization_eq_zero_iff _ _).mpr (Or.inl hp)]
  · intro p hp hpd
    have hnot : ¬p∣3876 := fun h => by
      have hh := Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpd,h⟩
      exact hh hcop
    have h2 : p≠2 := fun h => hnot (h ▸ (by decide : 2∣3876))
    have h3 : p≠3 := fun h => hnot (h ▸ (by decide : 3∣3876))
    have h4 : p≠4 := fun h => by subst p; exact absurd hp (by decide)
    have := hp.two_le
    omega

#print axioms goodPart_properties
end Kourovka.Analytic.SingularSupportCofinal
