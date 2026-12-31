import Kourovka.A5.AbelianInactive
import Kourovka.A5.CentralActorCount

/-! Exact four eligible non-elementary p⁴ kernels for an actor of degree
two, with one nontrivial action orbit per eligible kernel. -/
noncomputable section
namespace Kourovka1599.A5.LocalDegreeTwo
open Kourovka1599.A5.P4Count Kourovka1599.A5.AbelianActorPlanes
open Kourovka1599.A5.CentralActorCount Kourovka1599.A5.AbelianInactive
open Kourovka1599.A5.PrimeFlagRigidity Kourovka.A5.CentralModels

variable (p x : ℕ) [Fact p.Prime] [Fact (3<p)] [Fact x.Prime]
abbrev Actor := Multiplicative (ZMod x)

def active (i : Tag) : Prop :=
  i = .inl 1 ∨ i = .inl 2 ∨ i = .inr (.inl .C0) ∨ i = .inr (.inl .E0)

theorem eligible_iff (i : Tag) (he : i ≠ .inl 0) (hdiv : x∣p+1)
    (hd : ¬ x∣p*(p-1)) :
    (∃ ρ : Actor x →* MulAut (model p i), ρ ≠ 1) ↔ active i := by
  have hx : x.Prime := Fact.out
  rcases i with a | (c|d)
  · fin_cases a
    · exact (he rfl).elim
    · exact iff_of_true (g11_model_counts1 p x hx hdiv hd).1 (Or.inl rfl)
    · exact iff_of_true (g11_model_counts2 p x hx hdiv hd).1 (Or.inr (Or.inl rfl))
    · apply iff_of_false _ (by simp [active])
      rintro ⟨ρ,hρ⟩
      obtain ⟨σ,hσ⟩ := nontrivial_hom_order hx (natCard_multiplicative_zmod x) ρ hρ
      exact model3_no_order hx hd σ hσ
    · apply iff_of_false _ (by simp [active])
      rintro ⟨ρ,hρ⟩
      obtain ⟨σ,hσ⟩ := nontrivial_hom_order hx (natCard_multiplicative_zmod x) ρ hρ
      exact model4_no_order hx hd σ hσ
  · change (∃ ρ : Actor x →* MulAut (IModel p c), ρ ≠ 1) ↔ active (.inr (.inl c))
    simpa [active] using nontrivial_action_iff (p:=p) (x:=x) c hx hdiv hd
  · apply iff_of_false _ (by simp [active])
    rintro ⟨ρ,hρ⟩
    obtain ⟨σ,hσ⟩ := nontrivial_hom_order hx (natCard_multiplicative_zmod x) ρ hρ
    exact small_center_no_order (ChainClass.model_size d) (ChainClass.model_center_size d) hx hd σ hσ

theorem compatible_active (i : Tag) (ha : active i) (hdiv : x∣p+1)
    (hd : ¬ x∣p*(p-1)) (ρ σ : Actor x →* MulAut (model p i))
    (hr : ρ≠1) (hs : σ≠1) :
    ∃ α β, A3.Compatible ρ σ α β := by
  have hx : x.Prime := Fact.out
  rcases ha with h|h|h|h <;> subst i
  · exact (g11_model_counts1 p x hx hdiv hd).2 ρ σ hr hs
  · exact (g11_model_counts2 p x hx hdiv hd).2 ρ σ hr hs
  · exact compatible_central (context (p:=p) .C0) hx hd (natCard_multiplicative_zmod x) ρ σ hr hs
  · exact compatible_central (context (p:=p) .E0) hx hd (natCard_multiplicative_zmod x) ρ σ hr hs

#print axioms eligible_iff
#print axioms compatible_active
end Kourovka1599.A5.LocalDegreeTwo
