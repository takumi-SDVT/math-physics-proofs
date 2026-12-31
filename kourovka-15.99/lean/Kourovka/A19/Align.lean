import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace Kourovka.A19
open scoped Pointwise
variable {p : ℕ} {X B : Type} [Group X] [Group B]

def Lifts (p : ℕ) (X : Type) [Group X] : Prop :=
  ∀ (T : Type) [Group T], Nat.card T = p → ∀ f g : X →* T,
    f ≠ 1 → g ≠ 1 → ∃ e : MulAut X, ∀ x, g (e x) = f x

variable [Fact p.Prime] [Finite B]

theorem smallRange (hx : IsPGroup p X) (hb : ¬ p^2 ∣ Nat.card B)
    (f : X →* B) (hf : f ≠ 1) : Nat.card f.range = p := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp
    (hx.of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  have h : n < 2 := by
    by_contra! he
    exact hb ((pow_dvd_pow p he).trans (hn ▸ f.range.card_subgroup_dvd_card))
  interval_cases n
  · have ht : f.range = ⊥ := (Subgroup.eq_bot_iff_card _).mpr (by simpa using hn)
    exact (hf (by ext x; exact Subgroup.mem_bot.mp (show f x ∈ (⊥ : Subgroup B) from ht ▸ (show f x ∈ f.range from ⟨x,rfl⟩)))).elim
  · simpa using hn

def fullRange (hx : IsPGroup p X) (hb : ¬ p^2 ∣ Nat.card B)
    (f : X →* B) (hf : f ≠ 1) : Sylow p B :=
  (hx.of_surjective f.rangeRestrict f.rangeRestrict_surjective).toSylow (by
    intro hd
    apply hb
    rw [← f.range.card_mul_index, smallRange hx hb f hf, sq]
    exact mul_dvd_mul_left _ hd)

theorem align (hx : IsPGroup p X) (hl : Lifts p X) (hb : ¬ p^2 ∣ Nat.card B)
    (f g : X →* B) (hf : f ≠ 1) (hg : g ≠ 1) :
    ∃ b : B, ∃ e : MulAut X, ∀ x, g (e x) = MulAut.conj b (f x) := by
  obtain ⟨b,hb'⟩ := MulAction.exists_smul_eq B (fullRange hx hb f hf) (fullRange hx hb g hg)
  have hm (x : X) : MulAut.conj b (f x) ∈ g.range := by
    change MulAut.conj b (f x) ∈ fullRange hx hb g hg
    rw [← hb']
    exact ⟨f x, ⟨x,rfl⟩, rfl⟩
  let F := ((MulAut.conj b).toMonoidHom.comp f).codRestrict g.range hm
  have hF : F ≠ 1 := by
    intro h
    apply hf
    ext x
    apply (MulAut.conj b).injective
    rw [MonoidHom.one_apply, map_one]
    exact congrArg Subtype.val (DFunLike.congr_fun h x)
  have hG : g.rangeRestrict ≠ 1 := by
    intro h
    exact hg (by ext x; exact congrArg Subtype.val (DFunLike.congr_fun h x))
  obtain ⟨e,he⟩ := hl _ (smallRange hx hb g hg) F g.rangeRestrict hF hG
  exact ⟨b,e,fun x => congrArg Subtype.val (he x)⟩
end Kourovka.A19
