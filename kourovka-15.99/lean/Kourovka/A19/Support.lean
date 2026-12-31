import Kourovka.KernelProductAut
import Mathlib.GroupTheory.Sylow

namespace Kourovka.A19
variable {I : Type*} [DecidableEq I] {G : I → Type} [∀ i, CommGroup (G i)]
  {B : Type} [Group B] {K : Type} [Group K]

def part (f : (∀ i, G i) →* B) (i : I) := f.comp (MonoidHom.mulSingle G i)

def support (f : (∀ i, G i) →* B) : Set I := {i | part f i ≠ 1}

theorem support_empty [Finite I] (f : (∀ i, G i) →* B) :
    support f = ∅ ↔ f = 1 := by
  constructor
  · intro h
    apply MonoidHom.pi_ext
    intro i x
    have he : part f i = 1 := by
      by_contra hn
      exact Set.notMem_empty i (h ▸ (show i ∈ support f from hn))
    exact DFunLike.congr_fun he x
  · rintro rfl
    exact Set.eq_empty_of_forall_notMem fun i h => h (MonoidHom.ext fun _ => rfl)

variable (cop : Pairwise fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
include cop in
theorem pure (b : MulAut (∀ i, G i)) (i : I) (x : G i) :
    b (Pi.mulSingle i x) = Pi.mulSingle i (b (Pi.mulSingle i x) i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  rw [Pi.mulSingle_eq_of_ne h]
  let ev : (∀ i, G i) →* G j := ⟨⟨fun z => z j,rfl⟩,fun _ _ => rfl⟩
  exact KernelProductAut.hom_eq_one_of_coprime (cop (Ne.symm h))
    (ev.comp (b.toMonoidHom.comp (MonoidHom.mulSingle G i))) x

include cop in
theorem invariant {f g : (∀ i, G i) →* MulAut K} {a : MulAut K} {b : MulAut (∀ i, G i)}
    (h : A3.Compatible f g a b) : support f = support g := by
  ext i
  apply not_congr
  constructor
  · intro hf
    apply MonoidHom.ext
    intro x
    let y := b.symm (Pi.mulSingle i x)
    have hy : f y = 1 := by
      unfold y
      rw [pure cop b.symm i x]
      exact DFunLike.congr_fun hf _
    change g (Pi.mulSingle i x) = 1
    have hh : g (b y) = MulAut.conj a (f y) := h y
    rw [hy,map_one] at hh
    simpa [y] using hh
  · intro hg
    apply MonoidHom.ext
    intro x
    change f (Pi.mulSingle i x) = 1
    apply (MulAut.conj a).injective
    rw [map_one]
    change (a.symm.trans (f (Pi.mulSingle i x))).trans a = 1
    rw [← h, pure cop b i x]
    exact DFunLike.congr_fun hg _

theorem assemble [Finite I] (f g : (∀ i, G i) →* B) (a : B)
    (h : ∀ i, ∃ e : MulAut (G i), ∀ x, part g i (e x) = MulAut.conj a (part f i x)) :
    ∃ b : MulAut (∀ i, G i), ∀ x, g (b x) = MulAut.conj a (f x) := by
  choose e he using h
  let b := MulEquiv.piCongrRight e
  refine ⟨b, ?_⟩
  suffices g.comp b.toMonoidHom = (MulAut.conj a).toMonoidHom.comp f from
    DFunLike.congr_fun this
  apply MonoidHom.pi_ext
  intro i x
  have hh : b (Pi.mulSingle i x) = Pi.mulSingle i (e i x) := by
    funext j
    change e j (Pi.mulSingle i x j) = _
    by_cases hji : j = i
    · subst j
      simp
    simp [Pi.mulSingle_eq_of_ne hji]
  change g (b (Pi.mulSingle i x)) = _
  rw [hh]
  exact he i x
end Kourovka.A19
