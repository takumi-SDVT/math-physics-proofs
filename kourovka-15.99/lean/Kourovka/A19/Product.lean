import Kourovka.A19.Child
import Kourovka.A19.Simultaneous
import Mathlib.GroupTheory.NoncommPiCoprod

namespace Kourovka.A19
open ActorCoordinates
variable {I : Type*} [DecidableEq I] [Fintype I] {G : I → Type} [∀ i, CommGroup (G i)]
  {p : I → ℕ} {K : Type} [Group K]
  (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) (hc : ∀ i, Child (p i) (G i))

include hp inj hc in
theorem product_iff [Finite (MulAut K)] (hb : ∀ i, ¬ p i ^ 2 ∣ Nat.card (MulAut K))
    (f g : (∀ i, G i) →* MulAut K) :
    (∃ a : MulAut K, ∃ b : MulAut (∀ i, G i), A3.Compatible f g a b) ↔
    support f = support g := by
  have primes : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  constructor
  · rintro ⟨a,b,h⟩
    refine invariant ?_ h
    intro i j hij
    obtain ⟨n,hn⟩ := (hc i).card
    obtain ⟨m,hm⟩ := (hc j).card
    rw [hn,hm]
    exact (((Nat.coprime_primes (hp i) (hp j)).mpr (inj.ne hij)).pow_left n).pow_right m
  · intro h
    have hx (i : I) : IsPGroup (p i) (G i) := by
      obtain ⟨n,hn⟩ := (hc i).card
      exact IsPGroup.of_card hn
    obtain ⟨a,ha⟩ := simultaneous hp hx (fun i => (hc i).lifts) hb f g h Finset.univ
    obtain ⟨b,hb'⟩ := assemble f g a (fun i => ha i (Finset.mem_univ i))
    exact ⟨a,b,hb'⟩

include hp hc in
theorem realize {T : Type} [CommGroup T] (u : T →* MulAut K) (hu : Function.Injective u)
    (ht : ∀ i, ∃ t : T, orderOf t = p i) (S : Set I) :
    ∃ f : (∀ i, G i) →* MulAut K, support f = S := by
  classical
  have active (i : I) : ∃ v : G i →* T, v ≠ 1 := by
    have : Fact (p i).Prime := ⟨hp i⟩
    obtain ⟨v,x,hx⟩ := (hc i).quot
    obtain ⟨t,he⟩ := ht i
    have ht' : t ^ p i = 1 := by rw [← he,pow_orderOf_eq_one]
    refine ⟨(homOfRoot (p i) T t ht').comp v,fun h => ?_⟩
    have hh := DFunLike.congr_fun h x
    rw [MonoidHom.comp_apply,hx,MonoidHom.one_apply] at hh
    have he' : t = 1 := (pow_val_one ht').symm.trans hh
    exact (hp i).ne_one (he.symm.trans (orderOf_eq_one_iff.mpr he'))
  choose w hw using active
  let v := fun i => if i ∈ S then w i else (1 : G i →* T)
  let z := MonoidHom.noncommPiCoprod v (fun _ _ _ _ _ => Commute.all _ _)
  refine ⟨u.comp z,?_⟩
  ext i
  have eq : part (u.comp z) i = u.comp (v i) := by
    apply MonoidHom.ext
    intro x
    change u (z (Pi.mulSingle i x)) = _
    rw [show z (Pi.mulSingle i x) = v i x from MonoidHom.noncommPiCoprod_mulSingle _ _ _]
    rfl
  change part (u.comp z) i ≠ 1 ↔ _
  rw [eq]
  by_cases hi : i ∈ S
  · refine iff_of_true (fun hh => hw i ?_) hi
    apply MonoidHom.ext
    intro x
    apply hu
    rw [MonoidHom.one_apply,map_one]
    simpa [v,hi] using DFunLike.congr_fun hh x
  · simp [v,hi]
end Kourovka.A19
