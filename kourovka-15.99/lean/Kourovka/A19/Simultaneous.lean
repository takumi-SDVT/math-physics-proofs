import Kourovka.A19.Support
import Kourovka.A19.Align

namespace Kourovka.A19
variable {I : Type*} [DecidableEq I] {G : I → Type} [∀ i, CommGroup (G i)]
  {B : Type} [Group B] [Finite B] {p : I → ℕ}

theorem step {X : Type} [CommGroup X] {r : ℕ} [Fact r.Prime]
    (hx : IsPGroup r X) (hl : Lifts r X) (hb : ¬ r^2 ∣ Nat.card B)
    (f g : X →* B) (h : f ≠ 1 ↔ g ≠ 1) (s : Set B)
    (hf : ∀ x, f x ∈ Subgroup.centralizer s)
    (hg : ∀ x, g x ∈ Subgroup.centralizer s) :
    ∃ b ∈ Subgroup.centralizer s, ∃ e : MulAut X, ∀ x, g (e x) = MulAut.conj b (f x) := by
  by_cases hn : f = 1
  · have hn' := (not_iff_not.mp h).mp hn
    exact ⟨1,one_mem _,1,by simp [hn,hn']⟩
  let C := Subgroup.centralizer s
  have hC : ¬ r^2 ∣ Nat.card C := fun hd => hb (hd.trans C.card_subgroup_dvd_card)
  have nz (v : X →* B) (hv : ∀ x, v x ∈ C) (nv : v ≠ 1) : v.codRestrict C hv ≠ 1 := by
    intro he
    exact nv (MonoidHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun he x))
  obtain ⟨b,e,he⟩ := align hx hl hC _ _ (nz f hf hn) (nz g hg (h.mp hn))
  exact ⟨b,b.property,e,fun x => congrArg Subtype.val (he x)⟩

theorem simultaneous (hp : ∀ i, (p i).Prime) (hx : ∀ i, IsPGroup (p i) (G i))
    (hl : ∀ i, Lifts (p i) (G i)) (hb : ∀ i, ¬ p i ^ 2 ∣ Nat.card B)
    (f g : (∀ i, G i) →* B) (h : support f = support g) (t : Finset I) :
    ∃ a : B, ∀ i ∈ t, ∃ e : MulAut (G i), ∀ x,
      part g i (e x) = MulAut.conj a (part f i x) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i t _ ih =>
    obtain ⟨a,ha⟩ := ih
    let s : Set B := {y | ∃ j ∈ t, ∃ x, y = MulAut.conj a (part f j x)}
    let F := (MulAut.conj a).toMonoidHom.comp (part f i)
    have hF : F ≠ 1 ↔ part g i ≠ 1 := by
      have hh : part f i ≠ 1 ↔ part g i ≠ 1 := Set.ext_iff.mp h i
      rw [← hh]
      apply not_congr
      constructor
      · intro he
        apply MonoidHom.ext
        intro x
        apply (MulAut.conj a).injective
        rw [MonoidHom.one_apply,map_one]
        exact DFunLike.congr_fun he x
      · intro he
        simp [F,he]
    have comm (v : (∀ i, G i) →* B) (j : I) (x : G j) (y : G i) :
        part v j x * part v i y = part v i y * part v j x := by
      unfold part
      simp only [MonoidHom.comp_apply, ← map_mul, mul_comm]
    have : Fact (p i).Prime := ⟨hp i⟩
    obtain ⟨b,hb',e,he⟩ := step (hx i) (hl i) (hb i) F (part g i) hF s (by
      intro y
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨j,_,x,rfl⟩
      change _ * MulAut.conj a (part f i y) = MulAut.conj a (part f i y) * _
      rw [← map_mul,← map_mul,comm]) (by
      intro y
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨j,hj,x,rfl⟩
      obtain ⟨u,hu⟩ := ha j hj
      rw [← hu,comm])
    refine ⟨b*a,fun j hj => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨e,he⟩
    obtain ⟨u,hu⟩ := ha j hj
    refine ⟨u, fun x => ?_⟩
    rw [hu,MulAut.mul_apply,MulAut.conj_apply b,← Subgroup.mem_centralizer_iff.mp hb' _
      (show MulAut.conj a (part f j x) ∈ s from ⟨j,hj,x,rfl⟩),mul_inv_cancel_right]
end Kourovka.A19
