import Kourovka.A5.CentralModels
namespace Kourovka.A5.CentralModels
open Subgroup
variable {p : ℕ} {G H : Type} [Group G] [Group H]

theorem center_mem_equiv (e : G ≃* H) (x : G) :
    e x ∈ center H ↔ x ∈ center G := by
  constructor
  · intro hx
    apply mem_center_iff.mpr
    intro y
    apply e.injective
    simpa only [map_mul] using mem_center_iff.mp hx (e y)
  · intro hx
    apply mem_center_iff.mpr
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    simpa only [map_mul] using congrArg e (mem_center_iff.mp hx z)

theorem centerKilled_equiv (e : G ≃* H) :
    CenterKilled p G ↔ CenterKilled p H := by
  have step {A B : Type} [Group A] [Group B] (f : A ≃* B) :
      CenterKilled p A → CenterKilled p B := by
    intro h y hy
    obtain ⟨x,rfl⟩ := f.surjective y
    rw [← map_pow, h x ((center_mem_equiv f x).mp hy),map_one]
  exact ⟨step e,step e.symm⟩

theorem qZero_equiv (e : G ≃* H) : QZero p G ↔ QZero p H := by
  have step {A B : Type} [Group A] [Group B] (f : A ≃* B) :
      QZero p A → QZero p B := by
    intro h y
    obtain ⟨x,rfl⟩ := f.surjective y
    obtain ⟨z,hz,hpow⟩ := h x
    exact ⟨f z,(center_mem_equiv f z).mpr hz,by simpa only [map_pow] using congrArg f hpow⟩
  exact ⟨step e,step e.symm⟩

theorem powers_image (e : G ≃* H) : e '' powers p G = powers p H := by
  ext w
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨e g,(map_pow e g p).symm⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨g,rfl⟩ := e.surjective h
    exact ⟨g^p,⟨g,rfl⟩,map_pow e g p⟩

theorem line_image (e : G ≃* H) : e '' line G = line H := by
  ext w
  constructor
  · rintro ⟨_,⟨g,h,rfl⟩,rfl⟩
    exact ⟨e g,e h,by simp only [map_mul,map_inv]⟩
  · rintro ⟨g,h,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective g
    obtain ⟨b,rfl⟩ := e.surjective h
    exact ⟨a*b*a⁻¹*b⁻¹, ⟨a,b,rfl⟩,by simp only [map_mul,map_inv]⟩

theorem powers_card_equiv (e : G ≃* H) :
    Nat.card (powers p G) = Nat.card (powers p H) := by
  let f : powers p G → powers p H := fun x => ⟨e x, by rw [← powers_image e]; exact ⟨x,x.property,rfl⟩⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨fun a b h => Subtype.ext (e.injective (congrArg Subtype.val h)),?_⟩)
  intro y
  have hy : y.val ∈ e '' powers p G := (powers_image e).symm ▸ y.property
  obtain ⟨x,hx,he⟩ := hy
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem power_line_equiv (e : G ≃* H) :
    powers p G = line G ↔ powers p H = line H := by
  constructor
  · intro h
    rw [← powers_image e,← line_image e,h]
  · intro h
    rw [← powers_image e.symm,← line_image e.symm,h]

theorem TestI_transport (e : G ≃* H) (i : I) : TestI p i G ↔ TestI p i H := by
  have step {A B : Type} [Group A] [Group B] (f : A ≃* B) :
      (∃ a b : A, a*b ≠ b*a) → ∃ a b : B, a*b ≠ b*a := by
    rintro ⟨a,b,h⟩
    refine ⟨f a,f b,?_⟩
    intro he
    exact h (f.injective (by simpa only [map_mul] using he))
  have hn := Iff.intro (step e) (step e.symm)
  have hz : Nat.card (center G) = Nat.card (center H) := Nat.card_congr (Subgroup.centerCongr e).toEquiv
  have hk := centerKilled_equiv (p := p) e
  have hq := qZero_equiv (p := p) e
  have hc := powers_card_equiv (p := p) e
  have hl := power_line_equiv (p := p) e
  have hne := not_congr hl
  cases i <;> simp only [TestI,hn,hz,hk,hq,hc,hl,hne]

theorem TestI_unique (hp : 1 < p) (i j : I) (hi : TestI p i G) (hj : TestI p j G) : i = j := by
  have hpp : p < p^2 := by rw [sq]; exact (Nat.lt_mul_iff_one_lt_right (by omega)).mpr hp
  cases i <;> cases j <;> first | rfl | (exfalso; simp only [TestI] at hi hj; obtain ⟨_,_,hi⟩ := hi; obtain ⟨_,_,hj⟩ := hj; rcases hi with ⟨ha,hb⟩; rcases hj with ⟨hc,hd⟩; first | contradiction | omega | aesop)

theorem models_distinct [NeZero p] (hp : p.Prime) (big : 3 < p) (i j : I)
    (e : IModel p i ≃* IModel p j) : i = j :=
  TestI_unique hp.one_lt i j ((TestI_transport e i).mp (model hp big i).2) (model hp big j).2

#print axioms TestI_transport
#print axioms TestI_unique
#print axioms models_distinct
end Kourovka.A5.CentralModels
