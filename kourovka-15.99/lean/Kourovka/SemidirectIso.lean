import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SchurZassenhaus

/-! W1599-17 A3. The two distinguished subgroups are the images of inl and inr. -/
namespace A3
open SemidirectProduct

variable {K A : Type*} [Group K] [Group A] {ρ ρ' : A →* MulAut K}

/-- Composition in application order is α ∘ ρ(a) ∘ α⁻¹. -/
def Compatible (ρ ρ' : A →* MulAut K) (α : MulAut K) (β : MulAut A) : Prop :=
  ∀ a, ρ' (β a) = (α.symm.trans (ρ a)).trans α

def semidirectIso (α : MulAut K) (β : MulAut A) (h : Compatible ρ ρ' α β) :
    K ⋊[ρ] A ≃* K ⋊[ρ'] A :=
  SemidirectProduct.congr α β (by
    intro a
    rw [h a]
    ext k
    simp)

theorem compatible_of_restrictions (e : K ⋊[ρ] A ≃* K ⋊[ρ'] A)
    (α : MulAut K) (β : MulAut A)
    (hl : ∀ k, e (inl k) = inl (α k)) (hr : ∀ a, e (inr a) = inr (β a)) :
    Compatible ρ ρ' α β := by
  intro a
  ext k
  have eq := congrArg e (inl_aut (φ := ρ) a (α.symm k))
  rw [hl, map_mul, map_mul, hr, hl, α.apply_symm_apply, hr, map_inv β, ← inl_aut] at eq
  exact inl_injective eq.symm

/-- Restrict an equivalence to a pair of embedded copies of a group. -/
theorem restrictCopies {B G H : Type*} [Group B] [Group G] [Group H]
    (i : B →* G) (j : B →* H) (hi : Function.Injective i) (hj : Function.Injective j)
    (e : G ≃* H) (h : ∀ x, e x ∈ j.range ↔ x ∈ i.range) :
    ∃ u : MulAut B, ∀ b, e (i b) = j (u b) := by
  have he : ∀ b, ∃ c, j c = e (i b) := fun b => (h _).mpr ⟨b, rfl⟩
  choose f hf using he
  have hinj : Function.Injective f := by
    intro b c eq
    apply hi
    apply e.injective
    rw [← hf, ← hf, eq]
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨x, hx⟩ := e.surjective (j c)
    obtain ⟨b, rfl⟩ := (h x).mp ⟨c, hx.symm⟩
    exact ⟨b, hj ((hf b).trans hx)⟩
  have hm : ∀ b c, f (b * c) = f b * f c := by
    intro b c
    apply hj
    rw [hf, map_mul j, hf, hf, map_mul i, map_mul e]
  exact ⟨{ Equiv.ofBijective f ⟨hinj, hsurj⟩ with map_mul' := hm }, fun b => (hf b).symm⟩

def PreservesKernel (e : K ⋊[ρ] A ≃* K ⋊[ρ'] A) : Prop :=
  ∀ x, e x ∈ (inl : K →* K ⋊[ρ'] A).range ↔ x ∈ (inl : K →* K ⋊[ρ] A).range

def PreservesComplement (e : K ⋊[ρ] A ≃* K ⋊[ρ'] A) : Prop :=
  ∀ x, e x ∈ (inr : A →* K ⋊[ρ'] A).range ↔ x ∈ (inr : A →* K ⋊[ρ] A).range

theorem compatible_of_preserves (e : K ⋊[ρ] A ≃* K ⋊[ρ'] A)
    (hk : PreservesKernel e) (ha : PreservesComplement e) :
    ∃ (α : MulAut K) (β : MulAut A), (∀ k, e (inl k) = inl (α k)) ∧
      (∀ a, e (inr a) = inr (β a)) ∧ Compatible ρ ρ' α β := by
  obtain ⟨α, hl⟩ := restrictCopies inl inl inl_injective inl_injective e hk
  obtain ⟨β, hr⟩ := restrictCopies inr inr inr_injective inr_injective e ha
  exact ⟨α, β, hl, hr, compatible_of_restrictions e α β hl hr⟩

/-- Every homomorphism between the two products carries the kernel into the kernel
when the factor orders are coprime. -/
theorem maps_kernel (h : Nat.Coprime (Nat.card K) (Nat.card A))
    (f : K ⋊[ρ] A →* K ⋊[ρ'] A) {x : K ⋊[ρ] A}
    (hx : x ∈ (inl : K →* K ⋊[ρ] A).range) :
    f x ∈ (inl : K →* K ⋊[ρ'] A).range := by
  obtain ⟨k, rfl⟩ := hx
  rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  let g : K →* A := rightHom.comp (f.comp inl)
  change g k = 1
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_one
  rw [← h.gcd_eq_one]
  exact Nat.dvd_gcd ((orderOf_map_dvd g k).trans (orderOf_dvd_natCard k))
    (orderOf_dvd_natCard (g k))

theorem preservesKernel_of_coprime (h : Nat.Coprime (Nat.card K) (Nat.card A))
    (e : K ⋊[ρ] A ≃* K ⋊[ρ'] A) : PreservesKernel e := by
  intro x
  constructor
  · intro hx
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      maps_kernel h e.symm.toMonoidHom hx
  · exact maps_kernel h e.toMonoidHom

/-- The precise conjugacy input for this isomorphism, expressed as membership
in the chosen complement after an inner automorphism of the target. -/
def Alignable (e : K ⋊[ρ] A ≃* K ⋊[ρ'] A) : Prop :=
  ∃ t : K ⋊[ρ'] A, PreservesComplement (e.trans (MulAut.conj t))

theorem orbit_of_alignable (h : Nat.Coprime (Nat.card K) (Nat.card A))
    (e : K ⋊[ρ] A ≃* K ⋊[ρ'] A) (hc : Alignable e) :
    ∃ (α : MulAut K) (β : MulAut A), Compatible ρ ρ' α β := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨α, β, _, _, hab⟩ := compatible_of_preserves _ (preservesKernel_of_coprime h _) ht
  exact ⟨α, β, hab⟩


/-- Exact orbit criterion for isomorphisms respecting both distinguished subgroups. -/
theorem marked_iff (ρ ρ' : A →* MulAut K) :
    (∃ e : K ⋊[ρ] A ≃* K ⋊[ρ'] A, PreservesKernel e ∧ PreservesComplement e) ↔
      ∃ (α : MulAut K) (β : MulAut A), Compatible ρ ρ' α β := by
  constructor
  · rintro ⟨e, hk, ha⟩
    obtain ⟨α, β, _, _, h⟩ := compatible_of_preserves e hk ha
    exact ⟨α, β, h⟩
  · rintro ⟨α, β, h⟩
    let e := semidirectIso α β h
    have hl (k : K) : e (inl k) = inl (α k) := by
      ext <;> simp [e, semidirectIso]
    have hr (a : A) : e (inr a) = inr (β a) := by
      ext <;> simp [e, semidirectIso]
    refine ⟨e, ?_, ?_⟩
    · intro x
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨α.symm k, e.injective (by rw [hl, α.apply_symm_apply, hk])⟩
      · rintro ⟨k, rfl⟩
        exact ⟨α k, (hl k).symm⟩
    · intro x
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨β.symm a, e.injective (by rw [hr, β.apply_symm_apply, ha])⟩
      · rintro ⟨a, rfl⟩
        exact ⟨β a, (hr a).symm⟩

end A3
