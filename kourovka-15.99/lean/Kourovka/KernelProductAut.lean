import Mathlib.GroupTheory.OrderOfElement
import Kourovka.SemidirectIso

/-!
# G15: Automorphisms and Isomorphisms of Coprime Direct Products of Kernels

This file establishes the factor-preservation and automorphism-splitting
correspondence for direct products of pairwise coprime-order groups:

1. **Two-factor helper (`K₁ × K₂`)**:
   Whenever `Nat.Coprime (Nat.card K₁) (Nat.card K₂')` and
   `Nat.Coprime (Nat.card K₂) (Nat.card K₁')` (and symmetrically for the
   inverse), every `MulEquiv` `K₁ × K₂ ≃* K₁' × K₂'` is uniquely a coordinatewise
   product `e₁.prodCongr e₂`. For a fixed coprime pair, this yields an explicit
   multiplicative equivalence `MulAut (K₁ × K₂) ≃* MulAut K₁ × MulAut K₂`.

2. **Three-factor specialization (`K₁ × K₂ × K₃`)**:
   Parenthesization is Lean's standard right-associative product
   `K₁ × (K₂ × K₃)`. Given pairwise coprime cardinalities `|Kᵢ|` and matching
   cardinalities `|Kᵢ| = |Kᵢ'|`, every `e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃'`
   is uniquely a coordinatewise product `prod3Congr e₁ e₂ e₃`.
   For a fixed pairwise-coprime triple, we construct:
   - `mulAutProd3Equiv : MulAut (K₁ × K₂ × K₃) ≃* MulAut K₁ × MulAut K₂ × MulAut K₃`
   - `actionProd3Equiv : (C →* MulAut (K₁ × K₂ × K₃)) ≃ (C →* MulAut K₁) × (C →* MulAut K₂) × (C →* MulAut K₃)`
   - `compatible_prod3_iff` / `compatible_actionProd3_iff`: exact equivalence of
     `A3.Compatible` on the product with simultaneous `A3.Compatible` on all
     three factors sharing the **same** actor automorphism `β : MulAut C`.

Note: Because `orderOf_dvd_natCard` holds for arbitrary groups (for infinite
groups `Nat.card = 0`, and `Nat.Coprime 0 n ↔ n = 1`), the coprimality
arguments work without needing `[Finite]` typeclass arguments; finite groups
with matching positive cardinalities satisfy all hypotheses automatically.
-/

namespace KernelProductAut

/-! ## Section 1: Two-Factor Coprime Direct Products -/

section TwoFactor

variable {K₁ K₂ K₁' K₂' : Type*} [Group K₁] [Group K₂] [Group K₁'] [Group K₂']

/-- Any homomorphism between groups of coprime cardinalities is trivial. -/
theorem hom_eq_one_of_coprime {G H : Type*} [Group G] [Group H]
    (h : Nat.Coprime (Nat.card G) (Nat.card H)) (f : G →* H) (g : G) :
    f g = 1 := by
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_one
  rw [← h.gcd_eq_one]
  exact Nat.dvd_gcd ((orderOf_map_dvd f g).trans (orderOf_dvd_natCard g))
    (orderOf_dvd_natCard (f g))

/-- A homomorphism `K₁ × K₂ →* K₁' × K₂'` maps pure first-factor elements
`(k₁, 1)` to elements with trivial second coordinate when `|K₁|` and `|K₂'|`
are coprime. -/
theorem prodHom_inl_snd (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂'))
    (f : K₁ × K₂ →* K₁' × K₂') (k₁ : K₁) :
    (f (k₁, 1)).2 = 1 :=
  hom_eq_one_of_coprime h₁₂ ((MonoidHom.snd K₁' K₂').comp (f.comp (MonoidHom.inl K₁ K₂))) k₁

/-- A homomorphism `K₁ × K₂ →* K₁' × K₂'` maps pure second-factor elements
`(1, k₂)` to elements with trivial first coordinate when `|K₂|` and `|K₁'|`
are coprime. -/
theorem prodHom_inr_fst (h₂₁ : Nat.Coprime (Nat.card K₂) (Nat.card K₁'))
    (f : K₁ × K₂ →* K₁' × K₂') (k₂ : K₂) :
    (f (1, k₂)).1 = 1 :=
  hom_eq_one_of_coprime h₂₁ ((MonoidHom.fst K₁' K₂').comp (f.comp (MonoidHom.inr K₁ K₂))) k₂

/-- Restriction of a homomorphism `K₁ × K₂ →* K₁' × K₂'` to the first factor. -/
def prodHomFst (f : K₁ × K₂ →* K₁' × K₂') : K₁ →* K₁' :=
  (MonoidHom.fst K₁' K₂').comp (f.comp (MonoidHom.inl K₁ K₂))

/-- Restriction of a homomorphism `K₁ × K₂ →* K₁' × K₂'` to the second factor. -/
def prodHomSnd (f : K₁ × K₂ →* K₁' × K₂') : K₂ →* K₂' :=
  (MonoidHom.snd K₁' K₂').comp (f.comp (MonoidHom.inr K₁ K₂))

@[simp]
theorem prodHomFst_apply (f : K₁ × K₂ →* K₁' × K₂') (k₁ : K₁) :
    prodHomFst f k₁ = (f (k₁, 1)).1 := rfl

@[simp]
theorem prodHomSnd_apply (f : K₁ × K₂ →* K₁' × K₂') (k₂ : K₂) :
    prodHomSnd f k₂ = (f (1, k₂)).2 := rfl

/-- Any homomorphism `K₁ × K₂ →* K₁' × K₂'` with cross-coprime factor orders
splits coordinatewise as `(prodHomFst f k₁, prodHomSnd f k₂)`. -/
theorem prodHom_apply_eq (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂'))
    (h₂₁ : Nat.Coprime (Nat.card K₂) (Nat.card K₁'))
    (f : K₁ × K₂ →* K₁' × K₂') (k₁ : K₁) (k₂ : K₂) :
    f (k₁, k₂) = (prodHomFst f k₁, prodHomSnd f k₂) := by
  have hmul : (k₁, k₂) = (k₁, (1 : K₂)) * ((1 : K₁), k₂) := by
    ext <;> simp
  rw [hmul, map_mul]
  ext
  · simp [prodHom_inr_fst h₂₁ f k₂]
  · simp [prodHom_inl_snd h₁₂ f k₁]

/-- Extract the first-factor `MulEquiv` from a `MulEquiv` of two coprime products. -/
def prodMulEquivToFst
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂'))
    (h₁₂' : Nat.Coprime (Nat.card K₁') (Nat.card K₂))
    (e : K₁ × K₂ ≃* K₁' × K₂') : K₁ ≃* K₁' where
  toFun k₁ := (e (k₁, 1)).1
  invFun k₁' := (e.symm (k₁', 1)).1
  left_inv k₁ := by
    have h1 : e (k₁, 1) = ((e (k₁, 1)).1, 1) := by
      ext
      · rfl
      · exact prodHom_inl_snd h₁₂ e.toMonoidHom k₁
    have h2 := congrArg (fun p : K₁ × K₂ => p.1) (e.symm_apply_apply (k₁, 1))
    rw [h1] at h2
    exact h2
  right_inv k₁' := by
    have h1 : e.symm (k₁', 1) = ((e.symm (k₁', 1)).1, 1) := by
      ext
      · rfl
      · exact prodHom_inl_snd h₁₂' e.symm.toMonoidHom k₁'
    have h2 := congrArg (fun p : K₁' × K₂' => p.1) (e.apply_symm_apply (k₁', 1))
    rw [h1] at h2
    exact h2
  map_mul' a b := (prodHomFst e.toMonoidHom).map_mul a b

/-- Extract the second-factor `MulEquiv` from a `MulEquiv` of two coprime products. -/
def prodMulEquivToSnd
    (h₂₁ : Nat.Coprime (Nat.card K₂) (Nat.card K₁'))
    (h₂₁' : Nat.Coprime (Nat.card K₂') (Nat.card K₁))
    (e : K₁ × K₂ ≃* K₁' × K₂') : K₂ ≃* K₂' where
  toFun k₂ := (e (1, k₂)).2
  invFun k₂' := (e.symm (1, k₂')).2
  left_inv k₂ := by
    have h1 : e (1, k₂) = (1, (e (1, k₂)).2) := by
      ext
      · exact prodHom_inr_fst h₂₁ e.toMonoidHom k₂
      · rfl
    have h2 := congrArg (fun p : K₁ × K₂ => p.2) (e.symm_apply_apply (1, k₂))
    rw [h1] at h2
    exact h2
  right_inv k₂' := by
    have h1 : e.symm (1, k₂') = (1, (e.symm (1, k₂')).2) := by
      ext
      · exact prodHom_inr_fst h₂₁' e.symm.toMonoidHom k₂'
      · rfl
    have h2 := congrArg (fun p : K₁' × K₂' => p.2) (e.apply_symm_apply (1, k₂'))
    rw [h1] at h2
    exact h2
  map_mul' a b := (prodHomSnd e.toMonoidHom).map_mul a b

@[simp]
theorem prodMulEquivToFst_apply
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂'))
    (h₁₂' : Nat.Coprime (Nat.card K₁') (Nat.card K₂))
    (e : K₁ × K₂ ≃* K₁' × K₂') (k₁ : K₁) :
    prodMulEquivToFst h₁₂ h₁₂' e k₁ = (e (k₁, 1)).1 := rfl

@[simp]
theorem prodMulEquivToSnd_apply
    (h₂₁ : Nat.Coprime (Nat.card K₂) (Nat.card K₁'))
    (h₂₁' : Nat.Coprime (Nat.card K₂') (Nat.card K₁))
    (e : K₁ × K₂ ≃* K₁' × K₂') (k₂ : K₂) :
    prodMulEquivToSnd h₂₁ h₂₁' e k₂ = (e (1, k₂)).2 := rfl

/-- Bijection between isomorphisms `K₁ × K₂ ≃* K₁' × K₂'` and pairs of
coordinate isomorphisms `(K₁ ≃* K₁') × (K₂ ≃* K₂')` under coprime factor orders. -/
def prodMulEquivEquiv
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂'))
    (h₂₁ : Nat.Coprime (Nat.card K₂) (Nat.card K₁'))
    (h₁₂' : Nat.Coprime (Nat.card K₁') (Nat.card K₂))
    (h₂₁' : Nat.Coprime (Nat.card K₂') (Nat.card K₁)) :
    (K₁ × K₂ ≃* K₁' × K₂') ≃ (K₁ ≃* K₁') × (K₂ ≃* K₂') where
  toFun e := (prodMulEquivToFst h₁₂ h₁₂' e, prodMulEquivToSnd h₂₁ h₂₁' e)
  invFun p := p.1.prodCongr p.2
  left_inv e := by
    ext ⟨k₁, k₂⟩
    · exact congrArg Prod.fst (prodHom_apply_eq h₁₂ h₂₁ e.toMonoidHom k₁ k₂).symm
    · exact congrArg Prod.snd (prodHom_apply_eq h₁₂ h₂₁ e.toMonoidHom k₁ k₂).symm
  right_inv p := by
    rcases p with ⟨e₁, e₂⟩
    ext k₁ <;> rfl

@[simp]
theorem prodMulEquivEquiv_symm_apply
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂'))
    (h₂₁ : Nat.Coprime (Nat.card K₂) (Nat.card K₁'))
    (h₁₂' : Nat.Coprime (Nat.card K₁') (Nat.card K₂))
    (h₂₁' : Nat.Coprime (Nat.card K₂') (Nat.card K₁))
    (p : (K₁ ≃* K₁') × (K₂ ≃* K₂')) :
    (prodMulEquivEquiv h₁₂ h₂₁ h₁₂' h₂₁').symm p = p.1.prodCongr p.2 := rfl

/-- Multiplicative equivalence `MulAut (K₁ × K₂) ≃* MulAut K₁ × MulAut K₂`
for two coprime-order groups. -/
def mulAutProdEquiv (h : Nat.Coprime (Nat.card K₁) (Nat.card K₂)) :
    MulAut (K₁ × K₂) ≃* MulAut K₁ × MulAut K₂ :=
  { prodMulEquivEquiv h h.symm h h.symm with
    map_mul' := fun α β => by
      ext k₁
      · change (α (β (k₁, 1))).1 = (α ((β (k₁, 1)).1, 1)).1
        have hβ : β (k₁, 1) = ((β (k₁, 1)).1, 1) := by
          ext
          · rfl
          · exact prodHom_inl_snd h β.toMonoidHom k₁
        conv_lhs => rw [hβ]
      · change (α (β (1, k₁))).2 = (α (1, (β (1, k₁)).2)).2
        have hβ : β (1, k₁) = (1, (β (1, k₁)).2) := by
          ext
          · exact prodHom_inr_fst h.symm β.toMonoidHom k₁
          · rfl
        conv_lhs => rw [hβ] }

@[simp]
theorem mulAutProdEquiv_apply_fst (h : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (α : MulAut (K₁ × K₂)) (k₁ : K₁) :
    (mulAutProdEquiv h α).1 k₁ = (α (k₁, 1)).1 := rfl

@[simp]
theorem mulAutProdEquiv_apply_snd (h : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (α : MulAut (K₁ × K₂)) (k₂ : K₂) :
    (mulAutProdEquiv h α).2 k₂ = (α (1, k₂)).2 := rfl

@[simp]
theorem mulAutProdEquiv_symm_apply (h : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (α₁ : MulAut K₁) (α₂ : MulAut K₂) (k₁ : K₁) (k₂ : K₂) :
    (mulAutProdEquiv h).symm (α₁, α₂) (k₁, k₂) = (α₁ k₁, α₂ k₂) := rfl

theorem mulAutProd_eval (h : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (α : MulAut (K₁ × K₂)) (k₁ : K₁) (k₂ : K₂) :
    α (k₁, k₂) = ((mulAutProdEquiv h α).1 k₁, (mulAutProdEquiv h α).2 k₂) :=
  prodHom_apply_eq h h.symm α.toMonoidHom k₁ k₂

end TwoFactor

/-! ## Section 2: Three-Factor Coprime Direct Products (`K₁ × (K₂ × K₃)`)

Parenthesization convention: throughout this file, `K₁ × K₂ × K₃` is Lean's
standard right-associated product `K₁ × (K₂ × K₃)`. -/

private lemma coprime_first_rest {K₁ K₂ K₃ : Type*}
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃)) :
    Nat.Coprime (Nat.card K₁) (Nat.card (K₂ × K₃)) := by
  rw [Nat.card_prod]
  exact h₁₂.mul_right h₁₃

section ThreeFactor

variable {K₁ K₂ K₃ K₁' K₂' K₃' : Type*}
  [Group K₁] [Group K₂] [Group K₃]
  [Group K₁'] [Group K₂'] [Group K₃']

/-- Coordinatewise `MulEquiv` on right-associated triples `K₁ × (K₂ × K₃)`. -/
def prod3Congr (e₁ : K₁ ≃* K₁') (e₂ : K₂ ≃* K₂') (e₃ : K₃ ≃* K₃') :
    K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃' :=
  e₁.prodCongr (e₂.prodCongr e₃)

@[simp]
theorem prod3Congr_apply (e₁ : K₁ ≃* K₁') (e₂ : K₂ ≃* K₂') (e₃ : K₃ ≃* K₃')
    (k₁ : K₁) (k₂ : K₂) (k₃ : K₃) :
    prod3Congr e₁ e₂ e₃ (k₁, k₂, k₃) = (e₁ k₁, e₂ k₂, e₃ k₃) := rfl

@[simp]
theorem prod3Congr_symm (e₁ : K₁ ≃* K₁') (e₂ : K₂ ≃* K₂') (e₃ : K₃ ≃* K₃') :
    (prod3Congr e₁ e₂ e₃).symm = prod3Congr e₁.symm e₂.symm e₃.symm := rfl

theorem prod3Congr_refl :
    prod3Congr (MulEquiv.refl K₁) (MulEquiv.refl K₂) (MulEquiv.refl K₃) =
      MulEquiv.refl (K₁ × K₂ × K₃) := by
  ext ⟨k₁, k₂, k₃⟩ <;> rfl

theorem prod3Congr_trans {K₁'' K₂'' K₃'' : Type*} [Group K₁''] [Group K₂''] [Group K₃'']
    (e₁ : K₁ ≃* K₁') (e₂ : K₂ ≃* K₂') (e₃ : K₃ ≃* K₃')
    (f₁ : K₁' ≃* K₁'') (f₂ : K₂' ≃* K₂'') (f₃ : K₃' ≃* K₃'') :
    (prod3Congr e₁ e₂ e₃).trans (prod3Congr f₁ f₂ f₃) =
      prod3Congr (e₁.trans f₁) (e₂.trans f₂) (e₃.trans f₃) := by
  ext ⟨k₁, k₂, k₃⟩ <;> rfl

/-- Coordinatewise `prod3Congr` is injective on triples of factor isomorphisms
(without any coprimality assumption). -/
theorem prod3Congr_eq_iff (e₁ f₁ : K₁ ≃* K₁') (e₂ f₂ : K₂ ≃* K₂') (e₃ f₃ : K₃ ≃* K₃') :
    prod3Congr e₁ e₂ e₃ = prod3Congr f₁ f₂ f₃ ↔ e₁ = f₁ ∧ e₂ = f₂ ∧ e₃ = f₃ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext k₁; exact congrArg (fun g : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃' => (g (k₁, 1, 1)).1) h
    · ext k₂; exact congrArg (fun g : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃' => (g (1, k₂, 1)).2.1) h
    · ext k₃; exact congrArg (fun g : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃' => (g (1, 1, k₃)).2.2) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Bijection between isomorphisms `K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃'` and triples
of factor isomorphisms `(K₁ ≃* K₁') × (K₂ ≃* K₂') × (K₃ ≃* K₃')`, given matching
cardinalities and pairwise coprime factor orders. -/
def prod3MulEquivEquiv
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃)) :
    (K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') ≃
      (K₁ ≃* K₁') × (K₂ ≃* K₂') × (K₃ ≃* K₃') :=
  have h1_23' : Nat.Coprime (Nat.card K₁) (Nat.card (K₂' × K₃')) := by
    rw [Nat.card_prod, ← hc₂, ← hc₃]; exact h₁₂.mul_right h₁₃
  have h23_1' : Nat.Coprime (Nat.card (K₂ × K₃)) (Nat.card K₁') := by
    rw [Nat.card_prod, ← hc₁]; exact (h₁₂.mul_right h₁₃).symm
  have h1'_23 : Nat.Coprime (Nat.card K₁') (Nat.card (K₂ × K₃)) := by
    rw [Nat.card_prod, ← hc₁]; exact h₁₂.mul_right h₁₃
  have h23'_1 : Nat.Coprime (Nat.card (K₂' × K₃')) (Nat.card K₁) := by
    rw [Nat.card_prod, ← hc₂, ← hc₃]; exact (h₁₂.mul_right h₁₃).symm
  have h2_3' : Nat.Coprime (Nat.card K₂) (Nat.card K₃') := hc₃ ▸ h₂₃
  have h3_2' : Nat.Coprime (Nat.card K₃) (Nat.card K₂') := hc₂ ▸ h₂₃.symm
  have h2'_3 : Nat.Coprime (Nat.card K₂') (Nat.card K₃) := hc₂ ▸ h₂₃
  have h3'_2 : Nat.Coprime (Nat.card K₃') (Nat.card K₂) := hc₃ ▸ h₂₃.symm
  (prodMulEquivEquiv h1_23' h23_1' h1'_23 h23'_1).trans
    (Equiv.prodCongr (Equiv.refl (K₁ ≃* K₁'))
      (prodMulEquivEquiv h2_3' h3_2' h2'_3 h3'_2))

/-- First-factor restriction of a three-factor product isomorphism. -/
def prod3MulEquivTo1
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') : K₁ ≃* K₁' :=
  (prod3MulEquivEquiv hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e).1

/-- Second-factor restriction of a three-factor product isomorphism. -/
def prod3MulEquivTo2
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') : K₂ ≃* K₂' :=
  (prod3MulEquivEquiv hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e).2.1

/-- Third-factor restriction of a three-factor product isomorphism. -/
def prod3MulEquivTo3
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') : K₃ ≃* K₃' :=
  (prod3MulEquivEquiv hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e).2.2

@[simp]
theorem prod3MulEquivTo1_apply
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') (k₁ : K₁) :
    prod3MulEquivTo1 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₁ = (e (k₁, 1, 1)).1 := rfl

@[simp]
theorem prod3MulEquivTo2_apply
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') (k₂ : K₂) :
    prod3MulEquivTo2 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₂ = (e (1, k₂, 1)).2.1 := rfl

@[simp]
theorem prod3MulEquivTo3_apply
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') (k₃ : K₃) :
    prod3MulEquivTo3 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₃ = (e (1, 1, k₃)).2.2 := rfl

@[simp]
theorem prod3MulEquivTo1_prod3Congr
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e₁ : K₁ ≃* K₁') (e₂ : K₂ ≃* K₂') (e₃ : K₃ ≃* K₃') :
    prod3MulEquivTo1 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ (prod3Congr e₁ e₂ e₃) = e₁ := by
  ext k₁; rfl

@[simp]
theorem prod3MulEquivTo2_prod3Congr
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e₁ : K₁ ≃* K₁') (e₂ : K₂ ≃* K₂') (e₃ : K₃ ≃* K₃') :
    prod3MulEquivTo2 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ (prod3Congr e₁ e₂ e₃) = e₂ := by
  ext k₂; rfl

@[simp]
theorem prod3MulEquivTo3_prod3Congr
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e₁ : K₁ ≃* K₁') (e₂ : K₂ ≃* K₂') (e₃ : K₃ ≃* K₃') :
    prod3MulEquivTo3 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ (prod3Congr e₁ e₂ e₃) = e₃ := by
  ext k₃; rfl

@[simp]
theorem prod3MulEquivEquiv_symm_apply
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (t : (K₁ ≃* K₁') × (K₂ ≃* K₂') × (K₃ ≃* K₃')) :
    (prod3MulEquivEquiv hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃).symm t =
      prod3Congr t.1 t.2.1 t.2.2 := rfl

/-- Every isomorphism `K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃'` of pairwise coprime
groups with matching cardinalities is uniquely a coordinatewise product
`prod3Congr e₁ e₂ e₃`. -/
theorem prod3MulEquiv_existsUnique
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') :
    ∃! t : (K₁ ≃* K₁') × (K₂ ≃* K₂') × (K₃ ≃* K₃'),
      e = prod3Congr t.1 t.2.1 t.2.2 := by
  let E := prod3MulEquivEquiv hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃
  refine ⟨E e, (E.symm_apply_apply e).symm, ?_⟩
  intro t ht
  have : E e = E (E.symm t) := congrArg E ht
  rw [E.apply_symm_apply] at this
  exact this.symm

/-- Coordinatewise evaluation of any isomorphism `K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃'`. -/
theorem prod3MulEquiv_eval
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') (k₁ : K₁) (k₂ : K₂) (k₃ : K₃) :
    e (k₁, k₂, k₃) =
      (prod3MulEquivTo1 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₁,
       prod3MulEquivTo2 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₂,
       prod3MulEquivTo3 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₃) := by
  have h := (prod3MulEquivEquiv hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃).symm_apply_apply e
  exact congrArg (fun f : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃' => f (k₁, k₂, k₃)) h.symm

/-- Pure first-factor preservation for `K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃'`. -/
theorem prod3MulEquiv_pure1
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') (k₁ : K₁) :
    e (k₁, 1, 1) = (prod3MulEquivTo1 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₁, 1, 1) := by
  simpa only [map_one] using prod3MulEquiv_eval hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₁ 1 1

/-- Pure second-factor preservation for `K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃'`. -/
theorem prod3MulEquiv_pure2
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') (k₂ : K₂) :
    e (1, k₂, 1) = (1, prod3MulEquivTo2 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₂, 1) := by
  simpa only [map_one] using prod3MulEquiv_eval hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e 1 k₂ 1

/-- Pure third-factor preservation for `K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃'`. -/
theorem prod3MulEquiv_pure3
    (hc₁ : Nat.card K₁ = Nat.card K₁')
    (hc₂ : Nat.card K₂ = Nat.card K₂')
    (hc₃ : Nat.card K₃ = Nat.card K₃')
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (e : K₁ × K₂ × K₃ ≃* K₁' × K₂' × K₃') (k₃ : K₃) :
    e (1, 1, k₃) = (1, 1, prod3MulEquivTo3 hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e k₃) := by
  simpa only [map_one] using prod3MulEquiv_eval hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃ e 1 1 k₃

end ThreeFactor

/-! ## Section 3: Fixed-Triple `MulAut` Multiplicative Equivalence -/

section FixedTripleAut

variable {K₁ K₂ K₃ : Type*} [Group K₁] [Group K₂] [Group K₃]

/-- Explicit multiplicative group equivalence
`MulAut (K₁ × K₂ × K₃) ≃* MulAut K₁ × MulAut K₂ × MulAut K₃`
for a fixed pairwise-coprime triple. -/
def mulAutProd3Equiv
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃)) :
    MulAut (K₁ × K₂ × K₃) ≃* MulAut K₁ × MulAut K₂ × MulAut K₃ :=
  (mulAutProdEquiv (coprime_first_rest h₁₂ h₁₃)).trans
    ((MulEquiv.refl (MulAut K₁)).prodCongr (mulAutProdEquiv h₂₃))

@[simp]
theorem mulAutProd3Equiv_apply_1
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (α : MulAut (K₁ × K₂ × K₃)) (k₁ : K₁) :
    (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).1 k₁ = (α (k₁, 1, 1)).1 := rfl

@[simp]
theorem mulAutProd3Equiv_apply_2
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (α : MulAut (K₁ × K₂ × K₃)) (k₂ : K₂) :
    (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.1 k₂ = (α (1, k₂, 1)).2.1 := rfl

@[simp]
theorem mulAutProd3Equiv_apply_3
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (α : MulAut (K₁ × K₂ × K₃)) (k₃ : K₃) :
    (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.2 k₃ = (α (1, 1, k₃)).2.2 := rfl

@[simp]
theorem mulAutProd3Equiv_symm_eq
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (α₁ : MulAut K₁) (α₂ : MulAut K₂) (α₃ : MulAut K₃) :
    (mulAutProd3Equiv h₁₂ h₁₃ h₂₃).symm (α₁, α₂, α₃) = prod3Congr α₁ α₂ α₃ := rfl

@[simp]
theorem mulAutProd3Equiv_prod3Congr
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (α₁ : MulAut K₁) (α₂ : MulAut K₂) (α₃ : MulAut K₃) :
    mulAutProd3Equiv h₁₂ h₁₃ h₂₃ (prod3Congr α₁ α₂ α₃) = (α₁, α₂, α₃) :=
  (mulAutProd3Equiv h₁₂ h₁₃ h₂₃).apply_symm_apply (α₁, α₂, α₃)

@[simp]
theorem mulAutProd3Equiv_symm_apply
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (α₁ : MulAut K₁) (α₂ : MulAut K₂) (α₃ : MulAut K₃)
    (k₁ : K₁) (k₂ : K₂) (k₃ : K₃) :
    (mulAutProd3Equiv h₁₂ h₁₃ h₂₃).symm (α₁, α₂, α₃) (k₁, k₂, k₃) =
      (α₁ k₁, α₂ k₂, α₃ k₃) := rfl

theorem mulAutProd3_eval
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (α : MulAut (K₁ × K₂ × K₃)) (k₁ : K₁) (k₂ : K₂) (k₃ : K₃) :
    α (k₁, k₂, k₃) =
      ((mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).1 k₁,
       (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.1 k₂,
       (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.2 k₃) := by
  have h := (mulAutProd3Equiv h₁₂ h₁₃ h₂₃).symm_apply_apply α
  exact congrArg (fun f : MulAut (K₁ × K₂ × K₃) => f (k₁, k₂, k₃)) h.symm

end FixedTripleAut

/-! ## Section 4: Action Homomorphism Correspondence -/

section ActionCorrespondence

variable {C K₁ K₂ K₃ : Type*} [Group C] [Group K₁] [Group K₂] [Group K₃]

/-- Construct a product action `C →* MulAut (K₁ × K₂ × K₃)` from three factor
actions `ρᵢ : C →* MulAut Kᵢ`. Requires no coprimality. -/
def actionProd3 (ρ₁ : C →* MulAut K₁) (ρ₂ : C →* MulAut K₂) (ρ₃ : C →* MulAut K₃) :
    C →* MulAut (K₁ × K₂ × K₃) where
  toFun c := prod3Congr (ρ₁ c) (ρ₂ c) (ρ₃ c)
  map_one' := by
    ext ⟨k₁, k₂, k₃⟩ <;> simp
  map_mul' c₁ c₂ := by
    ext ⟨k₁, k₂, k₃⟩ <;> simp

@[simp]
theorem actionProd3_apply (ρ₁ : C →* MulAut K₁) (ρ₂ : C →* MulAut K₂) (ρ₃ : C →* MulAut K₃)
    (c : C) (k₁ : K₁) (k₂ : K₂) (k₃ : K₃) :
    actionProd3 ρ₁ ρ₂ ρ₃ c (k₁, k₂, k₃) = (ρ₁ c k₁, ρ₂ c k₂, ρ₃ c k₃) := rfl

/-- First-factor restriction of an action `ρ : C →* MulAut (K₁ × K₂ × K₃)`. -/
def actionFactor1
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ : C →* MulAut (K₁ × K₂ × K₃)) : C →* MulAut K₁ :=
  (MonoidHom.fst (MulAut K₁) (MulAut K₂ × MulAut K₃)).comp
    ((mulAutProd3Equiv h₁₂ h₁₃ h₂₃).toMonoidHom.comp ρ)

/-- Second-factor restriction of an action `ρ : C →* MulAut (K₁ × K₂ × K₃)`. -/
def actionFactor2
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ : C →* MulAut (K₁ × K₂ × K₃)) : C →* MulAut K₂ :=
  (MonoidHom.fst (MulAut K₂) (MulAut K₃)).comp
    ((MonoidHom.snd (MulAut K₁) (MulAut K₂ × MulAut K₃)).comp
      ((mulAutProd3Equiv h₁₂ h₁₃ h₂₃).toMonoidHom.comp ρ))

/-- Third-factor restriction of an action `ρ : C →* MulAut (K₁ × K₂ × K₃)`. -/
def actionFactor3
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ : C →* MulAut (K₁ × K₂ × K₃)) : C →* MulAut K₃ :=
  (MonoidHom.snd (MulAut K₂) (MulAut K₃)).comp
    ((MonoidHom.snd (MulAut K₁) (MulAut K₂ × MulAut K₃)).comp
      ((mulAutProd3Equiv h₁₂ h₁₃ h₂₃).toMonoidHom.comp ρ))

@[simp]
theorem actionFactor1_apply
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ : C →* MulAut (K₁ × K₂ × K₃)) (c : C) (k₁ : K₁) :
    actionFactor1 h₁₂ h₁₃ h₂₃ ρ c k₁ = (ρ c (k₁, 1, 1)).1 := rfl

@[simp]
theorem actionFactor2_apply
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ : C →* MulAut (K₁ × K₂ × K₃)) (c : C) (k₂ : K₂) :
    actionFactor2 h₁₂ h₁₃ h₂₃ ρ c k₂ = (ρ c (1, k₂, 1)).2.1 := rfl

@[simp]
theorem actionFactor3_apply
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ : C →* MulAut (K₁ × K₂ × K₃)) (c : C) (k₃ : K₃) :
    actionFactor3 h₁₂ h₁₃ h₂₃ ρ c k₃ = (ρ c (1, 1, k₃)).2.2 := rfl

@[simp]
theorem actionFactor1_actionProd3
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ₁ : C →* MulAut K₁) (ρ₂ : C →* MulAut K₂) (ρ₃ : C →* MulAut K₃) :
    actionFactor1 h₁₂ h₁₃ h₂₃ (actionProd3 ρ₁ ρ₂ ρ₃) = ρ₁ := by
  ext c k₁; rfl

@[simp]
theorem actionFactor2_actionProd3
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ₁ : C →* MulAut K₁) (ρ₂ : C →* MulAut K₂) (ρ₃ : C →* MulAut K₃) :
    actionFactor2 h₁₂ h₁₃ h₂₃ (actionProd3 ρ₁ ρ₂ ρ₃) = ρ₂ := by
  ext c k₂; rfl

@[simp]
theorem actionFactor3_actionProd3
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ₁ : C →* MulAut K₁) (ρ₂ : C →* MulAut K₂) (ρ₃ : C →* MulAut K₃) :
    actionFactor3 h₁₂ h₁₃ h₂₃ (actionProd3 ρ₁ ρ₂ ρ₃) = ρ₃ := by
  ext c k₃; rfl

theorem actionProd3_actionFactors
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ : C →* MulAut (K₁ × K₂ × K₃)) :
    actionProd3 (actionFactor1 h₁₂ h₁₃ h₂₃ ρ)
      (actionFactor2 h₁₂ h₁₃ h₂₃ ρ)
      (actionFactor3 h₁₂ h₁₃ h₂₃ ρ) = ρ := by
  ext c ⟨k₁, k₂, k₃⟩
  · exact congrArg Prod.fst (mulAutProd3_eval h₁₂ h₁₃ h₂₃ (ρ c) k₁ k₂ k₃).symm
  · exact congrArg (fun p => p.2.1) (mulAutProd3_eval h₁₂ h₁₃ h₂₃ (ρ c) k₁ k₂ k₃).symm
  · exact congrArg (fun p => p.2.2) (mulAutProd3_eval h₁₂ h₁₃ h₂₃ (ρ c) k₁ k₂ k₃).symm

/-- Evaluation of any action `ρ : C →* MulAut (K₁ × K₂ × K₃)` via its three
factor restrictions. -/
theorem action_eval_prod3
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ : C →* MulAut (K₁ × K₂ × K₃)) (c : C) (k₁ : K₁) (k₂ : K₂) (k₃ : K₃) :
    ρ c (k₁, k₂, k₃) =
      (actionFactor1 h₁₂ h₁₃ h₂₃ ρ c k₁,
       actionFactor2 h₁₂ h₁₃ h₂₃ ρ c k₂,
       actionFactor3 h₁₂ h₁₃ h₂₃ ρ c k₃) :=
  mulAutProd3_eval h₁₂ h₁₃ h₂₃ (ρ c) k₁ k₂ k₃

/-- Explicit bijection identifying homomorphisms `C →* MulAut (K₁ × K₂ × K₃)`
with triples of homomorphisms `(C →* MulAut K₁) × (C →* MulAut K₂) × (C →* MulAut K₃)`. -/
def actionProd3Equiv
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃)) :
    (C →* MulAut (K₁ × K₂ × K₃)) ≃
      (C →* MulAut K₁) × (C →* MulAut K₂) × (C →* MulAut K₃) where
  toFun ρ :=
    (actionFactor1 h₁₂ h₁₃ h₂₃ ρ,
     actionFactor2 h₁₂ h₁₃ h₂₃ ρ,
     actionFactor3 h₁₂ h₁₃ h₂₃ ρ)
  invFun t := actionProd3 t.1 t.2.1 t.2.2
  left_inv ρ := actionProd3_actionFactors h₁₂ h₁₃ h₂₃ ρ
  right_inv t := by
    rcases t with ⟨ρ₁, ρ₂, ρ₃⟩
    ext c k <;> rfl

@[simp]
theorem actionProd3Equiv_symm_apply
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (t : (C →* MulAut K₁) × (C →* MulAut K₂) × (C →* MulAut K₃)) :
    (actionProd3Equiv h₁₂ h₁₃ h₂₃).symm t = actionProd3 t.1 t.2.1 t.2.2 := rfl

end ActionCorrespondence

/-! ## Section 5: `A3.Compatible` on Product Kernels -/

section Compatibility

variable {C K₁ K₂ K₃ : Type*} [Group C] [Group K₁] [Group K₂] [Group K₃]

/-- For coordinatewise product actions and a coordinatewise kernel automorphism,
`A3.Compatible` with a single shared `β : MulAut C` holds iff `A3.Compatible`
holds simultaneously on all three factors with the same `β` (exact orientation
from `A3.Compatible`: `ρ' (β a) = (α.symm.trans (ρ a)).trans α`). -/
theorem compatible_actionProd3_iff
    (ρ₁ ρ₁' : C →* MulAut K₁) (ρ₂ ρ₂' : C →* MulAut K₂) (ρ₃ ρ₃' : C →* MulAut K₃)
    (α₁ : MulAut K₁) (α₂ : MulAut K₂) (α₃ : MulAut K₃) (β : MulAut C) :
    A3.Compatible (actionProd3 ρ₁ ρ₂ ρ₃) (actionProd3 ρ₁' ρ₂' ρ₃')
      (prod3Congr α₁ α₂ α₃) β ↔
      A3.Compatible ρ₁ ρ₁' α₁ β ∧
      A3.Compatible ρ₂ ρ₂' α₂ β ∧
      A3.Compatible ρ₃ ρ₃' α₃ β := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro c; ext k₁
      have eq := congrArg (fun f : MulAut (K₁ × K₂ × K₃) => (f (k₁, 1, 1)).1) (h c)
      simpa [A3.Compatible, actionProd3] using eq
    · intro c; ext k₂
      have eq := congrArg (fun f : MulAut (K₁ × K₂ × K₃) => (f (1, k₂, 1)).2.1) (h c)
      simpa [A3.Compatible, actionProd3] using eq
    · intro c; ext k₃
      have eq := congrArg (fun f : MulAut (K₁ × K₂ × K₃) => (f (1, 1, k₃)).2.2) (h c)
      simpa [A3.Compatible, actionProd3] using eq
  · rintro ⟨h₁, h₂, h₃⟩ c
    ext ⟨k₁, k₂, k₃⟩
    · have eq := congrArg (fun f : MulAut K₁ => f k₁) (h₁ c)
      simpa [A3.Compatible, actionProd3] using eq
    · have eq := congrArg (fun f : MulAut K₂ => f k₂) (h₂ c)
      simpa [A3.Compatible, actionProd3] using eq
    · have eq := congrArg (fun f : MulAut K₃ => f k₃) (h₃ c)
      simpa [A3.Compatible, actionProd3] using eq

/-- For arbitrary actions `ρ, ρ' : C →* MulAut (K₁ × K₂ × K₃)`, an arbitrary
kernel automorphism `α : MulAut (K₁ × K₂ × K₃)`, and a single actor automorphism
`β : MulAut C`, `A3.Compatible ρ ρ' α β` holds iff `A3.Compatible` holds on all
three factor restrictions with the same `β`. -/
theorem compatible_prod3_iff
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ ρ' : C →* MulAut (K₁ × K₂ × K₃))
    (α : MulAut (K₁ × K₂ × K₃)) (β : MulAut C) :
    A3.Compatible ρ ρ' α β ↔
      A3.Compatible (actionFactor1 h₁₂ h₁₃ h₂₃ ρ) (actionFactor1 h₁₂ h₁₃ h₂₃ ρ')
        (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).1 β ∧
      A3.Compatible (actionFactor2 h₁₂ h₁₃ h₂₃ ρ) (actionFactor2 h₁₂ h₁₃ h₂₃ ρ')
        (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.1 β ∧
      A3.Compatible (actionFactor3 h₁₂ h₁₃ h₂₃ ρ) (actionFactor3 h₁₂ h₁₃ h₂₃ ρ')
        (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.2 β := by
  have hρ : ρ = actionProd3 (actionFactor1 h₁₂ h₁₃ h₂₃ ρ)
      (actionFactor2 h₁₂ h₁₃ h₂₃ ρ) (actionFactor3 h₁₂ h₁₃ h₂₃ ρ) :=
    (actionProd3_actionFactors h₁₂ h₁₃ h₂₃ ρ).symm
  have hρ' : ρ' = actionProd3 (actionFactor1 h₁₂ h₁₃ h₂₃ ρ')
      (actionFactor2 h₁₂ h₁₃ h₂₃ ρ') (actionFactor3 h₁₂ h₁₃ h₂₃ ρ') :=
    (actionProd3_actionFactors h₁₂ h₁₃ h₂₃ ρ').symm
  have hα : α = prod3Congr (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).1
      (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.1
      (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.2 :=
    ((mulAutProd3Equiv h₁₂ h₁₃ h₂₃).symm_apply_apply α).symm
  conv_lhs => rw [hρ, hρ', hα]
  exact compatible_actionProd3_iff _ _ _ _ _ _ _ _ _ β

/-- Orbit-level compatibility equivalence for arbitrary actions on a pairwise
coprime three-factor kernel product: existence of `(α, β)` satisfying
`A3.Compatible` is equivalent to existence of a **single shared** `β : MulAut C`
and factor automorphisms `α₁, α₂, α₃` satisfying `A3.Compatible` on each factor. -/
theorem exists_compatible_prod3_iff
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ ρ' : C →* MulAut (K₁ × K₂ × K₃)) :
    (∃ (α : MulAut (K₁ × K₂ × K₃)) (β : MulAut C), A3.Compatible ρ ρ' α β) ↔
      ∃ (β : MulAut C) (α₁ : MulAut K₁) (α₂ : MulAut K₂) (α₃ : MulAut K₃),
        A3.Compatible (actionFactor1 h₁₂ h₁₃ h₂₃ ρ) (actionFactor1 h₁₂ h₁₃ h₂₃ ρ') α₁ β ∧
        A3.Compatible (actionFactor2 h₁₂ h₁₃ h₂₃ ρ) (actionFactor2 h₁₂ h₁₃ h₂₃ ρ') α₂ β ∧
        A3.Compatible (actionFactor3 h₁₂ h₁₃ h₂₃ ρ) (actionFactor3 h₁₂ h₁₃ h₂₃ ρ') α₃ β := by
  constructor
  · rintro ⟨α, β, h⟩
    exact ⟨β, (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).1,
      (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.1,
      (mulAutProd3Equiv h₁₂ h₁₃ h₂₃ α).2.2,
      (compatible_prod3_iff h₁₂ h₁₃ h₂₃ ρ ρ' α β).mp h⟩
  · rintro ⟨β, α₁, α₂, α₃, h₁, h₂, h₃⟩
    refine ⟨(mulAutProd3Equiv h₁₂ h₁₃ h₂₃).symm (α₁, α₂, α₃), β, ?_⟩
    rw [compatible_prod3_iff h₁₂ h₁₃ h₂₃]
    simpa only [MulEquiv.apply_symm_apply] using And.intro h₁ (And.intro h₂ h₃)

/-- Orbit-level compatibility equivalence specialized to `actionProd3`. -/
theorem exists_compatible_actionProd3_iff
    (h₁₂ : Nat.Coprime (Nat.card K₁) (Nat.card K₂))
    (h₁₃ : Nat.Coprime (Nat.card K₁) (Nat.card K₃))
    (h₂₃ : Nat.Coprime (Nat.card K₂) (Nat.card K₃))
    (ρ₁ ρ₁' : C →* MulAut K₁) (ρ₂ ρ₂' : C →* MulAut K₂) (ρ₃ ρ₃' : C →* MulAut K₃) :
    (∃ (α : MulAut (K₁ × K₂ × K₃)) (β : MulAut C),
        A3.Compatible (actionProd3 ρ₁ ρ₂ ρ₃) (actionProd3 ρ₁' ρ₂' ρ₃') α β) ↔
      ∃ (β : MulAut C) (α₁ : MulAut K₁) (α₂ : MulAut K₂) (α₃ : MulAut K₃),
        A3.Compatible ρ₁ ρ₁' α₁ β ∧
        A3.Compatible ρ₂ ρ₂' α₂ β ∧
        A3.Compatible ρ₃ ρ₃' α₃ β := by
  simpa only [actionFactor1_actionProd3, actionFactor2_actionProd3, actionFactor3_actionProd3] using
    exists_compatible_prod3_iff h₁₂ h₁₃ h₂₃ (actionProd3 ρ₁ ρ₂ ρ₃) (actionProd3 ρ₁' ρ₂' ρ₃')

end Compatibility

end KernelProductAut
