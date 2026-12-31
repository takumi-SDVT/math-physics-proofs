import Kourovka.R8ChildAction

/-! The exact free root types involved in the R8 local orbit problem.
High-rank root types are deliberately NOT part of this type. -/
noncomputable section
namespace Kourovka1599.R8FreeRoots
open R8RankModels ActorCoordinates
inductive Kind where
  | prime | cyclicSquare | elementarySquare
  deriving DecidableEq
structure Root where
  p : ℕ
  hp : p.Prime
  hgt : 17<p
  kind : Kind

def Root.model (r : Root) : GModel :=
  match r.kind with
  | .prime => ⟨C r.p⟩
  | .cyclicSquare => ⟨C (r.p^2)⟩
  | .elementarySquare => ⟨E r.p 2⟩

def Root.rank (r : Root) : ℕ :=
  match r.kind with
  | .prime => 1
  | _ => 2

theorem Root.card_model (r : Root) : Nat.card r.model=r.p^r.rank := by
  letI : Fact r.p.Prime := ⟨r.hp⟩
  letI : Fact (3<r.p) := ⟨by have := r.hgt;omega⟩
  cases hk : r.kind
  · simpa [Root.model,Root.rank,hk] using F5GroupOrbit.actorC_card r.p
  · simpa [Root.model,Root.rank,hk] using F5GroupOrbit.actorC_card (r.p^2)
  · simpa [Root.model,Root.rank,hk] using elem_card r.p 2

def freeProduct : List Root→GModel
  | [] => ⟨PUnit⟩
  | r::rs => ⟨r.model×freeProduct rs⟩

def freeOrder : List Root→ℕ
  | [] => 1
  | r::rs => r.p^r.rank * freeOrder rs

theorem freeProduct_card (rs : List Root) : Nat.card (freeProduct rs)=freeOrder rs := by
  induction rs with
  | nil => simp [freeProduct,freeOrder]
  | cons r rs ih =>
    change Nat.card (r.model×freeProduct rs)=r.p^r.rank*freeOrder rs
    rw [Nat.card_prod,r.card_model,ih]

theorem freeOrder_pos (rs : List Root) : 0<freeOrder rs := by
  induction rs with
  | nil => decide
  | cons r rs ih => exact Nat.mul_pos (pow_pos r.hp.pos _) ih

instance (rs : List Root) : Finite (freeProduct rs) :=
  Nat.finite_of_card_ne_zero (by rw [freeProduct_card]; exact (freeOrder_pos rs).ne')

def productAppend : (a b : List Root) → freeProduct (a++b) ≃* (freeProduct a×freeProduct b)
  | [], b =>
    { toFun := fun x=>(PUnit.unit,x)
      invFun := Prod.snd
      left_inv := fun _=>rfl
      right_inv := by rintro ⟨⟨⟩,x⟩;rfl
      map_mul' := by intros;rfl }
  | r::rs,b => by
    change r.model×freeProduct (rs++b) ≃* (r.model×freeProduct rs)×freeProduct b
    exact ((MulEquiv.refl r.model).prodCongr (productAppend rs b)).trans MulEquiv.prodAssoc.symm

theorem prime_dvd_freeOrder (rs : List Root) (p : ℕ) (hp : p.Prime) :
    p∣freeOrder rs ↔ ∃ r∈rs,r.p=p := by
  induction rs with
  | nil => simp [freeOrder,hp.not_dvd_one]
  | cons r rs ih =>
    simp only [freeOrder,List.mem_cons]
    rw [hp.dvd_mul,ih]
    constructor
    · rintro (h|⟨s,hs,he⟩)
      · exact ⟨r,Or.inl rfl,((Nat.prime_dvd_prime_iff_eq hp r.hp).mp (hp.dvd_of_dvd_pow h)).symm⟩
      · exact ⟨s,Or.inr hs,he⟩
    · rintro ⟨s,(rfl|hs),he⟩
      · left
        rw [← he]
        exact dvd_pow_self s.p (by cases h:s.kind <;> simp [Root.rank,h])
      · exact Or.inr ⟨s,hs,he⟩

#print axioms Root.card_model
#print axioms freeProduct_card
#print axioms productAppend
#print axioms prime_dvd_freeOrder
end Kourovka1599.R8FreeRoots
