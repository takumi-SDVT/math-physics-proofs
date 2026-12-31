import Kourovka.R8Catalogue

noncomputable section
namespace Kourovka1599.R8RootCatalogue
open R8Catalogue R8RankModels ActorCoordinates F5GroupOrbit Monoid
variable (p : ℕ) [Fact p.Prime] [Fact (3<p)]

def squareModel : Bool→GModel
  | false => ⟨C (p^2)⟩
  | true => ⟨E p 2⟩

/-- Complete root-group catalogue with a distinguished elementary type. -/
structure RootCat (p d : ℕ) extends Catalogue (p^d) where
  elt : I
  eltIso : Nonempty (model elt ≃* E p d)

def rank1 : RootCat p 1 where
  pos := pow_pos (Fact.out : p.Prime).pos _
  I := Unit
  model := fun _=>⟨E p 1⟩
  card_eq := fun _=>elem_card p 1
  distinct := fun _ _ _=>Subsingleton.elim _ _
  complete := by
    intro G _ hG
    have hG' : Nat.card G=p := by simpa using hG
    letI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG']; exact (Fact.out : p.Prime).ne_zero)
    letI : IsCyclic G := isCyclic_of_prime_card hG'
    letI : CommGroup G := IsCyclic.commGroup
    exact ⟨(),elementary_recognize p 1 hG mul_comm (fun g=>by rw [← hG']; exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard g))⟩
  elt := ()
  eltIso := ⟨MulEquiv.refl _⟩

def rank2 : RootCat p 2 where
  pos := pow_pos (Fact.out : p.Prime).pos _
  I := Bool
  model := squareModel p
  card_eq := by
    intro i;cases i
    · exact actorC_card (p^2)
    · exact elem_card p 2
  distinct := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (square_distinct p h).elim
    · obtain ⟨e⟩ := h
      exact (square_distinct p ⟨e.symm⟩).elim
    · rfl
  complete := by
    intro G _ hG
    rcases square_complete p hG with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  elt := true
  eltIso := ⟨MulEquiv.refl _⟩

def rank3 : RootCat p 3 where
  pos := pow_pos (Fact.out : p.Prime).pos _
  I := Fin 5
  model := P3.oddModels p
  card_eq := P3.card_oddModels p
  distinct := fun i j ⟨e⟩=>P3.odd_distinct p (by have := (Fact.out : 3<p);omega) i j ⟨e⟩
  complete := P3.exists_model_odd p (by have := (Fact.out : 3<p);omega)
  elt := 2
  eltIso := ⟨Kourovka.A8.LowElementaryAction.M3Equiv p⟩

def rank4 : RootCat p 4 where
  pos := pow_pos (Fact.out : p.Prime).pos _
  I := A5.P4Count.Tag
  finiteI := Finite.of_equiv (Fin 15) A5.P4Count.tagEquiv.symm
  model := A5.P4Count.model p
  card_eq := A5.P4Count.model_card p
  distinct := fun i j ⟨e⟩=>A5.P4Count.model_distinct p i j e
  complete := A5.P4Count.model_complete p
  elt := .inl 0
  eltIso := ⟨A5.ElementaryModel.elementaryEquiv p⟩

theorem rank1_card : Nat.card (rank1 p).I=1 := by change Nat.card Unit=1; simp
theorem rank2_card : Nat.card (rank2 p).I=2 := by change Nat.card Bool=2; simp
theorem rank3_card : Nat.card (rank3 p).I=5 := by change Nat.card (Fin 5)=5; simp
theorem rank4_card : Nat.card (rank4 p).I=15 := by
  change Nat.card A5.P4Count.Tag=15
  rw [Nat.card_congr A5.P4Count.tagEquiv,Nat.card_fin]

theorem elementary_tag {d : ℕ} (C : RootCat p d) (i : C.I)
    (hc : ∀ a b : C.model i,a*b=b*a) (hp : ∀ g : C.model i,g^p=1) : i=C.elt := by
  obtain ⟨e⟩ := elementary_recognize p d (C.card_eq i) hc hp
  obtain ⟨ee⟩ := C.eltIso
  exact C.distinct i C.elt ⟨e.trans ee.symm⟩

#print axioms rank1
#print axioms rank2
#print axioms rank3
#print axioms rank4
#print axioms elementary_tag
end Kourovka1599.R8RootCatalogue
