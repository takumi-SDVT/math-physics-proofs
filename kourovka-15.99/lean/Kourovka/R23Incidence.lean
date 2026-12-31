import Kourovka.R23ChoiceSupport

/-! Finite incidence arithmetic for the 27 lower support choices.
Each sector has either private actor coordinates or precisely one shared
coordinate in exactly two rows. -/
noncomputable section
namespace Kourovka1599.R23Incidence
open R23OrbitPolynomial R23RowTable R23ChoiceSupport
abbrev ChoiceIdx := Fin 3→Fin 3

def supports (m : Mode) (s : ChoiceIdx) (r : Fin 3) : Finset (Fin 3) :=
  choiceSupport (choice m r (s r))

def sectorOf (m : Mode) (s : ChoiceIdx) : Sector :=
  (choice m 0 (s 0),choice m 1 (s 1),choice m 2 (s 2))

def actorAt (i : Fin 3) : Actor := ![.p,.q,.t] i
theorem actorAt_index (a : Actor) : actorAt (actorIndex a)=a := by cases a <;> rfl
theorem index_actorAt (i : Fin 3) : actorIndex (actorAt i)=i := by fin_cases i <;> rfl

def Private (m : Mode) (s : ChoiceIdx) : Prop :=
  (∀ i r r', i∈supports m s r → i∈supports m s r' → r=r') ∧
    repeatedActor (sectorOf m s)=none

def Pair (m : Mode) (s : ChoiceIdx) (i r r' : Fin 3) : Prop :=
  r≠r' ∧
  (∀ j,i∈supports m s j ↔ j=r ∨ j=r') ∧
  (∀ k,k≠i → ∀ j j',k∈supports m s j → k∈supports m s j' → j=j') ∧
  entry m r i≤4 ∧ entry m r' i≤4 ∧
  repeatedActor (sectorOf m s)=some (actorAt i,Nat.lcm (entry m r i) (entry m r' i)) ∧
  Nat.lcm (entry m r i) (entry m r' i) ∣ scales (actorAt i)

instance (m : Mode) (s : ChoiceIdx) : Decidable (Private m s) := by unfold Private; infer_instance
instance (m : Mode) (s : ChoiceIdx) (i r r' : Fin 3) : Decidable (Pair m s i r r') := by unfold Pair; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sharing (m : Mode) : ∀ s : ChoiceIdx, Private m s ∨ ∃ i r r',Pair m s i r r' := by
  cases m <;> decide +kernel

theorem sectorOf_mem (m : Mode) (s : ChoiceIdx) : sectorOf m s ∈ sectors m := by
  unfold sectors sectorOf
  apply List.mem_flatMap.mpr
  refine ⟨choice m 0 (s 0),choice_mem m 0 _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨choice m 1 (s 1),choice_mem m 1 _,?_⟩
  exact List.mem_map.mpr ⟨choice m 2 (s 2),choice_mem m 2 _,rfl⟩

theorem sectorOf_injective (m : Mode) : Function.Injective (sectorOf m) := by
  intro s t h
  funext r
  apply choice_injective m r
  apply congrArg choiceSupport
  fin_cases r
  · exact congrArg Prod.fst h
  · exact congrArg (fun x : Sector=>x.2.1) h
  · exact congrArg (fun x : Sector=>x.2.2) h

theorem choice_surj (m : Mode) (r : Fin 3) (c : RowChoice) (h : c∈rowChoices m r) :
    ∃ j : Fin 3, choice m r j=c := by
  cases m <;> fin_cases r <;> simp [rowChoices,row1,row2,row3] at h <;>
    rcases h with rfl|rfl|rfl <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩

theorem sectorOf_surj (m : Mode) (s : Sector) (hs : s∈sectors m) :
    ∃ x : ChoiceIdx, sectorOf m x=s := by
  rcases s with ⟨c,d,e⟩
  unfold sectors at hs
  obtain ⟨c',hc',hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨d',hd',hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨e',he',h⟩ := List.mem_map.mp hs
  have h1 : c'=c := congrArg Prod.fst h
  have h2 : d'=d := congrArg (fun x : Sector=>x.2.1) h
  have h3 : e'=e := congrArg (fun x : Sector=>x.2.2) h
  subst c'; subst d'; subst e'
  obtain ⟨i,hi⟩ := choice_surj m 0 c hc'
  obtain ⟨j,hj⟩ := choice_surj m 1 d hd'
  obtain ⟨k,hk⟩ := choice_surj m 2 e he'
  refine ⟨![i,j,k],?_⟩
  change (choice m 0 i,choice m 1 j,choice m 2 k)=(c,d,e)
  rw [hi,hj,hk]

abbrev SectorIdx (m : Mode) := {s : Sector // s∈sectors m}

def sectorEquiv (m : Mode) : ChoiceIdx ≃ SectorIdx m :=
  Equiv.ofBijective (fun s=>⟨sectorOf m s,sectorOf_mem m s⟩)
    ⟨fun _ _ e=>sectorOf_injective m (congrArg Subtype.val e),
      fun s=>by obtain ⟨x,hx⟩:=sectorOf_surj m s.1 s.2; exact ⟨x,Subtype.ext hx⟩⟩

theorem sectors_nodup (m : Mode) : (sectors m).Nodup := by cases m <;> decide +kernel

#print axioms sharing
#print axioms sectorEquiv
#print axioms sectors_nodup
end Kourovka1599.R23Incidence
