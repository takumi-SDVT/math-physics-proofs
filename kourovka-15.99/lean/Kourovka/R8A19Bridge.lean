import Kourovka.R8ForestCount
import Kourovka.A19.Statement

/-! Connect the independently replayed actual dependent product action
classification of A19 to the recursively represented free-root group. -/
noncomputable section
namespace Kourovka1599.R8A19Bridge
open R8FreeRoots R8ForestCount R8NodeCount R8FreeFactor R8RankModels F5GroupOrbit

abbrev rootComm (r : Root) : CommGroup r.model where
  toGroup := r.model.inst
  mul_comm := by
      rcases r with ⟨p,hp,hgt,k⟩
      cases k
      · change ∀ a b : ActorCoordinates.C p, a*b=b*a
        exact mul_comm
      · change ∀ a b : ActorCoordinates.C (p^2), a*b=b*a
        exact mul_comm
      · change ∀ a b : E p 2, a*b=b*a
        exact mul_comm

theorem rootChild (r : Root) :
    @Kourovka.A19.Child r.p r.model (rootComm r) := by
  rcases r with ⟨p,hp,hgt,k⟩
  cases k
  · exact Or.inl ⟨MulEquiv.refl _⟩
  · exact Or.inr (Or.inl ⟨MulEquiv.refl _⟩)
  · exact Or.inr (Or.inr ⟨MulEquiv.refl _⟩)

def freePiIso : (rs : List Root) → freeProduct rs ≃* ((i : Fin rs.length) → (rs.get i).model)
  | [] => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := by intro x; cases x; rfl
      right_inv := by intro f; ext i; exact Fin.elim0 i
      map_mul' := by intros; ext i; exact Fin.elim0 i }
  | r::rs => by
      let e := freePiIso rs
      refine {
        toFun := fun x => @Fin.cons rs.length (fun i : Fin (rs.length+1) => ((r::rs).get i).model) x.1 (e x.2)
        invFun := fun f => (f 0, e.symm (fun i => f i.succ))
        left_inv := ?_
        right_inv := ?_
        map_mul' := ?_ }
      · rintro ⟨a,b⟩
        apply Prod.ext
        · rfl
        · change e.symm (e b) = b
          exact e.symm_apply_apply b
      · intro f
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · change @Fin.cons rs.length (fun i : Fin (rs.length+1) => ((r::rs).get i).model) (f 0) (e (e.symm (fun i => f i.succ))) j.succ = f j.succ
          simp only [Fin.cons_succ,MulEquiv.apply_symm_apply]
      · intro a b
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · change e (a.2*b.2) j = e a.2 j * e b.2 j
          rw [map_mul]
          rfl

theorem freeActorCount : FreeActorCount := by
  intro rs q d hq _hq17 hd _hd4 hnodup hh
  classical
  let I := Fin rs.length
  let p : I → ℕ := fun i => (rs.get i).p
  let G : I → Type := fun i => (rs.get i).model
  letI : Fact q.Prime := ⟨hq⟩
  letI (i : I) : CommGroup (G i) := rootComm (rs.get i)
  have hp (i : I) : (p i).Prime := (rs.get i).hp
  have hinj : Function.Injective p := by
    intro i j he
    apply Fin.ext
    have he' : (rs.map Root.p).get ⟨i.val,by simpa using i.isLt⟩ =
        (rs.map Root.p).get ⟨j.val,by simpa using j.isLt⟩ := by simpa [p] using he
    exact congrArg (fun x : Fin (rs.map Root.p).length => x.val) (hnodup.injective_get he')
  have hc (i : I) : Kourovka.A19.Child (p i) (G i) := rootChild (rs.get i)
  have ho (i : I) : orderOf (q : ZMod (p i))=d :=
    (hh (rs.get i) (List.get_mem ..)).2.1
  have hs (i : I) : ¬ p i ^2∣q^d-1 :=
    (hh (rs.get i) (List.get_mem ..)).2.2
  have he := R8FreeFactor.sourceOrbitEquiv (K:=E q d) (freePiIso rs)
  rw [Nat.card_congr he]
  change Nat.card (Quotient (Kourovka.A19.orbits (∀ i:I, G i) (Kourovka.A19.K q d))) = _
  simpa [I] using Kourovka.A19.orbit_count hp hinj hc hd ho hs

#print axioms freePiIso
#print axioms freeActorCount
end Kourovka1599.R8A19Bridge
