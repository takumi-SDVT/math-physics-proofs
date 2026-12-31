import Kourovka.A8.RowShapes

/-! Explicit finite support-incidence facts used when joining the true GL
sector counts. In particular the exceptional row1 support is private. -/
namespace Kourovka.A8.F5SectorIncidence
open F5OrbitPolynomial RowShapes

def rowSupport (s : Sector) (r : Fin 3) : Finset (Fin 6) :=
  supportOfCode (if r=0 then s.x else if r=1 then s.y else s.z)

def occurrences (s : Sector) (i : Fin 6) : Finset (Fin 3) :=
  Finset.univ.filter (fun r => i ∈ rowSupport s r)

def sharedActors (s : Sector) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => 2 ≤ (occurrences s i).card)

def incidenceOK (s : Sector) : Prop :=
  (∀ i : Fin 6, (occurrences s i).card ≤ 2) ∧
  (sharedActors s).card ≤ 1 ∧
  (s.x = [0] → sharedActors s = ∅)

instance (s : Sector) : Decidable (incidenceOK s) := by
  unfold incidenceOK
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem all_incidence : sectors.all (fun s => decide (incidenceOK s)) = true := by
  decide +kernel

theorem incidence_of_mem {s : Sector} (hs : s ∈ sectors) : incidenceOK s := by
  have h := (List.all_eq_true.mp all_incidence) s hs
  exact of_decide_eq_true h

#print axioms all_incidence
#print axioms incidence_of_mem
end Kourovka.A8.F5SectorIncidence
