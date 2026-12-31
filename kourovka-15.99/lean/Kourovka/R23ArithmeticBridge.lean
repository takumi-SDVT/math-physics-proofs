import Kourovka.R23KernelChoice
import Kourovka.LowSeedPairs

/-! Every actual arithmetic Triple used by the R4/R7 ladders realizes
the required positive GNU value at an odd group order. This is the
semantic bridge, without rerunning or assuming the finite coverage. -/
namespace Kourovka1599.R23ArithmeticBridge
open LowSeedPairs R23KernelChoice R23OrbitPolynomial
set_option maxHeartbeats 4000000

theorem triple_realizes {X R t k : ℕ} (hX : 5<X) (w : Triple X R t)
    (hk : (if k%2=1 then k else k+9)=1039+16*R+17*((t-1)/3)) :
    ∃ n : ℕ, 0<n ∧ Odd n ∧ gnu n=k := by
  let p : Fin 3→ℕ := ![w.p,w.q,t]
  let a := (w.p-1)/6
  let b := (w.q-1)/4
  let c := (t-1)/6
  have hp : ∀ i,(p i).Prime := by
    intro i; fin_cases i
    · exact w.hp
    · exact w.hq
    · exact w.ht
  have ht5 : 5<t := by
    have := w.ht.two_le
    have := w.modT
    omega
  have hgt : ∀ i,5<p i := by
    intro i; fin_cases i
    · exact hX.trans_le w.pLarge
    · exact hX.trans_le w.qLarge
    · exact ht5
  have hinj : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (w.pne h).elim
    · exact (w.ptne h).elim
    · exact (w.pne h.symm).elim
    · rfl
    · exact (w.qtne h).elim
    · exact (w.ptne h.symm).elim
    · exact (w.qtne h.symm).elim
    · rfl
  have hn : ∀ i j,i≠j → ¬p i∣p j-1 := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact w.pq
    · exact w.pt
    · exact w.qp
    · exact (h rfl).elim
    · exact w.qt
    · exact w.tp
    · exact w.tq
    · exact (h rfl).elim
  have p0 : p 0=6*a+1 := by
    change w.p=6*((w.p-1)/6)+1
    have := w.modP; omega
  have p1 : p 1=4*b+1 := by
    change w.q=4*((w.q-1)/4)+1
    have := w.modQ; omega
  have p2 : p 2=6*c+1 := by
    change t=6*((t-1)/6)+1
    have := w.modT; omega
  have hab : a+b=R := w.sum
  have hct : (t-1)/3=2*c := by
    change (t-1)/3=2*((t-1)/6)
    have := w.modT; omega
  let m := if k%2=1 then Mode.odd else Mode.even
  obtain ⟨n,hn',ho,he⟩ := r23_exists p hp hgt hinj hn a b c p0 p1 p2 m
  refine ⟨n,hn',ho,he.trans ?_⟩
  rw [hct] at hk
  by_cases h : k%2=1
  · simp [m,h] at hk ⊢
    omega
  · simp [m,h] at hk ⊢
    omega

theorem coverage_of_arithmetic {X lo hi : ℕ} (hX : 5<X)
    (h : ∀ k,lo≤k → k≤hi → ∃ R t,Nonempty (Triple X R t) ∧
      (if k%2=1 then k else k+9)=1039+16*R+17*((t-1)/3)) :
    FiniteCoverage lo hi := by
  intro k hl hu
  obtain ⟨R,t,⟨w⟩,hk⟩ := h k hl hu
  exact triple_realizes hX w hk

#print axioms triple_realizes
#print axioms coverage_of_arithmetic
end Kourovka1599.R23ArithmeticBridge
