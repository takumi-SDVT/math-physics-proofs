import Kourovka.R8ForestState
import Kourovka.R8PrimeChoice

/-! External earlier primes are arbitrary; forest union can therefore
choose genuinely disjoint new primes with all cross-edges absent. -/
namespace Kourovka1599.R8ForestPrime
open R8ForestState R8SeparatedTower R8PrimeChoice

def GoodOrder (m : ℕ) : Prop :=
  0<m ∧ ∀ p,p.Prime → p∣m → 17<p ∧ 12∣p-1

theorem good_one : GoodOrder 1 := ⟨by decide,fun p hp hd=>(hp.not_dvd_one hd).elim⟩

theorem good_mul {m n : ℕ} (hm : GoodOrder m) (hn : GoodOrder n) :
    GoodOrder (m*n) := ⟨Nat.mul_pos hm.1 hn.1,by
      intro p hp h
      rcases hp.dvd_mul.mp h with h|h
      · exact hm.2 p hp h
      · exact hn.2 p hp h⟩

theorem good_primepow {q d : ℕ} (hq : q.Prime) (hg : 17<q) (h12 : 12∣q-1) :
    GoodOrder (q^d) := by
  refine ⟨pow_pos hq.pos _,?_⟩
  intro p hp h
  have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
  simpa [he] using And.intro hg h12

theorem good_odd {n : ℕ} (h : GoodOrder n) : Odd n := by
  have hno : ¬ 2∣n := by
    intro htwo
    have := (h.2 2 (by decide) htwo).1
    omega
  rw [Nat.odd_iff]
  omega

theorem choose_node {m n : ℕ} (F : Forest n) (hm : GoodOrder m) (hn : GoodOrder n)
    (hs : SepTower m n) (d : ℕ) (hd : 0<d) (hd4 : d≤4) :
    ∃ q,q.Prime ∧ 17<q ∧ 12∣q-1 ∧ n<q ∧
      SepTower m (q^d*n) ∧ GoodOrder (q^d*n) ∧
      (∀ r,r.Prime → r∣n → r≠q ∧ d≤orderOf (q : ZMod r)) ∧
      BlankOutside n F.roots q d ∧
      (∀ r∈F.roots,orderOf (q : ZMod r)=d ∧ ¬r^2∣q^d-1) := by
  let S := (m*n).primeFactors
  have hmn := good_mul hm hn
  have mem (p : ℕ) : p∈S ↔ p.Prime ∧ p∣m*n := Nat.mem_primeFactors_of_ne_zero hmn.1.ne'
  obtain ⟨q,hqgt,hq,h17,h12,hres⟩ := exists_next_prime S F.roots (m*n) d
    (fun p h=>(mem p).mp h |>.1)
    (fun p h=>(hmn.2 p ((mem p).mp h).1 ((mem p).mp h).2).1)
    (fun p h=>(hmn.2 p ((mem p).mp h).1 ((mem p).mp h).2).2) hd hd4
  have hnq : n<q := (Nat.le_mul_of_pos_left n hm.1).trans_lt hqgt
  have hc := coprime hm.1 hs
  have hnotq (r : ℕ) (hr : r.Prime) (hdvd : r∣m*n) : r≠q := by
    intro he; subst r
    exact (Nat.le_of_dvd hmn.1 hdvd).not_gt hqgt
  have hroot (r : ℕ) (hr : r∈F.roots) :
      orderOf (q : ZMod r)=d ∧ ¬r^2∣q^d-1 := by
    have hs' := hres r ((mem r).mpr ⟨F.root_prime r hr,(F.root_dvd r hr).trans (dvd_mul_left n m)⟩)
    simpa [hr] using hs'
  have hblank' (r : ℕ) (hr : r.Prime) (hdvd : r∣m*n) (hb : r∉F.roots) :
      4<orderOf (q : ZMod r) := by
    simpa [hb] using hres r ((mem r).mpr ⟨hr,hdvd⟩)
  refine ⟨q,hq,h17,h12,hnq,.step hs hq hd hqgt ?_,good_mul (good_primepow hq h17 h12) hn,
    ?_,?_,hroot⟩
  · intro r hp hr
    have hdvd := hr.trans (dvd_mul_right m n)
    refine ⟨hnotq r hp hdvd,hd4.trans_lt (hblank' r hp hdvd ?_)⟩
    intro hroot'
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hr (F.root_dvd r hroot'))
  · intro r hp hr
    have hdvd := hr.trans (dvd_mul_left n m)
    refine ⟨hnotq r hp hdvd,?_⟩
    by_cases h : r∈F.roots
    · rw [(hroot r h).1]
    · exact hd4.trans (hblank' r hp hdvd h).le
  · intro r hp hr
    have hdvd := hr.trans (dvd_mul_left n m)
    exact ⟨hnotq r hp hdvd,fun hb=>hd4.trans_lt (hblank' r hp hdvd hb)⟩

#print axioms good_odd
#print axioms choose_node
end Kourovka1599.R8ForestPrime
