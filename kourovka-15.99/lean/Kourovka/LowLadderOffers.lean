import Kourovka.LowSeedPairs

namespace Kourovka1599.LowLadderOffers
open LowSeedPairs

def lower (U t : Nat) := 1039 + 16*U + 17*((t-1)/3)
def upper (V t : Nat) := 1039 + 16*V + 17*((t-1)/3)
def residue (c : Fin 8) : Nat := (15 + 2*c.val) % 16

/-- Each actual ladder offer is a certificate of prime t and an index R in the seed interval. -/
def Offers (X U V : Nat) (c : Fin 8) (L H : Nat) : Prop :=
  ∀ k, L ≤ k → k ≤ H → k % 16 = residue c →
    ∃ R t : Nat, U ≤ R ∧ R ≤ V ∧ t.Prime ∧ 3*X < 2*t ∧
      t-1 < X^2 ∧ t % 6 = 1 ∧ k = 1039 + 16*R + 17*((t-1)/3)

theorem endpoint_residue (U t : Nat) (c : Fin 8)
    (ht : t % 48 = 6*c.val + 1) :
    lower U t % 16 = residue c := by
  unfold lower residue
  have hc := c.isLt
  omega

theorem single (X U V t : Nat) (c : Fin 8)
    (hp : t.Prime) (htl : 3*X < 2*t) (htcap : t-1 < X^2)
    (ht : t % 48 = 6*c.val + 1) :
    Offers X U V c (lower U t) (upper V t) := by
  intro k hkl hkh hkres
  have hL := endpoint_residue U t c ht
  let R := U+(k-lower U t)/16
  refine ⟨R,t,?_,?_,hp,htl,htcap,?_,?_⟩
  · omega
  · unfold R lower upper at *
    omega
  · have hc := c.isLt
    omega
  · unfold R lower at *
    omega

/-- Adjacent same-residue bands can be joined without enumerating the covered integers. -/
theorem join {X U V : Nat} {c : Fin 8} {a b d e : Nat}
    (h₁ : Offers X U V c a b) (h₂ : Offers X U V c d e)
    (hb : b % 16 = residue c) (hd : d % 16 = residue c)
    (hgap : d ≤ b+16) :
    Offers X U V c a e := by
  intro k ha he hk
  by_cases hkb : k ≤ b
  · exact h₁ k ha hkb hk
  · have hkd : d ≤ k := by omega
    exact h₂ k hkd he hk

/-- The gap criterion in prime coordinates yields exact adjacent index bands. -/
theorem prime_gap_adjacency {U V t t' : Nat} {c : Fin 8}
    (ht : t % 48 = 6*c.val+1) (ht' : t' % 48 = 6*c.val+1)
    (hgap : 17*((t'-t)/48) ≤ V-U+1) (hUV : U ≤ V) (htt : t ≤ t') :
    lower U t' ≤ upper V t+16 := by
  unfold lower upper
  have hc := c.isLt
  omega

/-- Every odd residue mod16 occurs exactly once among the eight lane labels. -/
theorem odd_lane (k : Nat) (hk : k % 2 = 1) :
    ∃ c : Fin 8, k % 16 = residue c := by
  have hlt : (k%16+1)/2%8 < 8 := Nat.mod_lt _ (by decide)
  refine ⟨⟨(k%16+1)/2%8,hlt⟩,?_⟩
  change k % 16 = (15 + 2 * ((k % 16 + 1) / 2 % 8)) % 16
  omega

/-- Join all eight lanes with endpoint slack, shifting the even values by nine.
This is a purely arithmetic theorem; the two group formulas are separate. -/
theorem cover_all {X U V L H : Nat} (ls hs : Fin 8 → Nat)
    (hoff : ∀ c, Offers X U V c (ls c) (hs c))
    (hresL : ∀ c, ls c % 16 = residue c) (hresH : ∀ c, hs c % 16 = residue c)
    (hL : ∀ c, ls c ≤ L+15) (hH : ∀ c, H+9 ≤ hs c+15) :
    ∀ k, L ≤ k → k ≤ H →
    ∃ R t : Nat, U ≤ R ∧ R ≤ V ∧ t.Prime ∧ 3*X < 2*t ∧ t-1 < X^2 ∧ t % 6 = 1 ∧
      (if k%2=1 then k else k+9) = 1039+16*R+17*((t-1)/3) := by
  intro k hkL hkH
  let m := if k%2=1 then k else k+9
  have hm : m%2=1 := by unfold m; split <;> omega
  obtain ⟨c,hc⟩ := odd_lane m hm
  have hml : L ≤ m := by unfold m; split <;> omega
  have hmh : m ≤ H+9 := by unfold m; split <;> omega
  have hle : ls c ≤ m := by
    have h := hL c
    have hr : m % 16 = ls c % 16 := hc.trans (hresL c).symm
    omega
  have hge : m ≤ hs c := by
    have h := hH c
    have hr : m % 16 = hs c % 16 := hc.trans (hresH c).symm
    omega
  exact hoff c m hle hge hc

/-- Connect an entire certified ladder to actual arithmetic actor triples. -/
theorem triple_cover {X U V L H : Nat} (hX : 3 ≤ X) (ls hs : Fin 8 → Nat)
    (seeds : ∀ R, U ≤ R → R ≤ V → Nonempty (Seed X R))
    (hoff : ∀ c, Offers X U V c (ls c) (hs c))
    (hresL : ∀ c, ls c % 16 = residue c) (hresH : ∀ c, hs c % 16 = residue c)
    (hL : ∀ c, ls c ≤ L+15) (hH : ∀ c, H+9 ≤ hs c+15) :
    ∀ k, L ≤ k → k ≤ H →
    ∃ R t : Nat, Nonempty (Triple X R t) ∧
      (if k%2=1 then k else k+9) = 1039+16*R+17*((t-1)/3) := by
  intro k hkL hkH
  obtain ⟨R,t,hRU,hRV,ht,htl,htcap,htmod,hEq⟩ :=
    cover_all ls hs hoff hresL hresH hL hH k hkL hkH
  obtain ⟨s⟩ := seeds R hRU hRV
  exact ⟨R,t, valid_triple hX s ht htl htcap htmod,hEq⟩

end Kourovka1599.LowLadderOffers
