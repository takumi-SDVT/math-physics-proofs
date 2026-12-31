import Kourovka.R8A19Bridge
import Kourovka.R8ForestPrime
import R8DAG

/-! R8 group-theoretic soundness for the EXACT arithmetic PairReach and
ValueReach constructors used by the Colab kernel certificate DAG.
The proof constructs actual finite group catalogues by choosing new
prime towers; disjoint forest multiplication is never assumed for
arbitrary coprime group orders. -/
noncomputable section
namespace Kourovka1599.R8Soundness
open R8Catalogue R8RootCatalogue R8ForestState R8ForestAttach R8ForestCount
open R8ForestPrime R8SeparatedTower R8A19Bridge R8DAG

/-- The external earlier prime product is arbitrary. This strength is
needed when disjoint copies of forests are concatenated. -/
theorem pairRealize {f g : ℕ} (h : PairReach f g) :
    ∀ m, GoodOrder m → ∃ n, ∃ F : Forest n,
      GoodOrder n ∧ SepTower m n ∧ gnu n=f ∧ weightSum F=g := by
  induction h with
  | base =>
    intro m hm
    exact ⟨1,emptyForest,good_one,.base,empty_gnu,empty_weight⟩
  | @t1 f g h ih =>
    intro m hm
    obtain ⟨n,F,hn,hs,hf,hg⟩ := ih m hm
    obtain ⟨q,hq,hgt,h12,hbig,hs',hn',hdeg,hblank,hedge⟩ :=
      choose_node F hm hn hs 1 (by decide) (by decide)
    letI : Fact q.Prime := ⟨hq⟩
    letI : Fact (3<q) := ⟨by omega⟩
    let K := rank1 q
    let w := attach F K (by decide : 0<1) hbig hdeg (rank1_form hgt)
    refine ⟨q^1*n,w,hn',hs',?_,?_⟩
    · have H := count_attached F K (by decide) (by decide) hgt hbig hdeg hblank hedge freeActorCount
      change gnu (q^1*n)=(Nat.card (rank1 q).I-1)*gnu n+weightSum F at H
      rw [rank1_card,hf,hg] at H
      simpa using H
    · have H := attached_weight F K (by decide) (by decide) hgt hbig hdeg hblank hedge (rank1_form hgt) freeActorCount
      change weightSum w=(Nat.card (rank1 q).I-1)*gnu n+weightSum F+Nat.card (rank1 q).I*gnu n at H
      rw [rank1_card,hf,hg] at H
      simpa [Nat.add_comm] using H
  | @t2 f g h ih =>
    intro m hm
    obtain ⟨n,F,hn,hs,hf,hg⟩ := ih m hm
    obtain ⟨q,hq,hgt,h12,hbig,hs',hn',hdeg,hblank,hedge⟩ :=
      choose_node F hm hn hs 2 (by decide) (by decide)
    letI : Fact q.Prime := ⟨hq⟩
    letI : Fact (3<q) := ⟨by omega⟩
    let K := rank2 q
    let w := attach F K (by decide : 0<2) hbig hdeg (rank2_form hgt)
    refine ⟨q^2*n,w,hn',hs',?_,?_⟩
    · have H := count_attached F K (by decide) (by decide) hgt hbig hdeg hblank hedge freeActorCount
      change gnu (q^2*n)=(Nat.card (rank2 q).I-1)*gnu n+weightSum F at H
      rw [rank2_card,hf,hg] at H
      simpa using H
    · have H := attached_weight F K (by decide) (by decide) hgt hbig hdeg hblank hedge (rank2_form hgt) freeActorCount
      change weightSum w=(Nat.card (rank2 q).I-1)*gnu n+weightSum F+Nat.card (rank2 q).I*gnu n at H
      rw [rank2_card,hf,hg] at H
      omega
  | @mul f₁ g₁ f₂ g₂ h₁ h₂ ih₁ ih₂ =>
    intro m hm
    obtain ⟨a,A,ha,hs₁,hf₁,hg₁⟩ := ih₁ m hm
    obtain ⟨b,B,hb,hs₂,hf₂,hg₂⟩ := ih₂ (m*a) (good_mul hm ha)
    have hab : SepTower a b := restrict ha.1 (dvd_mul_left a m) (Nat.mul_pos hm.1 ha.1) hs₂
    exact ⟨a*b,union A B hab,good_mul ha hb,append hs₁ hs₂,
      by rw [gnu_product A.cat B.cat hab,hf₁,hf₂],by rw [union_weight A B hab,hg₁,hg₂]⟩

/-- Terminal rank 3 and 4 give an actual catalogue but are deliberately
not returned as low-rank forests. -/
theorem valueRealize {k : ℕ} (h : ValueReach k) :
    ∀ m, GoodOrder m → ∃ n, ∃ C : Catalogue n,
      GoodOrder n ∧ SepTower m n ∧ gnu n=k := by
  induction h with
  | ofPair h =>
    intro m hm
    obtain ⟨n,F,hn,hs,hf,hg⟩ := pairRealize h m hm
    exact ⟨n,F.cat,hn,hs,hf⟩
  | @term5 f g h =>
    intro m hm
    obtain ⟨n,F,hn,hs,hf,hg⟩ := pairRealize h m hm
    obtain ⟨q,hq,hgt,h12,hbig,hs',hn',hdeg,hblank,hedge⟩ :=
      choose_node F hm hn hs 3 (by decide) (by decide)
    letI : Fact q.Prime := ⟨hq⟩
    letI : Fact (3<q) := ⟨by omega⟩
    let K := rank3 q
    refine ⟨q^3*n,extend K.toCatalogue F.cat hq hbig,hn',hs',?_⟩
    have H := count_attached F K (by decide) (by decide) hgt hbig hdeg hblank hedge freeActorCount
    change gnu (q^3*n)=(Nat.card (rank3 q).I-1)*gnu n+weightSum F at H
    rw [rank3_card,hf,hg] at H
    simpa using H
  | @term15 f g h =>
    intro m hm
    obtain ⟨n,F,hn,hs,hf,hg⟩ := pairRealize h m hm
    obtain ⟨q,hq,hgt,h12,hbig,hs',hn',hdeg,hblank,hedge⟩ :=
      choose_node F hm hn hs 4 (by decide) (by decide)
    letI : Fact q.Prime := ⟨hq⟩
    letI : Fact (3<q) := ⟨by omega⟩
    let K := rank4 q
    refine ⟨q^4*n,extend K.toCatalogue F.cat hq hbig,hn',hs',?_⟩
    have H := count_attached F K (by decide) (by decide) hgt hbig hdeg hblank hedge freeActorCount
    change gnu (q^4*n)=(Nat.card (rank4 q).I-1)*gnu n+weightSum F at H
    rw [rank4_card,hf,hg] at H
    simpa using H
  | @mul u v hu hv ihu ihv =>
    intro m hm
    obtain ⟨a,A,ha,hs₁,hf₁⟩ := ihu m hm
    obtain ⟨b,B,hb,hs₂,hf₂⟩ := ihv (m*a) (good_mul hm ha)
    have hab : SepTower a b := restrict ha.1 (dvd_mul_left a m) (Nat.mul_pos hm.1 ha.1) hs₂
    exact ⟨a*b,product A B hab,good_mul ha hb,append hs₁ hs₂,
      by rw [gnu_product A B hab,hf₁,hf₂]⟩

theorem valueReach_sound {k : ℕ} (h : ValueReach k) :
    ∃ n, 0<n ∧ Odd n ∧ gnu n=k := by
  obtain ⟨n,C,hn,hs,hk⟩ := valueRealize h 1 good_one
  exact ⟨n,hn.1,good_odd hn,hk⟩

theorem coverage_of_arithmetic
    (h : ∀ k, 1 ≤ k → k < 1621132 → ValueReach k) :
    FiniteCoverage 1 1621131 := by
  intro k hlo hhi
  exact valueReach_sound (h k hlo (by omega))

#print axioms coverage_of_arithmetic
#print axioms pairRealize
#print axioms valueRealize
#print axioms valueReach_sound
end Kourovka1599.R8Soundness
