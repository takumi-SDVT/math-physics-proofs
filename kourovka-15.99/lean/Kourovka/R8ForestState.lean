import Kourovka.R8FreeRoots
import Kourovka.R8SeparatedTower

/-! Invariant carried by the actual group catalogue of a low-rank forest.
Every model separates into independent free-root factors and a remainder
that provably cannot act on a later parent. -/
noncomputable section
namespace Kourovka1599.R8ForestState
open R8Catalogue R8RootCatalogue R8NodeCount R8FreeFactor R8ChildAction R8FreeRoots
open R8SeparatedTower R8ForestProduct SemidirectProduct
open scoped BigOperators

def BlankOutside (n : ℕ) (roots : Finset ℕ) (q d : ℕ) : Prop :=
  ∀ r,r.Prime → r∣n → r≠q ∧ (r∉roots → d<orderOf (q : ZMod r))

structure SplitModel (G : GModel) (n : ℕ) (roots : Finset ℕ) where
  free : List Root
  rest : GModel
  iso : G ≃* (freeProduct free × rest)
  coprime : (Nat.card (freeProduct free)).Coprime (Nat.card rest)
  primes_nodup : (free.map Root.p).Nodup
  root_mem : ∀ r∈free,r.p∈roots
  restKills : ∀ (T : Type) [Group T] [Finite T] (q d : ℕ), q.Prime →
    Nat.card T=q^d → BlankOutside n roots q d → ∀ f : rest→*MulAut T,f=1

theorem SplitModel.card_eq {G : GModel} {n : ℕ} {roots : Finset ℕ}
    (S : SplitModel G n roots) (h : Nat.card G=n) :
    Nat.card (freeProduct S.free)*Nat.card S.rest=n := by
  rw [← Nat.card_prod,← Nat.card_congr S.iso.toEquiv,h]

theorem SplitModel.rest_dvd {G : GModel} {n : ℕ} {roots : Finset ℕ}
    (S : SplitModel G n roots) (h : Nat.card G=n) : Nat.card S.rest∣n :=
  ⟨Nat.card (freeProduct S.free), (S.card_eq h).symm.trans (Nat.mul_comm _ _)⟩

theorem SplitModel.free_dvd {G : GModel} {n : ℕ} {roots : Finset ℕ}
    (S : SplitModel G n roots) (h : Nat.card G=n) : Nat.card (freeProduct S.free)∣n :=
  ⟨Nat.card S.rest,(S.card_eq h).symm⟩

structure Forest (n : ℕ) where
  cat : Catalogue n
  roots : Finset ℕ
  root_prime : ∀ r∈roots,r.Prime
  root_dvd : ∀ r∈roots,r∣n
  split : ∀ i : cat.I, SplitModel (cat.model i) n roots

def freeCount {n : ℕ} (F : Forest n) (i : F.cat.I) : ℕ := (F.split i).free.length

def weightSum {n : ℕ} (F : Forest n) : ℕ := by
  letI : Fintype F.cat.I := Fintype.ofFinite F.cat.I
  exact ∑ i,2^(freeCount F i)

/-- Finite action source may be replaced by its actual free-root
product, retaining the full automorphism equivalence. -/
def source_reduce {n : ℕ} (F : Forest n) (i : F.cat.I)
    (T : Type) [Group T] [Finite T] (q d : ℕ) (hq : q.Prime)
    (hT : Nat.card T=q^d) (hb : BlankOutside n F.roots q d) :
    Orbits T (F.cat.model i) ≃ Orbits T (freeProduct (F.split i).free) :=
  (sourceOrbitEquiv (F.split i).iso).trans
    (restrictOrbit (F.split i).coprime (fun ρ r=>DFunLike.congr_fun
      ((F.split i).restKills T q d hq hT hb (ρ.comp (MonoidHom.inr _ _))) r)).symm

theorem blank_mono {m n : ℕ} {U V : Finset ℕ} {q d : ℕ}
    (hd : m∣n) (hdis : ∀ r,r.Prime → r∣m → r∈V → r∈U)
    (h : BlankOutside n V q d) : BlankOutside m U q d := by
  intro r hp hdiv
  have hr := h r hp (hdiv.trans hd)
  exact ⟨hr.1,fun hm=>hr.2 (fun hn=>hm (hdis r hp hdiv hn))⟩

def prodShuffle (A B C D : GModel) : (A×B)×(C×D) ≃* (A×C)×(B×D) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩;rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩;rfl
  map_mul' := by intros;rfl

def unionSplit {m n : ℕ} (A : Forest m) (B : Forest n) (hc : m.Coprime n)
    (i : A.cat.I) (j : B.cat.I) :
    SplitModel ⟨A.cat.model i×B.cat.model j⟩ (m*n) (A.roots∪B.roots) := by
  let X := A.split i
  let Y := B.split j
  have hX := A.cat.card_eq i
  have hY := B.cat.card_eq j
  have hfn : ∀ r∈X.free,r.p∣m := fun r hr=>A.root_dvd _ (X.root_mem r hr)
  have hgn : ∀ r∈Y.free,r.p∣n := fun r hr=>B.root_dvd _ (Y.root_mem r hr)
  have hcross : ∀ r∈A.roots,r∉B.roots := by
    intro r hr hbr
    exact (A.root_prime r hr).not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (A.root_dvd r hr) (B.root_dvd r hbr))
  let F := freeProduct (X.free++Y.free)
  let N : GModel := ⟨X.rest×Y.rest⟩
  refine {
    free := X.free++Y.free
    rest := N
    iso :=((X.iso.prodCongr Y.iso).trans (prodShuffle _ _ _ _)).trans
      ((productAppend X.free Y.free).symm.prodCongr (MulEquiv.refl _))
    coprime := ?_
    primes_nodup := ?_
    root_mem := ?_
    restKills := ?_ }
  · have he : Nat.card F=Nat.card (freeProduct X.free)*Nat.card (freeProduct Y.free) :=
      (Nat.card_congr (productAppend X.free Y.free).toEquiv).trans (Nat.card_prod _ _)
    change (Nat.card F).Coprime (Nat.card (X.rest×Y.rest))
    rw [he,Nat.card_prod,Nat.coprime_mul_iff_left]
    refine ⟨Nat.coprime_mul_iff_right.mpr ⟨X.coprime,?_⟩,
      Nat.coprime_mul_iff_right.mpr ⟨?_,Y.coprime⟩⟩
    · exact hc.coprime_dvd_left (X.free_dvd hX) |>.coprime_dvd_right (Y.rest_dvd hY)
    · exact hc.symm.coprime_dvd_left (Y.free_dvd hY) |>.coprime_dvd_right (X.rest_dvd hX)
  · rw [List.map_append,List.nodup_append]
    refine ⟨X.primes_nodup,Y.primes_nodup,?_⟩
    intro r hr s hs heq
    subst s
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hs
    exact hcross _ (X.root_mem x hx) (he ▸ Y.root_mem y hy)
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact Finset.mem_union_left _ (X.root_mem r h)
    · exact Finset.mem_union_right _ (Y.root_mem r h)
  · intro T _ _ q d hq hT hb f
    have hbA := blank_mono (dvd_mul_right m n)
      (U:=A.roots) (V:=A.roots∪B.roots) (q:=q) (d:=d)
      (fun r hp hd hr=>by
        rcases Finset.mem_union.mp hr with hr|hr
        · exact hr
        · exact (hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd (B.root_dvd r hr))).elim) hb
    have hbB := blank_mono (dvd_mul_left n m)
      (U:=B.roots) (V:=A.roots∪B.roots) (q:=q) (d:=d)
      (fun r hp hd hr=>by
        rcases Finset.mem_union.mp hr with hr|hr
        · exact (hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (A.root_dvd r hr) hd)).elim
        · exact hr) hb
    have h1 := X.restKills T q d hq hT hbA (f.comp (MonoidHom.inl _ _))
    have h2 := Y.restKills T q d hq hT hbB (f.comp (MonoidHom.inr _ _))
    ext ⟨x,y⟩ t
    have hmul : (x,y)=(x,1)*((1:X.rest),y) := by ext <;> simp
    have hx : f (x,(1:Y.rest))=1 := DFunLike.congr_fun h1 x
    have hy : f ((1:X.rest),y)=1 := DFunLike.congr_fun h2 y
    rw [hmul,map_mul,hx,hy,mul_one]
    rfl

def union {m n : ℕ} (A : Forest m) (B : Forest n) (ht : SepTower m n) :
    Forest (m*n) where
  cat := product A.cat B.cat ht
  roots := A.roots∪B.roots
  root_prime := fun r hr=>(Finset.mem_union.mp hr).elim (A.root_prime r) (B.root_prime r)
  root_dvd := fun r hr=>(Finset.mem_union.mp hr).elim
    (fun hr=>(A.root_dvd r hr).trans (dvd_mul_right _ _))
    (fun hr=>(B.root_dvd r hr).trans (dvd_mul_left _ _))
  split := fun ij=>unionSplit A B (coprime A.cat.pos ht) ij.1 ij.2

#print axioms source_reduce
#print axioms unionSplit
#print axioms union
end Kourovka1599.R8ForestState
