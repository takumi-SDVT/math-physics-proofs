import Kourovka.A5.PrimeFlagRigidity
import Kourovka.A5.P4Count

/-! The two remaining non-elementary abelian p⁴ types admit a
characteristic prime flag; no degree-two prime actor acts nontrivially. -/
noncomputable section
namespace Kourovka1599.A5.AbelianInactive
open Subgroup Kourovka1599.A5.PrimeFlagRigidity
open Kourovka1599.A5.P4Count
open Kourovka1599

variable {p x : ℕ}

abbrev CP (p n : ℕ) := Multiplicative (ZMod (p^n))

def kerP {G : Type*} [CommGroup G] (d : ℕ) : Subgroup G := (powMonoidHom d).ker
def imgP {G : Type*} [CommGroup G] (d : ℕ) : Subgroup G := (powMonoidHom d).range

theorem kerP_char {G : Type*} [CommGroup G] (d : ℕ) : (kerP (G:=G) d).Characteristic := by
  rw [characteristic_iff_comap_eq]
  intro e
  ext g
  change (e g)^d=1 ↔ g^d=1
  rw [← map_pow]
  constructor
  · intro h
    exact e.injective (h.trans (map_one e).symm)
  · intro h
    rw [h,map_one]

theorem imgP_char {G : Type*} [CommGroup G] (d : ℕ) : (imgP (G:=G) d).Characteristic := by
  rw [characteristic_iff_map_eq]
  intro e
  ext g
  constructor
  · rintro ⟨a,⟨b,rfl⟩,rfl⟩
    exact ⟨e b,(map_pow e b d).symm⟩
  · rintro ⟨a,rfl⟩
    refine ⟨(e.symm a)^d,⟨e.symm a,rfl⟩,?_⟩
    change e ((e.symm a)^d)=a^d
    rw [map_pow,e.apply_symm_apply]

theorem kerP_mono {G : Type*} [CommGroup G] {d e : ℕ} (h : d∣e) :
    kerP (G:=G) d ≤ kerP e := by
  rintro g hg
  change g^d=1 at hg
  change g^e=1
  obtain ⟨k,rfl⟩ := h
  rw [pow_mul,hg,one_pow]

theorem imgP_antitone {G : Type*} [CommGroup G] {d e : ℕ} (h : d∣e) :
    imgP (G:=G) e ≤ imgP d := by
  rintro g ⟨a,rfl⟩
  obtain ⟨k,rfl⟩ := h
  exact ⟨a^k,by change (a^k)^d=a^(d*k); rw [← pow_mul,Nat.mul_comm k d]⟩

theorem kerP_card_CP (n : ℕ) [Fact p.Prime] (d : ℕ) :
    Nat.card (kerP (G:=CP p n) d) = (p^n).gcd d := by
  change Nat.card (powMonoidHom d : CP p n →* CP p n).ker = _
  rw [IsCyclic.card_powMonoidHom_ker]
  change (Nat.card (ZMod (p^n))).gcd d = _
  rw [Nat.card_zmod]

theorem imgP_card_CP (n : ℕ) [Fact p.Prime] (d : ℕ) :
    Nat.card (imgP (G:=CP p n) d) = p^n / (p^n).gcd d := by
  change Nat.card (powMonoidHom d : CP p n →* CP p n).range = _
  rw [IsCyclic.card_powMonoidHom_range]
  change Nat.card (ZMod (p^n)) / (Nat.card (ZMod (p^n))).gcd d = _
  rw [Nat.card_zmod]

theorem kerP_prod {G H : Type*} [CommGroup G] [CommGroup H] (d : ℕ) :
    kerP (G:=G×H) d = (kerP (G:=G) d).prod (kerP (G:=H) d) := by
  exact MonoidHom.ker_prodMap (powMonoidHom d : G →* G) (powMonoidHom d : H →* H)

theorem imgP_prod {G H : Type*} [CommGroup G] [CommGroup H] (d : ℕ) :
    imgP (G:=G×H) d = (imgP (G:=G) d).prod (imgP (G:=H) d) := by
  exact MonoidHom.range_prodMap (powMonoidHom d : G →* G) (powMonoidHom d : H →* H)

theorem kerP_card_prod [Fact p.Prime] (n m d : ℕ) :
    Nat.card (kerP (G:=CP p n × CP p m) d) = (p^n).gcd d * (p^m).gcd d := by
  rw [kerP_prod, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,Nat.card_prod,
    kerP_card_CP,kerP_card_CP]

theorem imgP_card_prod [Fact p.Prime] (n m d : ℕ) :
    Nat.card (imgP (G:=CP p n × CP p m) d) =
      (p^n / (p^n).gcd d) * (p^m / (p^m).gcd d) := by
  rw [imgP_prod,Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,Nat.card_prod,
    imgP_card_CP,imgP_card_CP]

theorem cyclic_no_order [Fact p.Prime] (hx : x.Prime) (hd : ¬ x∣p*(p-1))
    (σ : MulAut (CP p 4)) : orderOf σ ≠ x := by
  intro ho
  let B : ℕ → Subgroup (CP p 4) := fun i => kerP (p^i)
  have hbot : B 0=⊥ := by ext g; simp [B,kerP]
  have htop : B 4=⊤ := by
    ext g
    change g^(p^4)=1 ↔ g∈(⊤ : Subgroup (CP p 4))
    simp only [mem_top,iff_true]
    have h := pow_card_eq_one' (x:=g)
    change g^Nat.card (ZMod (p^4))=1 at h
    simpa [Nat.card_zmod] using h
  have hc : ∀ i≤4,Nat.card (B i)=p^i := by
    intro i hi
    change Nat.card (kerP (G:=CP p 4) (p^i)) = p^i
    rw [kerP_card_CP,Nat.gcd_eq_right (pow_dvd_pow p hi)]
  have h := eq_one_of_characteristic_prime_flag B 4 hbot htop
    (fun i _ => kerP_mono (pow_dvd_pow p (by omega))) hc (fun i _ => kerP_char _)
    (Fact.out : p.Prime) σ (ho ▸ pow_orderOf_eq_one σ) (hx.coprime_iff_not_dvd.mpr hd)
  exact hx.ne_one (by simpa [h] using ho.symm)

theorem mixed_no_order [Fact p.Prime] (hx : x.Prime) (hd : ¬ x∣p*(p-1))
    (σ : MulAut (CP p 3 × CP p 1)) : orderOf σ ≠ x := by
  intro ho
  let G := CP p 3 × CP p 1
  let B : ℕ → Subgroup G := fun i =>
    if i=0 then ⊥ else if i=1 then imgP (p^2) else if i=2 then imgP p
    else if i=3 then kerP (p^2) else ⊤
  have hp : p.Prime := Fact.out
  have hp0 : 0<p := hp.pos
  have hbot : B 0=⊥ := by simp [B]
  have htop : B 4=⊤ := by simp [B]
  have hle : ∀ i<4,B i≤B (i+1) := by
    intro i hi
    interval_cases i <;> simp [B]
    · exact imgP_antitone (dvd_pow_self p (by decide))
    · rintro g ⟨a,rfl⟩
      change (a^p)^(p^2)=1
      rw [← pow_mul]
      have hn : p*p^2=p^3 := by ring
      calc a^(p*p^2) = a^ (p^3) := congrArg (fun k : ℕ => a^k) hn
        _ = 1 := ?_
      apply Prod.ext
      · change a.1^(p^3)=1
        have h := pow_card_eq_one' (x:=a.1)
        change a.1^Nat.card (ZMod (p^3))=1 at h
        simpa [Nat.card_zmod] using h
      · have h : a.2^p=1 := by
          have hh := pow_card_eq_one' (x:=a.2)
          change a.2^Nat.card (ZMod (p^1))=1 at hh
          simpa [Nat.card_zmod] using hh
        change a.2^(p^3)=1
        exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr h) (dvd_pow_self p (by decide)))
  have d13 : p∣p^3 := dvd_pow_self p (by decide)
  have d12 : p∣p^2 := dvd_pow_self p (by decide)
  have d23 : p^2∣p^3 := pow_dvd_pow p (by decide)
  have hc : ∀ i≤4,Nat.card (B i)=p^i := by
    intro i hi
    interval_cases i <;> simp [B]
    · rw [imgP_card_prod,Nat.gcd_eq_right d23,pow_one,Nat.gcd_eq_left d12,
        pow_succ p 2,Nat.mul_div_cancel_left _ (pow_pos hp0 _),Nat.div_self hp0,mul_one]
    · rw [imgP_card_prod,Nat.gcd_eq_right d13,pow_one,Nat.gcd_self,
        pow_succ' p 2,Nat.mul_div_cancel_left _ hp0,Nat.div_self hp0,mul_one]
    · rw [kerP_card_prod,Nat.gcd_eq_right d23,pow_one,Nat.gcd_eq_left d12]
      ring
    · rw [← Nat.card_eq_fintype_card,Nat.card_prod]
      change Nat.card (ZMod (p^3))*Nat.card (ZMod (p^1))=_
      rw [Nat.card_zmod,Nat.card_zmod,pow_one,pow_succ]
      ring
  have hchar : ∀ i≤4,(B i).Characteristic := by
    intro i hi
    interval_cases i <;> simp [B]
    · infer_instance
    · exact imgP_char _
    · exact imgP_char _
    · exact kerP_char _
    · infer_instance
  have h := eq_one_of_characteristic_prime_flag B 4 hbot htop hle hc hchar hp σ
    (ho ▸ pow_orderOf_eq_one σ) (hx.coprime_iff_not_dvd.mpr hd)
  exact hx.ne_one (by simpa [h] using ho.symm)


def abModel3Equiv (p : ℕ) :
    Multiplicative (AbModel p (counts 3)) ≃* (CP p 3 × CP p 1) where
  toFun f := (Multiplicative.ofAdd (f.toAdd ⟨2,⟨0,by decide⟩⟩),
    Multiplicative.ofAdd (f.toAdd ⟨0,⟨0,by decide⟩⟩))
  invFun m := Multiplicative.ofAdd (fun ⟨v,i⟩ =>
    match v,i with
    | ⟨0,_⟩, ⟨0,_⟩ => m.2.toAdd
    | ⟨1,_⟩, ⟨_,h⟩ => False.elim (by simp [counts] at h)
    | ⟨2,_⟩, ⟨0,_⟩ => m.1.toAdd
    | ⟨3,_⟩, ⟨_,h⟩ => False.elim (by simp [counts] at h))
  left_inv f := by
    apply Multiplicative.toAdd.injective
    funext ⟨v,i⟩
    fin_cases v
    · fin_cases i; rfl
    · exact False.elim (by have := i.isLt; simp [counts] at this)
    · fin_cases i; rfl
    · exact False.elim (by have := i.isLt; simp [counts] at this)
  right_inv m := by rcases m with ⟨a,b⟩; rfl
  map_mul' a b := rfl

def abModel4Equiv (p : ℕ) :
    Multiplicative (AbModel p (counts 4)) ≃* CP p 4 where
  toFun f := Multiplicative.ofAdd (f.toAdd ⟨3,⟨0,by decide⟩⟩)
  invFun m := Multiplicative.ofAdd (fun ⟨v,i⟩ =>
    match v,i with
    | ⟨0,_⟩, ⟨_,h⟩ => False.elim (by simp [counts] at h)
    | ⟨1,_⟩, ⟨_,h⟩ => False.elim (by simp [counts] at h)
    | ⟨2,_⟩, ⟨_,h⟩ => False.elim (by simp [counts] at h)
    | ⟨3,_⟩, ⟨0,_⟩ => m.toAdd)
  left_inv f := by
    apply Multiplicative.toAdd.injective
    funext ⟨v,i⟩
    fin_cases v
    · exact False.elim (by have := i.isLt; simp [counts] at this)
    · exact False.elim (by have := i.isLt; simp [counts] at this)
    · exact False.elim (by have := i.isLt; simp [counts] at this)
    · fin_cases i; rfl
  right_inv m := rfl
  map_mul' a b := rfl

theorem model3_no_order [Fact p.Prime] (hx : x.Prime) (hd : ¬ x∣p*(p-1))
    (σ : MulAut (Multiplicative (AbModel p (counts 3)))) : orderOf σ ≠ x := by
  intro ho
  let e := MulAut.congr (abModel3Equiv p)
  have h : orderOf (e σ)=x := (orderOf_injective e.toMonoidHom e.injective σ).trans ho
  exact mixed_no_order hx hd (e σ) h

theorem model4_no_order [Fact p.Prime] (hx : x.Prime) (hd : ¬ x∣p*(p-1))
    (σ : MulAut (Multiplicative (AbModel p (counts 4)))) : orderOf σ ≠ x := by
  intro ho
  let e := MulAut.congr (abModel4Equiv p)
  have h : orderOf (e σ)=x := (orderOf_injective e.toMonoidHom e.injective σ).trans ho
  exact cyclic_no_order hx hd (e σ) h

#print axioms model3_no_order
#print axioms model4_no_order
#print axioms cyclic_no_order
#print axioms mixed_no_order
end Kourovka1599.A5.AbelianInactive
