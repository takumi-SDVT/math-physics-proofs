import Kourovka.CoprimeOrderBound
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
Duet (local fact L3, degree-3 part). If `x ∣ R^3 - 1`, `x ∤ R - 1`, `x ∤ R^2 - 1`, an `x`-group acts
trivially on every group of order `R^4` that is not elementary abelian.
-/

namespace Kourovka1599

open Subgroup

variable {P Q : Type*} [Group P] [Finite P] [Group Q] [Finite Q] [MulDistribMulAction Q P]

/-- The fixed subgroup. -/
abbrev Fix (Q P : Type*) [Group P] [Group Q] [MulDistribMulAction Q P] : Subgroup P :=
  FixedPoints.subgroup Q P

/-- Fixed-point count on an invariant subgroup. -/
theorem inv_count {x R : ℕ} [Fact x.Prime] (hR : R.Prime) (hQ : IsPGroup x Q) (H : Subgroup P)
    (hH : ∀ (q : Q) (h : P), h ∈ H → q • h ∈ H) {k : ℕ} (hk : Nat.card H = R ^ k) :
    ∃ w ≤ k, Nat.card (H ⊓ Fix Q P : Subgroup P) = R ^ w ∧ x ∣ R ^ k - R ^ w := by
  let _ : MulAction Q H :=
    { smul := fun q h => ⟨q • (h : P), hH q h h.2⟩
      one_smul := fun h => Subtype.ext (one_smul Q (h : P))
      mul_smul := fun q₁ q₂ h => Subtype.ext (mul_smul q₁ q₂ (h : P)) }
  have hle : H ⊓ Fix Q P ≤ H := inf_le_left
  obtain ⟨w, hw, hwc⟩ := (Nat.dvd_prime_pow hR).mp (hk ▸ Subgroup.card_dvd_of_le hle)
  refine ⟨w, hw, hwc, ?_⟩
  have hmod := hQ.card_modEq_card_fixedPoints H
  have e : MulAction.fixedPoints Q H ≃ (H ⊓ Fix Q P : Subgroup P) :=
    { toFun := fun h => ⟨h.1, h.1.2, fun q => congrArg Subtype.val (h.2 q)⟩
      invFun := fun h => ⟨⟨h.1, h.2.1⟩, fun q => Subtype.ext (h.2.2 q)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, hk, hwc] at hmod
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hR.pos hw)).mp hmod.symm

#print axioms inv_count

theorem deg3_gap {x R k w : ℕ} (hx : x.Prime) (hR : R.Prime) (hxR : x ≠ R)
    (h1 : ¬ x ∣ R - 1) (h2 : ¬ x ∣ R ^ 2 - 1) (h3 : x ∣ R ^ 3 - 1)
    (hw : w ≤ k) (hk : k ≤ 4) (h : x ∣ R ^ k - R ^ w) : w = k ∨ k = w + 3 := by
  have hd := prime_dvd_pow_sub_one_of hx hR hxR hw h
  have hR1 : 1 ≤ R := hR.one_lt.le
  have : k - w = 0 ∨ k - w = 1 ∨ k - w = 2 ∨ k - w = 3 ∨ k - w = 4 := by omega
  rcases this with h0 | h0 | h0 | h0 | h0
  · left; omega
  · rw [h0, pow_one] at hd; exact absurd hd h1
  · rw [h0] at hd; exact absurd hd h2
  · right; omega
  · exfalso
    rw [h0] at hd
    apply h1
    have e : R ^ 4 - 1 = R * (R ^ 3 - 1) + (R - 1) := by
      have a : 1 ≤ R ^ 3 := Nat.one_le_pow _ _ hR.pos
      zify [a, hR1, Nat.one_le_pow 4 R hR.pos]
      ring
    rw [e] at hd
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h3 R)).mp hd

/-- In a group of order `R^n`, a strictly larger subgroup is at least `R` times larger. -/
theorem card_lt_mul {G : Type*} [Group G] [Finite G] {R n : ℕ} (hR : R.Prime)
    (hG : Nat.card G = R ^ n) {H K : Subgroup G} (hHK : H < K) :
    R * Nat.card H ≤ Nat.card K := by
  have hdvd : Nat.card H ∣ Nat.card K := Subgroup.card_dvd_of_le hHK.le
  obtain ⟨m, hm⟩ := hdvd
  obtain ⟨j, hj, hKc⟩ := (Nat.dvd_prime_pow hR).mp (hG ▸ card_subgroup_dvd_card K)
  have hm1 : m ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hm
    exact hHK.ne (Subgroup.eq_of_le_of_card_ge hHK.le (le_of_eq hm))
  have hmdvd : m ∣ R ^ j := hKc ▸ Dvd.intro_left _ hm.symm
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hR).mp hmdvd
  have hi : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp at hm1
    · exact h
  calc R * Nat.card H ≤ R ^ i * Nat.card H :=
        Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hR.pos hi)
    _ = Nat.card K := by rw [hm]; ring

/-- The index of a centralizer is at most the order of the commutator subgroup. -/
theorem index_centralizer_le (G : Type*) [Group G] [Finite G] (g : G) :
    (centralizer {g}).index ≤ Nat.card (commutator G) := by
  rw [index_eq_card]
  let f : G ⧸ centralizer ({g} : Set G) → commutator G :=
    Quotient.lift (fun k => (⟨k * g * k⁻¹ * g⁻¹, commutator_mem_commutator (mem_top k)
      (mem_top g)⟩ : commutator G)) (by
        intro a b hab
        have hab' : a⁻¹ * b ∈ centralizer ({g} : Set G) := QuotientGroup.leftRel_apply.mp hab
        rw [mem_centralizer_singleton_iff] at hab'
        apply Subtype.ext
        simp only
        have hb : b = a * (a⁻¹ * b) := by group
        rw [hb]
        have : a⁻¹ * b * g * (a⁻¹ * b)⁻¹ = g := by
          rw [hab']; group
        symm
        calc a * (a⁻¹ * b) * g * (a * (a⁻¹ * b))⁻¹ * g⁻¹
            = a * (a⁻¹ * b * g * (a⁻¹ * b)⁻¹) * a⁻¹ * g⁻¹ := by group
          _ = a * g * a⁻¹ * g⁻¹ := by rw [this])
  have hf : Function.Injective f := by
    intro a b hab
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    rename_i a b
    have h := congrArg Subtype.val hab
    change a * g * a⁻¹ * g⁻¹ = b * g * b⁻¹ * g⁻¹ at h
    apply QuotientGroup.eq.mpr
    rw [mem_centralizer_singleton_iff]
    have h' : a * g * a⁻¹ = b * g * b⁻¹ := by
      have := congrArg (· * g) h
      simpa using this
    calc a⁻¹ * b * g = a⁻¹ * (b * g * b⁻¹) * b := by group
      _ = a⁻¹ * (a * g * a⁻¹) * b := by rw [h']
      _ = g * (a⁻¹ * b) := by group
  exact Nat.card_le_card_of_injective f hf

#print axioms deg3_gap
#print axioms card_lt_mul
#print axioms index_centralizer_le

theorem eq_top_of_card_ge {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (h : Nat.card G ≤ Nat.card H) : H = ⊤ :=
  Subgroup.eq_top_of_card_eq H (le_antisymm (Subgroup.card_le_card_group H) h)

/-- No group of order `R^4` has centre and commutator subgroup both of order `R`. -/
theorem no_center_commutator_prime {G : Type*} [Group G] [Finite G] {R : ℕ} (hR : R.Prime)
    (hG : Nat.card G = R ^ 4) (hZ : Nat.card (center G) = R)
    (hC : Nat.card (commutator G) = R) : False := by
  classical
  have hR1 := hR.one_lt
  have hRpos := hR.pos
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ center G := by
    by_contra H
    push Not at H
    have htop : center G = ⊤ := eq_top_iff.mpr (fun x _ => H x)
    have e : Nat.card (center G) = Nat.card (⊤ : Subgroup G) := by rw [htop]
    rw [hZ, card_top, hG] at e
    have hlt : R < R ^ 4 := by
      calc R = R ^ 1 := (pow_one R).symm
        _ < R ^ 4 := Nat.pow_lt_pow_right hR1 (by norm_num)
    omega
  obtain ⟨h, hh⟩ : ∃ h : G, h * g ≠ g * h := by
    by_contra H
    push Not at H
    exact hg (mem_center_iff.mpr H)
  set T := centralizer ({g} : Set G) ⊓ centralizer ({h} : Set G) with hTdef
  have hTi : T.index ≤ R * R :=
    index_inf_le.trans (Nat.mul_le_mul (hC ▸ index_centralizer_le G g)
      (hC ▸ index_centralizer_le G h))
  have hTc : R * R ≤ Nat.card T := by
    have e := T.card_mul_index
    rw [hG] at e
    have : R * R * (R * R) ≤ Nat.card T * (R * R) := by
      calc R * R * (R * R) = R ^ 4 := by ring
        _ = Nat.card T * T.index := e.symm
        _ ≤ Nat.card T * (R * R) := Nat.mul_le_mul_left _ hTi
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  obtain ⟨a, haT, ha⟩ : ∃ a ∈ T, a ∉ center G := by
    by_contra H
    push Not at H
    have hle : T ≤ center G := fun x hx => H x hx
    have := Subgroup.card_le_of_le hle
    rw [hZ] at this
    nlinarith
  have hag : a ∈ centralizer ({g} : Set G) := haT.1
  have hah : a ∈ centralizer ({h} : Set G) := haT.2
  rw [mem_centralizer_singleton_iff] at hag hah
  set S := closure ({g, h} : Set G) ⊔ center G with hSdef
  have hSa : S ≤ centralizer ({a} : Set G) := by
    apply sup_le
    · rw [closure_le]
      intro y hy
      rcases hy with rfl | rfl
      · rw [SetLike.mem_coe, mem_centralizer_singleton_iff]; exact hag.symm
      · rw [SetLike.mem_coe, mem_centralizer_singleton_iff]; exact hah.symm
    · intro z hz
      rw [mem_centralizer_singleton_iff]
      exact (mem_center_iff.mp hz a).symm
  have hcen_of_top : centralizer ({a} : Set G) = ⊤ → False := by
    intro htop
    apply ha
    rw [mem_center_iff]
    intro y
    have : y ∈ centralizer ({a} : Set G) := htop ▸ mem_top y
    rw [mem_centralizer_singleton_iff] at this
    exact this
  by_cases hS : S = ⊤
  · exact hcen_of_top (eq_top_iff.mpr (hS ▸ hSa))
  -- `|S| = R^3`
  have hgS : g ∈ S := mem_sup_left (subset_closure (by simp))
  have hhS : h ∈ S := mem_sup_left (subset_closure (by simp))
  set Zg := center G ⊔ zpowers g
  have h1 : center G < Zg := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    exact hg (heq ▸ mem_sup_right (mem_zpowers g))
  have hZg : Zg ≤ centralizer ({g} : Set G) := by
    apply sup_le
    · intro z hz; rw [mem_centralizer_singleton_iff]; exact (mem_center_iff.mp hz g).symm
    · rw [zpowers_le, mem_centralizer_singleton_iff]
  have h2 : Zg < S := by
    refine lt_of_le_of_ne (sup_le le_sup_right (zpowers_le.mpr hgS)) ?_
    intro heq
    have : h ∈ centralizer ({g} : Set G) := hZg (heq ▸ hhS)
    rw [mem_centralizer_singleton_iff] at this
    exact hh this
  have c1 := card_lt_mul hR hG h1
  have c2 := card_lt_mul hR hG h2
  rw [hZ] at c1
  obtain ⟨j, hj, hSc⟩ := (Nat.dvd_prime_pow hR).mp (hG ▸ card_subgroup_dvd_card S)
  have hj4 : j ≠ 4 := by
    intro h4
    exact hS (Subgroup.eq_top_of_card_eq S (by rw [hSc, hG, h4]))
  have hj3 : 3 ≤ j := by
    by_contra hlt
    push Not at hlt
    have : R ^ j ≤ R ^ 2 := Nat.pow_le_pow_right hRpos (by omega)
    nlinarith
  have hS3 : Nat.card S = R ^ 3 := by rw [hSc]; congr 1; omega
  by_cases haS : a ∈ S
  · -- the centre of `S` has order at least `R^2`
    let a' : S := ⟨a, haS⟩
    have ha'c : a' ∈ center S := by
      rw [mem_center_iff]
      intro y
      apply Subtype.ext
      have := hSa y.2
      rw [mem_centralizer_singleton_iff] at this
      exact this
    have hZS : (center G).subgroupOf S ≤ center S := by
      intro z hz
      rw [mem_subgroupOf] at hz
      rw [mem_center_iff]
      intro y
      apply Subtype.ext
      exact mem_center_iff.mp hz y
    have hZSc : Nat.card ((center G).subgroupOf S) = R := by
      rw [← hZ]
      exact Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv
    have hlt : (center G).subgroupOf S < center S := by
      refine lt_of_le_of_ne hZS ?_
      intro heq
      have : a' ∈ (center G).subgroupOf S := heq ▸ ha'c
      rw [mem_subgroupOf] at this
      exact ha this
    have c3 := card_lt_mul hR hS3 hlt
    rw [hZSc] at c3
    -- `S ⧸ Z(S)` has order at most `R`, hence is cyclic
    have hq : Nat.card (S ⧸ center S) * Nat.card (center S) = R ^ 3 := by
      rw [← hS3]; exact (card_eq_card_quotient_mul_card_subgroup _).symm
    have hqle : Nat.card (S ⧸ center S) ≤ R := by
      by_contra hgt
      push Not at hgt
      have : (R + 1) * (R * R) ≤ Nat.card (S ⧸ center S) * Nat.card (center S) :=
        Nat.mul_le_mul hgt c3
      rw [hq] at this
      nlinarith
    have hqd : Nat.card (S ⧸ center S) ∣ R ^ 3 := Dvd.intro _ hq
    obtain ⟨i, -, hqi⟩ := (Nat.dvd_prime_pow hR).mp hqd
    have hcyc : IsCyclic (S ⧸ center S) := by
      have : i = 0 ∨ i = 1 := by
        by_contra hi
        push Not at hi
        have : R ^ 2 ≤ R ^ i := Nat.pow_le_pow_right hRpos (by omega)
        rw [← hqi] at this
        nlinarith
      rcases this with rfl | rfl
      · rw [pow_zero] at hqi
        have : Subsingleton (S ⧸ center S) := (Nat.card_eq_one_iff_unique.mp hqi).1
        infer_instance
      · rw [pow_one] at hqi
        have : Fact R.Prime := ⟨hR⟩
        exact isCyclic_of_prime_card hqi
    have hcomm := (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.mk' (center S)) (le_of_eq (QuotientGroup.ker_mk' _))).is_comm.comm
      (⟨h, hhS⟩ : S) ⟨g, hgS⟩
    exact hh (congrArg Subtype.val hcomm)
  · -- `S ⊔ ⟨a⟩ = ⊤`
    have hlt : S < S ⊔ zpowers a := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      exact haS (heq ▸ mem_sup_right (mem_zpowers a))
    have c3 := card_lt_mul hR hG hlt
    rw [hS3] at c3
    have htop : S ⊔ zpowers a = ⊤ := eq_top_of_card_ge (by rw [hG]; nlinarith)
    apply hcen_of_top
    rw [eq_top_iff, ← htop]
    exact sup_le hSa (zpowers_le.mpr (by rw [mem_centralizer_singleton_iff]))

#print axioms no_center_commutator_prime

theorem smul_mem_of_characteristic (H : Subgroup P) [H.Characteristic] (q : Q) {h : P}
    (hh : h ∈ H) : q • h ∈ H := by
  have e := (inferInstance : H.Characteristic).fixed (MulDistribMulAction.toMulAut Q P q)
  rw [← e] at hh
  exact hh

theorem card_inf_fix_le (H : Subgroup P) : Nat.card (H ⊓ Fix Q P : Subgroup P) ≤ Nat.card (Fix Q P) :=
  Subgroup.card_le_of_le inf_le_right

theorem le_fix_of_card {H : Subgroup P} (h : Nat.card (H ⊓ Fix Q P : Subgroup P) = Nat.card H) :
    H ≤ Fix Q P := by
  have : H ⊓ Fix Q P = H := Subgroup.eq_of_le_of_card_ge inf_le_left (le_of_eq h.symm)
  rw [← this]; exact inf_le_right

/-- L3, degree-3 part: on a group of order `R^4` that is not elementary abelian, an `x`-group
with `x ∤ R - 1`, `x ∤ R^2 - 1`, `x ∣ R^3 - 1` acts trivially. -/
theorem action_trivial_deg3 {x R : ℕ} [hx : Fact x.Prime] (hR : R.Prime) (hxR : x ≠ R)
    (hQ : IsPGroup x Q) (hP : Nat.card P = R ^ 4)
    (hne : ¬ ((∀ a b : P, a * b = b * a) ∧ ∀ g : P, g ^ R = 1))
    (h1 : ¬ x ∣ R - 1) (h2 : ¬ x ∣ R ^ 2 - 1) (h3 : x ∣ R ^ 3 - 1) :
    ∀ (q : Q) (g : P), q • g = g := by
  classical
  have hRf : Fact R.Prime := ⟨hR⟩
  have hR1 := hR.one_lt
  have hpg : IsPGroup R P := IsPGroup.of_card hP
  have gap : ∀ {k w : ℕ}, w ≤ k → k ≤ 4 → x ∣ R ^ k - R ^ w → w = k ∨ k = w + 3 :=
    fun hw hk h => deg3_gap hx.out hR hxR h1 h2 h3 hw hk h
  -- the fixed subgroup has order `R` unless the action is trivial
  by_contra hnot
  push Not at hnot
  obtain ⟨q₀, g₀, hq₀⟩ := hnot
  have hFne : Fix Q P ≠ ⊤ := by
    intro htop
    exact hq₀ ((htop ▸ mem_top g₀ : g₀ ∈ Fix Q P) q₀)
  obtain ⟨c, hc, hcc, hcd⟩ := inv_count (P := P) (Q := Q) hR hQ (⊤ : Subgroup P) (fun _ _ _ => mem_top _)
    (by rw [card_top, hP])
  rw [top_inf_eq] at hcc
  have hc1 : c = 1 := by
    rcases gap hc (le_refl 4) hcd with h | h
    · exfalso; apply hFne
      exact Subgroup.eq_top_of_card_eq _ (by rw [hcc, hP, h])
    · omega
  rw [hc1, pow_one] at hcc
  -- bound for every invariant subgroup
  have hw1 : ∀ (H : Subgroup P) {w : ℕ}, Nat.card (H ⊓ Fix Q P : Subgroup P) = R ^ w → w ≤ 1 := by
    intro H w hw
    have := card_inf_fix_le (Q := Q) H
    rw [hw, hcc] at this
    by_contra hlt
    push Not at hlt
    have : R ^ 2 ≤ R ^ w := Nat.pow_le_pow_right hR.pos hlt
    nlinarith
  -- the centre
  have hPnt : Nontrivial P := by
    rw [← Finite.one_lt_card_iff_nontrivial, hP]; exact Nat.one_lt_pow (by norm_num) hR1
  obtain ⟨z, hz, hzc⟩ := (Nat.dvd_prime_pow hR).mp (hP ▸ card_subgroup_dvd_card (center P))
  obtain ⟨wz, hwz, hwzc, hwzd⟩ := inv_count (Q := Q) hR hQ (center P)
    (fun q _ hh => smul_mem_of_characteristic (center P) q hh) hzc
  have hz0 : z ≠ 0 := by
    intro h0
    have := hpg.bot_lt_center
    rw [h0, pow_zero] at hzc
    exact this.ne' (Subgroup.eq_bot_of_card_eq _ hzc)
  have hwz1 := hw1 _ hwzc
  rcases gap hwz hz hwzd with hzw | hzw
  · -- `|Z| = R` and `Z ≤ Fix`: the non-abelian case
    have hz1 : z = 1 := by omega
    rw [hz1, pow_one] at hzc
    -- the commutator subgroup
    set D := commutator P
    obtain ⟨d, hd, hdc⟩ := (Nat.dvd_prime_pow hR).mp (hP ▸ card_subgroup_dvd_card D)
    have hDne : D ≠ ⊥ := by
      intro hD
      have : center P = ⊤ := (commutator_eq_bot_iff_center_eq_top (G := P)).mp hD
      rw [this, card_top, hP] at hzc
      have : R ^ 1 < R ^ 4 := Nat.pow_lt_pow_right hR1 (by norm_num)
      rw [pow_one] at this; omega
    have : Group.IsNilpotent P := hpg.isNilpotent
    have hDtop : D ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial P).ne
    obtain ⟨wd, hwd, hwdc, hwdd⟩ := inv_count (Q := Q) hR hQ D
      (fun q _ hh => smul_mem_of_characteristic D q hh) hdc
    have hwd1 := hw1 _ hwdc
    have hDZ : D ⊓ center P ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hDne
    have hZfix : center P ≤ Fix Q P := le_fix_of_card (by rw [hwzc, hzc, hzw, hz1, pow_one])
    have hwd0 : wd ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hwdc
      apply hDZ
      have hb : D ⊓ Fix Q P = ⊥ := Subgroup.eq_bot_of_card_eq _ hwdc
      rw [eq_bot_iff, ← hb]
      exact inf_le_inf_left _ hZfix
    have hd4 : d ≠ 4 := by
      intro h4; apply hDtop
      exact Subgroup.eq_top_of_card_eq _ (by rw [hdc, hP, h4])
    rcases gap hwd hd hwdd with h | h
    · have hd1 : d = 1 := by omega
      rw [hd1, pow_one] at hdc
      exact no_center_commutator_prime hR hP hzc hdc
    · omega
  · rcases (show (wz = 0 ∧ z = 3) ∨ (wz = 1 ∧ z = 4) by omega) with ⟨-, hz3⟩ | ⟨-, hz4⟩
    · -- `|Z| = R^3`: `P/Z` is cyclic, so `P` is abelian, contradiction
      rw [hz3] at hzc
      have hq : Nat.card (P ⧸ center P) = R := by
        have e := card_eq_card_quotient_mul_card_subgroup (center P)
        rw [hP, hzc] at e
        have : R ^ 4 = R * R ^ 3 := by ring
        rw [this] at e
        exact (Nat.eq_of_mul_eq_mul_right (pow_pos hR.pos 3) e).symm
      have : IsCyclic (P ⧸ center P) := isCyclic_of_prime_card hq
      have hcomm := MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
        (QuotientGroup.mk' (center P)) (le_of_eq (QuotientGroup.ker_mk' _))
      have : center P = ⊤ := Subgroup.center_eq_top
      rw [this, card_top, hP] at hzc
      have : R ^ 3 < R ^ 4 := Nat.pow_lt_pow_right hR1 (by norm_num)
      omega
    · -- `P` abelian
      rw [hz4] at hzc
      have hZtop : center P = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hzc, hP])
      have hcomm : ∀ a b : P, a * b = b * a := by
        intro a b
        exact (mem_center_iff.mp (hZtop ▸ mem_top b) a)
      obtain ⟨g, hg⟩ : ∃ g : P, g ^ R ≠ 1 := by
        by_contra H
        push Not at H
        exact hne ⟨hcomm, H⟩
      let φ : P →* P :=
        { toFun := fun a => a ^ R
          map_one' := one_pow R
          map_mul' := fun a b => (Commute.mul_pow (hcomm a b) R) }
      have hKinv : ∀ (q : Q) (y : P), y ∈ φ.range → q • y ∈ φ.range := by
        rintro q _ ⟨y, rfl⟩
        exact ⟨q • y, by simp [φ, smul_pow']⟩
      have hNinv : ∀ (q : Q) (y : P), y ∈ φ.ker → q • y ∈ φ.ker := by
        intro q y hy
        rw [MonoidHom.mem_ker] at hy ⊢
        change (q • y) ^ R = 1
        change y ^ R = 1 at hy
        rw [← smul_pow', hy, smul_one]
      have hKN := Subgroup.card_ker_mul_card_range φ
      rw [hP] at hKN
      obtain ⟨k, hk, hkc⟩ := (Nat.dvd_prime_pow hR).mp (hP ▸ card_subgroup_dvd_card φ.range)
      obtain ⟨n, hn, hnc⟩ := (Nat.dvd_prime_pow hR).mp (hP ▸ card_subgroup_dvd_card φ.ker)
      rw [hkc, hnc, ← pow_add] at hKN
      have hnk : n + k = 4 := Nat.pow_right_injective hR.two_le hKN
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hkc
        have hb := Subgroup.eq_bot_of_card_eq _ hkc
        have : φ g ∈ φ.range := ⟨g, rfl⟩
        rw [hb, mem_bot] at this
        exact hg this
      have hn0 : n ≠ 0 := by
        intro h0
        obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := P) R
          (by rw [hP]; exact dvd_pow_self R (by norm_num))
        have hyN : y ∈ φ.ker := by
          rw [MonoidHom.mem_ker]; change y ^ R = 1; rw [← hy]; exact pow_orderOf_eq_one y
        rw [h0, pow_zero] at hnc
        have hb := Subgroup.eq_bot_of_card_eq _ hnc
        rw [hb, mem_bot] at hyN
        rw [hyN, orderOf_one] at hy
        exact hR.one_lt.ne hy
      obtain ⟨wk, hwk, hwkc, hwkd⟩ := inv_count (Q := Q) hR hQ φ.range hKinv hkc
      obtain ⟨wn, hwn, hwnc, hwnd⟩ := inv_count (Q := Q) hR hQ φ.ker hNinv hnc
      have hwk1 := hw1 _ hwkc
      have hwn1 := hw1 _ hwnc
      -- an element of order `R` in `K = φ.range` lies in `N = φ.ker`
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := φ.range) R
        (by rw [hkc]; exact dvd_pow_self R hk0)
      have hyN : (y : P) ∈ φ.ker := by
        rw [MonoidHom.mem_ker]; change (y : P) ^ R = 1
        rw [← hy, ← Subgroup.orderOf_coe]; exact pow_orderOf_eq_one (y : P)
      have hy1 : (y : P) ≠ 1 := by
        intro h1'
        have : y = 1 := Subtype.ext h1'
        rw [this, orderOf_one] at hy
        exact hR.one_lt.ne hy
      rcases gap hwk hk hwkd with hk' | hk' <;> rcases gap hwn hn hwnd with hn' | hn'
      · omega
      · -- `k = 1`, `n = 3`: `K ≤ Fix`, so `y ∈ N ⊓ Fix`, which is trivial
        have hKfix : φ.range ≤ Fix Q P := le_fix_of_card (by rw [hwkc, hkc, hk'])
        have hwn0 : wn = 0 := by omega
        rw [hwn0, pow_zero] at hwnc
        have hb := Subgroup.eq_bot_of_card_eq _ hwnc
        have : (y : P) ∈ φ.ker ⊓ Fix Q P := ⟨hyN, hKfix y.2⟩
        rw [hb, mem_bot] at this
        exact hy1 this
      · -- `k = 3`, `n = 1`: `N ≤ Fix`, so `y ∈ K ⊓ Fix`, which is trivial
        have hNfix : φ.ker ≤ Fix Q P := le_fix_of_card (by rw [hwnc, hnc, hn'])
        have hwk0 : wk = 0 := by omega
        rw [hwk0, pow_zero] at hwkc
        have hb := Subgroup.eq_bot_of_card_eq _ hwkc
        have : (y : P) ∈ φ.range ⊓ Fix Q P := ⟨y.2, hNfix hyN⟩
        rw [hb, mem_bot] at this
        exact hy1 this
      · omega

#print axioms action_trivial_deg3

/-- L3, degree-4 part, in the same form as `action_trivial_deg3` (non-elementary hypothesis
instead of `Φ(P) ≠ 1`): if `x ∤ R^j - 1` for `j = 1, 2, 3`, an `x`-group acts trivially on every
group of order `R^4` that is not elementary abelian. -/
theorem action_trivial_deg4 {x R : ℕ} [hx : Fact x.Prime] (hR : R.Prime) (hxR : x ≠ R)
    (hQ : IsPGroup x Q) (hP : Nat.card P = R ^ 4)
    (hne : ¬ ((∀ a b : P, a * b = b * a) ∧ ∀ g : P, g ^ R = 1))
    (hdeg : ∀ j, 1 ≤ j → j ≤ 3 → ¬ x ∣ R ^ j - 1) :
    ∀ (q : Q) (g : P), q • g = g := by
  classical
  have hRf : Fact R.Prime := ⟨hR⟩
  have hR1 := hR.one_lt
  have hpg : IsPGroup R P := IsPGroup.of_card hP
  have gap : ∀ {k w : ℕ}, w ≤ k → k ≤ 4 → x ∣ R ^ k - R ^ w → w = k ∨ k = w + 4 := by
    intro k w hw hk h
    have hd := prime_dvd_pow_sub_one_of hx.out hR hxR hw h
    by_contra H
    push Not at H
    exact hdeg (k - w) (by omega) (by omega) hd
  by_contra hnot
  push Not at hnot
  obtain ⟨q₀, g₀, hq₀⟩ := hnot
  obtain ⟨c, hc, hcc, hcd⟩ := inv_count (P := P) (Q := Q) hR hQ (⊤ : Subgroup P)
    (fun _ _ _ => mem_top _) (by rw [card_top, hP])
  rw [top_inf_eq] at hcc
  have hc0 : c = 0 := by
    rcases gap hc (le_refl 4) hcd with h | h
    · exfalso
      have htop : Fix Q P = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hcc, hP, h])
      exact hq₀ ((htop ▸ mem_top g₀ : g₀ ∈ Fix Q P) q₀)
    · omega
  rw [hc0, pow_zero] at hcc
  have hw0 : ∀ (H : Subgroup P) {w : ℕ}, Nat.card (H ⊓ Fix Q P : Subgroup P) = R ^ w → w = 0 := by
    intro H w hw
    have := card_inf_fix_le (Q := Q) H
    rw [hw, hcc] at this
    by_contra h0
    have : R ^ 1 ≤ R ^ w := Nat.pow_le_pow_right hR.pos (by omega)
    rw [pow_one] at this
    omega
  -- the centre is everything
  obtain ⟨z, hz, hzc⟩ := (Nat.dvd_prime_pow hR).mp (hP ▸ card_subgroup_dvd_card (center P))
  obtain ⟨wz, hwz, hwzc, hwzd⟩ := inv_count (Q := Q) hR hQ (center P)
    (fun q _ hh => smul_mem_of_characteristic (center P) q hh) hzc
  have hPnt : Nontrivial P := by
    rw [← Finite.one_lt_card_iff_nontrivial, hP]; exact Nat.one_lt_pow (by norm_num) hR1
  have hz0 : z ≠ 0 := by
    intro h0
    have := hpg.bot_lt_center
    rw [h0, pow_zero] at hzc
    exact this.ne' (Subgroup.eq_bot_of_card_eq _ hzc)
  have hwz0 := hw0 _ hwzc
  have hz4 : z = 4 := by rcases gap hwz hz hwzd with h | h <;> omega
  rw [hz4] at hzc
  have hZtop : center P = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hzc, hP])
  have hcomm : ∀ a b : P, a * b = b * a := fun a b => mem_center_iff.mp (hZtop ▸ mem_top b) a
  obtain ⟨g, hg⟩ : ∃ g : P, g ^ R ≠ 1 := by
    by_contra H
    push Not at H
    exact hne ⟨hcomm, H⟩
  let φ : P →* P :=
    { toFun := fun a => a ^ R
      map_one' := one_pow R
      map_mul' := fun a b => (Commute.mul_pow (hcomm a b) R) }
  have hKinv : ∀ (q : Q) (y : P), y ∈ φ.range → q • y ∈ φ.range := by
    rintro q _ ⟨y, rfl⟩
    exact ⟨q • y, by simp [φ, smul_pow']⟩
  have hKN := Subgroup.card_ker_mul_card_range φ
  rw [hP] at hKN
  obtain ⟨k, hk, hkc⟩ := (Nat.dvd_prime_pow hR).mp (hP ▸ card_subgroup_dvd_card φ.range)
  obtain ⟨n, hn, hnc⟩ := (Nat.dvd_prime_pow hR).mp (hP ▸ card_subgroup_dvd_card φ.ker)
  rw [hkc, hnc, ← pow_add] at hKN
  have hnk : n + k = 4 := Nat.pow_right_injective hR.two_le hKN
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hkc
    have hb := Subgroup.eq_bot_of_card_eq _ hkc
    have : φ g ∈ φ.range := ⟨g, rfl⟩
    rw [hb, mem_bot] at this
    exact hg this
  have hn0 : n ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := P) R
      (by rw [hP]; exact dvd_pow_self R (by norm_num))
    have hyN : y ∈ φ.ker := by
      rw [MonoidHom.mem_ker]; change y ^ R = 1; rw [← hy]; exact pow_orderOf_eq_one y
    rw [h0, pow_zero] at hnc
    have hb := Subgroup.eq_bot_of_card_eq _ hnc
    rw [hb, mem_bot] at hyN
    rw [hyN, orderOf_one] at hy
    exact hR.one_lt.ne hy
  obtain ⟨wk, hwk, hwkc, hwkd⟩ := inv_count (Q := Q) hR hQ φ.range hKinv hkc
  have := hw0 _ hwkc
  rcases gap hwk hk hwkd with h | h <;> omega

#print axioms action_trivial_deg4

end Kourovka1599
