import Kourovka.A5.SmallCenter
import Kourovka.A5.ChainModels
import Kourovka.A5.ChainChange

/-!
# G7. Canonical `SmallCenter.Frame` on `ChainModels.M s t`

For every prime `p > 3` and parameters `s, t : ZMod p`, this module constructs an actual
`Kourovka1599.A5.SmallCenter.Frame (Kourovka.A5.ChainModels.M s t) p` whose generators
`a, b, c, d` coincide with `ChainModels.a/b/c/d s t` and whose parameters satisfy
`E.s = s` and `E.t = t`.
-/

noncomputable section

namespace Kourovka1599.A5.ChainCanonicalFrame

open Subgroup Multiplicative
open Kourovka1599.A5.SmallCenter
open Kourovka.A5.ChainModels
open scoped commutatorElement

variable {p : ℕ} [hp : Fact p.Prime] [Fact (3 < p)]

omit [Fact (3 < p)] in
private lemma stepGen_top {G : Type*} [Group G] [Finite G] {U : Subgroup G}
    (size : Nat.card G = Nat.card U * p) {x : G} (out : x ∉ U) :
    U ⊔ zpowers x = ⊤ := by
  let W := U ⊔ zpowers x
  have l : U ≤ W := le_sup_left
  have r : W ≤ ⊤ := le_top
  obtain ⟨n, hn⟩ := card_dvd_of_le l
  have dn : n ∣ p := by
    have e := card_dvd_of_le r
    rw [card_top, hn, size] at e
    exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp e
  rcases (Nat.dvd_prime hp.out).mp dn with h | h
  · have eq := eq_of_le_of_card_ge l (by rw [hn, h, mul_one])
    exact False.elim (out (eq.symm ▸ (show x ∈ W from
      (le_sup_right : zpowers x ≤ W) (mem_zpowers x))))
  · exact eq_of_le_of_card_ge r (by rw [card_top, hn, h, size])

/-- In `ChainModels.M s t`, the commutator `[a, b]` equals `c`. -/
theorem commutator_a_b (s t : ZMod p) :
    ⁅a s t, b s t⁆ = c s t := by
  have hbc : b s t * c s t = c s t * b s t := (commute s t (B t) (C t)).eq
  rw [commutatorElement_def, ab s t, hbc, mul_inv_cancel_right]

/-- In `ChainModels.M s t`, the commutator `[a, c]` equals `d`. -/
theorem commutator_a_c (s t : ZMod p) :
    ⁅a s t, c s t⁆ = d s t := by
  have hcd : c s t * d s t = d s t * c s t := (commute s t (C t) (L t 1)).eq
  rw [commutatorElement_def, ac s t, hcd, mul_inv_cancel_right]

/-- The embedded abelian plane `H p = ZMod p × ZMod p` inside `ChainModels.M s t`. -/
def planeHom (s t : ZMod p) : Multiplicative (H p) →* M s t :=
  (Kourovka.A5.CyclicCarry.inB (datum s t)).comp (AddMonoidHom.toMultiplicative (j t))

theorem planeHom_apply (s t : ZMod p) (u : H p) :
    planeHom s t (ofAdd u) = incl s t (j t u) := rfl

theorem planeHom_injective (s t : ZMod p) : Function.Injective (planeHom s t) := by
  intro u v h
  have h1 : j t u.toAdd = j t v.toAdd := inj s t h
  have h2 : u.toAdd = v.toAdd := j_inj t h1
  exact congrArg ofAdd h2

/-- Any `SmallCenter.Flag` on `ChainModels.M s t` has `H` equal to the embedded plane. -/
theorem flag_H_eq_planeRange (s t : ZMod p) (F : Flag (M s t) p) :
    F.H = (planeHom s t).range := by
  have hcH : c s t ∈ F.H := by
    rw [F.derived, ← commutator_a_b s t]
    exact commutator_mem_commutator (mem_top (a s t)) (mem_top (b s t))
  have hdH : d s t ∈ F.H :=
    F.zh ((central s t (d s t)).mpr ⟨1, rfl⟩)
  have hle : (planeHom s t).range ≤ F.H := by
    rintro _ ⟨u, rfl⟩
    have hprod : c s t ^ u.toAdd.1.val * d s t ^ u.toAdd.2.val = incl s t (j t u.toAdd) := by
      unfold c d
      rw [power, power, ← plus, splitH]
    change incl s t (j t u.toAdd) ∈ F.H
    rw [← hprod]
    exact F.H.mul_mem (F.H.pow_mem hcH _) (F.H.pow_mem hdH _)
  have hcard : Nat.card (planeHom s t).range = p ^ 2 := by
    have hbij : Function.Bijective (planeHom s t).rangeRestrict :=
      ⟨fun _ _ h => planeHom_injective s t (congrArg Subtype.val h),
        (planeHom s t).rangeRestrict_surjective⟩
    rw [Nat.card_congr (Equiv.ofBijective _ hbij).symm]
    change Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
  exact (eq_of_le_of_card_ge hle (by rw [F.sizeH, hcard])).symm

private lemma b_mem_D (s t : ZMod p) (F : Flag (M s t) p) : b s t ∈ F.D := by
  rw [F.cent, flag_H_eq_planeRange s t F, mem_centralizer_iff]
  rintro _ ⟨u, rfl⟩
  exact (commute s t (j t u.toAdd) (B t)).eq

private lemma b_not_mem_H (s t : ZMod p) (F : Flag (M s t) p) : b s t ∉ F.H := by
  rw [flag_H_eq_planeRange s t F]
  rintro ⟨u, hu⟩
  have hD : j t u.toAdd = B t := inj s t hu
  have hi : (j t u.toAdd).toMul.i = (B t).toMul.i := congrArg (fun z => z.toMul.i) hD
  have hB : (B t).toMul = ⟨0, ⟨1, hp.out.one_lt⟩⟩ :=
    Kourovka.A5.CyclicCarry.a_eq (Kourovka.A5.CyclicCarry.trivialAction p ((0, t) : H p))
      hp.out.one_lt
  have h01 : (0 : ℕ) = 1 := by
    have hval := congrArg Fin.val hi
    change (0 : ℕ) = (B t).toMul.i.val at hval
    rw [hB] at hval
    exact hval
  exact Nat.zero_ne_one h01

private lemma a_not_mem_D (s t : ZMod p) (F : Flag (M s t) p) : a s t ∉ F.D := by
  intro haD
  have hcH : c s t ∈ F.H := by
    rw [F.derived, ← commutator_a_b s t]
    exact commutator_mem_commutator (mem_top (a s t)) (mem_top (b s t))
  rw [F.cent, mem_centralizer_iff] at haD
  exact nonabelian s t (haD (c s t) hcH).symm

/-- Existence of a `SmallCenter.Frame` on `ChainModels.M s t` with canonical generators
`a, b, c, d` and exact parameters `s, t`. -/
theorem exists_canonical_frame (s t : ZMod p) :
    ∃ E : Frame (M s t) p,
      E.a = a s t ∧ E.b = b s t ∧ E.c = c s t ∧ E.d = d s t ∧ E.s = s ∧ E.t = t := by
  obtain ⟨F⟩ := SmallCenter.flag_exists (size s t) (center_size s t)
  have ha_out : a s t ∉ F.D := a_not_mem_D s t F
  have ha_gen : F.D ⊔ zpowers (a s t) = ⊤ :=
    stepGen_top (by rw [F.sizeG, F.sizeD, pow_succ p 3]) ha_out
  let F' : Flag (M s t) p :=
    { F with
      a := a s t
      out := ha_out
      gen := ha_gen }
  have hb_D : b s t ∈ F'.D := b_mem_D s t F
  have hb_not_H : b s t ∉ F'.H := b_not_mem_H s t F
  obtain ⟨E, hF', hb_eq⟩ := F'.adapt (Fact.out : 3 < p) (b s t) hb_D hb_not_H
  have ha_eq : E.a = a s t := congrArg Flag.a hF'
  have hc_eq : E.c = c s t := by
    rw [E.cb, ha_eq, hb_eq, commutator_a_b s t]
  have hd_eq : E.d = d s t := by
    rw [E.dc, ha_eq, hc_eq, commutator_a_c s t]
  have hs_eq : E.s = s := by
    apply (Kourovka1599.A5.ChainChange.d_pow_val_eq_iff E E.s s).mp
    rw [← E.pa, ha_eq, hd_eq, ap s t]
  have ht_eq : E.t = t := by
    apply (Kourovka1599.A5.ChainChange.d_pow_val_eq_iff E E.t t).mp
    rw [← E.pb, hb_eq, hd_eq, bp s t]
  exact ⟨E, ha_eq, hb_eq, hc_eq, hd_eq, hs_eq, ht_eq⟩

/-- The canonical `SmallCenter.Frame` on `ChainModels.M s t`. -/
def canonicalFrame (s t : ZMod p) : Frame (M s t) p :=
  Classical.choose (exists_canonical_frame s t)

@[simp] theorem canonicalFrame_a (s t : ZMod p) : (canonicalFrame s t).a = a s t :=
  (Classical.choose_spec (exists_canonical_frame s t)).1

@[simp] theorem canonicalFrame_b (s t : ZMod p) : (canonicalFrame s t).b = b s t :=
  (Classical.choose_spec (exists_canonical_frame s t)).2.1

@[simp] theorem canonicalFrame_c (s t : ZMod p) : (canonicalFrame s t).c = c s t :=
  (Classical.choose_spec (exists_canonical_frame s t)).2.2.1

@[simp] theorem canonicalFrame_d (s t : ZMod p) : (canonicalFrame s t).d = d s t :=
  (Classical.choose_spec (exists_canonical_frame s t)).2.2.2.1

@[simp] theorem canonicalFrame_s (s t : ZMod p) : (canonicalFrame s t).s = s :=
  (Classical.choose_spec (exists_canonical_frame s t)).2.2.2.2.1

@[simp] theorem canonicalFrame_t (s t : ZMod p) : (canonicalFrame s t).t = t :=
  (Classical.choose_spec (exists_canonical_frame s t)).2.2.2.2.2

/-- Subtype-packaged nonemptiness form of the canonical frame theorem. -/
theorem canonicalFrame_nonempty (s t : ZMod p) :
    Nonempty { E : Frame (M s t) p //
      E.a = a s t ∧ E.b = b s t ∧ E.c = c s t ∧ E.d = d s t ∧ E.s = s ∧ E.t = t } :=
  ⟨⟨canonicalFrame s t, canonicalFrame_a s t, canonicalFrame_b s t, canonicalFrame_c s t,
    canonicalFrame_d s t, canonicalFrame_s s t, canonicalFrame_t s t⟩⟩

end Kourovka1599.A5.ChainCanonicalFrame
