import Kourovka.A5.SmallCenter
import Kourovka.A5.ChainModels
namespace Kourovka1599.A5.ChainRecognition
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [Fact (3 < p)]
abbrev SmallFrame := SmallCenter.Frame G p
noncomputable def toModelFrame (F : SmallFrame (G := G) (p := p)) :
    Kourovka.A5.ChainModels.Frame F.s F.t G := by
  have hc : F.c ∈ F.H := F.genH ▸
    (show F.c ∈ center G ⊔ zpowers F.c from (le_sup_right : zpowers F.c ≤ center G ⊔ zpowers F.c) (mem_zpowers F.c))
  have hd : F.d ∈ center G := F.genZ ▸ mem_zpowers F.d
  have hcD : F.c ∈ F.D := F.hd hc
  have hdD : F.d ∈ F.D := F.hd (F.zh hd)
  refine {
    A := F.a
    B := F.b
    C := F.c
    D := F.d
    ap := F.pa
    bp := F.pb
    cp := F.pc
    dp := F.pd
    bc := F.commuteD F.bD hcD
    bd := F.commuteD F.bD hdD
    cd := F.commuteD hcD hdD
    ab := ?_
    ac := ?_
    ad := ?_
    generate := ?_
    size := F.sizeG
  }
  · rw [F.cb,commutatorElement_def]
    have h := F.commuteD F.bD hcD
    rw [F.cb,commutatorElement_def] at h
    calc
      F.a * F.b * F.a⁻¹ = (F.a * F.b * F.a⁻¹ * F.b⁻¹) * F.b := by group
      _ = F.b * (F.a * F.b * F.a⁻¹ * F.b⁻¹) := h.symm
  · rw [F.dc,commutatorElement_def]
    have h := F.commuteD hcD hdD
    rw [F.dc,commutatorElement_def] at h
    calc
      F.a * F.c * F.a⁻¹ = (F.a * F.c * F.a⁻¹ * F.c⁻¹) * F.c := by group
      _ = F.c * (F.a * F.c * F.a⁻¹ * F.c⁻¹) := h.symm
  · rw [mem_center_iff.mp hd F.a, mul_inv_cancel_right]
  · intro K ha hb hc hd x
    have hz : center G ≤ K := by rw [← F.genZ]; exact zpowers_le.mpr hd
    have hh : F.H ≤ K := by rw [← F.genH]; exact sup_le hz (zpowers_le.mpr hc)
    have hD : F.D ≤ K := by rw [← F.genD]; exact sup_le hh (zpowers_le.mpr hb)
    have ht : (⊤ : Subgroup G) ≤ K := by rw [← F.gen]; exact sup_le hD (zpowers_le.mpr ha)
    exact ht (mem_top x)

noncomputable def recognizeFrame (F : SmallFrame (G := G) (p := p)) :
    Kourovka.A5.ChainModels.M F.s F.t ≃* G :=
  Kourovka.A5.ChainModels.recognize (toModelFrame F)

theorem smallCenter_is_model (g : Nat.card G = p^4) (z : Nat.card (center G) = p) :
    ∃ s t : ZMod p, Nonempty (Kourovka.A5.ChainModels.M s t ≃* G) := by
  obtain ⟨F⟩ := SmallCenter.frame_exists (Fact.out : 3 < p) g z
  exact ⟨F.s,F.t,⟨recognizeFrame F⟩⟩

#print axioms toModelFrame
#print axioms recognizeFrame
#print axioms smallCenter_is_model
end Kourovka1599.A5.ChainRecognition
