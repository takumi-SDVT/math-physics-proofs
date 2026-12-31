import Kourovka.Analytic.FiniteCRT

/-! Exact CRT split of the actual unit and congruence conditions:
r is a unit and r.val ≡ 1 modulo gcd(q,m_i). -/
namespace Kourovka.Analytic.FiniteFourier
open scoped BigOperators

variable {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def apAllowed (q : ℕ) [NeZero q] (moduli : ι → ℕ) :
    ι → Finset (ZMod q) := by
  classical
  exact fun i => Finset.univ.filter
    (fun r => IsUnit r ∧ Nat.ModEq (Nat.gcd q (moduli i)) r.val 1)

theorem mem_apAllowed {q : ℕ} [NeZero q] (moduli : ι → ℕ) (i : ι) (r : ZMod q) :
    r ∈ apAllowed q moduli i ↔ IsUnit r ∧ Nat.ModEq (Nat.gcd q (moduli i)) r.val 1 := by
  classical
  simp [apAllowed]

theorem val_fstCRT (h : m.Coprime n) (x : ZMod (m*n)) :
    (fstCRT h x).val = x.val % m := by
  calc
    _ = (fstCRT h (x.val : ZMod (m*n))).val := by rw [ZMod.natCast_zmod_val]
    _ = _ := by rw [map_natCast, ZMod.val_natCast]

theorem val_sndCRT (h : m.Coprime n) (x : ZMod (m*n)) :
    (sndCRT h x).val = x.val % n := by
  calc
    _ = (sndCRT h (x.val : ZMod (m*n))).val := by rw [ZMod.natCast_zmod_val]
    _ = _ := by rw [map_natCast, ZMod.val_natCast]

theorem isUnit_crt_iff (h : m.Coprime n) (x : ZMod (m*n)) :
    IsUnit x ↔ IsUnit (fstCRT h x) ∧ IsUnit (sndCRT h x) := by
  constructor
  · intro hx
    exact ⟨hx.map (fstCRT h), hx.map (sndCRT h)⟩
  · rintro ⟨hf,hs⟩
    let e := ZMod.chineseRemainder h
    have he : IsUnit (e x) := Prod.isUnit_iff.mpr ⟨hf,hs⟩
    have hh := he.map e.symm.toMonoidHom
    simpa [e] using hh

theorem ap_crt_iff (h : m.Coprime n) (k : ℕ) (x : ZMod (m*n)) :
    Nat.ModEq ((m*n).gcd k) x.val 1 ↔
      Nat.ModEq (m.gcd k) (fstCRT h x).val 1 ∧
      Nat.ModEq (n.gcd k) (sndCRT h x).val 1 := by
  rw [val_fstCRT, val_sndCRT]
  have hm : Nat.ModEq (m.gcd k) (x.val % m) x.val :=
    (Nat.mod_modEq x.val m).of_dvd (Nat.gcd_dvd_left m k)
  have hn : Nat.ModEq (n.gcd k) (x.val % n) x.val :=
    (Nat.mod_modEq x.val n).of_dvd (Nat.gcd_dvd_left n k)
  have hmiff : Nat.ModEq (m.gcd k) (x.val % m) 1 ↔ Nat.ModEq (m.gcd k) x.val 1 :=
    ⟨fun hh => hm.symm.trans hh, fun hh => hm.trans hh⟩
  have hniff : Nat.ModEq (n.gcd k) (x.val % n) 1 ↔ Nat.ModEq (n.gcd k) x.val 1 :=
    ⟨fun hh => hn.symm.trans hh, fun hh => hn.trans hh⟩
  rw [hmiff, hniff, Nat.gcd_comm (m*n) k, h.gcd_mul k]
  rw [Nat.gcd_comm m k, Nat.gcd_comm n k]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (h.gcd_both k k)).symm

theorem apAllowed_crt (h : m.Coprime n) (moduli : ι → ℕ) :
    apAllowed (m*n) moduli =
      joinedAllowed h (apAllowed m moduli) (apAllowed n moduli) := by
  classical
  funext i
  ext x
  rw [mem_apAllowed, mem_joinedAllowed, mem_apAllowed, mem_apAllowed,
    isUnit_crt_iff h x, ap_crt_iff h _ x]
  tauto

theorem ap_density_crt (h : m.Coprime n) (moduli : ι → ℕ)
    (c : ι → ZMod (m*n)) (N : ZMod (m*n)) :
    density (apAllowed (m*n) moduli) c N =
      density (apAllowed m moduli) (fun i => fstCRT h (c i)) (fstCRT h N) *
      density (apAllowed n moduli) (fun i => sndCRT h (c i)) (sndCRT h N) := by
  rw [apAllowed_crt h, density_crt]

#print axioms ap_crt_iff
#print axioms apAllowed_crt
#print axioms ap_density_crt
end Kourovka.Analytic.FiniteFourier
