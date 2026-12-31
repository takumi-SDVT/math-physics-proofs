import Kourovka.A5.CyclicCarry
import Mathlib.GroupTheory.Subgroup.Center

/-! Branch I. The inner carry adjoins y=b and the outer carry adjoins x=a.
The power and commutator tests use sets of actual values in the group. -/
namespace Kourovka.A5.CentralModels
open Multiplicative CyclicCarry
noncomputable section
variable {p : ℕ} [NeZero p] {Z : Type} [AddCommGroup Z]

structure Row (p : ℕ) (Z : Type) [AddCommGroup Z] where
  c : Z
  A : Z
  B : Z
  kill : p • c = 0
  detect : ∀ k : ℕ, k < p → k • c = 0 → k = 0

namespace Row
variable (r : Row p Z)
abbrev V := Ab p r.B
abbrev j := base p r.B
abbrev u := gen p r.B
def idx (x : r.V) := x.toMul.i.val

theorem j_inj : Function.Injective r.j := by
  intro x y h
  exact congrArg (fun v : r.V => v.toMul.v) h

theorem form (x : r.V) : x = r.j x.toMul.v + r.idx x • r.u :=
  congrArg Additive.ofMul (normal (trivialAction p r.B) x.toMul).symm

def delta : r.V →+ r.V where
  toFun x := r.j (r.idx x • r.c)
  map_zero' := by change r.j ((0:ℕ) • r.c) = 0; rw [zero_smul, map_zero]
  map_add' x y := by
    change r.j ((x.toMul.i + y.toMul.i).val • r.c) = _
    rw [Fin.val_add]
    have h (n : ℕ) : (n % p) • r.c = n • r.c := by
      calc
        _ = (n % p) • r.c + (n / p) • (p • r.c) := by rw [r.kill, smul_zero, add_zero]
        _ = _ := by rw [← mul_smul, Nat.mul_comm (n / p), ← add_nsmul, Nat.mod_add_div]
    rw [h, add_nsmul, map_add]
    rfl

@[simp] theorem delta_j (z : Z) : r.delta (r.j z) = 0 := by
  change r.j ((0:ℕ) • r.c) = 0
  rw [zero_smul, map_zero]

@[simp] theorem delta_delta (x : r.V) : r.delta (r.delta x) = 0 :=
  r.delta_j _

theorem delta_u (hp : 1 < p) : r.delta r.u = r.j r.c := by
  change r.j ((1 % p) • r.c) = _
  rw [Nat.mod_eq_of_lt hp, one_smul]

def shear : AddAut r.V where
  toFun x := x + r.delta x
  invFun x := x - r.delta x
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by rw [map_add]; abel

theorem iter (n : ℕ) (x : r.V) : (n • r.shear) x = x + n • r.delta x := by
  induction n with
  | zero => rw [zero_smul, zero_smul, add_zero]; rfl
  | succ n ih =>
    rw [succ_nsmul']
    change (n • r.shear) x + r.delta ((n • r.shear) x) = _
    rw [ih, map_add, map_nsmul, delta_delta, smul_zero, add_zero, succ_nsmul, add_assoc]

theorem period : p • r.shear = 0 := by
  apply DFunLike.ext
  intro x
  rw [iter]
  change x + p • r.j (r.idx x • r.c) = x
  rw [← map_nsmul, smul_comm, r.kill, smul_zero, map_zero, add_zero]

def outer : Datum r.V p :=
  ⟨r.shear, r.j r.A, r.period, by
    change r.j r.A + r.delta (r.j r.A) = _
    rw [delta_j, add_zero]⟩

abbrev G := E r.outer
abbrev f := inB r.outer
def emb : Multiplicative Z →* r.G := r.f.comp r.j.toMultiplicative
abbrev z (t : Z) := r.emb (ofAdd t)
abbrev x := a r.outer
abbrev y := r.f (ofAdd r.u)

theorem z_inj : Function.Injective r.z := by
  intro s t h
  exact r.j_inj (congrArg (fun g : r.G => g.v) h)

theorem size (hz : Nat.card Z = p^2) : Nat.card r.G = p^4 := by
  rw [card]
  change p * Nat.card (E (trivialAction p r.B)) = _
  rw [card, hz, pow_succ p 3, pow_succ p 2, Nat.mul_comm (p^2), Nat.mul_comm (p * p^2)]

theorem xp : r.x ^ p = r.z r.A := a_pow_n r.outer
theorem yp : r.y ^ p = r.z r.B := by
  unfold y
  rw [← map_pow, ← ofAdd_nsmul, gen_nsmul]
  rfl

theorem commute_base (g : r.G) (v : r.V) :
    g * r.f (ofAdd v) = r.f (ofAdd v) * g ↔ g.i.val • r.delta v = 0 := by
  rw [base_mul]
  have hv : (g * r.f (ofAdd v)).v = g.v + (v + g.i.val • r.delta v) := by
    change g.v + (g.i.val • r.shear) v + ((g.i.val+0)/p) • r.outer.h = _
    rw [iter, add_zero, Nat.div_eq_of_lt g.i.isLt, zero_smul, add_zero]
  constructor
  · intro h
    have e := hv.symm.trans (congrArg E.v h)
    change g.v + (v + g.i.val • r.delta v) = v + g.v at e
    rw [← add_assoc, add_comm g.v v] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  · intro h
    apply E.ext
    · rw [hv, h, add_zero, add_comm]
    · exact add_zero g.i

theorem central (t : Z) : r.z t ∈ Subgroup.center r.G := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply (r.commute_base g (r.j t)).mpr
  rw [delta_j, smul_zero]

theorem center (hp : 1 < p) : Subgroup.center r.G = r.emb.range := by
  ext g
  constructor
  · intro hg
    have h := Subgroup.mem_center_iff.mp hg
    have e := (r.commute_base g r.u).mp (h r.y).symm
    rw [delta_u _ hp, ← map_nsmul] at e
    have hi := r.detect _ g.i.isLt (r.j_inj (e.trans (map_zero _).symm))
    have eg : g = r.f (ofAdd g.v) := E.ext rfl (Fin.ext hi)
    have hx := h r.x
    rw [eg] at hx
    have d := (r.commute_base r.x g.v).mp hx
    have ix : r.x.i.val = 1 := Nat.mod_eq_of_lt hp
    rw [ix, one_smul] at d
    have hj := r.detect (r.idx g.v) g.v.toMul.i.isLt
      (r.j_inj (d.trans (map_zero r.j).symm))
    have hform := r.form g.v
    rw [hj, zero_smul, add_zero] at hform
    refine ⟨ofAdd g.v.toMul.v, ?_⟩
    exact (congrArg (fun w : r.V => r.f (ofAdd w)) hform.symm).trans eg.symm
  · rintro ⟨t,rfl⟩
    exact r.central t.toAdd

theorem comm (hp : 1 < p) : r.x * r.y * r.x⁻¹ * r.y⁻¹ = r.z r.c := by
  rw [mul_inv_eq_iff_eq_mul, conj_a]
  change r.f (ofAdd (r.u + r.delta r.u)) = r.f (ofAdd (r.j r.c)) * r.f (ofAdd r.u)
  rw [delta_u _ hp, add_comm, ofAdd_add, map_mul]

theorem nonabelian (hp : 1 < p) : r.x * r.y ≠ r.y * r.x := by
  intro h
  have e := (r.commute_base r.x r.u).mp h
  have ix : r.x.i.val = 1 := Nat.mod_eq_of_lt hp
  rw [ix, delta_u _ hp, ← map_nsmul] at e
  exact Nat.one_ne_zero (r.detect 1 hp (r.j_inj (e.trans (map_zero _).symm)))

theorem words (g : r.G) : ∃ t : Z, ∃ i k : Fin p,
    r.z t * r.y ^ i.val * r.x ^ k.val = g := by
  refine ⟨g.v.toMul.v,g.v.toMul.i,g.i,?_⟩
  change r.f (ofAdd (r.j _)) * r.f (ofAdd r.u) ^ _ * _ = _
  rw [← map_pow, ← map_mul, ← ofAdd_nsmul, ← ofAdd_add]
  exact (congrArg (fun w : r.V => r.f (ofAdd w) * r.x ^ g.i.val)
    (r.form g.v).symm).trans (normal r.outer g)

end Row

inductive I where
  | C0 | C1 | E0 | EL | ET | E2
  deriving DecidableEq

abbrev Plane (p : ℕ) := ZMod p × ZMod p
def cyclic (p : ℕ) [NeZero p] (s : ZMod (p^2)) : Row p (ZMod (p^2)) where
  c := p
  A := s
  B := 0
  kill := by rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq]
  detect k hk e := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq] at e
    exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_right (NeZero.pos p) e) hk

def elementary (p : ℕ) (s t : Plane p) : Row p (Plane p) where
  c := (1,0)
  A := s
  B := t
  kill := by ext <;> simp [nsmul_eq_mul]
  detect k hk e := by
    have h : k • (1 : ZMod p) = 0 := congrArg Prod.fst e
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
    exact Nat.eq_zero_of_dvd_of_lt h hk

structure Family (p : ℕ) where
  carrier : Type
  [group : AddCommGroup carrier]
  [fin : Finite carrier]
  row : Row p carrier
  count : Nat.card carrier = p^2

attribute [instance] Family.group Family.fin
def C (p : ℕ) [NeZero p] (s : ZMod (p^2)) : Family p :=
  ⟨_,cyclic p s,Nat.card_zmod _⟩
def Elem (p : ℕ) [NeZero p] (s t : Plane p) : Family p :=
  ⟨_,elementary p s t,by
    rw [Nat.card_prod,Nat.card_zmod,sq]⟩

def family (p : ℕ) [NeZero p] : I → Family p
  | .C0 => C p 0
  | .C1 => C p 1
  | .E0 => Elem p 0 0
  | .EL => Elem p (1,0) 0
  | .ET => Elem p (0,1) 0
  | .E2 => Elem p (0,1) (1,0)

abbrev IModel (p : ℕ) [NeZero p] (i : I) := (family p i).row.G

namespace Row
variable (r : Row p Z)
theorem center_size (hp : 1 < p) (hz : Nat.card Z = p^2) :
    Nat.card (Subgroup.center r.G) = p^2 := by
  rw [r.center hp]
  change Nat.card (Set.range r.z) = _
  rw [Nat.card_range_of_injective r.z_inj, hz]

theorem shift (k : ℕ) (v : r.V) :
    r.x^k * r.f (ofAdd v) = r.f (ofAdd (v + k • r.delta v)) * r.x^k := by
  have h := move r.outer r.f r.x (conj_a r.outer) k v
  exact h.trans (by change r.f (ofAdd ((k • r.shear) v)) * _ = _; rw [iter])

theorem prod (v w : r.V) (i k : ℕ) :
    r.f (ofAdd v) * r.x^i * (r.f (ofAdd w) * r.x^k) =
    r.f (ofAdd (v + (w + i • r.delta w))) * r.x^(i+k) := by
  rw [← mul_assoc, mul_assoc (r.f _), shift, ← mul_assoc, mul_assoc _ (r.x^i),
    ← pow_add, ofAdd_add v, map_mul]

theorem power (v : r.V) (k n : ℕ) :
    (r.f (ofAdd v) * r.x^k)^n =
    r.f (ofAdd (n • v + (n.choose 2 * k) • r.delta v)) * r.x^(n*k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, prod, Nat.succ_mul, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.add_mul, succ_nsmul, add_nsmul (r.delta v)]
    congr 3; abel

theorem ppower (odd : Odd p) (v : r.V) (k : ℕ) :
    (r.f (ofAdd v) * r.x^k)^p =
    r.z (p • v.toMul.v + r.idx v • r.B + k • r.A) := by
  have h : p ∣ p.choose 2 := by
    obtain ⟨m,hm⟩ := odd
    rw [Nat.choose_two_right, show p - 1 = 2*m by omega, ← Nat.mul_assoc,
      Nat.mul_comm p 2, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have hd : p • r.delta v = 0 := by
    change p • r.j (r.idx v • r.c) = 0
    rw [← map_nsmul, smul_comm, r.kill, smul_zero, map_zero]
  have he : (p.choose 2 * k) • r.delta v = 0 := by
    obtain ⟨m,hm⟩ := dvd_mul_of_dvd_left h k
    rw [hm, Nat.mul_comm, mul_smul, hd, smul_zero]
  have hv : p • v = r.j (p • v.toMul.v + r.idx v • r.B) := by
    calc
      _ = p • (r.j v.toMul.v + r.idx v • r.u) := congrArg (p • ·) (r.form v)
      _ = _ := by rw [smul_add, smul_comm p (r.idx v), gen_nsmul, map_add,
        map_nsmul, map_nsmul]
  rw [power, he, add_zero, hv, pow_mul, xp]
  change r.emb (ofAdd _) * r.emb (ofAdd r.A)^k = r.emb (ofAdd _)
  rw [ofAdd_add (_ + _), ofAdd_nsmul k, map_mul, map_pow]
  rfl

theorem comm_formula (v w : r.V) (i k : ℕ) :
    let g := r.f (ofAdd v) * r.x^i
    let h := r.f (ofAdd w) * r.x^k
    g*h*g⁻¹*h⁻¹ = r.z ((i*r.idx w) • r.c - (k*r.idx v) • r.c) := by
  dsimp only
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc (r.z _), prod, prod,
      Nat.add_comm k i]
  change _ = r.f (ofAdd (r.j _)) * (_ * _)
  rw [← mul_assoc, ← map_mul, ← ofAdd_add, toAdd_ofAdd, map_sub r.j, mul_smul, mul_smul, map_nsmul r.j i,
    map_nsmul r.j k]
  change _ = r.f (ofAdd ((i • r.delta w - k • r.delta v) + _)) * _
  congr 3; abel
end Row

def powers (p : ℕ) (H : Type) [Group H] := Set.range (fun g : H => g^p)
def line (H : Type) [Group H] : Set H := {w | ∃ g h : H, g*h*g⁻¹*h⁻¹ = w}
def QZero (p : ℕ) (H : Type) [Group H] :=
  ∀ g : H, ∃ h : H, h ∈ Subgroup.center H ∧ h^p = g^p

namespace Row
variable (r : Row p Z)
theorem power_mem (odd : Odd p) (g : r.G) :
    ∃ t : Z, ∃ i k : ℕ, g^p = r.z (p • t + i • r.B + k • r.A) := by
  refine ⟨g.v.toMul.v,r.idx g.v,g.i.val,?_⟩
  exact (congrArg (· ^ p) (normal r.outer g).symm).trans (r.ppower odd _ _)

theorem zpow (t : Z) (n : ℕ) : (r.z t)^n = r.z (n • t) := by
  unfold z
  rw [ofAdd_nsmul, map_pow]


theorem mem_pow (odd : Odd p) (i : Fin p) (k : ℕ) :
    r.z (i.val • r.B + k • r.A) ∈ powers p r.G := by
  let v : r.V := Additive.ofMul (⟨0,i⟩ : E (trivialAction p r.B))
  refine ⟨r.f (ofAdd v) * r.x^k, (r.ppower odd v k).trans ?_⟩
  change r.z (p • (0 : Z) + i.val • r.B + k • r.A) = _
  rw [smul_zero, zero_add]

theorem line_mem (g h : r.G) : ∃ m n : ℕ, g*h*g⁻¹*h⁻¹ = r.z (m • r.c - n • r.c) := by
  refine ⟨g.i.val*r.idx h.v,h.i.val*r.idx g.v,?_⟩
  simpa only [normal] using r.comm_formula g.v h.v g.i.val h.i.val

/-- A normalized target is given by a faithful central map and element equations. -/
theorem recognizeTuple [Finite Z] (hp : 1 < p) (hz : Nat.card Z = p^2)
    {H : Type*} [Group H] (F : Multiplicative Z →* H) (a' b' : H)
    (hc : ∀ t, F t ∈ Subgroup.center H)
    (ha : a'^p = F (ofAdd r.A)) (hb : b'^p = F (ofAdd r.B))
    (hab : a' * b' * a'⁻¹ * b'⁻¹ = F (ofAdd r.c))
    (faithful : Function.Injective F)
    (sizeH : Nat.card H = p^4) :
    ∃ e : r.G ≃* H, (∀ t, e (r.z t) = F (ofAdd t)) ∧ e r.x = a' ∧ e r.y = b' := by
  obtain ⟨l,⟨lb,lu⟩,_⟩ := universal (trivialAction p r.B) F b' (by
    intro t
    rw [Subgroup.mem_center_iff.mp (hc _) b', mul_assoc, mul_inv_cancel, mul_one]
    rfl) hb
  let L : Multiplicative r.V →* H := l
  have lj (t : Z) : L (ofAdd (r.j t)) = F (ofAdd t) := lb _
  have ly : L (ofAdd r.u) = b' := lu
  have act : ∀ v : r.V, a' * L (ofAdd v) * a'⁻¹ = L (ofAdd (r.outer.T v)) := by
    intro v
    let C := MulAut.conj a'
    change C (L (ofAdd v)) = L (ofAdd (r.shear v))
    have cj (t : Z) : C (F (ofAdd t)) = F (ofAdd t) := by
      change a' * _ * a'⁻¹ = _
      rw [Subgroup.mem_center_iff.mp (hc _) a', mul_assoc, mul_inv_cancel, mul_one]
    have sj (t : Z) : r.shear (r.j t) = r.j t := by
      change r.j t + r.delta (r.j t) = _
      rw [delta_j, add_zero]
    have su : r.shear r.u = r.j r.c + r.u := by
      change r.u + r.delta r.u = _
      rw [delta_u _ hp, add_comm]
    have cb : C b' = F (ofAdd r.c) * b' := mul_inv_eq_iff_eq_mul.mp hab
    rw [r.form v, map_add r.shear, map_nsmul r.shear, sj, su]
    simp only [ofAdd_add, ofAdd_nsmul, map_mul, map_pow, lj, ly, cj, cb]
  have powA : a'^p = L (ofAdd r.outer.h) := ha.trans (lj _).symm
  let ev := lift r.outer L a' act powA
  have ez (t : Z) : ev (r.z t) = F (ofAdd t) :=
    (lift_base r.outer L a' act powA (ofAdd (r.j t))).trans (lj t)
  have reflect (t : Z) (e : ev (r.z t) = 1) : r.z t = 1 := by
    have h := faithful ((ez t).symm.trans (e.trans (map_one F).symm))
    exact (congrArg r.emb h).trans (map_one r.emb)
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_one ev).mpr
    intro g hg
    have cent : g ∈ Subgroup.center r.G := by
      apply Subgroup.mem_center_iff.mpr
      intro w
      obtain ⟨m,n,e⟩ := r.line_mem w g
      have he : w*g*w⁻¹*g⁻¹ = 1 := by
        rw [e]
        apply reflect
        rw [← e, map_mul, map_mul, map_mul, map_inv, map_inv, hg]
        simp
      exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)
    rw [r.center hp] at cent
    obtain ⟨t,rfl⟩ := cent
    exact reflect t.toAdd hg
  let : Finite H := Nat.finite_of_card_ne_zero (by rw [sizeH]; exact pow_ne_zero _ (NeZero.ne p))
  have surj := ((Nat.bijective_iff_injective_and_card ev).mpr
    ⟨inj,(r.size hz).trans sizeH.symm⟩).2
  have cv : ∀ g : H, ∃ v : r.V, ∃ k : Fin p, L (ofAdd v) * a'^k.val = g := by
    intro g
    obtain ⟨w,e⟩ := surj g
    exact ⟨w.v,w.i,e⟩
  have sz : Nat.card H = p * Nat.card r.V :=
    sizeH.trans ((r.size hz).symm.trans (card r.outer))
  let : Finite r.V := inferInstanceAs (Finite (E (trivialAction p r.B)))
  refine ⟨recognize r.outer L a' act powA cv sz, ?_, lift_a r.outer L a' act powA, ?_⟩
  · intro t
    exact (lift_base r.outer L a' act powA (ofAdd (r.j t))).trans (lj t)
  · exact (lift_base r.outer L a' act powA (ofAdd r.u)).trans ly

theorem mem_line (hp : 1 < p) (k : ℕ) : r.z (k • r.c) ∈ line r.G := by
  refine ⟨r.x^k, r.y, ?_⟩
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, shift, delta_u _ hp,
      ← map_nsmul, add_comm r.u, ofAdd_add, map_mul, mul_assoc]
  exact (mul_assoc _ _ _).symm

theorem central_powers (hp : 1 < p) :
    QZero p r.G ↔ ∀ g : r.G, ∃ t : Z, r.z (p • t) = g^p := by
  constructor
  · intro h g
    obtain ⟨w,hw,e⟩ := h g
    rw [r.center hp] at hw
    obtain ⟨t,rfl⟩ := hw
    exact ⟨t.toAdd,(r.zpow _ _).symm.trans e⟩
  · intro h g
    obtain ⟨t,e⟩ := h g
    exact ⟨r.z t,r.central t,(r.zpow _ _).trans e⟩
end Row

theorem C0_test (hp : 1 < p) (odd : Odd p) : QZero p (IModel p .C0) := by
  let r := cyclic p 0
  apply (r.central_powers hp).mpr
  intro g
  obtain ⟨t,i,k,h⟩ := r.power_mem odd g
  refine ⟨t, Eq.trans ?_ h.symm⟩
  change r.z (p • t) = r.z (p • t + i • (0 : ZMod (p^2)) + k • 0)
  rw [smul_zero, smul_zero, add_zero, add_zero]

theorem C1_test (hp : 1 < p) : ¬ QZero p (IModel p .C1) := by
  let r := cyclic p 1
  intro h
  obtain ⟨t,e⟩ := (r.central_powers hp).mp h r.x
  have he : p • t = 1 := r.z_inj (e.trans r.xp)
  have h0 : p • (1 : ZMod (p^2)) = 0 := by
    calc
      _ = p • (p • t) := congrArg (p • ·) he.symm
      _ = _ := by rw [← mul_smul, ← sq, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff, sq] at h0
  exact (Nat.not_le_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left hp (NeZero.pos p) :
    p < p*p)) (Nat.le_of_dvd (NeZero.pos p) h0)

omit [NeZero p] in
theorem plane_kill (v : Plane p) : p • v = 0 := by
  ext <;> simp [nsmul_eq_mul]

theorem elementary_line (hp : 1 < p) (s t : Plane p) :
    line (elementary p s t).G =
    Set.range (fun a : ZMod p => (elementary p s t).z (a,0)) := by
  let r := elementary p s t
  ext w
  constructor
  · rintro ⟨g,h,rfl⟩
    obtain ⟨m,n,e⟩ := r.line_mem g h
    refine ⟨(m : ZMod p) - n, Eq.trans ?_ e.symm⟩
    apply r.z_inj.eq_iff.mpr
    change (_,_) = m • ((1,0) : Plane p) - n • (1,0)
    ext <;> simp [nsmul_eq_mul]
  · rintro ⟨a,rfl⟩
    have e : a.val • r.c = (a,0) := by
      change a.val • ((1,0) : Plane p) = _
      ext <;> simp [nsmul_eq_mul]
    have h := r.mem_line hp a.val
    rw [e] at h
    exact h

theorem axis (odd : Odd p) (s : Plane p) (d : ZMod p → Plane p)
    (hd : ∀ k : ℕ, k • s = d k) :
    powers p (elementary p s 0).G =
    Set.range (fun a : ZMod p => (elementary p s 0).z (d a)) := by
  let r := elementary p s 0
  ext w
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨t,i,k,h⟩ := r.power_mem odd g
    refine ⟨k, Eq.trans ?_ h.symm⟩
    change r.z (d k) = r.z (p • t + i • (0 : Plane p) + k • s)
    rw [plane_kill, smul_zero, zero_add, zero_add, hd]
  · rintro ⟨a,rfl⟩
    have h := r.mem_pow odd 0 a.val
    change r.z ((0:ℕ) • r.B + a.val • s) ∈ _ at h
    rw [zero_smul, zero_add, hd, ZMod.natCast_zmod_val] at h
    exact h

theorem E0_test (odd : Odd p) : Nat.card (powers p (IModel p .E0)) = 1 := by
  change Nat.card (powers p (elementary p 0 0).G) = 1
  rw [axis odd 0 (fun _ => 0) (fun _ => smul_zero _), Set.range_const]
  simp

theorem EL_test (hp : 1 < p) (odd : Odd p) :
    Nat.card (powers p (IModel p .EL)) = p ∧
    powers p (IModel p .EL) = line (IModel p .EL) := by
  have e := axis odd (1,0) (fun a => (a,0)) (by intro k; ext <;> simp [nsmul_eq_mul])
  change Nat.card (powers p (elementary p (1,0) 0).G) = p ∧ powers p (elementary p (1,0) 0).G = line (elementary p (1,0) 0).G
  rw [e, elementary_line hp]
  refine ⟨(Nat.card_range_of_injective ?_).trans (Nat.card_zmod p),rfl⟩
  exact fun _ _ h => congrArg Prod.fst ((elementary p (1,0) 0).z_inj h)

theorem ET_test (hp : 1 < p) (odd : Odd p) :
    Nat.card (powers p (IModel p .ET)) = p ∧
    powers p (IModel p .ET) ≠ line (IModel p .ET) := by
  have e := axis odd (0,1) (fun a => (0,a)) (by intro k; ext <;> simp [nsmul_eq_mul])
  change Nat.card (powers p (elementary p (0,1) 0).G) = p ∧ powers p (elementary p (0,1) 0).G ≠ line (elementary p (0,1) 0).G
  rw [e, elementary_line hp]
  let r := elementary p (0,1) 0
  constructor
  · refine (Nat.card_range_of_injective ?_).trans (Nat.card_zmod p)
    exact fun _ _ h => congrArg Prod.snd (r.z_inj h)
  · intro h
    have hw : r.z (0,1) ∈ Set.range (fun a : ZMod p => r.z (0,a)) := ⟨1,rfl⟩
    change Set.range (fun a : ZMod p => r.z (0,a)) = Set.range (fun a : ZMod p => r.z (a,0)) at h
    rw [h] at hw
    obtain ⟨a,ha⟩ := hw
    have he : (0 : ZMod p) = 1 := congrArg Prod.snd (r.z_inj ha)
    have h1 : ((1:ℕ) : ZMod p) = 0 := by rw [Nat.cast_one, he]
    exact Nat.one_ne_zero (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h1) hp)

theorem E2_test (odd : Odd p) : Nat.card (powers p (IModel p .E2)) = p^2 := by
  let r := elementary p (0,1) (1,0)
  have e : powers p r.G = Set.range r.z := by
    ext w
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨t,i,k,h⟩ := r.power_mem odd g
      exact ⟨_,h.symm⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      have he : a.val • r.B + b.val • r.A = (a,b) := by
        change a.val • ((1,0) : Plane p) + b.val • ((0,1) : Plane p) = _
        ext <;> simp [nsmul_eq_mul]
      rw [← he]
      exact r.mem_pow odd ⟨a.val,a.val_lt⟩ b.val
  change Nat.card (powers p r.G) = _
  rw [e, Nat.card_range_of_injective r.z_inj, Nat.card_prod, Nat.card_zmod, sq]

def CenterKilled (p : ℕ) (H : Type) [Group H] :=
  ∀ w : H, w ∈ Subgroup.center H → w^p = 1

theorem center_elementary (hp : 1 < p) (s t : Plane p) :
    CenterKilled p (elementary p s t).G := by
  let r := elementary p s t
  intro w hw
  rw [Row.center _ hp] at hw
  obtain ⟨v,rfl⟩ := hw
  change r.z v.toAdd ^ p = 1
  rw [r.zpow, plane_kill]
  exact map_one r.emb

theorem center_cyclic (hp : 1 < p) (s : ZMod (p^2)) :
    ¬ CenterKilled p (cyclic p s).G := by
  let r := cyclic p s
  intro h
  have e := h (r.z 1) (r.central 1)
  rw [r.zpow] at e
  have he := r.z_inj (e.trans (show r.z 0 = 1 from map_one r.emb).symm)
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff, sq] at he
  exact (Nat.not_le_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left hp (NeZero.pos p) :
    p < p*p)) (Nat.le_of_dvd (NeZero.pos p) he)

def TestI (p : ℕ) (i : I) (H : Type) [Group H] : Prop :=
  (∃ a b : H, a*b ≠ b*a) ∧ Nat.card (Subgroup.center H) = p^2 ∧
  match i with
  | .C0 => ¬ CenterKilled p H ∧ QZero p H
  | .C1 => ¬ CenterKilled p H ∧ ¬ QZero p H
  | .E0 => CenterKilled p H ∧ Nat.card (powers p H) = 1
  | .EL => CenterKilled p H ∧ Nat.card (powers p H) = p ∧ powers p H = line H
  | .ET => CenterKilled p H ∧ Nat.card (powers p H) = p ∧ powers p H ≠ line H
  | .E2 => CenterKilled p H ∧ Nat.card (powers p H) = p^2

theorem model (prime : Nat.Prime p) (gt : 3 < p) (i : I) :
    Nat.card (IModel p i) = p^4 ∧ TestI p i (IModel p i) := by
  have hp := prime.one_lt
  have odd := prime.odd_of_ne_two (by omega)
  let r := (family p i).row
  refine ⟨r.size (family p i).count, ⟨r.x,r.y,r.nonabelian hp⟩,
    r.center_size hp (family p i).count, ?_⟩
  cases i with
  | C0 => exact ⟨center_cyclic hp 0,C0_test hp odd⟩
  | C1 => exact ⟨center_cyclic hp 1,C1_test hp⟩
  | E0 => exact ⟨center_elementary hp 0 0,E0_test odd⟩
  | EL => exact ⟨center_elementary hp (1,0) 0,EL_test hp odd⟩
  | ET => exact ⟨center_elementary hp (0,1) 0,ET_test hp odd⟩
  | E2 => exact ⟨center_elementary hp (0,1) (1,0),E2_test odd⟩

end
end Kourovka.A5.CentralModels
