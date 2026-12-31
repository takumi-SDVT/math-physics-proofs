import Kourovka.A5.CyclicCarry
import Kourovka.A5.ChainNorm

/-! Branch II models. The inner carry stores t in the second plane coordinate.
The outer carry stores s in that same line. Normal words use c,d,b,a order.
The independent Frame interface is used only for recognition. -/

noncomputable section
namespace Kourovka.A5.ChainModels
open CyclicCarry Multiplicative
variable {p : ℕ} [Fact p.Prime]
abbrev H (p : ℕ) := ZMod p × ZMod p
abbrev D (t : ZMod p) := Ab p ((0,t) : H p)
variable (s t : ZMod p)
def j := base p ((0,t) : H p)
def B : D t := gen p ((0,t) : H p)
def C := j t (1,0)
def L (z : ZMod p) := j t (0,z)

theorem j_inj : Function.Injective (j t) := by
  intro x y h
  exact congrArg (fun z : D t => z.toMul.v) h

theorem scale (x y : ZMod p) (k : ℕ) :
    k • j t (x,y) = j t (k*x,k*y) := by
  rw [← map_nsmul]
  simp [nsmul_eq_mul]

theorem pb : p • B t = L t t := gen_nsmul _
theorem pc : p • C t = 0 := by
  unfold C
  rw [scale]
  simp only [ZMod.natCast_self, zero_mul]
  exact map_zero (j t)

def shift : H p →+ D t :=
  (j t).comp ((0 : H p →+ ZMod p).prod (AddMonoidHom.fst _ _))

theorem carry_ok : p • C t = shift t (0,t) := by
  rw [pc]
  exact (map_zero (j t)).symm

/-- The compatibility proof is essential even though the digit formula ignores t. -/
def N : AddMonoid.End (D t) := addLift (0,t) (shift t) (C t) (carry_ok t)

theorem formula (x : D t) :
    N t x = j t (x.toMul.i.val, x.toMul.v.1) := by
  change j t (0,x.toMul.v.1) + x.toMul.i.val • j t (1,0) = _
  rw [scale, ← map_add]
  simp

theorem onH (x y : ZMod p) : N t (j t (x,y)) = L t x := by
  rw [formula]
  change j t (↑(0:ℕ), x) = _
  rw [Nat.cast_zero]
  rfl

theorem nb : N t (B t) = C t := by
  rw [formula]
  unfold B gen
  rw [a_eq _ (Fact.out : p.Prime).one_lt]
  change j t (↑(1:ℕ),0) = _
  rw [Nat.cast_one]
  rfl

theorem nc : N t (C t) = L t 1 := onH t 1 0
theorem nd (z : ZMod p) : N t (L t z) = 0 :=
  (onH t 0 z).trans (map_zero (j t))

theorem cube : N t ^ 3 = 0 := by
  apply DFunLike.ext
  intro x
  change N t (N t (N t x)) = 0
  rw [formula t x, onH, nd]

theorem torsion : p • N t = 0 := by
  apply DFunLike.ext
  intro x
  change p • N t x = 0
  rw [formula, scale, ZMod.natCast_self, zero_mul, zero_mul]
  exact map_zero (j t)

theorem digit_zero (i : Fin p) (e : (i.val : ZMod p) = 0) : i = 0 := by
  apply Fin.ext
  exact (ZMod.val_natCast_of_lt i.isLt).symm.trans (by rw [e]; exact ZMod.val_zero)

theorem kernel (x : D t) : N t x = 0 ↔ ∃ z, x = L t z := by
  constructor
  · intro h
    rw [formula, ← map_zero (j t)] at h
    have e := j_inj t h
    refine ⟨x.toMul.v.2, ?_⟩
    change x.toMul = (L t x.toMul.v.2).toMul
    exact E.ext (Prod.ext (congrArg Prod.snd e) rfl) (digit_zero _ (congrArg Prod.fst e))
  · rintro ⟨z,rfl⟩
    exact nd t z

def T : AddAut (D t) where
  toFun x := x + N t x
  invFun x := x - N t x + N t (N t x)
  map_add' x y := by rw [map_add]; abel
  left_inv x := by
    have h : N t (N t (N t x)) = 0 := DFunLike.congr_fun (cube t) x
    simp only [map_add,h]
    abel
  right_inv x := by
    have h : N t (N t (N t x)) = 0 := DFunLike.congr_fun (cube t) x
    simp only [map_add,map_sub,h]
    abel

theorem iterate (i : ℕ) (x : D t) :
    (i • T t) x = (ChainNorm.T (N t) ^ i) x := by
  induction i with
  | zero => rw [zero_smul,pow_zero]; rfl
  | succ i ih =>
    rw [succ_nsmul', AddAut.add_apply, ih, pow_succ']
    rfl

variable [Fact (3 < p)]
theorem period : p • T t = 0 := by
  apply DFunLike.ext
  intro x
  rw [iterate, ChainNorm.pow_prime_eq_one _ (cube t) Fact.out Fact.out (torsion t)]
  rfl

def datum (s t : ZMod p) : Datum (D t) p :=
  ⟨T t, L t s, period t, by change L t s + N t (L t s) = _; rw [nd, add_zero]⟩
abbrev M (s t : ZMod p) := E (datum s t)

omit [Fact p.Prime] [Fact (3 < p)] in
theorem sizeD : Nat.card (D t) = p * (p * p) := by
  change Nat.card (E (trivialAction p ((0,t) : H p))) = _
  rw [card, Nat.card_prod, Nat.card_zmod]

theorem size (s t : ZMod p) : Nat.card (M s t) = p ^ 4 := by
  rw [card, sizeD]
  simp [pow_succ, mul_assoc]

variable {t s}
def incl (s t : ZMod p) (x : D t) := inB (datum s t) (ofAdd x)
def a (s t : ZMod p) := CyclicCarry.a (datum s t)
def b (s t : ZMod p) := incl s t (B t)
def c (s t : ZMod p) := incl s t (C t)
def d (s t : ZMod p) := incl s t (L t 1)

section
variable (s t)
theorem inj : Function.Injective (incl s t) :=
  fun _ _ e => congrArg E.v e

theorem plus (x y : D t) : incl s t (x+y) = incl s t x * incl s t y :=
  map_mul (inB (datum s t)) (ofAdd x) (ofAdd y)

theorem power (x : D t) (k : ℕ) : incl s t x ^ k = incl s t (k • x) :=
  (map_pow (inB (datum s t)) (ofAdd x) k).symm

theorem commute (x y : D t) : Commute (incl s t x) (incl s t y) := by
  unfold Commute SemiconjBy
  rw [← plus, ← plus, add_comm]

theorem dpow (k : ℕ) : d s t ^ k = incl s t (L t k) := by
  unfold d L
  rw [power, scale, mul_zero, mul_one]

theorem ap : a s t ^ p = d s t ^ s.val := by
  rw [dpow, ZMod.natCast_zmod_val]
  exact a_pow_n (datum s t)

theorem bp : b s t ^ p = d s t ^ t.val := by
  unfold b
  rw [power, pb, dpow, ZMod.natCast_zmod_val]

theorem cp : c s t ^ p = 1 := by
  unfold c
  rw [power,pc]
  exact map_one (inB (datum s t))

theorem dp : d s t ^ p = 1 := by
  rw [dpow,ZMod.natCast_self,show L t 0 = 0 from map_zero (j t)]
  exact map_one (inB (datum s t))

theorem action (x : D t) :
    a s t * incl s t x * (a s t)⁻¹ = incl s t (x + N t x) :=
  conj_a (datum s t) x

theorem ab : a s t * b s t * (a s t)⁻¹ = b s t * c s t := by
  unfold b c
  rw [action, nb, plus]

theorem ac : a s t * c s t * (a s t)⁻¹ = c s t * d s t := by
  unfold c d
  rw [action, nc, plus]

theorem ad : a s t * d s t * (a s t)⁻¹ = d s t := by
  unfold d
  rw [action, nd, add_zero]

theorem line_inj : Function.Injective (fun z => incl s t (L t z)) :=
  fun _ _ e => congrArg Prod.snd (j_inj t (inj s t e))

theorem d_ne : d s t ≠ 1 := by
  intro h
  apply one_ne_zero (α := ZMod p)
  apply line_inj s t
  change d s t = incl s t (L t 0)
  rw [h,show L t 0 = 0 from map_zero (j t)]
  exact (map_one (inB (datum s t))).symm

theorem nonabelian : ¬ Commute (a s t) (c s t) := by
  intro h
  have e := ac s t
  rw [h.eq, mul_inv_cancel_right] at e
  exact d_ne s t (mul_left_cancel (e.symm.trans (mul_one _).symm))

omit [Fact (3 < p)] in
theorem translate (i : ℕ) : (i • T t) (C t) = C t + L t i := by
  rw [iterate, ChainNorm.pow_eq _ (cube t)]
  change C t + i • N t (C t) + i.choose 2 • N t (N t (C t)) = _
  rw [nc,nd,smul_zero,add_zero]
  unfold L
  rw [scale,mul_zero,mul_one]

theorem outside (x : M s t) (h : Commute x (c s t)) : x.i = 0 := by
  have e := congrArg E.v h.eq
  unfold c incl at e
  rw [mul_v, base_mul] at e
  change x.v + (x.i.val • T t) (C t) + ((x.i.val+0)/p) • L t s = C t + x.v at e
  rw [add_zero,Nat.div_eq_of_lt x.i.isLt,zero_smul,add_zero,translate,
    add_comm (C t) x.v] at e
  have q := add_left_cancel (add_left_cancel e |>.trans (add_zero _).symm)
  apply digit_zero
  exact congrArg Prod.snd (j_inj t (q.trans (map_zero (j t)).symm))

theorem central (x : M s t) :
    x ∈ Subgroup.center (M s t) ↔ ∃ z, x = incl s t (L t z) := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hi := outside s t x (h (c s t)).symm
    have hx : x = incl s t x.v := E.ext rfl hi
    have e := action s t x.v
    rw [← hx,h, mul_inv_cancel_right] at e
    have q := inj s t (e.symm.trans hx)
    obtain ⟨z,hz⟩ := (kernel t x.v).mp (add_left_cancel (q.trans (add_zero _).symm))
    exact ⟨z,hx.trans (congrArg _ hz)⟩
  · rintro ⟨z,rfl⟩ y
    have ha : Commute (a s t) (incl s t (L t z)) := by
      have e := action s t (L t z)
      rw [nd,add_zero,mul_inv_eq_iff_eq_mul] at e
      exact e
    rw [← normal (datum s t) y]
    exact ((commute s t y.v (L t z)).mul_left (ha.pow_left y.i.val)).eq

theorem center_size : Nat.card (Subgroup.center (M s t)) = p := by
  let f : ZMod p → Subgroup.center (M s t) :=
    fun z => ⟨_,(central s t _).mpr ⟨z,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => line_inj s t (congrArg Subtype.val h)
    · intro x
      obtain ⟨z,h⟩ := (central s t x.val).mp x.property
      exact ⟨z,Subtype.ext h.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (Nat.card_zmod p)
end

section
variable (s t)
/-- Coordinates in normal word order, with the two plane entries grouped. -/
def digits : M s t ≃ (H p × Fin p) × Fin p where
  toFun x := ((x.v.toMul.v,x.v.toMul.i),x.i)
  invFun u := ⟨Additive.ofMul ⟨u.1.1,u.1.2⟩,u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance finiteModel : Finite (M s t) := Finite.of_equiv _ (digits s t).symm

theorem center_powers (x : M s t) : x ∈ Subgroup.center (M s t) ↔
    ∃ i : Fin p, x = d s t ^ i.val := by
  rw [central]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨⟨z.val,z.val_lt⟩,?_⟩
    rw [dpow]
    change _ = incl s t (L t (z.val : ZMod p))
    rw [ZMod.natCast_zmod_val]
  · rintro ⟨i,rfl⟩
    exact ⟨_,dpow s t i.val⟩

omit [Fact (3 < p)] in
theorem splitH (x y : ZMod p) :
    x.val • C t + y.val • L t 1 = j t (x,y) := by
  unfold C L
  rw [scale,scale,← map_add]
  simp

omit [Fact (3 < p)] in
theorem splitD (v : D t) :
    j t v.toMul.v + v.toMul.i.val • B t = v :=
  congrArg Additive.ofMul (normal (trivialAction p ((0,t) : H p)) v.toMul)

theorem normal_form (x : M s t) :
    c s t ^ x.v.toMul.v.1.val * d s t ^ x.v.toMul.v.2.val *
      b s t ^ x.v.toMul.i.val * a s t ^ x.i.val = x := by
  unfold b c d
  rw [power,power,power,← plus,splitH,← plus,splitD]
  exact normal (datum s t) x

theorem unique_form (u : (H p × Fin p) × Fin p) :
    (digits s t).symm u =
    c s t ^ u.1.1.1.val * d s t ^ u.1.1.2.val * b s t ^ u.1.2.val * a s t ^ u.2.val :=
  (normal_form s t ((digits s t).symm u)).symm
end

section Recognition
variable {G : Type*} [Group G]

omit [Fact p.Prime] [Fact (3 < p)] in
private theorem reduce (z : G) (hz : z ^ p = 1) (i : ℕ) :
    z ^ (i % p) = z ^ i := by
  conv => rhs; rw [← Nat.mod_add_div i p, pow_add, pow_mul,hz,one_pow,mul_one]

def plane (u v : G) (hu : u ^ p = 1) (hv : v ^ p = 1) (h : Commute u v) :
    Multiplicative (H p) →* G where
  toFun x := u ^ x.toAdd.1.val * v ^ x.toAdd.2.val
  map_one' := by
    change u ^ (0 : ZMod p).val * v ^ (0 : ZMod p).val = 1
    simp
  map_mul' x y := by
    change u ^ (x.toAdd.1 + y.toAdd.1).val * v ^ (x.toAdd.2 + y.toAdd.2).val = _
    simp only [ZMod.val_add,reduce u hu,reduce v hv,pow_add,mul_assoc]
    rw [← mul_assoc (u ^ y.toAdd.1.val), (h.pow_pow _ _).eq, mul_assoc]

/-- A normalized generating tuple in a target of the correct cardinality. -/
structure Frame (s t : ZMod p) (G : Type*) [Group G] where
  A : G
  B : G
  C : G
  D : G
  ap : A ^ p = D ^ s.val
  bp : B ^ p = D ^ t.val
  cp : C ^ p = 1
  dp : D ^ p = 1
  bc : Commute B C
  bd : Commute B D
  cd : Commute C D
  ab : A * B * A⁻¹ = B * C
  ac : A * C * A⁻¹ = C * D
  ad : A * D * A⁻¹ = D
  generate : ∀ K : Subgroup G, A ∈ K → B ∈ K → C ∈ K → D ∈ K → ∀ x, x ∈ K
  size : Nat.card G = p ^ 4

def canonical (s t : ZMod p) : Frame s t (M s t) where
  A := a s t
  B := b s t
  C := c s t
  D := d s t
  ap := ap s t
  bp := bp s t
  cp := cp s t
  dp := dp s t
  bc := commute s t _ _
  bd := commute s t _ _
  cd := commute s t _ _
  ab := ab s t
  ac := ac s t
  ad := ad s t
  generate K ha hb hc hd x := by
    rw [← normal_form s t x]
    exact K.mul_mem (K.mul_mem (K.mul_mem (K.pow_mem hc _) (K.pow_mem hd _))
      (K.pow_mem hb _)) (K.pow_mem ha _)
  size := size s t

variable (r : Frame s t G)
def innerMap : Multiplicative (D t) →* G :=
  lift (trivialAction p ((0,t) : H p)) (plane r.C r.D r.cp r.dp r.cd) r.B
    (by
      intro x
      rw [mul_inv_eq_iff_eq_mul]
      exact ((r.bc.pow_right x.1.val).mul_right (r.bd.pow_right x.2.val)).eq)
    (by
      change r.B ^ p = r.C ^ (0 : ZMod p).val * r.D ^ t.val
      simp [r.bp])

omit [Fact (3 < p)] in
theorem inner_j (x y : ZMod p) :
    innerMap r (ofAdd (j t (x,y))) = r.C ^ x.val * r.D ^ y.val :=
  lift_base _ _ _ _ _ (ofAdd (x,y))

omit [Fact (3 < p)] in
theorem inner_b : innerMap r (ofAdd (B t)) = r.B := lift_a _ _ _ _ _

omit [Fact (3 < p)] in
theorem inner_c : innerMap r (ofAdd (C t)) = r.C := by
  unfold C
  rw [inner_j]
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [ZMod.val_one]

omit [Fact (3 < p)] in
theorem inner_d : innerMap r (ofAdd (L t 1)) = r.D := by
  unfold L
  rw [inner_j]
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [ZMod.val_one]

omit [Fact (3 < p)] in
theorem base_ext {f g : Multiplicative (D t) →* G}
    (hb : f (ofAdd (B t)) = g (ofAdd (B t)))
    (hc : f (ofAdd (C t)) = g (ofAdd (C t)))
    (hd : f (ofAdd (L t 1)) = g (ofAdd (L t 1))) : f = g := by
  apply DFunLike.ext
  intro x
  change f (ofAdd x.toAdd) = g (ofAdd x.toAdd)
  rw [← splitD t x.toAdd, ← splitH t x.toAdd.toMul.v.1 x.toAdd.toMul.v.2]
  simp only [ofAdd_add,ofAdd_nsmul,map_mul,map_pow,hb,hc,hd]

theorem compatible (x : D t) :
    r.A * innerMap r (ofAdd x) * r.A⁻¹ = innerMap r (ofAdd ((datum s t).T x)) := by
  let f := (MulAut.conj r.A).toMonoidHom.comp (innerMap r)
  let g := (innerMap r).comp (AddMonoidHom.toMultiplicative (ChainNorm.T (N t)))
  have e : f = g := by
    apply base_ext
    · change r.A * innerMap r (ofAdd (B t)) * r.A⁻¹ =
        innerMap r (ofAdd (B t + N t (B t)))
      rw [nb,ofAdd_add,map_mul,inner_b,inner_c,r.ab]
    · change r.A * innerMap r (ofAdd (C t)) * r.A⁻¹ =
        innerMap r (ofAdd (C t + N t (C t)))
      rw [nc,ofAdd_add,map_mul,inner_c,inner_d,r.ac]
    · change r.A * innerMap r (ofAdd (L t 1)) * r.A⁻¹ =
        innerMap r (ofAdd (L t 1 + N t (L t 1)))
      rw [nd,add_zero,inner_d,r.ad]
  exact DFunLike.congr_fun e (ofAdd x)

theorem outer_ok : r.A ^ p = innerMap r (ofAdd (datum s t).h) := by
  change r.A ^ p = innerMap r (ofAdd (j t (0,s)))
  rw [inner_j,r.ap]
  simp

def realize : M s t →* G :=
  lift (datum s t) (innerMap r) r.A (compatible r) (outer_ok r)

theorem images : realize r (a s t) = r.A ∧ realize r (b s t) = r.B ∧
    realize r (c s t) = r.C ∧ realize r (d s t) = r.D := by
  have h (v : D t) : realize r (incl s t v) = innerMap r (ofAdd v) :=
    lift_base (datum s t) (innerMap r) r.A (compatible r) (outer_ok r) (ofAdd v)
  exact ⟨lift_a (datum s t) (innerMap r) r.A (compatible r) (outer_ok r),
    (h _).trans (inner_b r), (h _).trans (inner_c r), (h _).trans (inner_d r)⟩

theorem bijective : Function.Bijective (realize r) := by
  obtain ⟨ha,hb,hc,hd⟩ := images r
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  exact ⟨r.generate (realize r).range ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩ ⟨_,hd⟩,
    (size s t).trans r.size.symm⟩

/-- The canonical map from the model onto a supplied frame, as an isomorphism. -/
def recognize : M s t ≃* G := MulEquiv.ofBijective (realize r) (bijective r)
end Recognition
end Kourovka.A5.ChainModels
