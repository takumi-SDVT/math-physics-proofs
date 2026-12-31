import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/- A9. Intrinsic flag and adapted generators for the small-center branch. -/
noncomputable section
namespace Kourovka1599.A5.SmallCenter
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

private lemma stepGen {U V : Subgroup G} (uv : U ≤ V)
    (size : Nat.card V = Nat.card U * p) {x : G} (hx : x ∈ V) (out : x ∉ U) :
    U ⊔ zpowers x = V := by
  let W := U ⊔ zpowers x
  have l : U ≤ W := le_sup_left
  have r : W ≤ V := sup_le uv (zpowers_le.mpr hx)
  obtain ⟨n, hn⟩ := card_dvd_of_le l
  have dn : n ∣ p := by
    have e := card_dvd_of_le r
    rw [hn, size] at e
    exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp e
  rcases (Nat.dvd_prime hp.out).mp dn with h|h
  · have eq := eq_of_le_of_card_ge l (by rw [hn,h,mul_one])
    exact False.elim (out (eq.symm ▸ (show x ∈ W from
      (le_sup_right : zpowers x ≤ W) (mem_zpowers x))))
  · exact eq_of_le_of_card_ge r (by rw [hn,h,size])

omit [Finite G] in
private lemma subcard {A B : Subgroup G} (h : A ≤ B) :
    Nat.card (A.subgroupOf B) = Nat.card A :=
  Nat.card_congr (subgroupOfEquivOfLe h).toEquiv

private lemma qcard (U : Subgroup G) {m : ℕ} (e : Nat.card G = m * Nat.card U) :
    Nat.card (G ⧸ U) = m :=
  Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((card_eq_card_quotient_mul_card_subgroup U).symm.trans e)

private lemma liftH (g : Nat.card G = p^4) (z : Nat.card (center G) = p) :
    ∃ (H : Subgroup G) (h : G), H.Normal ∧ Nat.card H = p^2 ∧ center G ≤ H ∧
      h ∈ H ∧ h ∉ center G ∧ ∀ x : G, ∀ y ∈ H, ⁅x,y⁆ ∈ center G := by
  have q := qcard (center G) (m := p^3) (by rw [g,z]; ring)
  obtain ⟨k,hk,e⟩ := IsPGroup.card_center_eq_prime_pow q (by decide)
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' p
    (G := center (G ⧸ center G)) (by rw [e]; exact dvd_pow_self p hk.ne')
  let L := zpowers (u.val)
  have ol : orderOf u.val = p := by rw [Subgroup.orderOf_coe, hu]
  have lc : L ≤ center _ := zpowers_le.mpr u.property
  let f := mk' (center G)
  let H := L.comap f
  have zh : center G ≤ H := by
    intro x hx
    change f x ∈ L
    rw [show f x = 1 from (eq_one_iff x).mpr hx]
    exact L.one_mem
  let r := (f.domRestrict H).codRestrict L (fun x => x.property)
  have sur : Function.Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := mk'_surjective (center G) y.val
    exact ⟨⟨x,show f x ∈ L from hx.symm ▸ y.property⟩, Subtype.ext hx⟩
  have card := card_ker_mul_card_of_surjective sur
  have ker : r.ker = (center G).subgroupOf H := by
    ext x
    exact (Subtype.ext_iff.trans (eq_one_iff (x : G)))
  rw [ker,subcard zh,z,show Nat.card L = p from (Nat.card_zpowers _).trans ol] at card
  obtain ⟨h,hh⟩ := mk'_surjective (center G) u.val
  refine ⟨H,h,(normal_of_le_center lc).comap f, by rw [← card,sq],zh,
    show f h ∈ L from hh.symm ▸ mem_zpowers u.val,?_,?_⟩
  · intro hc
    have one := hh.symm.trans ((eq_one_iff h).mpr hc)
    rw [one,orderOf_one] at ol
    exact hp.out.ne_one ol.symm
  · intro x y hy
    apply (eq_one_iff _).mp
    change f ⁅x,y⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp (lc hy) _

def bracket (h : G) (hc : ∀ x : G, ⁅x,h⁆ ∈ center G) : G →* center G where
  toFun x := ⟨⁅x,h⁆,hc x⟩
  map_one' := Subtype.ext (commutatorElement_one_left _)
  map_mul' x y := by
    apply Subtype.ext
    change ⁅x*y,h⁆ = ⁅x,h⁆ * ⁅y,h⁆
    rw [commutatorElement_mul_left_eq_conj_mul,mem_center_iff.mp (hc y) x,
      mul_inv_cancel_right,mem_center_iff.mp (hc y)]


private lemma outside {U V : Subgroup G} (lt : Nat.card U < Nat.card V) :
    ∃ x ∈ V, x ∉ U := by
  by_contra! h
  exact lt.not_ge (card_le_of_le (show V ≤ U from fun x => h x))

private lemma abelian {H D : Subgroup G} (hd : H ≤ D)
    (size : Nat.card D = p * Nat.card H) (dc : D ≤ centralizer H) :
    IsMulCommutative D := by
  let K := H.subgroupOf D
  have kc : K ≤ center D := by
    intro x hx
    apply mem_center_iff.mpr
    intro y
    exact Subtype.ext (mem_centralizer_iff.mp (dc y.property) x hx).symm
  let := normal_of_le_center kc
  let := isCyclic_of_prime_card (qcard K (m := p) (by
    change Nat.card D = p * Nat.card (H.subgroupOf D)
    rw [subcard hd,size]))
  exact IsMulCommutative.of_comm
    (commGroupOfCyclicCenterQuotient (mk' K) ((ker_mk' K).le.trans kc)).mul_comm

/-- The preliminary flag, before identifying the derived subgroup. -/
structure Flag (G : Type*) [Group G] (p : ℕ) where
  H : Subgroup G
  D : Subgroup G
  h : G
  a : G
  sizeG : Nat.card G = p^4
  sizeZ : Nat.card (center G) = p
  sizeH : Nat.card H = p^2
  sizeD : Nat.card D = p^3
  zh : center G ≤ H
  hd : H ≤ D
  norm : H.Normal
  central : ∀ x : G, ∀ y ∈ H, ⁅x,y⁆ ∈ center G
  liftGen : center G ⊔ zpowers h = H
  hH : h ∈ H
  hZ : h ∉ center G
  onto : Function.Surjective (bracket h (fun x => central x h hH))
  kernel : (bracket h (fun x => central x h hH)).ker = D
  cent : D = centralizer H
  ab : IsMulCommutative D
  out : a ∉ D
  gen : D ⊔ zpowers a = ⊤

theorem flag_exists (g : Nat.card G = p^4) (z : Nat.card (center G) = p) :
    Nonempty (Flag G p) := by
  obtain ⟨H,h,hn,hs,zh,hh,hz,hc⟩ := liftH g z
  have gen := stepGen zh (p := p) (by rw [hs,z,sq]) hh hz
  let f := bracket h (fun x => hc x h hh)
  have sur : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply eq_of_le_of_card_ge le_top
    rw [card_top,z]
    have dv := card_dvd_of_le (show f.range ≤ ⊤ from le_top)
    rw [card_top,z] at dv
    rcases (Nat.dvd_prime hp.out).mp dv with e|e
    · exfalso
      apply hz
      apply mem_center_iff.mpr
      intro x
      have m : f x ∈ f.range := ⟨x,rfl⟩
      rw [card_eq_one.mp e,mem_bot] at m
      exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val m)
    · exact e.ge
  let D := f.ker
  have ds : Nat.card D = p^3 := by
    apply Nat.eq_of_mul_eq_mul_right hp.out.pos
    have e := card_ker_mul_card_of_surjective sur
    rw [g,z] at e
    exact e.trans (pow_succ p 3)
  have ce : D = centralizer H := by
    ext x
    change f x = 1 ↔ _
    rw [Subtype.ext_iff]
    change ⁅x,h⁆ = 1 ↔ _
    rw [commutatorElement_eq_one_iff_mul_comm,mem_centralizer_iff]
    constructor
    · intro e y hy
      have l : H ≤ centralizer ({x} : Set G) := by
        rw [← gen]
        exact sup_le (center_le_centralizer _)
          (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr e.symm))
      exact mem_centralizer_singleton_iff.mp (l hy)
    · exact fun e => (e h hh).symm
  have hd : H ≤ D := by
    rw [← gen]
    exact sup_le (by rw [ce]; exact center_le_centralizer _)
      (zpowers_le.mpr (show f h = 1 from Subtype.ext (commutatorElement_self _)))
  obtain ⟨a,ha,out⟩ := outside (U := D) (V := ⊤)
    (by rw [ds,card_top,g]; exact Nat.pow_lt_pow_right hp.out.one_lt (by decide))
  exact ⟨⟨H,D,h,a,g,z,hs,ds,zh,hd,hn,hc,gen,hh,hz,sur,rfl,ce,
    abelian hd (p := p) (by rw [ds,hs]; ring) ce.le,out,
    stepGen le_top (p := p) (by rw [card_top,g,ds,pow_succ p 3]) ha out⟩⟩


namespace Flag
variable (F : Flag G p)

omit [Finite G] hp in
theorem normalD : F.D.Normal := by rw [← F.kernel]; infer_instance

omit [Finite G] hp in
theorem commuteD {x y : G} (hx : x ∈ F.D) (hy : y ∈ F.D) : x*y = y*x :=
  congrArg Subtype.val (F.ab.is_comm.comm ⟨x,hx⟩ ⟨y,hy⟩)

/-- Ambient-valued version avoids transports in range equations. -/
def delta : F.D →* G where
  toFun x := ⁅F.a,(x : G)⁆
  map_one' := commutatorElement_one_right _
  map_mul' x y := by
    have := F.normalD
    have m : ⁅F.a,(y : G)⁆ ∈ F.D :=
      commutator_mem_commutator (mem_top F.a) y.property |>
        (commutator_le_right (H₁ := ⊤) (H₂ := F.D))
    change ⁅F.a,(x : G)*(y : G)⁆ = ⁅F.a,(x : G)⁆ * ⁅F.a,(y : G)⁆
    rw [commutatorElement_mul_right_eq_mul_conj,mul_assoc _ (x : G),
      F.commuteD x.property m,← mul_assoc,mul_inv_cancel_right]

def T : MulAut F.D :=
  let := F.normalD
  MulAut.conjNormal F.a

def N : F.D →* F.D :=
  let := F.normalD
  F.delta.codRestrict F.D fun x =>
    commutator_le_right (H₁ := ⊤) (H₂ := F.D)
      (commutator_mem_commutator (mem_top F.a) x.property)

def Nadd : Additive F.D →+ Additive F.D := MonoidHom.toAdditive F.N

omit [Finite G] hp in
theorem Nadd_apply (x : Additive F.D) :
    F.Nadd x = Additive.ofMul (F.T x.toMul) - x := by
  rw [sub_eq_add_neg]
  apply Additive.toMul.injective
  apply Subtype.ext
  change ⁅F.a,(x.toMul : G)⁆ = (F.a * (x.toMul : G) * F.a⁻¹) * (x.toMul : G)⁻¹
  rw [commutatorElement_def]

omit [Finite G] hp in
theorem ker_delta : F.delta.ker = (center G).subgroupOf F.D := by
  ext x
  change ⁅F.a,(x : G)⁆ = 1 ↔ (x : G) ∈ center G
  rw [commutatorElement_eq_one_iff_mul_comm,mem_center_iff]
  refine ⟨fun e y => ?_,fun e => e _⟩
  have l : ⊤ ≤ centralizer ({(x : G)} : Set G) := by
    rw [← F.gen]
    exact sup_le (fun _ hy => mem_centralizer_singleton_iff.mpr (F.commuteD hy x.property))
      (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr e))
  exact mem_centralizer_singleton_iff.mp (l (mem_top y))

omit [Finite G] hp in
theorem ker_N : F.N.ker = (center G).subgroupOf F.D := by
  rw [← F.ker_delta]
  exact MonoidHom.ker_codRestrict _ _ _

theorem derived_le : _root_.commutator G ≤ F.H := by
  have := F.norm
  have ab := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (qcard F.H (m := p^2) (by rw [F.sizeH,F.sizeG]; ring))
  apply commutator_le.mpr
  intro x _ y _
  apply (eq_one_iff _).mp
  change mk' F.H ⁅x,y⁆ = 1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact ab.is_comm.comm _ _

omit [Finite G] hp in
theorem range_le : F.delta.range ≤ _root_.commutator G := by
  rintro _ ⟨x,rfl⟩
  exact commutator_mem_commutator (mem_top F.a) (mem_top (x : G))

theorem image : F.delta.range = F.H := by
  apply eq_of_le_of_card_ge (F.range_le.trans F.derived_le)
  have e := card_ker_mul_card_range F.delta
  rw [F.ker_delta,subcard (F.zh.trans F.hd),F.sizeZ,F.sizeD] at e
  apply Nat.le_of_mul_le_mul_left _ hp.out.pos
  rw [F.sizeH,e]
  exact le_of_eq (by ring)

theorem derived : F.H = _root_.commutator G :=
  le_antisymm (F.image ▸ F.range_le) F.derived_le

theorem charH : F.H.Characteristic := by rw [F.derived]; infer_instance
theorem charD : F.D.Characteristic := by rw [F.cent,F.derived]; infer_instance

theorem range_N : F.N.range = F.H.subgroupOf F.D := by
  ext x
  change (∃ y, F.N y = x) ↔ (x : G) ∈ F.H
  rw [← F.image]
  exact exists_congr fun y => Subtype.ext_iff


omit [Finite G] hp in
theorem killZ : ((center G).subgroupOf F.D).map F.delta = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact mem_bot.mpr (show x ∈ F.delta.ker by rw [F.ker_delta]; exact hx)

theorem preZ : (center G).comap F.delta = F.H.subgroupOf F.D := by
  let K := F.H.subgroupOf F.D
  have ks : Nat.card K = p^2 := (subcard F.hd).trans F.sizeH
  have le : K ≤ (center G).comap F.delta := fun x hx => F.central _ _ hx
  apply le_antisymm _ le
  intro x hx
  by_contra bad
  have gen := stepGen (U := K) (V := ⊤) le_top (p := p)
    (by rw [card_top,F.sizeD,ks,pow_succ p 2]) (mem_top x) bad
  have all : ⊤ ≤ (center G).comap F.delta := by
    rw [← gen]
    exact sup_le le (zpowers_le.mpr hx)
  have r : F.delta.range ≤ center G := by
    rintro _ ⟨y,rfl⟩
    exact all (mem_top y)
  rw [F.image] at r
  exact F.hZ (r F.hH)

theorem imageH : (F.H.subgroupOf F.D).map F.delta = center G := by
  rw [← F.preZ,map_comap_eq,F.image,inf_eq_right.mpr F.zh]

omit hp in
theorem ap : F.a ^ p ∈ center G := by
  have := F.normalD
  have q := qcard F.D (m := p) (by rw [F.sizeG,F.sizeD]; ring)
  have m : F.a ^ p ∈ F.D := by
    apply (eq_one_iff _).mp
    change mk' F.D (F.a ^ p) = 1
    rw [map_pow]
    simpa only [q] using (pow_card_eq_one' (x := mk' F.D F.a))
  change (⟨_,m⟩ : F.D) ∈ (center G).subgroupOf F.D
  rw [← F.ker_delta]
  exact commutatorElement_eq_one_iff_commute.mpr (Commute.refl F.a |>.pow_right p)

omit hp in
theorem Tp : F.T ^ p = 1 := by
  have := F.normalD
  change (MulAut.conjNormal F.a : MulAut F.D) ^ p = 1
  rw [← map_pow]
  ext x
  change F.a ^ p * (x : G) * (F.a ^ p)⁻¹ = (x : G)
  rw [← mem_center_iff.mp F.ap,mul_inv_cancel_right]

end Flag

private lemma triangle (n : ℕ) : 2 * n.choose 2 + n = n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1,Nat.choose_one_right]
    nlinarith

private lemma dvdTriangle (big : 3 < p) : p ∣ p.choose 2 := by
  have e : p ∣ 2 * p.choose 2 :=
    (Nat.dvd_add_iff_left (dvd_refl p)).mpr (by rw [triangle]; exact dvd_mul_right _ _)
  exact (hp.out.dvd_mul.mp e).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

omit [Finite G] in
private lemma iterateBracket (a b : G) (hz : ⁅a,⁅a,b⁆⁆ ∈ center G) (n : ℕ) :
    ⁅a^n,b⁆ = ⁅a,⁅a,b⁆⁆ ^ n.choose 2 * ⁅a,b⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have co : Commute a ⁅a,⁅a,b⁆⁆ := mem_center_iff.mp hz _
    have id : a^n * ⁅a,b⁆ * (a^n)⁻¹ = ⁅a,⁅a,b⁆⁆^n * ⁅a,b⁆ := by
      rw [co.commutatorElement_pow_left, commutatorElement_def (a^n) ⁅a,b⁆, inv_mul_cancel_right]
    have cm : Commute ⁅a,b⁆ ⁅a,⁅a,b⁆⁆ := mem_center_iff.mp hz _
    rw [pow_succ,commutatorElement_mul_left_eq_conj_mul,id,ih,
      Nat.choose_succ_succ n 1,Nat.choose_one_right,pow_add,pow_succ' ⁅a,b⁆,
      mul_assoc,← mul_assoc ⁅a,b⁆, (cm.pow_right _).eq]
    simp only [mul_assoc]


omit hp in
private lemma coordinate {d x : G} (gen : zpowers d = center G)
    (z : Nat.card (center G) = p) (hx : x ∈ center G) :
    ∃ s : ZMod p, x = d ^ s.val := by
  classical
  rw [← gen,(isOfFinOrder_of_finite d).mem_zpowers_iff_mem_range_orderOf] at hx
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hx
  have lt := Finset.mem_range.mp hi
  rw [← Nat.card_zpowers,gen,z] at lt
  exact ⟨i,by rw [ZMod.val_natCast_of_lt lt,eq]⟩

/-- Equations in G. On D, multiplication by p in additive notation is p-th power. -/
structure Frame (G : Type*) [Group G] (p : ℕ) extends Flag G p where
  b : G
  c : G
  d : G
  s : ZMod p
  t : ZMod p
  bD : b ∈ D
  bH : b ∉ H
  cb : c = ⁅a,b⁆
  dc : d = ⁅a,c⁆
  genD : H ⊔ zpowers b = D
  genH : center G ⊔ zpowers c = H
  genZ : zpowers d = center G
  pc : c ^ p = 1
  pd : d ^ p = 1
  pb : b ^ p = d ^ t.val
  pa : a ^ p = d ^ s.val

theorem Flag.adapt (F : Flag G p) (big : 3 < p) (b : G) (mb : b ∈ F.D) (ob : b ∉ F.H) :
    ∃ E : Frame G p, E.toFlag = F ∧ E.b = b := by
  let c := ⁅F.a,b⁆
  let d := ⁅F.a,c⁆
  have mc : c ∈ F.H := by
    rw [← F.image]
    exact ⟨⟨b,mb⟩,rfl⟩
  have oc : c ∉ center G := by
    intro e
    have m : (⟨b,mb⟩ : F.D) ∈ (center G).comap F.delta := e
    rw [F.preZ] at m
    exact ob m
  have md : d ∈ center G := F.central _ _ mc
  have od : d ≠ 1 := by
    intro e
    have m : (⟨c,F.hd mc⟩ : F.D) ∈ F.delta.ker := e
    rw [F.ker_delta] at m
    exact oc m
  have gz : zpowers d = center G := by
    simpa using stepGen (U := ⊥) (V := center G) bot_le (p := p)
      (by rw [card_bot,one_mul,F.sizeZ]) md (by simpa using od)
  have pd : d^p = 1 := by
    have o := Nat.card_zpowers d
    rw [gz,F.sizeZ] at o
    rw [o,pow_orderOf_eq_one]
  have pc : c^p = 1 := by
    have e : ⁅F.a^p,b⁆ = d^(p.choose 2) * c^p := iterateBracket F.a b md p
    obtain ⟨k,hk⟩ := dvdTriangle big
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp F.ap b).symm,
      hk,pow_mul,pd,one_pow,one_mul] at e
    exact e.symm
  have bp : b^p ∈ center G := by
    let v : F.D := ⟨b,mb⟩
    have m : v^p ∈ F.delta.ker := by
      rw [MonoidHom.mem_ker,map_pow]
      exact pc
    rw [F.ker_delta] at m
    exact m
  obtain ⟨s,hs⟩ := coordinate gz F.sizeZ F.ap
  obtain ⟨t,ht⟩ := coordinate gz F.sizeZ bp
  exact ⟨⟨F,b,c,d,s,t,mb,ob,rfl,rfl,
    stepGen F.hd (p := p) (by rw [F.sizeD,F.sizeH,pow_succ p 2]) mb ob,
    stepGen F.zh (p := p) (by rw [F.sizeH,F.sizeZ,sq]) mc oc,gz,pc,pd,ht,hs⟩,rfl,rfl⟩

/-- No extra noncommutativity assumption is needed with these two sizes. -/
theorem frame_exists (big : 3 < p) (g : Nat.card G = p^4) (z : Nat.card (center G) = p) :
    Nonempty (Frame G p) := by
  obtain ⟨F⟩ := flag_exists g z
  obtain ⟨b,mb,ob⟩ := outside (U := F.H) (V := F.D)
    (by rw [F.sizeH,F.sizeD]; exact Nat.pow_lt_pow_right hp.out.one_lt (by decide))
  obtain ⟨E,_,_⟩ := F.adapt big b mb ob
  exact ⟨E⟩


namespace Frame
variable (E : Frame G p)

omit [Finite G] hp in
theorem chain :
    ∃ B C L : Additive E.D, B.toMul.val = E.b ∧ C.toMul.val = E.c ∧ L.toMul.val = E.d ∧
      E.toFlag.Nadd B = C ∧ E.toFlag.Nadd C = L ∧
      p • C = 0 ∧ p • L = 0 ∧ p • B = E.t.val • L := by
  have hc : E.c ∈ E.H := E.genH ▸
    (show E.c ∈ center G ⊔ zpowers E.c from (le_sup_right : zpowers E.c ≤ center G ⊔ zpowers E.c) (mem_zpowers _))
  have hd : E.d ∈ center G := E.genZ ▸ mem_zpowers E.d
  refine ⟨Additive.ofMul ⟨E.b,E.bD⟩, Additive.ofMul ⟨E.c,E.hd hc⟩,
    Additive.ofMul ⟨E.d,E.hd (E.zh hd)⟩,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact Additive.toMul.injective (Subtype.ext E.cb.symm)
  · exact Additive.toMul.injective (Subtype.ext E.dc.symm)
  · exact Additive.toMul.injective (Subtype.ext E.pc)
  · exact Additive.toMul.injective (Subtype.ext E.pd)
  · exact Additive.toMul.injective (Subtype.ext E.pb)

theorem elementary (big : 3 < p) (x : G) (hx : x ∈ E.H) : x^p = 1 := by
  obtain ⟨v,eq⟩ := (show x ∈ E.toFlag.delta.range by rw [E.toFlag.image]; exact hx)
  by_cases h : v.val ∈ E.H
  · have z : x ∈ center G := eq ▸ E.central E.a v.val h
    simpa only [E.sizeZ,Subgroup.coe_pow,Subgroup.coe_one] using congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,z⟩ : center G)))
  · obtain ⟨F,e,b⟩ := E.toFlag.adapt big v.val v.property h
    rw [← eq]
    change ⁅E.a,v.val⁆ ^ p = 1
    have t := F.pc
    rw [F.cb,b] at t
    rw [show F.a = E.a from congrArg Flag.a e] at t
    exact t
end Frame

omit [Finite G] in
/-- The actual subgroup H/Z inside G/Z, with its generator. -/
theorem Flag.quotient_line (F : Flag G p) :
    let q := mk' (center G)
    F.H.map q = zpowers (q F.h) ∧ F.H.map q ≤ center (G ⧸ center G) ∧
      Nat.card (F.H.map q) = p := by
  intro q
  have k : q.ker = center G := ker_mk' _
  refine ⟨?_,?_,?_⟩
  · apply le_antisymm
    · apply map_le_iff_le_comap.mpr
      rw [← F.liftGen]
      refine sup_le ?_ (zpowers_le.mpr ?_)
      · intro x hx
        change q x ∈ zpowers (q F.h)
        rw [show q x = 1 from (eq_one_iff x).mpr hx]
        exact one_mem _
      · exact mem_zpowers (q F.h)
    · exact zpowers_le.mpr ⟨_,F.hH,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply mem_center_iff.mpr
    intro y
    obtain ⟨v,rfl⟩ := mk'_surjective (center G) y
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact (eq_one_iff _).mpr (F.central v x hx)
  · have e := card_ker_mul_card_range (q.domRestrict F.H)
    have r : (q.domRestrict F.H).range = F.H.map q := by
      ext x
      constructor
      · rintro ⟨v,rfl⟩
        exact ⟨_,v.property,rfl⟩
      · rintro ⟨v,hv,rfl⟩
        exact ⟨⟨v,hv⟩,rfl⟩
    rw [MonoidHom.ker_domRestrict,k,subcard F.zh,r,F.sizeZ,F.sizeH,sq] at e
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos e

end Kourovka1599.A5.SmallCenter
