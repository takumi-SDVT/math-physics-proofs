import A18Phase
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree

open DirichletCharacter Finset Real Complex AddChar
open scoped ComplexConjugate

noncomputable section

namespace G34

/-- Complex conjugate of a Dirichlet character value equals the inverse character value
at every element of `ZMod q` (both units and non-units). -/
theorem conj_apply_eq_inv {q : ℕ} (χ : A18.Ch q) (x : ZMod q) :
    conj (χ x) = χ⁻¹ x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [MulChar.inv_apply_eq_inv', ← Complex.inv_eq_conj (χ.unit_norm_eq_one u)]
  · rw [MulChar.map_nonunit χ hx, MulChar.map_nonunit χ⁻¹ hx, map_zero]

/-- A Dirichlet character factors through `d` if and only if its inverse does. -/
theorem factorsThrough_inv_iff {q d : ℕ} (χ : A18.Ch q) :
    χ⁻¹.FactorsThrough d ↔ χ.FactorsThrough d := by
  constructor
  · rintro ⟨hd, χ₀, hχ₀⟩
    refine ⟨hd, χ₀⁻¹, ?_⟩
    have h1 := congrArg Inv.inv hχ₀
    simpa [map_inv] using h1
  · rintro ⟨hd, χ₀, hχ₀⟩
    refine ⟨hd, χ₀⁻¹, ?_⟩
    rw [hχ₀, map_inv]

/-- The inverse of a Dirichlet character has the same conductor. -/
theorem conductor_inv {q : ℕ} (χ : A18.Ch q) : χ⁻¹.conductor = χ.conductor := by
  unfold DirichletCharacter.conductor DirichletCharacter.conductorSet
  congr 1
  ext d
  exact factorsThrough_inv_iff χ

/-- The inverse of a primitive Dirichlet character is primitive. -/
theorem isPrimitive_inv {q : ℕ} {χ : A18.Ch q} (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def, conductor_inv]
  exact hχ

/-- For `h : 1 ∣ q`, the subgroup `A18.H h` is all of `(ZMod q)ˣ`. -/
def equivHUnits {q : ℕ} [NeZero q] (h : 1 ∣ q) : A18.H h ≃ (ZMod q)ˣ where
  toFun r := r.val
  invFun u := ⟨u, Subsingleton.elim _ _⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- At a rational phase `β = a / q`, `A18.phase` agrees with the shifted standard additive
character `ZMod.stdAddChar.mulShift (a : ZMod q)`. -/
theorem phase_eq_stdAddChar_mulShift {q : ℕ} [NeZero q] (h : 1 ∣ q) (a : ℕ) (r : A18.H h) :
    A18.phase h ((a : ℝ) / (q : ℝ)) r =
      (ZMod.stdAddChar.mulShift (a : ZMod q)) (A18.val h r) := by
  rw [A18.phase, A17Local.e, AddChar.mulShift_apply]
  have hcast : ((a : ZMod q) * A18.val h r) = (((a * (A18.val h r).val : ℕ) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- For `m = 1` (`h : 1 ∣ q`), the A18 coefficient at `β = a / q` is literally the Gauss sum
of `χ⁻¹` with `stdAddChar.mulShift a`, divided by `φ(q)`. -/
theorem coef_phase_eq_gaussSum_div {q : ℕ} [NeZero q] (h : 1 ∣ q) (a : ℕ) (χ : A18.Ch q) :
    A18.coef h (A18.phase h ((a : ℝ) / (q : ℝ))) χ =
      gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod q)) / (q.totient : ℂ) := by
  unfold A18.coef
  congr 1
  calc
    ∑ r : A18.H h, A18.phase h ((a : ℝ) / (q : ℝ)) r * conj (χ (A18.val h r))
        = ∑ r : A18.H h,
            χ⁻¹ (r.val : ZMod q) * (ZMod.stdAddChar.mulShift (a : ZMod q)) (r.val : ZMod q) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [phase_eq_stdAddChar_mulShift h a r, conj_apply_eq_inv, mul_comm]
    _ = ∑ u : (ZMod q)ˣ,
            χ⁻¹ (u : ZMod q) * (ZMod.stdAddChar.mulShift (a : ZMod q)) (u : ZMod q) := by
          exact Fintype.sum_equiv (equivHUnits h) _ _ (fun _ => rfl)
    _ = ∑ x : ZMod q, χ⁻¹ x * (ZMod.stdAddChar.mulShift (a : ZMod q)) x := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : ZMod q => IsUnit x)]
          have hnon :
              ∑ x ∈ Finset.univ.filter (fun x : ZMod q => ¬ IsUnit x),
                χ⁻¹ x * (ZMod.stdAddChar.mulShift (a : ZMod q)) x = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [Finset.mem_filter] at hx
            rw [MulChar.map_nonunit χ⁻¹ hx.2, zero_mul]
          rw [hnon, add_zero]
          refine Finset.sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ ?_
          · intro u _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
          · intro u₁ _ u₂ _ heq
            exact Units.ext heq
          · intro x hx
            rw [Finset.mem_filter] at hx
            exact ⟨hx.2.unit, Finset.mem_univ _, rfl⟩
          · intro u _
            rfl
    _ = gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod q)) := rfl

/-- When `gcd(a, q) = 1`, shifting `stdAddChar` by `a` preserves the norm of the Gauss sum. -/
theorem norm_gaussSum_mulShift_of_coprime {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    (ψ : A18.Ch q) :
    ‖gaussSum ψ (ZMod.stdAddChar.mulShift (a : ZMod q))‖ =
      ‖gaussSum ψ (ZMod.stdAddChar (N := q))‖ := by
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime a ha
  have hu : (u : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a ha
  rw [← hu, gaussSum_mulShift_eq ψ ZMod.stdAddChar u, norm_mul,
    MulChar.inv_apply_eq_inv', norm_inv, ψ.unit_norm_eq_one u, inv_one, one_mul]

/-- Complex conjugate of `gaussSum ψ stdAddChar` equals `ψ⁻¹ (-1) * gaussSum ψ⁻¹ stdAddChar`. -/
theorem conj_gaussSum_stdAddChar {d : ℕ} [NeZero d] (ψ : A18.Ch d) :
    conj (gaussSum ψ (ZMod.stdAddChar (N := d))) =
      ψ⁻¹ (-1) * gaussSum ψ⁻¹ (ZMod.stdAddChar (N := d)) := by
  unfold gaussSum
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun x => ?_
  rw [map_mul, conj_apply_eq_inv]
  have hconj : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, map_neg_eq_inv]
    exact (Complex.inv_eq_conj (by simp)).symm
  rw [hconj, Equiv.neg_apply, ← mul_assoc, ← map_mul]
  congr 2
  ring

/-- For a primitive Dirichlet character `ψ` modulo `d` (`d ≥ 1`, including `d = 1`),
`‖gaussSum ψ stdAddChar‖ = √d`. -/
theorem norm_gaussSum_primitive {d : ℕ} [NeZero d] {ψ : A18.Ch d} (hψ : ψ.IsPrimitive) :
    ‖gaussSum ψ (ZMod.stdAddChar (N := d))‖ = Real.sqrt (d : ℝ) := by
  have hψinv : ψ⁻¹.IsPrimitive := isPrimitive_inv hψ
  -- Apply discrete Fourier inversion `𝓕 (𝓕 ψ) 1 = d • ψ (-1)`
  have hdft1 : ZMod.dft (fun x => ψ x) = fun k => ψ⁻¹ (-k) * gaussSum ψ ZMod.stdAddChar := by
    ext k
    exact hψ.fourierTransform_eq_inv_mul_gaussSum k
  have hdft2 :
      ZMod.dft (ZMod.dft (fun x => ψ x)) (1 : ZMod d) =
        gaussSum ψ ZMod.stdAddChar * gaussSum ψ⁻¹ ZMod.stdAddChar := by
    rw [hdft1, ZMod.dft_mul_const]
    dsimp only
    rw [ZMod.dft_comp_neg]
    dsimp only
    have h2 := hψinv.fourierTransform_eq_inv_mul_gaussSum (-1 : ZMod d)
    simp only [inv_inv, neg_neg, map_one, one_mul] at h2
    rw [h2, mul_comm]
  have hinv : ZMod.dft (ZMod.dft (fun x => ψ x)) (1 : ZMod d) = (d : ℂ) * ψ (-1) := by
    have h := congrFun (ZMod.dft_dft (fun x => ψ x)) (1 : ZMod d)
    simpa [smul_eq_mul] using h
  have hprod : gaussSum ψ ZMod.stdAddChar * gaussSum ψ⁻¹ ZMod.stdAddChar = (d : ℂ) * ψ (-1) :=
    hdft2.symm.trans hinv
  -- Multiply by `ψ⁻¹ (-1)` to get `G(ψ) * conj G(ψ) = d`
  have hsq : ((‖gaussSum ψ ZMod.stdAddChar‖ : ℝ) ^ 2 : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      conj_gaussSum_stdAddChar]
    calc
      gaussSum ψ ZMod.stdAddChar * (ψ⁻¹ (-1) * gaussSum ψ⁻¹ ZMod.stdAddChar)
          = ψ⁻¹ (-1) * (gaussSum ψ ZMod.stdAddChar * gaussSum ψ⁻¹ ZMod.stdAddChar) := by ring
      _ = ψ⁻¹ (-1) * ((d : ℂ) * ψ (-1)) := by rw [hprod]
      _ = (d : ℂ) * (ψ⁻¹ (-1) * ψ (-1)) := by ring
      _ = (d : ℂ) * 1 := by
          have hu : IsUnit (-1 : ZMod d) := isUnit_one.neg
          rw [MulChar.inv_apply_eq_inv', inv_mul_cancel₀]
          intro hzero
          have hn := ψ.unit_norm_eq_one hu.unit
          rw [hu.unit_spec, hzero, norm_zero] at hn
          norm_num at hn
      _ = (d : ℂ) := mul_one _
  have hsq_real : ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 = (d : ℝ) := by
    exact_mod_cast hsq
  rw [← Real.sqrt_sq (norm_nonneg _), hsq_real]

/-- Vanishing of the Gauss sum when there exists a prime `p` with `p^2 ∣ q` and `ψ.conductor ∣ q / p`. -/
theorem gaussSum_eq_zero_of_prime_sq_dvd {q : ℕ} [NeZero q] (ψ : A18.Ch q)
    {p : ℕ} (hp : p.Prime) (hp2 : p ^ 2 ∣ q) (hd : ψ.conductor ∣ q / p) :
    gaussSum ψ (ZMod.stdAddChar (N := q)) = 0 := by
  set q' := q / p with hq'_def
  have hq_pos : 0 < q := NeZero.pos q
  have hp_dvd_q : p ∣ q := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hp2
  have hq_eq : p * q' = q := Nat.mul_div_cancel' hp_dvd_q
  have hp_dvd_q' : p ∣ q' := by
    obtain ⟨k, hk⟩ := hp2
    have : q' = p * k := by
      rw [hq'_def, hk, sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact ⟨k, this⟩
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq_pos hp_dvd_q) hp.pos
  have hq'_lt : q' < q := Nat.div_lt_self hq_pos hp.one_lt
  -- Key invariance: `ψ (x + q') = ψ x` for every `x : ZMod q`
  have hinv : ∀ x : ZMod q, ψ (x + (q' : ZMod q)) = ψ x := by
    intro x
    have hisUnit : IsUnit (x + (q' : ZMod q)) ↔ IsUnit x := by
      have hx_eq : x = (x.val : ZMod q) := (ZMod.natCast_zmod_val x).symm
      rw [hx_eq, ← Nat.cast_add, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
      constructor
      · intro hcop
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hr_x : r ∣ x.val := dvd_trans hr_dvd (Nat.gcd_dvd_left _ _)
        have hr_q : r ∣ q := dvd_trans hr_dvd (Nat.gcd_dvd_right _ _)
        have hr_q' : r ∣ q' := by
          rw [← hq_eq] at hr_q
          rcases hr_prime.dvd_mul.mp hr_q with hr_p | hr_q'
          · exact dvd_trans hr_p hp_dvd_q'
          · exact hr_q'
        have hr_sum : r ∣ x.val + q' := dvd_add hr_x hr_q'
        have hr_gcd : r ∣ Nat.gcd (x.val + q') q := Nat.dvd_gcd hr_sum hr_q
        rw [hcop.gcd_eq_one] at hr_gcd
        exact hr_prime.not_dvd_one hr_gcd
      · intro hcop
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hr_sum : r ∣ x.val + q' := dvd_trans hr_dvd (Nat.gcd_dvd_left _ _)
        have hr_q : r ∣ q := dvd_trans hr_dvd (Nat.gcd_dvd_right _ _)
        have hr_q' : r ∣ q' := by
          rw [← hq_eq] at hr_q
          rcases hr_prime.dvd_mul.mp hr_q with hr_p | hr_q'
          · exact dvd_trans hr_p hp_dvd_q'
          · exact hr_q'
        have hr_x : r ∣ x.val := (Nat.dvd_add_left hr_q').mp hr_sum
        have hr_gcd : r ∣ Nat.gcd x.val q := Nat.dvd_gcd hr_x hr_q
        rw [hcop.gcd_eq_one] at hr_gcd
        exact hr_prime.not_dvd_one hr_gcd
    by_cases hx : IsUnit x
    · have hx' : IsUnit (x + (q' : ZMod q)) := hisUnit.mpr hx
      have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ.primitiveCharacter
        ψ.conductor_dvd_level hx'.unit
      have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ.primitiveCharacter
        ψ.conductor_dvd_level hx.unit
      rw [ψ.changeLevel_primitiveCharacter, hx'.unit_spec] at h1
      rw [ψ.changeLevel_primitiveCharacter, hx.unit_spec] at h2
      rw [h1, h2]
      congr 1
      have hcast_q' : (ZMod.cast (q' : ZMod q) : ZMod ψ.conductor) = 0 := by
        rw [ZMod.cast_natCast ψ.conductor_dvd_level, ZMod.natCast_eq_zero_iff]
        exact hd
      rw [ZMod.cast_add ψ.conductor_dvd_level, hcast_q', add_zero]
    · have hx' : ¬ IsUnit (x + (q' : ZMod q)) := fun h => hx (hisUnit.mp h)
      rw [MulChar.map_nonunit ψ hx', MulChar.map_nonunit ψ hx]
  -- Translate the Gauss sum by `q'`
  have hshift : gaussSum ψ (ZMod.stdAddChar (N := q)) =
      ZMod.stdAddChar (N := q) (q' : ZMod q) * gaussSum ψ (ZMod.stdAddChar (N := q)) := by
    unfold gaussSum
    rw [Finset.mul_sum]
    conv_lhs =>
      rw [← Fintype.sum_equiv (Equiv.addRight (q' : ZMod q))
        (fun x => ψ (x + (q' : ZMod q)) * ZMod.stdAddChar (x + (q' : ZMod q)))
        (fun x => ψ x * ZMod.stdAddChar x)
        (fun _ => rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hinv x, AddChar.map_add_eq_mul]
    ring
  have hne_zero : (q' : ZMod q) ≠ 0 := by
    intro hzero
    rw [ZMod.natCast_eq_zero_iff] at hzero
    exact absurd (Nat.le_of_dvd hq'_pos hzero) (not_le_of_gt hq'_lt)
  have he_ne_one : ZMod.stdAddChar (N := q) (q' : ZMod q) ≠ 1 := by
    intro heq
    rw [← (ZMod.stdAddChar (N := q)).map_zero_eq_one] at heq
    exact hne_zero (ZMod.injective_stdAddChar heq)
  have hmul : (ZMod.stdAddChar (N := q) (q' : ZMod q) - 1) *
      gaussSum ψ (ZMod.stdAddChar (N := q)) = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr he_ne_one)

/-- CRT factorization of a Gauss sum when `d` and `m` are coprime. -/
theorem gaussSum_changeLevel_mul_of_coprime {d m : ℕ} [NeZero d] [NeZero m]
    (hcop : d.Coprime m) (ψ₀ : A18.Ch d) :
    gaussSum (DirichletCharacter.changeLevel (Nat.dvd_mul_right d m) ψ₀)
        (ZMod.stdAddChar (N := d * m)) =
      ψ₀ (m : ZMod d) * gaussSum ψ₀ (ZMod.stdAddChar (N := d)) *
        gaussSum (1 : A18.Ch m) (ZMod.stdAddChar (N := m)) := by
  have : NeZero (d * m) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
  let e_crt : ZMod (d * m) ≃+* ZMod d × ZMod m := ZMod.chineseRemainder hcop
  let um : (ZMod d)ˣ := ZMod.unitOfCoprime m hcop.symm
  let ud : (ZMod m)ˣ := ZMod.unitOfCoprime d hcop
  let e_scale : ZMod d × ZMod m ≃ ZMod d × ZMod m :=
    Equiv.prodCongr um.mulLeft ud.mulLeft
  let e_tot : ZMod d × ZMod m ≃ ZMod (d * m) := e_scale.trans e_crt.symm.toEquiv
  -- Compute `e_tot (y, z)` explicitly as `(m * y.val + d * z.val : ZMod (d * m))`
  have he_tot : ∀ p : ZMod d × ZMod m,
      e_tot p = ((m * p.1.val + d * p.2.val : ℕ) : ZMod (d * m)) := by
    intro ⟨y, z⟩
    apply e_crt.injective
    have hL : e_crt (e_tot (y, z)) = ((um : ZMod d) * y, (ud : ZMod m) * z) := by
      simp [e_tot, e_scale]
    rw [hL, map_natCast]
    ext
    · simp only [Nat.cast_add, Nat.cast_mul, Prod.fst_add, Prod.fst_mul, Prod.fst_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero, um, ZMod.coe_unitOfCoprime]
    · simp only [Nat.cast_add, Nat.cast_mul, Prod.snd_add, Prod.snd_mul, Prod.snd_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add, ud, ZMod.coe_unitOfCoprime]
  unfold gaussSum
  rw [← Fintype.sum_equiv e_tot
    (fun p => DirichletCharacter.changeLevel (Nat.dvd_mul_right d m) ψ₀ (e_tot p) *
      ZMod.stdAddChar (N := d * m) (e_tot p))
    (fun x => DirichletCharacter.changeLevel (Nat.dvd_mul_right d m) ψ₀ x *
      ZMod.stdAddChar (N := d * m) x)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 1
    rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  -- Additive character splits cleanly
  have hadd : ZMod.stdAddChar (N := d * m) (e_tot (y, z)) =
      ZMod.stdAddChar (N := d) y * ZMod.stdAddChar (N := m) z := by
    rw [he_tot (y, z)]
    have h1 : (((m * y.val + d * z.val : ℕ) : ℤ) : ZMod (d * m)) =
        ((m * y.val + d * z.val : ℕ) : ZMod (d * m)) := by push_cast; rfl
    rw [← h1, ZMod.stdAddChar_coe]
    have hy : y = ((y.val : ℤ) : ZMod d) := by push_cast; exact (ZMod.natCast_zmod_val y).symm
    have hz : z = ((z.val : ℤ) : ZMod m) := by push_cast; exact (ZMod.natCast_zmod_val z).symm
    conv_rhs => rw [hy, hz, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    rw [← Complex.exp_add]
    congr 1
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    push_cast
    field_simp [hd0, hm0]
  -- Multiplicative character splits cleanly
  have hmul :
      DirichletCharacter.changeLevel (Nat.dvd_mul_right d m) ψ₀ (e_tot (y, z)) =
        ψ₀ (m : ZMod d) * ψ₀ y * (1 : A18.Ch m) z := by
    have hisUnit : IsUnit (e_tot (y, z)) ↔ IsUnit y ∧ IsUnit z := by
      have h1 : IsUnit (e_tot (y, z)) ↔ IsUnit (e_crt (e_tot (y, z))) :=
        ⟨fun h => h.map e_crt.toMonoidHom, fun h => by simpa using h.map e_crt.symm.toMonoidHom⟩
      rw [h1]
      have h2 : e_crt (e_tot (y, z)) = ((um : ZMod d) * y, (ud : ZMod m) * z) := by
        simp [e_tot, e_scale]
      rw [h2, Prod.isUnit_iff, um.isUnit.mul_left_iff, ud.isUnit.mul_left_iff]
    by_cases hyz : IsUnit y ∧ IsUnit z
    · have hu : IsUnit (e_tot (y, z)) := hisUnit.mpr hyz
      rw [← hu.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd, hu.unit_spec]
      have hcast : (ZMod.cast (e_tot (y, z)) : ZMod d) = (m : ZMod d) * y := by
        rw [he_tot (y, z), ZMod.cast_natCast (Nat.dvd_mul_right d m)]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
      rw [hcast, map_mul, MulChar.one_apply hyz.2, mul_one]
    · have hnu : ¬ IsUnit (e_tot (y, z)) := fun h => hyz (hisUnit.mp h)
      rw [MulChar.map_nonunit _ hnu]
      by_cases hy : IsUnit y
      · have hnz : ¬ IsUnit z := fun hz => hyz ⟨hy, hz⟩
        rw [MulChar.map_nonunit (1 : A18.Ch m) hnz, mul_zero]
      · rw [MulChar.map_nonunit ψ₀ hy, mul_zero, zero_mul]
  rw [hadd, hmul]
  ring

/-- For a prime `p`, the principal Gauss sum modulo `p` equals `-1`. -/
theorem gaussSum_one_prime {p : ℕ} (hp : p.Prime) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    gaussSum (1 : A18.Ch p) (ZMod.stdAddChar (N := p)) = -1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  unfold gaussSum
  have hsum : ∑ x : ZMod p, ZMod.stdAddChar (N := p) x = 0 := by
    exact AddChar.sum_eq_zero_of_ne_one (by
      intro h1
      have := DFunLike.congr_fun h1 (1 : ZMod p)
      rw [AddChar.one_apply, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at this
      exact one_ne_zero (ZMod.injective_stdAddChar this))
  have hsplit :
      ∑ x : ZMod p, (1 : A18.Ch p) x * ZMod.stdAddChar (N := p) x + ZMod.stdAddChar (N := p) 0 =
        ∑ x : ZMod p, ZMod.stdAddChar (N := p) x := by
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    rw [add_comm]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : (1 : A18.Ch p) (0 : ZMod p) * ZMod.stdAddChar (N := p) 0 = 0 := by
      rw [MulChar.map_nonunit (1 : A18.Ch p) not_isUnit_zero, zero_mul]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    have h1 : (1 : A18.Ch p) x = 1 := MulChar.one_apply hx0.isUnit
    rw [h1, one_mul]
  rw [AddChar.map_zero_eq_one, hsum] at hsplit
  linear_combination hsplit

/-- Transporting `gaussSum` across an equality of moduli. -/
private lemma gaussSum_eq_of_mod_eq {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ = q₂)
    (ψ₁ : A18.Ch q₁) (ψ₂ : A18.Ch q₂)
    (hψ : ∀ n : ℕ, ψ₁ (n : ZMod q₁) = ψ₂ (n : ZMod q₂)) :
    gaussSum ψ₁ (ZMod.stdAddChar (N := q₁)) = gaussSum ψ₂ (ZMod.stdAddChar (N := q₂)) := by
  subst h
  unfold gaussSum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← ZMod.natCast_zmod_val x, hψ x.val]

private lemma norm_gaussSum_one_of_squarefree_aux (m : ℕ) :
    ∀ [NeZero m], Squarefree m →
      ‖gaussSum (1 : A18.Ch m) (ZMod.stdAddChar (N := m))‖ = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm_nz hm
    by_cases hm1 : m = 1
    · subst hm1
      have h1 : gaussSum (1 : A18.Ch 1) (ZMod.stdAddChar (N := 1)) = 1 := by
        unfold gaussSum
        rw [Finset.univ_unique, Finset.sum_singleton]
        have hdef1 : (default : ZMod 1) = 1 := Subsingleton.elim _ _
        have hdef0 : (default : ZMod 1) = 0 := Subsingleton.elim _ _
        change (1 : A18.Ch 1) (default : ZMod 1) * ZMod.stdAddChar (N := 1) (default : ZMod 1) = 1
        rw [show (1 : A18.Ch 1) (default : ZMod 1) = 1 by rw [hdef1, map_one],
          show ZMod.stdAddChar (N := 1) (default : ZMod 1) = 1 by rw [hdef0, AddChar.map_zero_eq_one],
          one_mul]
      rw [h1, norm_one]
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      set k := m / p
      have hm_eq : p * k = m := Nat.mul_div_cancel' hp_dvd
      have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0, mul_zero] at hm_eq
        exact NeZero.ne m hm_eq.symm
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero k := ⟨hk_ne⟩
      have : NeZero (p * k) := ⟨Nat.mul_ne_zero hp.ne_zero hk_ne⟩
      have hsq_pk : Squarefree (p * k) := hm_eq.symm ▸ hm
      have hcop : p.Coprime k := (Nat.squarefree_mul_iff.mp hsq_pk).1
      have hsq_k : Squarefree k := (Nat.squarefree_mul_iff.mp hsq_pk).2.2
      have hk_lt : k < m := Nat.div_lt_self (NeZero.pos m) hp.one_lt
      have hfac := gaussSum_changeLevel_mul_of_coprime hcop (1 : A18.Ch p)
      rw [DirichletCharacter.changeLevel_one] at hfac
      have hsub : gaussSum (1 : A18.Ch m) (ZMod.stdAddChar (N := m)) =
          gaussSum (1 : A18.Ch (p * k)) (ZMod.stdAddChar (N := p * k)) := by
        refine gaussSum_eq_of_mod_eq hm_eq.symm _ _ fun n => ?_
        by_cases hn : n.Coprime m
        · have hn' : n.Coprime (p * k) := hm_eq.symm ▸ hn
          rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n m).mpr hn),
            MulChar.one_apply ((ZMod.isUnit_iff_coprime n (p * k)).mpr hn')]
        · have hn' : ¬ n.Coprime (p * k) := hm_eq.symm ▸ hn
          rw [MulChar.map_nonunit (1 : A18.Ch m) (by rwa [ZMod.isUnit_iff_coprime]),
            MulChar.map_nonunit (1 : A18.Ch (p * k)) (by rwa [ZMod.isUnit_iff_coprime])]
      rw [hsub, hfac, norm_mul, norm_mul]
      have hk_unit : IsUnit (k : ZMod p) := (ZMod.isUnit_iff_coprime k p).mpr hcop.symm
      rw [MulChar.one_apply hk_unit, norm_one, one_mul, gaussSum_one_prime hp, norm_neg,
        norm_one, one_mul]
      exact @ih k hk_lt ⟨hk_ne⟩ hsq_k

/-- For squarefree `m ≥ 1`, the principal Gauss sum modulo `m` has norm `1`. -/
theorem norm_gaussSum_one_of_squarefree {m : ℕ} [NeZero m] (hm : Squarefree m) :
    ‖gaussSum (1 : A18.Ch m) (ZMod.stdAddChar (N := m))‖ = 1 :=
  norm_gaussSum_one_of_squarefree_aux m hm

/-- Exact norm of the Gauss sum of any Dirichlet character `ψ` modulo `q` (`q ≥ 1`):
it equals `√(ψ.conductor)` if `q / ψ.conductor` is squarefree and coprime to `ψ.conductor`,
and `0` otherwise. -/
theorem norm_gaussSum_eq_or_zero {q : ℕ} [NeZero q] (ψ : A18.Ch q) :
    ‖gaussSum ψ (ZMod.stdAddChar (N := q))‖ =
      if Squarefree (q / ψ.conductor) ∧ ψ.conductor.Coprime (q / ψ.conductor)
      then Real.sqrt (ψ.conductor : ℝ) else 0 := by
  set d := ψ.conductor with hd_def
  set m := q / d with hm_def
  have hd_dvd : d ∣ q := ψ.conductor_dvd_level
  have hq_eq : d * m = q := Nat.mul_div_cancel' hd_dvd
  have hd_ne : d ≠ 0 := ψ.conductor_ne_zero
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hq_eq
    exact NeZero.ne q hq_eq.symm
  have : NeZero d := ⟨hd_ne⟩
  have : NeZero m := ⟨hm_ne⟩
  have : NeZero (d * m) := ⟨Nat.mul_ne_zero hd_ne hm_ne⟩
  split_ifs with hcond
  · rcases hcond with ⟨hsq, hcop⟩
    have hprim : ψ.primitiveCharacter.IsPrimitive := ψ.primitiveCharacter_isPrimitive
    have hfac := gaussSum_changeLevel_mul_of_coprime hcop ψ.primitiveCharacter
    have heq : gaussSum ψ (ZMod.stdAddChar (N := q)) =
        gaussSum (DirichletCharacter.changeLevel (Nat.dvd_mul_right d m) ψ.primitiveCharacter)
          (ZMod.stdAddChar (N := d * m)) := by
      refine gaussSum_eq_of_mod_eq hq_eq.symm _ _ fun n => ?_
      by_cases hn : n.Coprime q
      · have hn' : n.Coprime (d * m) := hq_eq.symm ▸ hn
        have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
        have hu' : IsUnit (n : ZMod (d * m)) := (ZMod.isUnit_iff_coprime n (d * m)).mpr hn'
        have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ.primitiveCharacter
          ψ.conductor_dvd_level hu.unit
        have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ.primitiveCharacter
          (Nat.dvd_mul_right d m) hu'.unit
        rw [ψ.changeLevel_primitiveCharacter, hu.unit_spec] at h1
        rw [hu'.unit_spec] at h2
        rw [h1, h2, ZMod.cast_natCast ψ.conductor_dvd_level,
          ZMod.cast_natCast (Nat.dvd_mul_right d m)]
      · have hn' : ¬ n.Coprime (d * m) := hq_eq.symm ▸ hn
        rw [MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime]),
          MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    rw [heq, hfac, norm_mul, norm_mul]
    have hm_unit : IsUnit (m : ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr hcop.symm
    rw [← hm_unit.unit_spec, ψ.primitiveCharacter.unit_norm_eq_one hm_unit.unit, one_mul,
      norm_gaussSum_primitive hprim, norm_gaussSum_one_of_squarefree hsq, mul_one]
  · -- Either `¬ Squarefree m` or `¬ d.Coprime m`; in both cases `∃ p` prime with `p^2 ∣ q` and `d ∣ q / p`
    have hex : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ q ∧ d ∣ q / p := by
      by_cases hsq : Squarefree m
      · have hncop : ¬ d.Coprime m := fun hc => hcond ⟨hsq, hc⟩
        have hgcd : Nat.gcd d m ≠ 1 := by rwa [Nat.coprime_iff_gcd_eq_one] at hncop
        obtain ⟨p, hp, hp_gcd⟩ := Nat.exists_prime_and_dvd hgcd
        have hp_d : p ∣ d := dvd_trans hp_gcd (Nat.gcd_dvd_left d m)
        have hp_m : p ∣ m := dvd_trans hp_gcd (Nat.gcd_dvd_right d m)
        refine ⟨p, hp, ?_, ?_⟩
        · rw [← hq_eq, sq]
          exact mul_dvd_mul hp_d hp_m
        · rw [← hq_eq, Nat.mul_div_assoc d hp_m]
          exact dvd_mul_right d (m / p)
      · rw [Nat.squarefree_iff_prime_squarefree] at hsq
        push Not at hsq
        obtain ⟨p, hp, hp2_m⟩ := hsq
        have hp_m : p ∣ m := dvd_trans (dvd_mul_left p p) hp2_m
        refine ⟨p, hp, ?_, ?_⟩
        · rw [← hq_eq, sq]
          exact dvd_mul_of_dvd_right hp2_m d
        · rw [← hq_eq, Nat.mul_div_assoc d hp_m]
          exact dvd_mul_right d (m / p)
    obtain ⟨p, hp, hp2, hdp⟩ := hex
    rw [gaussSum_eq_zero_of_prime_sq_dvd ψ hp hp2 hdp, norm_zero]

/-- Upper bound `‖gaussSum ψ stdAddChar‖ ≤ √(ψ.conductor)` for any `q ≥ 1` and `ψ : A18.Ch q`. -/
theorem norm_gaussSum_le_sqrt_conductor {q : ℕ} [NeZero q] (ψ : A18.Ch q) :
    ‖gaussSum ψ (ZMod.stdAddChar (N := q))‖ ≤ Real.sqrt (ψ.conductor : ℝ) := by
  rw [norm_gaussSum_eq_or_zero]
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

/-- **Main Theorem (G34)**: For `q ≥ 1`, `h : 1 ∣ q`, reduced rational `β = a / q` with
`gcd(a, q) = 1` (all `q = 1` and `conductor = 1` cases included), and any `χ : A18.Ch q`,
`‖A18.coef h (A18.phase h (a / q)) χ‖ ≤ √(χ.conductor) / φ(q)`. -/
theorem norm_coef_phase_le {q : ℕ} [NeZero q] (h : 1 ∣ q) {a : ℕ} (ha : a.Coprime q)
    (χ : A18.Ch q) :
    ‖A18.coef h (A18.phase h ((a : ℝ) / (q : ℝ))) χ‖ ≤
      Real.sqrt (χ.conductor : ℝ) / (q.totient : ℝ) := by
  rw [coef_phase_eq_gaussSum_div h a χ, norm_div, Complex.norm_natCast,
    norm_gaussSum_mulShift_of_coprime ha χ⁻¹]
  have hphi : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  refine div_le_div_of_nonneg_right ?_ hphi
  rw [← conductor_inv χ]
  exact norm_gaussSum_le_sqrt_conductor χ⁻¹

/-- Exact norm formula for `A18.coef h (A18.phase h (a / q)) χ`. -/
theorem norm_coef_phase_eq_or_zero {q : ℕ} [NeZero q] (h : 1 ∣ q) {a : ℕ} (ha : a.Coprime q)
    (χ : A18.Ch q) :
    ‖A18.coef h (A18.phase h ((a : ℝ) / (q : ℝ))) χ‖ =
      if Squarefree (q / χ.conductor) ∧ χ.conductor.Coprime (q / χ.conductor)
      then Real.sqrt (χ.conductor : ℝ) / (q.totient : ℝ) else 0 := by
  rw [coef_phase_eq_gaussSum_div h a χ, norm_div, Complex.norm_natCast,
    norm_gaussSum_mulShift_of_coprime ha χ⁻¹, norm_gaussSum_eq_or_zero χ⁻¹, conductor_inv χ]
  split_ifs <;> simp

/-- The principal Dirichlet character modulo `q` (`q ≥ 1`) has conductor `1`. -/
theorem conductor_principal {q : ℕ} [NeZero q] :
    (1 : A18.Ch q).conductor = 1 :=
  DirichletCharacter.conductor_one

/-- **Principal Character Corollary (G34)**: For `q ≥ 1`, `h : 1 ∣ q`, and `gcd(a, q) = 1`,
`‖A18.coef h (A18.phase h (a / q)) 1‖ ≤ 1 / φ(q)`. -/
theorem norm_coef_phase_principal_le {q : ℕ} [NeZero q] (h : 1 ∣ q) {a : ℕ} (ha : a.Coprime q) :
    ‖A18.coef h (A18.phase h ((a : ℝ) / (q : ℝ))) 1‖ ≤ 1 / (q.totient : ℝ) := by
  have hbound := norm_coef_phase_le h ha (1 : A18.Ch q)
  rwa [conductor_principal, Nat.cast_one, Real.sqrt_one] at hbound

/-- Equivalent form for `A18.C h (a / q)` via `A18.principal`. -/
theorem norm_C_phase_le {q : ℕ} [NeZero q] (h : 1 ∣ q) {a : ℕ} (ha : a.Coprime q) :
    ‖A18.C h ((a : ℝ) / (q : ℝ))‖ ≤ 1 / (q.totient : ℝ) := by
  rw [← A18.principal h ((a : ℝ) / (q : ℝ))]
  exact norm_coef_phase_principal_le h ha

end G34
