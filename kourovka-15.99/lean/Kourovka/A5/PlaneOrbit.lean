import Kourovka.SemidirectIso
import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Field.Basic

/-! A7. Fixed-point-free prime-order actions and the orbit of embeddings. -/
namespace Kourovka1599.PlaneOrbit
open Subgroup Finset

variable {G A : Type*} [Group G] [Group A] {x : ℕ} [hp : Fact x.Prime]

omit hp in
private theorem primeGroup {H : Type*} [Group H] (h : Nat.card H = x) : IsPGroup x H :=
  IsPGroup.of_card (n := 1) (by simpa using h)

section Action
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
  (π : G →* (W ≃ₗ[F] W))
  (free : ∀ g : G, orderOf g = x → ∀ v : W, π g v = v → v = 0)

include free in
omit hp in
private theorem lineSum (g : G) (hg : orderOf g = x) (v : W) :
    ∑ r ∈ range x, π (g ^ r) v = 0 := by
  apply free g hg
  rw [map_sum]
  simp_rw [← LinearEquiv.mul_apply, ← map_mul, ← pow_succ']
  apply add_right_cancel (b := v)
  let f := fun r : ℕ => π (g ^ r) v
  have he : f x = f 0 := by unfold f; rw [← hg, pow_orderOf_eq_one, pow_zero]
  have h := (sum_range_succ' f x).symm.trans (sum_range_succ f x)
  rw [he] at h
  simpa [f] using h

include free in
private theorem subgroupSum (L : Subgroup G) [Fintype L] (hc : Nat.card L = x) (v : W) :
    ∑ l : L, π l.val v = 0 := by
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := L) x (by rw [hc])
  apply free a.val ((orderOf_coe a).trans ha)
  rw [map_sum]
  simp_rw [← LinearEquiv.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft a) (fun l : L => π l.val v)

variable [Finite G] [Nontrivial W] (hchar : (x : F) ≠ 0)

include free hchar in
/-- A prime-order element centralizing a subgroup of the same prime order belongs to it. -/
theorem mem_of_commute (L : Subgroup G) (hc : Nat.card L = x) (u : G)
    (hu : orderOf u = x) (comm : ∀ l : L, Commute u l.val) : u ∈ L := by
  classical
  by_contra hout
  let := Fintype.ofFinite L
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have ho (l : L) : orderOf (u * l.val) = x := by
    apply orderOf_eq_prime
    · have hl : l ^ x = 1 := by rw [← hc]; exact pow_card_eq_one'
      rw [(comm l).mul_pow, (orderOf_eq_prime_iff.mp hu).1, ← Subgroup.coe_pow, hl, Subgroup.coe_one, one_mul]
    · intro e
      exact hout ((mul_eq_one_iff_eq_inv.mp e).symm ▸ L.inv_mem l.property)
  have hz : ∑ l : L, ∑ r ∈ range x, π ((u * l.val) ^ r) v = 0 :=
    sum_eq_zero fun l _ => lineSum π free _ (ho l) v
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr hp.out.pos)] at hz
  · have hcard : Fintype.card L = x := Nat.card_eq_fintype_card.symm.trans hc
    have hn : (x : F) • v = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      simpa [hcard] using hz
    exact hv ((smul_eq_zero.mp hn).resolve_left hchar)
  · intro r hr hr0
    have hcop := hp.out.coprime_iff_not_dvd.mpr
      (fun d => (mem_range.mp hr).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) d))
    let e := (primeGroup hc).powEquiv hcop
    calc
      _ = ∑ l : L, π (u ^ r) (π (e l).val v) := by
        apply sum_congr rfl
        intro l _
        rw [(comm l).mul_pow, map_mul, LinearEquiv.mul_apply]
        rfl
      _ = π (u ^ r) (∑ l : L, π l.val v) := by
        rw [← map_sum, e.sum_comp (fun l : L => π l.val v)]
      _ = 0 := by rw [subgroupSum π free L hc, map_zero]

include free hchar in
/-- Ambient formulation, valid inside any x-subgroup. -/
theorem unique_in_pgroup (S : Subgroup G) (hs : IsPGroup x S)
    {L M : Subgroup G} (hl : L ≤ S) (hm : M ≤ S)
    (cl : Nat.card L = x) (cm : Nat.card M = x) : L = M := by
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le (cl.symm ▸ hp.out.one_lt : 1 < Nat.card L) (card_le_of_le hl))
  have : Nontrivial (center S) := hs.center_nontrivial
  have d := ((hs.to_subgroup (center S)).card_eq_or_dvd).resolve_left
    (ne_of_gt Finite.one_lt_card)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' x d
  let u : G := z.val.val
  have hu : orderOf u = x := (orderOf_coe z.val).trans ((orderOf_coe z).trans hz)
  have key (H : Subgroup G) (h : H ≤ S) (c : Nat.card H = x) : zpowers u = H := by
    apply eq_of_le_of_card_ge _ (by rw [Nat.card_zpowers, hu, c])
    apply zpowers_le.mpr
    apply mem_of_commute π free hchar H c u hu
    intro l
    exact congrArg S.subtype ((mem_center_iff.mp z.property ⟨l.val, h l.property⟩).symm)
  exact (key L hl cl).symm.trans (key M hm cm)

include free hchar in
theorem sylow_unique (S : Sylow x G) {L M : Subgroup G}
    (hl : L ≤ S.toSubgroup) (hm : M ≤ S.toSubgroup)
    (cl : Nat.card L = x) (cm : Nat.card M = x) : L = M :=
  unique_in_pgroup π free hchar _ S.isPGroup' hl hm cl cm

include free hchar in
theorem conjugate {L M : Subgroup G} (cl : Nat.card L = x) (cm : Nat.card M = x) :
    ∃ g : G, L.map (MulAut.conj g).toMonoidHom = M := by
  obtain ⟨P, hP⟩ := (primeGroup cl).exists_le_sylow
  obtain ⟨Q, hQ⟩ := (primeGroup cm).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  refine ⟨g, sylow_unique π free hchar Q ?_ hQ ?_ cm⟩
  · rw [← hg, Sylow.coe_subgroup_smul]
    exact map_mono hP
  · rw [card_map_of_injective (MulAut.conj g).injective, cl]

include free hchar in
theorem single_class (d : x ∣ Nat.card G) :
    ∃ L : Subgroup G, Nat.card L = x ∧ ∀ M : Subgroup G, Nat.card M = x →
      ∃ g : G, L.map (MulAut.conj g).toMonoidHom = M := by
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' x d
  have c := (Nat.card_zpowers a).trans ha
  exact ⟨_, c, fun _ h => conjugate π free hchar c h⟩
end Action

private theorem faithful {f : A →* G} (ca : Nat.card A = x) (hf : f ≠ 1) :
    Function.Injective f := by
  have : IsSimpleGroup A := isSimpleGroup_of_prime_card ca
  exact f.ker_eq_bot_iff.mp ((Subgroup.Normal.eq_bot_or_eq_top f.ker).resolve_right
    (fun h => hf (MonoidHom.ker_eq_top_iff.mp h)))

/-- Keep the conjugator fixed. The parameter automorphism accounts for the
choice of generator of the source. -/
theorem image_iff {f k : A →* G} (ca : Nat.card A = x) (hf : f ≠ 1) (hk : k ≠ 1)
    (g : G) :
    f.range.map (MulAut.conj g).toMonoidHom = k.range ↔
      ∃ β : MulAut A, ∀ a, k (β a) = MulAut.conj g (f a) := by
  let t := (MulAut.conj g).toMonoidHom.comp f
  rw [← MonoidHom.range_comp]
  change t.range = k.range ↔ ∃ β : MulAut A, ∀ a, k (β a) = t a
  constructor
  · intro h
    have ht : Function.Injective t := (MulAut.conj g).injective.comp (faithful ca hf)
    let e := (MonoidHom.ofInjective ht).trans (MulEquiv.subgroupCongr h)
    let d := MonoidHom.ofInjective (faithful ca hk)
    refine ⟨e.trans d.symm, fun a => ?_⟩
    exact congrArg Subtype.val (d.apply_symm_apply (e a))
  · rintro ⟨β, h⟩
    ext y
    rw [MonoidHom.mem_range, MonoidHom.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨β a, h a⟩
    · rintro ⟨a, rfl⟩
      exact ⟨β.symm a, by rw [← h, β.apply_symm_apply]⟩

variable {K : Type*} [Group K]

theorem image_iff_compatible {ρ σ : A →* MulAut K} (ca : Nat.card A = x)
    (hr : ρ ≠ 1) (hs : σ ≠ 1) (α : MulAut K) :
    ρ.range.map (MulAut.conj α).toMonoidHom = σ.range ↔
      ∃ β : MulAut A, A3.Compatible ρ σ α β := by
  rw [image_iff ca hr hs]
  rfl

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [Nontrivial W]

theorem hom_orbit [Finite G] (π : G →* (W ≃ₗ[F] W))
    (free : ∀ g : G, orderOf g = x → ∀ v : W, π g v = v → v = 0)
    (hchar : (x : F) ≠ 0) {f k : A →* G} (ca : Nat.card A = x)
    (hf : f ≠ 1) (hk : k ≠ 1) :
    ∃ (g : G) (β : MulAut A), ∀ a, k (β a) = MulAut.conj g (f a) := by
  have card (r : A →* G) (hr : r ≠ 1) : Nat.card r.range = x :=
    (Nat.card_congr (MonoidHom.ofInjective (faithful ca hr)).toEquiv.symm).trans ca
  obtain ⟨g, h⟩ := conjugate π free hchar (card f hf) (card k hk)
  exact ⟨g, (image_iff ca hf hk g).mp h⟩

theorem compatible [Finite K] (π : MulAut K →* (W ≃ₗ[F] W))
    (free : ∀ g : MulAut K, orderOf g = x → ∀ v : W, π g v = v → v = 0)
    (hchar : (x : F) ≠ 0) {ρ σ : A →* MulAut K} (ca : Nat.card A = x)
    (hr : ρ ≠ 1) (hs : σ ≠ 1) :
    ∃ (α : MulAut K) (β : MulAut A), A3.Compatible ρ σ α β :=
  hom_orbit π free hchar ca hr hs

end Kourovka1599.PlaneOrbit
