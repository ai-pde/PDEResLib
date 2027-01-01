import PDEResLib.Toolkit.FunctionSpaces.BMO.Hardy.CZDecomposition
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The atomic Hardy space `H¹(ℝⁿ)` and Fefferman's duality `(H¹)* = BMO`

An **atom** is a function `a` supported in a cube `Q` with `|a| ≤ |Q|⁻¹` and `∫ a = 0`
(so `‖a‖_{L¹} ≤ 1`). The **atomic Hardy space** is the space of `L¹` sums `Σ λ_j a_j`,
`Σ |λ_j| < ∞`, with norm `inf Σ |λ_j|`: formally `ℓ¹(atoms)` modulo the kernel of the summation map
`atomSum : ℓ¹(atoms) →L L¹` (a Banach space by Mathlib's quotient theory).

## Main statements

* `H1.toL1` — the inclusion `H¹ → L¹` (injective, norm `≤ 1`);
* `pairing` — every `b ∈ BMO` defines `f ↦ ∫ f b` on `H¹` (on atoms `|∫ a b| = |∫_Q a (b − b_Q)| ≤
  ‖b‖_BMO`), well defined modulo constants since `∫ f = 0`;
* `fefferman` — **Fefferman's duality**: `pairing` is an isomorphism of Banach spaces
  `BMO/constants ≃L (H¹)*` (surjectivity: restrict a functional to `L²₀(Q)` for each cube, represent
  it by Riesz, glue modulo constants).

## Proof

* The pairing vanishes on `ker atomSum` by truncation: for bounded `b_N = max (−N) (min b N)` the
  pairing is the `L¹`–`L^∞` integral, `|∫ a b_N| ≤ ‖b‖_BMO`, and `N → ∞` by dominated convergence
  (`functional_eq_zero_of_atomSum_eq_zero`).
* Injectivity, with `‖b‖_BMO ≤ 2 ‖⟨b, ·⟩‖`: test against the sign atoms `sign (b − b_Q) − mean`
  (`seminorm_le_of_forall_isAtom`).
* Surjectivity: bounded mean-zero functions on `cube 0 (2^k)` lie in `H¹` with
  `‖h‖_{H¹} ≤ C_k ‖h‖₂` (`exists_H1_of_sq`, by iterated Calderón–Zygmund decompositions,
  `Toolkit/FunctionSpaces/BMO/Hardy/CZDecomposition.lean`); so `ℓ` is `L²`-bounded there, and
  Hahn–Banach plus Riesz give `β_k ∈ L²` representing `ℓ` on the atoms of the cube (`exists_rep`).
  Normalized by their mean over `cube 0 1`, the `β_k` are compatible and glue to `b ∈ BMO` with
  `⟨b, ·⟩ = ℓ` on atoms, hence everywhere (`H1.ext`).

The atomic `H¹` coincides with the real-variable `H¹` (maximal function or Riesz transforms) by the
Coifman–Latter atomic decomposition, which is not formalized here.
-/

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace BMO

variable {n : ℕ}

/-- `a` is an atom for the cube `cube c r`. -/
structure IsAtom (a : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Prop where
  /-- The half-side of the cube is positive. -/
  pos : 0 < r
  /-- The atom is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable a
  /-- The atom is supported in the cube. -/
  support_subset : Function.support a ⊆ cube c r
  /-- The atom is bounded by the inverse of the volume of the cube. -/
  abs_le : ∀ x, |a x| ≤ (volume.real (cube c r))⁻¹
  /-- The atom has mean zero. -/
  integral_eq_zero : ∫ x, a x = 0

variable (n) in
/-- The atoms, as elements of `L¹(ℝⁿ)`. -/
def Atom : Type :=
  {f : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) //
    ∃ (a : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      IsAtom a c r ∧ (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] a}

/-- Equality of atoms is decidable, classically. -/
noncomputable instance : DecidableEq (Atom n) := Classical.decEq _

namespace IsAtom

variable {a : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}

/-- An atom is `|Q|⁻¹`-bounded and mean-zero on its cube. -/
theorem bddMeanZero (ha : IsAtom a c r) : BddMeanZero a c r (volume.real (cube c r))⁻¹ :=
  ⟨ha.pos, ha.stronglyMeasurable.aestronglyMeasurable, ha.support_subset,
    ae_of_all _ ha.abs_le, ha.integral_eq_zero⟩

/-- The `L¹` norm of an atom is at most `1`. -/
theorem lintegral_enorm_le_one (ha : IsAtom a c r) : ∫⁻ x, ‖a x‖ₑ ≤ 1 := by
  have hQ := volume_real_cube_pos c ha.pos
  calc ∫⁻ x, ‖a x‖ₑ
      ≤ ∫⁻ x, (cube c r).indicator (fun _ ↦ ENNReal.ofReal (volume.real (cube c r))⁻¹) x := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ cube c r
        · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (ha.abs_le x)
        · rw [Set.indicator_of_notMem hx, Function.notMem_support.mp fun h ↦ hx
            (ha.support_subset h), eNorm_zero]
    _ = 1 := by
      rw [lintegral_indicator_const (measurableSet_cube c r), ← ofReal_measureReal
        (volume_cube_lt_top c ha.pos.le).ne, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ hQ.ne', ENNReal.ofReal_one]

end IsAtom

/-- An atom has norm at most `1` as an element of `L¹`. -/
theorem Atom.norm_le_one (a : Atom n) :
    ‖(a.val : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖ ≤ 1 := by
  obtain ⟨φ, c, r, ha, hae⟩ := a.property
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    eLpNorm_one_eq_lintegral_eNorm ha.stronglyMeasurable.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (ha.lintegral_enorm_le_one.trans_eq
    ENNReal.ofReal_one.symm)

variable (n) in
/-- The summation map `(λ_a) ↦ Σ λ_a a`, `ℓ¹(atoms) → L¹`. -/
def atomSum : lp (fun _ : Atom n ↦ ℝ) 1 →L[ℝ] Lp ℝ 1
    (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (lp.tsumCLM ℝ (Atom n) (Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))).comp
    (lp.mapCLM 1 (fun a ↦ ContinuousLinearMap.toSpanSingleton ℝ a.val) zero_le_one fun a ↦ by
      rw [ContinuousLinearMap.norm_toSpanSingleton]; exact a.norm_le_one)

/-- The sum map sends a coefficient sequence `x` to `∑ x_a a`. -/
theorem atomSum_apply (x : lp (fun _ : Atom n ↦ ℝ) 1) : atomSum n x = ∑' a, x a • a.val :=
  rfl

/-- The sum map sends the unit sequence at an atom to that atom. -/
theorem atomSum_single (a : Atom n) : atomSum n (lp.single 1 a 1) = a.val := by
  rw [atomSum_apply, tsum_eq_single a fun b hb ↦ by rw [lp.single_apply_ne 1 a 1 hb, zero_smul],
    lp.single_apply_self, one_smul]

variable (n) in
/-- The **atomic Hardy space** `H¹(ℝⁿ)`. -/
abbrev H1 : Type := lp (fun _ : Atom n ↦ ℝ) 1 ⧸ LinearMap.ker (atomSum n).toLinearMap

/-- The kernel of the atomic sum is closed. -/
instance (n : ℕ) : IsClosed ((LinearMap.ker (atomSum n).toLinearMap : Submodule ℝ _) :
    Set (lp (fun _ : Atom n ↦ ℝ) 1)) :=
  (atomSum n).isClosed_ker

/-- `H¹` is a normed space (the kernel of `atomSum` is closed); stated for `H1 n` directly so that
instance search finds it under the `StrongDual`. -/
instance (n : ℕ) : NormedAddCommGroup (H1 n) := Submodule.Quotient.normedAddCommGroup _

/-- The normed space structure of `H¹`, a quotient of `ℓ¹`. -/
instance (n : ℕ) : NormedSpace ℝ (H1 n) := Submodule.Quotient.normedSpace _ ℝ

/-- The inclusion `H¹ → L¹`. -/
def H1.toL1 : H1 n →L[ℝ] Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (LinearMap.ker (atomSum n).toLinearMap).liftQL (atomSum n) le_rfl

/-- The embedding of `H¹` into `L¹` on the class of a coefficient sequence. -/
theorem H1.toL1_mk (x : lp (fun _ : Atom n ↦ ℝ) 1) :
    H1.toL1 (Submodule.Quotient.mk x : H1 n) = atomSum n x :=
  rfl

/-- The embedding of `H¹` into `L¹` is injective. -/
theorem H1.toL1_injective : Function.Injective (H1.toL1 (n := n)) :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)

/-- The quotient norm: `‖liftQ g x‖ ≤ ‖g‖ ‖x‖`. -/
theorem norm_liftQL_apply_le {M N : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    [SeminormedAddCommGroup N] [NormedSpace ℝ N] {S : Submodule ℝ M} (g : M →L[ℝ] N)
    (h : S ≤ g.ker) (x : M ⧸ S) :
    ‖S.liftQL g h x‖ ≤ ‖g‖ * ‖x‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨y, rfl, hy⟩ := Submodule.Quotient.norm_mk_lt x (show 0 < ε / (‖g‖ + 1) by positivity)
  have hε' : ‖g‖ * (ε / (‖g‖ + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg g]
  calc ‖S.liftQL g h (Submodule.Quotient.mk y)‖ = ‖g y‖ := rfl
    _ ≤ ‖g‖ * ‖y‖ := g.le_opNorm y
    _ ≤ ‖g‖ * (‖(Submodule.Quotient.mk y : M ⧸ S)‖ + ε / (‖g‖ + 1)) := by gcongr
    _ < ‖g‖ * ‖(Submodule.Quotient.mk y : M ⧸ S)‖ + ε := by rw [mul_add]; linarith

/-- The sum map from `ℓ¹` to `L¹` has norm at most `1`. -/
theorem norm_atomSum_le : ‖atomSum n‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    lp.norm_tsumCLM_le).trans (lp.norm_mapCLM_le _ _ _ _))

/-- The embedding of `H¹` into `L¹` does not increase the norm. -/
theorem H1.norm_toL1_le (x : H1 n) : ‖H1.toL1 x‖ ≤ ‖x‖ :=
  (norm_liftQL_apply_le _ _ x).trans (mul_le_of_le_one_left (norm_nonneg _) norm_atomSum_le)

/-- An element of `H¹` is determined by its `L¹` function. -/
theorem H1.eq_of_toL1_ae_eq {x y : H1 n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hx : (H1.toL1 x : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f)
    (hy : (H1.toL1 y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f) : x = y :=
  H1.toL1_injective (Lp.ext (hx.trans hy.symm))

/-! ### The pairing with `BMO` -/

section Pairing

/-- The truncation `max (−N) (min t N)`. -/
private def trunc (N t : ℝ) : ℝ := max (-N) (min t N)

/-- Truncation at level `N` is continuous. -/
private theorem continuous_trunc (N : ℝ) : Continuous (trunc N) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Truncation is `1`-Lipschitz. -/
private theorem abs_trunc_sub_le (N s t : ℝ) : |trunc N s - trunc N t| ≤ |s - t| := by
  simp only [trunc, max_comm (-N)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- Truncation does not increase the absolute value. -/
private theorem abs_trunc_le {N : ℝ} (hN : 0 ≤ N) (t : ℝ) : |trunc N t| ≤ |t| := by
  have h0 : trunc N 0 = 0 := by simp [trunc, hN]
  simpa [h0] using abs_trunc_sub_le N t 0

/-- The truncations of a fixed number are eventually that number. -/
private theorem trunc_eventually_eq (t : ℝ) : ∀ᶠ N : ℕ in Filter.atTop, trunc N t = t := by
  filter_upwards [Filter.eventually_ge_atTop ⌈|t|⌉₊] with N hN
  have h := (Nat.le_ceil |t|).trans (Nat.cast_le.mpr hN)
  simp only [trunc]
  rw [min_eq_left (le_of_abs_le h), max_eq_right (neg_le_of_abs_le h)]

/-- The product of an atom with a function integrable on cubes is integrable. -/
theorem Atom.integrable_mul (a : Atom n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ c r, 0 < r → IntegrableOn f (cube c r)) :
    Integrable fun x ↦ (a.val : EuclideanSpace ℝ (Fin n) → ℝ) x * f x := by
  obtain ⟨φ, c, r, ha, hae⟩ := a.property
  refine Integrable.congr ?_ (hae.mono fun x hx ↦ congrArg (· * f x) hx.symm)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp
    ((hf c r ha.pos).bdd_mul (c := (volume.real (cube c r))⁻¹)
      ha.stronglyMeasurable.aestronglyMeasurable.restrict (ae_of_all _ fun x ↦ ha.abs_le x))
  exact ha.support_subset (Function.support_mul_subset_left _ _ hx)

/-- Testing `g ∘ f` against an atom, for `f ∈ BMO` and `g` `1`-Lipschitz: `|∫ a (g ∘ f)| ≤ ‖f‖_BMO`
(the oscillation of `g ∘ f` is at most that of `f`). -/
theorem Atom.abs_integral_mul_comp_le (a : Atom n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemBMO f) {g : ℝ → ℝ} (hg : Continuous g) (hgl : ∀ s t, |g s - g t| ≤ |s - t|) :
    |∫ x, (a.val : EuclideanSpace ℝ (Fin n) → ℝ) x * g (f x)| ≤ (seminorm f).toReal := by
  obtain ⟨φ, c, r, ha, hae⟩ := a.property
  have hfQ : IntegrableOn f (cube c r) := MemBMOOn.integrableOn hf c r ha.pos (Set.subset_univ _)
  have hQ := volume_real_cube_pos c ha.pos
  have hgf : IntegrableOn (fun x ↦ g (f x)) (cube c r) := by
    have hc : IntegrableOn (fun _ ↦ |g 0|) (cube c r) :=
      integrableOn_const (volume_cube_lt_top c ha.pos.le).ne
    refine Integrable.mono' (hfQ.norm.add hc)
      (hg.comp_aestronglyMeasurable hfQ.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    simpa [Real.norm_eq_abs] using (abs_sub_abs_le_abs_sub _ _).trans (hgl (f x) 0)
  set m := ⨍ y in cube c r, f y
  have hfm : IntegrableOn (fun x ↦ |f x - m|) (cube c r) :=
    (hfQ.sub (integrableOn_const (volume_cube_lt_top c ha.pos.le).ne)).norm
  calc |∫ x, (a.val : EuclideanSpace ℝ (Fin n) → ℝ) x * g (f x)|
      = |∫ x, φ x * g (f x)| := by
        rw [integral_congr_ae (hae.mono fun x hx ↦ congrArg (· * g (f x)) hx)]
    _ ≤ (volume.real (cube c r))⁻¹ * ∫ x in cube c r, |g (f x) - g m| :=
        ha.bddMeanZero.abs_integral_mul_le hgf _
    _ ≤ (volume.real (cube c r))⁻¹ * ∫ x in cube c r, |f x - m| := by
        refine mul_le_mul_of_nonneg_left (integral_mono ?_ hfm fun x ↦ hgl _ _) (by positivity)
        exact (hgf.sub (integrableOn_const (volume_cube_lt_top c ha.pos.le).ne)).norm
    _ = (meanOsc f (cube c r)).toReal := by
        rw [meanOsc_eq_ofReal ha.pos hfQ, ENNReal.toReal_ofReal (by positivity), inv_mul_eq_div]
    _ ≤ (seminorm f).toReal :=
        ENNReal.toReal_mono (MemBMOOn.seminormOn_lt_top hf).ne
          (meanOsc_le_seminormOn ha.pos (Set.subset_univ _))

/-- The coefficients `a ↦ ∫ a b` of `b ∈ BMO`. -/
def coeffs (b : Space n ℝ) (a : Atom n) : ℝ :=
  ∫ x, (a.val : EuclideanSpace ℝ (Fin n) → ℝ) x * b.toFun x

/-- The product of an atom and a `BMO` function is integrable. -/
theorem integrable_atom_mul_toFun (a : Atom n) (b : Space n ℝ) :
    Integrable fun x ↦ (a.val : EuclideanSpace ℝ (Fin n) → ℝ) x * b.toFun x :=
  a.integrable_mul fun c r hr ↦ MemBMOOn.integrableOn b.memBMO c r hr (Set.subset_univ _)

/-- The pairing of an atom with a `BMO` function is bounded by the `BMO` seminorm. -/
theorem abs_coeffs_le (b : Space n ℝ) (a : Atom n) : |coeffs b a| ≤ ‖b‖ := by
  rw [Space.norm_def, coeffs]
  exact a.abs_integral_mul_comp_le b.memBMO (g := fun t ↦ t) continuous_id fun _ _ ↦ le_rfl

/-- `b ↦ (∫ a b)_a`, a bounded linear map `BMO → ℓ^∞(atoms)`. -/
def coeffsCLM : Space n ℝ →L[ℝ] lp (fun _ : Atom n ↦ ℝ) ∞ :=
  LinearMap.mkContinuous
    { toFun b := ⟨coeffs b, memℓp_infty ⟨‖b‖, by
        rintro _ ⟨a, rfl⟩; exact (Real.norm_eq_abs _).trans_le (abs_coeffs_le b a)⟩⟩
      map_add' b b' := by
        ext a
        simp only [FunLike.coe_add, Pi.add_apply]
        change coeffs (b + b') a = coeffs b a + coeffs b' a
        rw [coeffs, coeffs, coeffs, ← integral_add (integrable_atom_mul_toFun a b)
          (integrable_atom_mul_toFun a b')]
        exact integral_congr_ae ((Space.toFun_add b b').mono fun x hx ↦ by
          simp only [hx, Pi.add_apply]; ring)
      map_smul' t b := by
        ext a
        simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        change coeffs (t • b) a = t * coeffs b a
        rw [coeffs, coeffs, ← integral_const_mul]
        exact integral_congr_ae ((Space.toFun_smul t b).mono fun x hx ↦ by
          simp only [hx, Pi.smul_apply, smul_eq_mul]; ring) }
    1 fun b ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg b) fun a ↦
        (Real.norm_eq_abs _).trans_le (abs_coeffs_le b a)

/-- The coefficients `coeffs b a` as values of the linear map `coeffsCLM`. -/
theorem coeffsCLM_apply (b : Space n ℝ) (a : Atom n) : coeffsCLM b a = coeffs b a := rfl

/-- The pairing `ℓ^∞ × ℓ¹ → ℝ`, `(c, λ) ↦ Σ c_a λ_a`. -/
private def dualP : lp (fun _ : Atom n ↦ ℝ) ∞ →L[ℝ] StrongDual ℝ (lp (fun _ : Atom n ↦ ℝ) 1) :=
  lp.dualPairing ∞ 1 (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ) (K := 1)
    fun _ ↦ by simp

/-- The duality map between `ℓ^∞` and `ℓ¹` has norm at most `1`. -/
private theorem norm_dualP_le : ‖(dualP (n := n))‖ ≤ 1 :=
  (lp.norm_dualPairing _ _).trans_eq NNReal.coe_one

/-- The functional `λ ↦ Σ λ_a ∫ a b` on `ℓ¹(atoms)`. -/
def functional : Space n ℝ →L[ℝ] StrongDual ℝ (lp (fun _ : Atom n ↦ ℝ) 1) :=
  dualP.comp coeffsCLM

/-- The functional of a `BMO` function `b` on `ℓ¹`: `x ↦ ∑ ⟨b, a⟩ x_a`. -/
theorem functional_apply (b : Space n ℝ) (x : lp (fun _ : Atom n ↦ ℝ) 1) :
    functional b x = ∑' a, coeffs b a * x a := rfl

/-- The functional of `b` on `ℓ¹` is bounded by the `BMO` seminorm of `b`. -/
theorem norm_functional_le (b : Space n ℝ) : ‖functional b‖ ≤ ‖b‖ :=
  calc ‖functional b‖ = ‖dualP (coeffsCLM b)‖ := rfl
    _ ≤ ‖(dualP (n := n))‖ * ‖coeffsCLM b‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (1 * ‖b‖) := mul_le_mul norm_dualP_le ((coeffsCLM (n := n)).le_of_opNorm_le
          (LinearMap.mkContinuous_norm_le _ zero_le_one _) b) (norm_nonneg _) zero_le_one
    _ = ‖b‖ := by ring

/-- A `BMO` function is almost everywhere strongly measurable. -/
theorem Space.aestronglyMeasurable_toFun (b : Space n ℝ) :
    AEStronglyMeasurable b.toFun volume :=
  AEEqFun.aestronglyMeasurable _

/-- The functional of `b` vanishes on the kernel of `atomSum`: if `Σ λ_a a = 0` in `L¹` then
`Σ λ_a ∫ a b = 0`. Truncate `b` at height `N`: the bounded `b_N` pairs continuously with `L¹`, so
`Σ λ_a ∫ a b_N = ∫ (Σ λ_a a) b_N = 0`; let `N → ∞` by dominated convergence (in `x` for each atom,
and in `a` with the bound `|λ_a ∫ a b_N| ≤ |λ_a| ‖b‖_BMO`). -/
theorem functional_eq_zero_of_atomSum_eq_zero (b : Space n ℝ) {x : lp (fun _ : Atom n ↦ ℝ) 1}
    (hx : atomSum n x = 0) : functional b x = 0 := by
  have hb := b.aestronglyMeasurable_toFun
  have hmem : ∀ N : ℕ, MemLp (fun y ↦ trunc N (b.toFun y)) ∞ volume := fun N ↦
    memLp_top_of_bound ((continuous_trunc N).comp_aestronglyMeasurable hb) N
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self N.cast_nonneg) (min_le_right _ _)⟩)
  let Λ : ℕ → Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ := fun N ↦
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing volume 1 ∞).flip (hmem N).toLp
  have hΛ : ∀ N (f : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      Λ N f = ∫ y, f y * trunc N (b.toFun y) := fun N f ↦ by
    simp only [Λ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral,
      ContinuousLinearMap.mul_apply']
    exact integral_congr_ae ((hmem N).coeFn_toLp.mono fun y hy ↦ congrArg (f y * ·) hy)
  have hzero : ∀ N, ∑' a, x a * Λ N a.val = 0 := fun N ↦ by
    have h := (lp.hasSum_single ENNReal.one_ne_top x).map ((Λ N).comp (atomSum n))
      ((Λ N).comp (atomSum n)).continuous
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hx, map_zero] at h
    rw [← h.tsum_eq]
    refine tsum_congr fun a ↦ ?_
    have hs : lp.single 1 a (x a) = x a • lp.single (E := fun _ : Atom n ↦ ℝ) 1 a 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    simp only [Function.comp_apply]
    rw [hs, map_smul, map_smul, atomSum_single, smul_eq_mul]
  have hlim : ∀ a : Atom n, Filter.Tendsto (fun N : ℕ ↦ x a * Λ N a.val) Filter.atTop
      (𝓝 (x a * coeffs b a)) := fun a ↦ by
    refine tendsto_const_nhds.mul ?_
    simp_rw [hΛ]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ |(a.val : EuclideanSpace ℝ (Fin n) → ℝ) y * b.toFun y|)
      (fun N ↦ (Lp.aestronglyMeasurable _).mul
        ((continuous_trunc N).comp_aestronglyMeasurable hb))
      (integrable_atom_mul_toFun a b).abs (fun N ↦ ae_of_all _ fun y ↦ ?_)
      (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_trunc_le N.cast_nonneg _) (abs_nonneg _)
    · filter_upwards [trunc_eventually_eq (b.toFun y)] with N hN
      rw [hN]
  have hbound : ∀ N (a : Atom n), ‖x a * Λ N a.val‖ ≤ ‖x a‖ * ‖b‖ := fun N a ↦ by
    rw [norm_mul, hΛ, Real.norm_eq_abs (∫ _, _)]
    exact mul_le_mul_of_nonneg_left (a.abs_integral_mul_comp_le b.memBMO (continuous_trunc N)
      (abs_trunc_sub_le N)) (norm_nonneg _)
  have hsum : Summable fun a ↦ ‖x a‖ * ‖b‖ := by
    refine Summable.mul_right _ ?_
    simpa using (lp.memℓp x).summable (by simp)
  have h := tendsto_tsum_of_dominated_convergence hsum hlim (Filter.Eventually.of_forall hbound)
  simp only [hzero] at h
  rw [functional_apply]
  simp_rw [mul_comm (coeffs b _)]
  exact tendsto_nhds_unique h tendsto_const_nhds

end Pairing

/-- The functional `f ↦ ∫ f b` on `H¹`, for `b ∈ BMO`. -/
def pairingFun (b : Space n ℝ) : StrongDual ℝ (H1 n) :=
  (LinearMap.ker (atomSum n).toLinearMap).liftQL (functional b)
    fun _ hx ↦ functional_eq_zero_of_atomSum_eq_zero b hx

/-- The pairing of `b` with the class of a coefficient sequence in `H¹`. -/
theorem pairingFun_mk (b : Space n ℝ) (x : lp (fun _ : Atom n ↦ ℝ) 1) :
    pairingFun b (Submodule.Quotient.mk x : H1 n) = functional b x := rfl

/-- The pairing with `b` is bounded by the `BMO` seminorm of `b`. -/
theorem norm_pairingFun_le (b : Space n ℝ) : ‖pairingFun b‖ ≤ ‖b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun x ↦
    (norm_liftQL_apply_le _ _ x).trans
      (mul_le_mul_of_nonneg_right (norm_functional_le b) (norm_nonneg x))

/-- `b ↦ (f ↦ ∫ f b)` on `BMO`, before passing to the quotient by constants. -/
def pairingSpace : Space n ℝ →L[ℝ] StrongDual ℝ (H1 n) :=
  LinearMap.mkContinuous
    { toFun := pairingFun
      map_add' b b' := by
        ext x
        induction x using Submodule.Quotient.induction_on with | _ y => ?_
        rw [add_apply, pairingFun_mk, pairingFun_mk, pairingFun_mk, map_add]
        rfl
      map_smul' t b := by
        ext x
        induction x using Submodule.Quotient.induction_on with | _ y => ?_
        rw [smul_apply, pairingFun_mk, pairingFun_mk, map_smul]
        rfl }
    1 fun b ↦ (norm_pairingFun_le b).trans_eq (one_mul _).symm

/-- The pairing, linear in `b`, on the class of a coefficient sequence. -/
theorem pairingSpace_mk (b : Space n ℝ) (x : lp (fun _ : Atom n ↦ ℝ) 1) :
    pairingSpace b (Submodule.Quotient.mk x : H1 n) = functional b x := rfl

/-- The pairing of `b` with a single atom is its coefficient `coeffs b a`. -/
theorem pairingSpace_mk_single (b : Space n ℝ) (a : Atom n) :
    pairingSpace b (Submodule.Quotient.mk (lp.single 1 a 1) : H1 n) = coeffs b a := by
  rw [pairingSpace_mk, functional_apply,
    tsum_eq_single a fun a' ha' ↦ by rw [lp.single_apply_ne 1 a 1 ha', mul_zero],
    lp.single_apply_self, mul_one]

/-! ### Elements of `H¹` -/

/-- The atom of a function satisfying `IsAtom`. -/
def Atom.ofIsAtom {a : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (ha : IsAtom a c r) : Atom n :=
  ⟨ha.bddMeanZero.integrable.toL1 a, a, c, r, ha, Integrable.coeFn_toL1 _⟩

/-- A bounded mean-zero function on a cube is `B |Q|` times an atom (after modification on a null
set). -/
theorem BddMeanZero.exists_isAtom {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {r B : ℝ} (h : BddMeanZero φ c r B) (hB : 0 < B) :
    ∃ a, IsAtom a c r ∧ φ =ᵐ[volume] fun y ↦ B * volume.real (cube c r) * a y := by
  have hQ := volume_real_cube_pos c h.pos
  set φ' := h.aestronglyMeasurable.mk φ
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := (cube c r).indicator fun y ↦ trunc B (φ' y)
  have hψφ : ψ =ᵐ[volume] φ := by
    filter_upwards [h.aestronglyMeasurable.ae_eq_mk, h.ae_abs_le] with y hy hyB
    by_cases hyQ : y ∈ cube c r
    · simp only [ψ, φ', Set.indicator_of_mem hyQ, ← hy, trunc]
      rw [min_eq_left (le_of_abs_le hyB), max_eq_right (neg_le_of_abs_le hyB)]
    · simp only [ψ, Set.indicator_of_notMem hyQ]
      exact (Function.notMem_support.mp fun h' ↦ hyQ (h.support_subset h')).symm
  have hψB : ∀ y, |ψ y| ≤ B := fun y ↦ by
    by_cases hyQ : y ∈ cube c r
    · simp only [ψ, Set.indicator_of_mem hyQ]
      exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB.le) (min_le_right _ _)⟩
    · simp only [ψ, Set.indicator_of_notMem hyQ, abs_zero]; exact hB.le
  set t := B * volume.real (cube c r)
  have ht : 0 < t := mul_pos hB hQ
  have hψm : StronglyMeasurable ψ :=
    ((continuous_trunc B).comp_stronglyMeasurable
      h.aestronglyMeasurable.stronglyMeasurable_mk).indicator (measurableSet_cube c r)
  refine ⟨fun y ↦ t⁻¹ * ψ y, ⟨h.pos, hψm.const_mul _, fun y hy ↦ ?_, fun y ↦ ?_, ?_⟩,
    hψφ.symm.mono fun y hy ↦ ?_⟩
  · by_contra hyQ
    exact hy (by simp only [ψ, Set.indicator_of_notMem hyQ, mul_zero])
  · rw [abs_mul, abs_inv, abs_of_pos ht]
    calc t⁻¹ * |ψ y| ≤ t⁻¹ * B := by gcongr; exact hψB y
      _ = (volume.real (cube c r))⁻¹ := by
        rw [mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  · rw [integral_const_mul, integral_congr_ae hψφ, h.integral_eq_zero, mul_zero]
  · change φ y = t * (t⁻¹ * ψ y)
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, hy]

/-- An atom has norm at most `1` in `H¹`. -/
theorem H1.norm_mk_single_le (a : Atom n) :
    ‖(Submodule.Quotient.mk (lp.single 1 a 1) : H1 n)‖ ≤ 1 :=
  (Submodule.Quotient.norm_mk_le _ _).trans ((lp.norm_single (by norm_num) _ _).trans norm_one).le

/-- A bounded mean-zero function on a cube is an element `x` of `H¹` with `‖x‖ ≤ B |Q|`, pairing
with `b ∈ BMO` by integration. -/
theorem exists_H1_of_bddMeanZero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {r B : ℝ} (h : BddMeanZero φ c r B) :
    ∃ x : H1 n, H1.toL1 x = h.integrable.toL1 φ ∧ ‖x‖ ≤ B * volume.real (cube c r) ∧
      ∀ b : Space n ℝ, pairingSpace b x = ∫ y, φ y * b.toFun y := by
  obtain ⟨y₀, hy₀⟩ := h.ae_abs_le.exists
  rcases ((abs_nonneg _).trans hy₀).eq_or_lt with hB0 | hBpos
  · have hφ0 : φ =ᵐ[volume] 0 := h.ae_abs_le.mono fun y hy ↦
      abs_nonpos_iff.mp (hy.trans hB0.symm.le)
    refine ⟨0, ?_, by rw [norm_zero, ← hB0, zero_mul], fun b ↦ ?_⟩
    · rw [map_zero, eq_comm, Lp.eq_zero_iff_ae_eq_zero]
      exact (Integrable.coeFn_toL1 _).trans hφ0
    · rw [map_zero, integral_eq_zero_of_ae (hφ0.mono fun y hy ↦ by simp [hy])]
  obtain ⟨a, ha, hφa⟩ := h.exists_isAtom hBpos
  set t := B * volume.real (cube c r)
  have ht : 0 < t := mul_pos hBpos (volume_real_cube_pos c h.pos)
  have hA : ∀ᵐ y, ((Atom.ofIsAtom ha).val : EuclideanSpace ℝ (Fin n) → ℝ) y = a y :=
    Integrable.coeFn_toL1 ha.bddMeanZero.integrable
  refine ⟨t • Submodule.Quotient.mk (lp.single 1 (Atom.ofIsAtom ha) 1), ?_, ?_, fun b ↦ ?_⟩
  · rw [map_smul, H1.toL1_mk, atomSum_single]
    refine Lp.ext_iff.mpr ?_
    filter_upwards [Lp.coeFn_smul t (Atom.ofIsAtom ha).val, hA,
      Integrable.coeFn_toL1 h.integrable, hφa] with y h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, h3, h4, smul_eq_mul]
  · rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le (H1.norm_mk_single_le _)
  · rw [map_smul, pairingSpace_mk_single, coeffs, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ((hA.and hφa).mono fun y hy ↦ ?_)
    calc t * ((Atom.ofIsAtom ha).val y * b.toFun y) = t * (a y * b.toFun y) :=
          congrArg (fun z ↦ t * (z * b.toFun y)) hy.1
      _ = φ y * b.toFun y := by rw [show φ y = t * a y from hy.2]; ring

/-- **Lower bound by testing against atoms**: if a functional `ℓ` on `H¹` is given on atoms by
integration against `f`, then `‖f‖_BMO ≤ 2 ‖ℓ‖` (test against the sign function
`sign (f − f_Q) − mean` on each cube). -/
theorem seminorm_le_of_forall_isAtom {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ c r, 0 < r → IntegrableOn f (cube c r)) (ℓ : StrongDual ℝ (H1 n))
    (hℓ : ∀ a c r (ha : IsAtom a c r),
      ℓ (Submodule.Quotient.mk (lp.single 1 (Atom.ofIsAtom ha) 1)) = ∫ y, a y * f y) :
    seminorm f ≤ ENNReal.ofReal (2 * ‖ℓ‖) := by
  refine iSup₂_le fun c r ↦ iSup₂_le fun hr _ ↦ ?_
  obtain ⟨φ, hφ, hφf⟩ := exists_bddMeanZero_integral_mul_eq hr (hf c r hr)
  obtain ⟨a, ha, hφa⟩ := hφ.exists_isAtom one_pos
  have hQ := volume_real_cube_pos c hr
  rw [meanOsc_eq_ofReal hr (hf c r hr)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hQ]
  have h1 : ∫ y, φ y * f y = volume.real (cube c r) * ∫ y, a y * f y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hφa.mono fun y hy ↦ by
      simp only at hy ⊢; rw [hy, one_mul, mul_assoc])
  have h2 : |∫ y, a y * f y| ≤ ‖ℓ‖ := by
    rw [← hℓ a c r ha, ← Real.norm_eq_abs]
    exact (ℓ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (H1.norm_mk_single_le _))
  have h3 := le_abs_self (∫ y, a y * f y)
  nlinarith

/-- The pairing map from `BMO` functions to the dual of `H¹` has norm at most `1`. -/
theorem norm_pairingSpace_le : ‖(pairingSpace (n := n))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The **pairing** `⟨b, f⟩ = ∫ f b` between `BMO/constants` and `H¹`. -/
def pairing : Quot n ℝ →L[ℝ] StrongDual ℝ (H1 n) :=
  SeparationQuotient.liftCLM pairingSpace fun x y hxy ↦ by
    rw [← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
    refine (pairingSpace.le_opNorm _).trans ?_
    rw [← dist_eq_norm, Metric.inseparable_iff.mp hxy, mul_zero]

/-- The pairing on `BMO` modulo constants agrees with the pairing of a representative. -/
theorem pairing_mk (b : Space n ℝ) :
    pairing (SeparationQuotient.mk b) = pairingSpace b := rfl

/-- On atoms the pairing is the integral `∫ a b`. -/
theorem pairing_atom (b : Space n ℝ) (a : Atom n) :
    pairing (SeparationQuotient.mk b) (Submodule.Quotient.mk (lp.single 1 a 1)) =
      ∫ x, (a.val : EuclideanSpace ℝ (Fin n) → ℝ) x * b.toFun x := by
  rw [pairing_mk, pairingSpace_mk_single, coeffs]

/-- The pairing of `b` with an atom `a` is `∫ a b`. -/
theorem pairingSpace_ofIsAtom (b : Space n ℝ) {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (ha : IsAtom a c r) :
    pairingSpace b (Submodule.Quotient.mk (lp.single 1 (Atom.ofIsAtom ha) 1)) =
      ∫ y, a y * b.toFun y := by
  rw [pairingSpace_mk_single, coeffs]
  exact integral_congr_ae ((Integrable.coeFn_toL1 ha.bddMeanZero.integrable).mono fun y hy ↦
    congrArg (· * b.toFun y) hy)

/-- **The lower bound** `‖b‖_BMO ≤ 2 ‖⟨b, ·⟩‖_{(H¹)*}`. -/
theorem norm_le_two_mul_norm_pairingSpace (b : Space n ℝ) : ‖b‖ ≤ 2 * ‖pairingSpace b‖ := by
  rw [Space.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (seminorm_le_of_forall_isAtom
    (fun c r hr ↦ MemBMOOn.integrableOn b.memBMO c r hr (Set.subset_univ _)) _
    fun a c r ha ↦ pairingSpace_ofIsAtom b ha)

/-- The pairing map on `BMO` modulo constants has trivial kernel. -/
theorem ker_pairing : (pairing (n := n)).ker = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun m hm ↦ ?_
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk m
  rw [← norm_eq_zero, SeparationQuotient.norm_mk]
  refine le_antisymm ((norm_le_two_mul_norm_pairingSpace b).trans ?_) (norm_nonneg _)
  rw [← pairing_mk, show pairing (SeparationQuotient.mk b) = 0 from hm, norm_zero, mul_zero]

/-! ### `L²` functions in `H¹` -/

/-- Functionals on `H¹` agree if they agree on the atoms. -/
theorem H1.ext {f g : StrongDual ℝ (H1 n)}
    (h : ∀ a : Atom n, f (Submodule.Quotient.mk (lp.single 1 a 1)) =
      g (Submodule.Quotient.mk (lp.single 1 a 1))) : f = g := by
  ext x
  induction x using Submodule.Quotient.induction_on with | _ y => ?_
  have hsum := fun (F : StrongDual ℝ (H1 n)) ↦
    (lp.hasSum_single ENNReal.one_ne_top y).map (F.comp (Submodule.mkQL _))
      (F.comp (Submodule.mkQL _)).continuous
  have hs : ∀ a : Atom n, lp.single 1 a (y a) = y a • lp.single (E := fun _ : Atom n ↦ ℝ) 1 a 1 :=
    fun a ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
  refine (hsum f).unique ?_
  convert hsum g using 1
  · funext a
    simp only [Function.comp_apply, ContinuousLinearMap.coe_comp, Submodule.mkQL_apply,
      Submodule.mkQ_apply, hs, map_smul, h a]
  · rfl

/-- "`f` is the `L¹` function of an element of `H¹` of norm at most `X`". -/
def H1Size (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : ℝ) : Prop :=
  ∃ x : H1 n, (H1.toL1 x : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f ∧ ‖x‖ ≤ X

/-- The `H¹` norm is an atomic gauge. -/
theorem atomicGauge_H1Size : AtomicGauge (H1Size (n := n)) where
  piece φ c r B h := by
    obtain ⟨x, hx, hxn, -⟩ := exists_H1_of_bddMeanZero h
    exact ⟨x, hx ▸ Integrable.coeFn_toL1 _, hxn.trans_eq (by rw [volume_real_cube c h.pos.le])⟩
  add f g X Y := by
    rintro ⟨x, hx, hxn⟩ ⟨y, hy, hyn⟩
    refine ⟨x + y, ?_, (norm_add_le _ _).trans (add_le_add hxn hyn)⟩
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (hx.add hy)
  mono f g X Y hfg hXY := by
    rintro ⟨x, hx, hxn⟩
    exact ⟨x, hx.trans hfg, hxn.trans hXY⟩
  tsum S f X hdisj hf hoff hpiece hX := by
    choose x hx hxn using fun Q : S ↦ hpiece Q.val Q.property
    have hxs : Summable x := Summable.of_norm_bounded hX hxn
    have hnorm : Summable fun Q ↦ ‖x Q‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hxn hX
    refine ⟨∑' Q, x Q, ?_, (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hxn hX)⟩
    rw [ContinuousLinearMap.map_tsum _ hxs]
    have hfin : ∑' Q, ‖H1.toL1 (x Q)‖ₑ ≠ ⊤ := by
      have hs : Summable fun Q ↦ ‖H1.toL1 (x Q)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun Q ↦ H1.norm_toL1_le _) hnorm
      simp_rw [← ofReal_norm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [Lp.coeFn_tsum hfin, ae_all_iff.mpr hx] with y hy hyx
    rw [hy]
    simp_rw [hyx]
    by_cases hyS : ∃ Q : S, y ∈ (Q : DyadicCube n).set
    · obtain ⟨Q₀, hQ₀⟩ := hyS
      rw [tsum_eq_single Q₀ fun Q hQ ↦ Set.indicator_of_notMem (fun hyQ ↦
        Set.disjoint_left.mp (hdisj Q.property Q₀.property fun h' ↦ hQ (Subtype.ext h')) hyQ hQ₀) _,
        Set.indicator_of_mem hQ₀]
    · simp only [not_exists] at hyS
      rw [tsum_congr fun Q ↦ Set.indicator_of_notMem (hyS Q) _, tsum_zero,
        hoff y fun Q hQ ↦ hyS ⟨Q, hQ⟩]

/-- **`L²` functions on cubes are in `H¹`**: a bounded mean-zero `h` supported in `cube 0 (2^k)`
is in `H¹` with `‖h‖_{H¹} ≤ C ‖h‖₂` (iterated Calderón–Zygmund decomposition). -/
theorem exists_H1_of_sq (hn : 0 < n) (k : ℤ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Integrable h) {M : ℝ} (hM : ∀ᵐ x, |h x| ≤ M)
    (hsupp : Function.support h ⊆ cube 0 (2 ^ k)) (hmean : ∫ x, h x = 0) :
    H1Size h (czConst n k * Real.sqrt (∫ x, h x ^ 2)) :=
  atomicGauge_H1Size.le_sqrt_integral_sq hn k hh hM hsupp hmean

/-! ### Representing a functional on a cube (Hahn–Banach and Riesz) -/

section Riesz

/-- Functions a.e. equal on `s` have a.e. equal extensions by zero. -/
theorem indicator_ae_eq_of_ae_restrict {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : f =ᵐ[volume.restrict s] g) :
    s.indicator f =ᵐ[volume] s.indicator g :=
  ((ae_restrict_iff' hs).mp h).mono fun x hx ↦ by
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, hx hxs]
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs]

/-- `‖u‖² = ∫ u²` in `L²`. -/
theorem L2.norm_sq_eq_integral {μ : Measure (EuclideanSpace ℝ (Fin n))} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp [pow_two]

variable (n) in
/-- The bounded mean-zero elements of `L²(cube 0 R)`. -/
def bddMeanZeroL2 (R : ℝ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (cube (0 : EuclideanSpace ℝ (Fin n)) R))) where
  carrier := {u | (∃ M, ∀ᵐ x ∂volume.restrict (cube 0 R), |u x| ≤ M) ∧
    ∫ x in cube 0 R, u x = 0}
  add_mem' := by
    rintro u v ⟨⟨M, hM⟩, hu⟩ ⟨⟨N, hN⟩, hv⟩
    have : IsFiniteMeasure (volume.restrict (cube (0 : EuclideanSpace ℝ (Fin n)) R)) :=
      isFiniteMeasure_restrict.mpr (volume_cube_ne_top 0 R)
    refine ⟨⟨M + N, ?_⟩, ?_⟩
    · filter_upwards [Lp.coeFn_add u v, hM, hN] with x hx h1 h2
      rw [hx, Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
    · rw [integral_congr_ae (Lp.coeFn_add u v), Pi.add_def,
        integral_add ((Lp.memLp u).integrable one_le_two) ((Lp.memLp v).integrable one_le_two),
        hu, hv, add_zero]
  zero_mem' := by
    refine ⟨⟨0, (Lp.coeFn_zero ..).mono fun x hx ↦ by rw [hx]; simp⟩, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_zero ..)]; simp
  smul_mem' := by
    rintro t u ⟨⟨M, hM⟩, hu⟩
    refine ⟨⟨|t| * M, ?_⟩, ?_⟩
    · filter_upwards [Lp.coeFn_smul t u, hM] with x hx h1
      rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · rw [integral_congr_ae (Lp.coeFn_smul t u)]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, hu, mul_zero]

/-- **Bounded mean-zero functions of `L²` of a cube are in `H¹`**: extension by zero defines a
bounded linear map from the bounded mean-zero elements of `L²(cube 0 (2^k))` to `H¹`. -/
theorem exists_clm_bddMeanZeroL2 (hn : 0 < n) (k : ℤ) :
    ∃ T : bddMeanZeroL2 n (2 ^ k) →L[ℝ] H1 n, ∀ u,
      (H1.toL1 (T u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (cube 0 (2 ^ k)).indicator
        ((u : Lp ℝ 2 (volume.restrict (cube (0 : EuclideanSpace ℝ (Fin n)) (2 ^ k)))) :
          EuclideanSpace ℝ (Fin n) → ℝ) := by
  set Ω : Set (EuclideanSpace ℝ (Fin n)) := cube 0 (2 ^ k)
  have hΩ : MeasurableSet Ω := measurableSet_cube 0 _
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr (volume_cube_ne_top 0 _)
  set W := bddMeanZeroL2 n (2 ^ k)
  set C := czConst n k
  have hx : ∀ u : W, ∃ x : H1 n, (H1.toL1 x : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      Ω.indicator ((u : Lp ℝ 2 (volume.restrict Ω)) : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      ‖x‖ ≤ C * ‖u‖ := fun u ↦ by
    obtain ⟨⟨M, hM⟩, hu⟩ := u.property
    have hint : Integrable (Ω.indicator ((u : Lp ℝ 2 (volume.restrict Ω)) :
        EuclideanSpace ℝ (Fin n) → ℝ)) :=
      (integrable_indicator_iff hΩ).mpr ((Lp.memLp _).integrable one_le_two)
    obtain ⟨x, hx, hxn⟩ := exists_H1_of_sq hn k hint (M := max M 0)
      (((ae_restrict_iff' hΩ).mp hM).mono fun y hy ↦ by
        by_cases hyΩ : y ∈ Ω
        · rw [Set.indicator_of_mem hyΩ]; exact (hy hyΩ).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hyΩ, abs_zero]; exact le_max_right _ _)
      Set.support_indicator_subset (by rw [integral_indicator hΩ]; exact hu)
    refine ⟨x, hx, hxn.trans_eq ?_⟩
    have hsq : ∫ y, Ω.indicator ((u : Lp ℝ 2 (volume.restrict Ω)) :
        EuclideanSpace ℝ (Fin n) → ℝ) y ^ 2 = ‖u‖ ^ 2 := by
      rw [show ‖u‖ = ‖(u : Lp ℝ 2 (volume.restrict Ω))‖ from rfl, L2.norm_sq_eq_integral,
        ← integral_indicator hΩ]
      congr 1; funext y
      by_cases hyΩ : y ∈ Ω
      · simp [Set.indicator_of_mem hyΩ]
      · simp [Set.indicator_of_notMem hyΩ]
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  choose X hX hXn using hx
  have hXadd : ∀ u v : W, X (u + v) = X u + X v := fun u v ↦ by
    refine H1.eq_of_toL1_ae_eq (hX (u + v)) ?_
    rw [map_add]
    refine (Lp.coeFn_add _ _).trans ((hX u).add (hX v) |>.trans ?_)
    rw [← Set.indicator_add']
    exact (indicator_ae_eq_of_ae_restrict hΩ (Lp.coeFn_add _ _)).symm
  have hXsmul : ∀ (t : ℝ) (u : W), X (t • u) = t • X u := fun t u ↦ by
    refine H1.eq_of_toL1_ae_eq (hX (t • u)) ?_
    rw [map_smul]
    refine (Lp.coeFn_smul _ _).trans (((hX u).const_smul t).trans ?_)
    filter_upwards [indicator_ae_eq_of_ae_restrict hΩ
      (Lp.coeFn_smul t (u : Lp ℝ 2 (volume.restrict Ω)))] with y hy
    rw [Submodule.coe_smul, hy]
    by_cases hyΩ : y ∈ Ω
    · simp [Set.indicator_of_mem hyΩ]
    · simp [Set.indicator_of_notMem hyΩ]
  exact ⟨LinearMap.mkContinuous ⟨⟨X, hXadd⟩, hXsmul⟩ C hXn, hX⟩

/-- **Representation on a cube**: a bounded functional `ℓ` on `H¹` is given on the atoms of
`Ω = cube 0 (2^k)` by integration against some `β ∈ L²(Ω)`. (The bounded mean-zero functions on
`Ω` lie in `H¹` with `‖h‖_{H¹} ≤ C ‖h‖₂`, so `ℓ` is `L²`-bounded on them; extend by
Hahn–Banach and represent by Riesz.) -/
theorem exists_rep (hn : 0 < n) (ℓ : StrongDual ℝ (H1 n)) (k : ℤ) :
    ∃ β : EuclideanSpace ℝ (Fin n) → ℝ, StronglyMeasurable β ∧
      IntegrableOn β (cube 0 (2 ^ k)) ∧
      ∀ a c r (ha : IsAtom a c r), cube c r ⊆ cube 0 (2 ^ k) →
        ℓ (Submodule.Quotient.mk (lp.single 1 (Atom.ofIsAtom ha) 1)) = ∫ y, a y * β y := by
  set Ω : Set (EuclideanSpace ℝ (Fin n)) := cube 0 (2 ^ k)
  have hΩ : MeasurableSet Ω := measurableSet_cube 0 _
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr (volume_cube_ne_top 0 _)
  set W := bddMeanZeroL2 n (2 ^ k)
  obtain ⟨T, hT⟩ := exists_clm_bddMeanZeroL2 hn k
  obtain ⟨Φ, hΦ, -⟩ := exists_extension_norm_eq W (ℓ.comp T)
  set β := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict Ω))).symm Φ
  refine ⟨β, Lp.stronglyMeasurable β, (Lp.memLp β).integrable one_le_two,
    fun a c r ha hsub ↦ ?_⟩
  have haΩ : ∀ y, y ∉ Ω → a y = 0 := fun y hy ↦
    Function.notMem_support.mp fun h' ↦ hy (hsub (ha.support_subset h'))
  have hmem : MemLp a 2 (volume.restrict Ω) :=
    MemLp.of_bound ha.stronglyMeasurable.aestronglyMeasurable _
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (ha.abs_le y))
  have hua : hmem.toLp a ∈ W := by
    refine ⟨⟨_, hmem.coeFn_toLp.mono fun y hy ↦ (hy ▸ ha.abs_le y)⟩, ?_⟩
    rw [integral_congr_ae hmem.coeFn_toLp,
      setIntegral_eq_integral_of_forall_compl_eq_zero haΩ, ha.integral_eq_zero]
  have hTa : T ⟨_, hua⟩ = Submodule.Quotient.mk (lp.single 1 (Atom.ofIsAtom ha) 1) := by
    refine H1.eq_of_toL1_ae_eq (f := a) ((hT _).trans ?_) ?_
    · refine (indicator_ae_eq_of_ae_restrict hΩ hmem.coeFn_toLp).trans ?_
      rw [Set.indicator_eq_self.mpr fun y hy ↦ by_contra fun h' ↦ hy (haΩ y h')]
    · rw [H1.toL1_mk, atomSum_single]
      exact Integrable.coeFn_toL1 ha.bddMeanZero.integrable
  calc ℓ (Submodule.Quotient.mk (lp.single 1 (Atom.ofIsAtom ha) 1)) = ℓ (T ⟨_, hua⟩) := by rw [hTa]
    _ = Φ (hmem.toLp a) := (hΦ _).symm
    _ = ∫ y in Ω, β y * a y := by
        rw [← InnerProductSpace.toDual_symm_apply, MeasureTheory.L2.inner_def]
        refine integral_congr_ae (hmem.coeFn_toLp.mono fun y hy ↦ ?_)
        beta_reduce
        rw [hy, Real.inner_apply]
    _ = ∫ y, a y * β y := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by rw [haΩ y hy, mul_zero]]
        simp_rw [mul_comm]

end Riesz

/-! ### Surjectivity of the pairing -/

/-- An atom times a function integrable on a set containing its cube is integrable. -/
theorem IsAtom.integrable_mul {a : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (ha : IsAtom a c r) {s : Set (EuclideanSpace ℝ (Fin n))} (hs : cube c r ⊆ s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f s) :
    Integrable fun y ↦ a y * f y :=
  (integrableOn_iff_integrable_of_support_subset fun _ hy ↦
    ha.support_subset (Function.support_mul_subset_left _ _ hy)).mp
    ((hf.mono_set hs).bdd_mul ha.stronglyMeasurable.aestronglyMeasurable.restrict
      (ae_of_all _ fun y ↦ ha.abs_le y))

/-- Every cube lies in a dyadic cube `cube 0 (2^k)`, `k ∈ ℕ`. -/
theorem exists_cube_subset_two_pow (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∃ k : ℕ, cube c r ⊆ cube 0 ((2 : ℝ) ^ (k : ℤ)) := by
  obtain ⟨R, hR⟩ := exists_cube_subset c r
  refine ⟨R + 1, hR.trans (cube_mono 0 ?_)⟩
  rw [zpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := R + 1)).le

/-- A function whose pairings with all atoms of a cube vanish is a.e. constant on the cube. -/
theorem ae_eq_average_of_forall_isAtom {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hf : IntegrableOn f (cube c r))
    (h : ∀ a, IsAtom a c r → ∫ y, a y * f y = 0) :
    ∀ᵐ y ∂volume.restrict (cube c r), f y = ⨍ z in cube c r, f z := by
  obtain ⟨φ, hφ, hφf⟩ := exists_bddMeanZero_integral_mul_eq hr hf
  obtain ⟨a, ha, hφa⟩ := hφ.exists_isAtom one_pos
  have h0 : ∫ y in cube c r, |f y - ⨍ z in cube c r, f z| = 0 := by
    have : ∫ y, φ y * f y = volume.real (cube c r) * ∫ y, a y * f y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hφa.mono fun y hy ↦ by simp only at hy ⊢; rw [hy]; ring)
    rw [h a ha, mul_zero, hφf] at this
    linarith
  have := (integral_eq_zero_iff_of_nonneg (fun y ↦ abs_nonneg _)
    (hf.sub (integrableOn_const (volume_cube_lt_top c hr.le).ne)).abs).mp h0
  exact this.mono fun y hy ↦ sub_eq_zero.mp (abs_eq_zero.mp hy)

/-- **Gluing**: measurable functions `f k` with `f j = f k` a.e. on `Ω j` for `j ≤ k`, where the
measurable sets `Ω k` cover the space, are a.e. on `Ω k` equal to one measurable function. -/
theorem exists_measurable_glue {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {Ω : ℕ → Set α} (hΩ : ∀ k, MeasurableSet (Ω k)) (hcov : ∀ y, ∃ k, y ∈ Ω k)
    {f : ℕ → α → β} (hf : ∀ k, Measurable (f k))
    (h : ∀ j k, j ≤ k → ∀ᵐ y ∂μ, y ∈ Ω j → f j y = f k y) :
    ∃ b : α → β, Measurable b ∧ ∀ k, ∀ᵐ y ∂μ, y ∈ Ω k → b y = f k y := by
  classical
  refine ⟨fun y ↦ f (Nat.find (hcov y)) y, Measurable.find hf hΩ hcov, fun k ↦ ?_⟩
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun (hjk : j ≤ k) ↦ h j k hjk]
    with y hy hyk
  exact hy _ (Nat.find_min' (hcov y) hyk) (Nat.find_spec (hcov y))

/-- A function on a cube which is annihilated by all atoms of the cube and has integral zero over a
subcube vanishes almost everywhere on the cube. -/
private theorem ae_eq_zero_of_forall_isAtom_of_setIntegral_eq_zero {c c₀ : EuclideanSpace ℝ (Fin n)}
    {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (hsub : cube c₀ r₀ ⊆ cube c r)
    {δ : EuclideanSpace ℝ (Fin n) → ℝ} (hδ : IntegrableOn δ (cube c r))
    (h : ∀ a, IsAtom a c r → ∫ y, a y * δ y = 0) (h0 : ∫ y in cube c₀ r₀, δ y = 0) :
    ∀ᵐ y, y ∈ cube c r → δ y = 0 := by
  have hconst := ae_eq_average_of_forall_isAtom hr hδ h
  have h1 := integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hconst)
  rw [h0, setIntegral_const, smul_eq_mul] at h1
  rw [(mul_eq_zero.mp h1.symm).resolve_left (volume_real_cube_pos c₀ hr₀).ne'] at hconst
  exact (ae_restrict_iff' (measurableSet_cube c r)).mp hconst

/-- **A representing function**: every bounded functional `ℓ` on `H¹` is given on all atoms by
integration against one measurable, locally integrable function `b`.
Represent `ℓ` on each `cube 0 (2^k)` by `β_k` (`exists_rep`), normalize by the average over
`cube 0 1`; the `β_k` are then compatible (`ae_eq_average_of_forall_isAtom`) and glue to `b`. -/
theorem exists_rep_integrableOn_cube (hn : 0 < n) (ℓ : StrongDual ℝ (H1 n)) :
    ∃ b : EuclideanSpace ℝ (Fin n) → ℝ, Measurable b ∧ (∀ c r, IntegrableOn b (cube c r)) ∧
      ∀ a c r (ha : IsAtom a c r),
        ℓ (Submodule.Quotient.mk (lp.single 1 (Atom.ofIsAtom ha) 1)) = ∫ y, a y * b y := by
  set Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ cube 0 ((2 : ℝ) ^ (k : ℤ))
  have hΩpos : ∀ k : ℕ, (0 : ℝ) < 2 ^ (k : ℤ) := fun k ↦ by positivity
  have hΩmono : ∀ {j k : ℕ}, j ≤ k → Ω j ⊆ Ω k := fun hjk ↦
    cube_mono 0 (zpow_le_zpow_right₀ one_le_two (by exact_mod_cast hjk))
  choose β hβm hβi hβrep using fun k : ℕ ↦ exists_rep hn ℓ (k : ℤ)
  -- normalization
  set m : ℕ → ℝ := fun k ↦ ⨍ y in Ω 0, β k y
  set β' : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦ β k y - m k
  have hβ'i : ∀ k, IntegrableOn (β' k) (Ω k) := fun k ↦
    (hβi k).sub (integrableOn_const (volume_cube_ne_top 0 _))
  have hβ'rep : ∀ k a c r (ha : IsAtom a c r), cube c r ⊆ Ω k →
      ℓ (Submodule.Quotient.mk (lp.single 1 (Atom.ofIsAtom ha) 1)) = ∫ y, a y * β' k y := by
    intro k a c r ha hsub
    simp only [β', mul_sub]
    rw [integral_sub (ha.integrable_mul hsub (hβi k)) (ha.bddMeanZero.integrable.mul_const _),
      integral_mul_const, ha.integral_eq_zero, zero_mul, sub_zero, hβrep k a c r ha hsub]
  have hβ'0 : ∀ k, ∫ y in Ω 0, β' k y = 0 := fun k ↦ by
    have := hβi k |>.mono_set (hΩmono (Nat.zero_le k))
    simp only [β', m]
    exact setAverage_sub_setAverage (volume_cube_ne_top 0 _) _
  -- compatibility
  have hcomp : ∀ j k, j ≤ k → ∀ᵐ y, y ∈ Ω j → β' j y = β' k y := by
    intro j k hjk
    have h1 := ae_eq_zero_of_forall_isAtom_of_setIntegral_eq_zero (hΩpos j) (hΩpos 0)
      (hΩmono (Nat.zero_le j)) (((hβ'i k).mono_set (hΩmono hjk)).sub (hβ'i j)) (fun a ha ↦ by
        simp only [Pi.sub_apply, mul_sub]
        rw [integral_sub (ha.integrable_mul (subset_refl _) ((hβ'i k).mono_set (hΩmono hjk)))
          (ha.integrable_mul (subset_refl _) (hβ'i j)), ← hβ'rep k a 0 _ ha (hΩmono hjk),
          ← hβ'rep j a 0 _ ha (subset_refl _), sub_self]) (by
        simp only [Pi.sub_apply]
        rw [integral_sub ((hβ'i k).mono_set (hΩmono (Nat.zero_le k)))
          ((hβ'i j).mono_set (hΩmono (Nat.zero_le j))), hβ'0, hβ'0, sub_zero])
    exact h1.mono fun y hy hyj ↦ (sub_eq_zero.1 (hy hyj)).symm
  -- gluing
  obtain ⟨b, hbm, hbk⟩ := exists_measurable_glue (Ω := Ω) (fun k ↦ measurableSet_cube 0 _)
    (fun y ↦ (exists_cube_subset_two_pow y 1).imp fun k hk ↦ hk fun i ↦ by simp)
    (fun k ↦ (hβm k).measurable.sub_const (m k)) hcomp
  have hbΩ : ∀ k, IntegrableOn b (Ω k) := fun k ↦
    (hβ'i k).congr_fun_ae (((ae_restrict_iff' (measurableSet_cube 0 _)).mpr (hbk k)).mono
      fun y hy ↦ hy.symm)
  refine ⟨b, hbm, fun c r ↦ ?_, fun a c r ha ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_cube_subset_two_pow c r
    exact (hbΩ k).mono_set hk
  · obtain ⟨k, hk⟩ := exists_cube_subset_two_pow c r
    rw [hβ'rep k a c r ha hk]
    refine integral_congr_ae ((hbk k).mono fun y hy ↦ ?_)
    beta_reduce
    by_cases hyk : y ∈ Ω k
    · rw [hy hyk]
    · rw [Function.notMem_support.mp fun h' ↦ hyk (hk (ha.support_subset h')), zero_mul,
        zero_mul]

/-- **Surjectivity**: every bounded functional on `H¹` is a pairing with some `b ∈ BMO`.
Represent `ℓ` on each `cube 0 (2^k)` by `β_k` (`exists_rep`), normalize by the average over
`cube 0 1`; the `β_k` are then compatible (`ae_eq_average_of_forall_isAtom`) and glue to `b`, with
`‖b‖_BMO ≤ 2 ‖ℓ‖` (`seminorm_le_of_forall_isAtom`), and `⟨b, ·⟩ = ℓ` on atoms. -/
theorem range_pairing (hn : 0 < n) : (pairing (n := n)).range = ⊤ := by
  refine LinearMap.range_eq_top.mpr fun ℓ ↦ ?_
  obtain ⟨b, hbm, hbi, hbrep⟩ := exists_rep_integrableOn_cube hn ℓ
  have hbBMO : MemBMO b :=
    ⟨fun c r _ _ ↦ hbi c r, (seminorm_le_of_forall_isAtom (fun c r _ ↦ hbi c r) ℓ hbrep).trans_lt
      ENNReal.ofReal_lt_top⟩
  set B := Space.mk b hbBMO hbm.aestronglyMeasurable
  refine ⟨SeparationQuotient.mk B, H1.ext fun A ↦ ?_⟩
  obtain ⟨a, c, r, ha, hae⟩ := A.property
  have hA : A = Atom.ofIsAtom ha :=
    Subtype.ext (Lp.ext (hae.trans (Integrable.coeFn_toL1 ha.bddMeanZero.integrable).symm))
  rw [hA]
  change pairingSpace B _ = _
  rw [pairingSpace_ofIsAtom, hbrep]
  exact integral_congr_ae ((Space.toFun_mk b hbBMO hbm.aestronglyMeasurable).mono fun y hy ↦
    congrArg (a y * ·) hy)

/-- **Fefferman's duality** `(H¹)* = BMO/constants`, as an isomorphism of Banach spaces. -/
def fefferman (hn : 0 < n) : Quot n ℝ ≃L[ℝ] StrongDual ℝ (H1 n) :=
  ContinuousLinearEquiv.ofBijective pairing ker_pairing (range_pairing hn)

/-- Fefferman's isomorphism is given by the pairing. -/
theorem fefferman_apply (hn : 0 < n) (b : Quot n ℝ) : fefferman hn b = pairing b :=
  rfl

end BMO
