import PDEResLib.EllipticRegularity.Nonlocal.Equation.Kernel
import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.Operator
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm

/-!
# Weak solutions of nonlocal equations

The equation is `L_K u = f` in an open set `Ω ⊆ EuclideanSpace ℝ (Fin d)`, where
`L_K u(x) = p.v. ∫ (u(x) − u(y)) K(x, y) dy` and `K` is a kernel of order `2s`
(`IsNonlocalKernel`), not necessarily symmetric.

## Main definitions

* `nonlocalForm K u φ = ½ ∬ (u(x) − u(y)) (φ(x) K(x, y) − φ(y) K(y, x)) dy dx`. For symmetric `K`
  this is the usual form `½ ∬ (u(x) − u(y)) (φ(x) − φ(y)) K(x, y) dy dx`.
* `HasLocalEnergy s Ω u`: `u` has finite `H^s` energy on compact subsets of `Ω` and is integrable
  against `(1 + |y|)^{−d−2s}`.
* `IsNonlocalTest s Ω φ`: `φ ∈ H^s(ℝᵈ)` has compact support in `Ω`.
* `IsNonlocalWeakSub`, `IsNonlocalWeakSuper`, `IsNonlocalWeakSol`: the weak formulations.

## Main results

* `integrable_nonlocalIntegrand`: the double integral converges absolutely for `u` of local energy
  and `φ` a test function, so the weak formulation contains no junk values.

## References

* M. Felsinger, M. Kassmann, P. Voigt, *The Dirichlet problem for nonlocal operators*, Math. Z. 279
  (2015).
* M. Kassmann, M. Weidner, *Nonlocal operators related to nonsymmetric forms I: Hölder estimates*,
  Math. Ann. 393 (2025).
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The integrand `(u(x) − u(y)) (φ(x) K(x, y) − φ(y) K(y, x))` of the nonlocal form. -/
def nonlocalIntegrand (K : E → E → ℝ) (u φ : E → ℝ) (z : E × E) : ℝ :=
  (u z.1 - u z.2) * (φ z.1 * K z.1 z.2 - φ z.2 * K z.2 z.1)

/-- The form `½ ∬ (u(x) − u(y)) (φ(x) K(x, y) − φ(y) K(y, x)) dy dx` of the operator `L_K`. -/
def nonlocalForm (K : E → E → ℝ) (u φ : E → ℝ) : ℝ :=
  1 / 2 * ∫ z, nonlocalIntegrand K u φ z ∂(volume.prod volume : Measure (E × E))

/-- **Local energy functions**: `u` has finite `H^s` energy on compact subsets of `Ω`, and is
integrable against `(1 + |y|)^{−d−2s}` on the whole space. -/
structure HasLocalEnergy (s : ℝ) (Ω : Set E) (u : E → ℝ) : Prop where
  /-- Integrability at infinity. -/
  weighted : IntegrableWeighted (2 * s) u
  /-- Local square integrability. -/
  memLp : ∀ C ⊆ Ω, IsCompact C → MemLp u 2 (volume.restrict C)
  /-- Local finiteness of the energy. -/
  energy : ∀ C ⊆ Ω, IsCompact C → fracDiffENorm volume C 2 s u < ⊤

/-- **Test functions** of the weak formulation: `φ ∈ H^s(ℝᵈ)` with compact support in `Ω`. -/
structure IsNonlocalTest (s : ℝ) (Ω : Set E) (φ : E → ℝ) : Prop where
  /-- Square integrability. -/
  memLp : MemLp φ 2 volume
  /-- Finiteness of the energy. -/
  energy : fracDiffENorm volume univ 2 s φ < ⊤
  /-- The support is compact. -/
  compact : HasCompactSupport φ
  /-- The support lies in `Ω`. -/
  subset : tsupport φ ⊆ Ω

/-- **Weak subsolutions** of `L_K u ≤ f` in `Ω`. -/
def IsNonlocalWeakSub (s : ℝ) (Ω : Set E) (K : E → E → ℝ) (f u : E → ℝ) : Prop :=
  HasLocalEnergy s Ω u ∧ ∀ φ, IsNonlocalTest s Ω φ → (∀ x, 0 ≤ φ x) →
    nonlocalForm K u φ ≤ ∫ x, f x * φ x

/-- **Weak supersolutions** of `L_K u ≥ f` in `Ω`. -/
def IsNonlocalWeakSuper (s : ℝ) (Ω : Set E) (K : E → E → ℝ) (f u : E → ℝ) : Prop :=
  HasLocalEnergy s Ω u ∧ ∀ φ, IsNonlocalTest s Ω φ → (∀ x, 0 ≤ φ x) →
    ∫ x, f x * φ x ≤ nonlocalForm K u φ

/-- **Weak solutions** of `L_K u = f` in `Ω`. -/
def IsNonlocalWeakSol (s : ℝ) (Ω : Set E) (K : E → E → ℝ) (f u : E → ℝ) : Prop :=
  HasLocalEnergy s Ω u ∧ ∀ φ, IsNonlocalTest s Ω φ → nonlocalForm K u φ = ∫ x, f x * φ x

variable {s lam Lam A : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A weak solution is a subsolution. -/
theorem IsNonlocalWeakSol.sub (h : IsNonlocalWeakSol s Ω K f u) : IsNonlocalWeakSub s Ω K f u :=
  ⟨h.1, fun φ hφ _ ↦ (h.2 φ hφ).le⟩

/-- A weak solution is a supersolution. -/
theorem IsNonlocalWeakSol.super (h : IsNonlocalWeakSol s Ω K f u) :
    IsNonlocalWeakSuper s Ω K f u :=
  ⟨h.1, fun φ hφ _ ↦ (h.2 φ hφ).ge⟩

/-- For symmetric kernels the form is `½ ∬ (u(x) − u(y)) (φ(x) − φ(y)) K(x, y) dy dx`. -/
theorem nonlocalForm_of_symm (hK : ∀ x y, K x y = K y x) (u φ : E → ℝ) :
    nonlocalForm K u φ = 1 / 2 * ∫ z : E × E, (u z.1 - u z.2) * (φ z.1 - φ z.2) * K z.1 z.2
      ∂(volume.prod volume) := by
  unfold nonlocalForm nonlocalIntegrand
  congr 2
  funext z
  rw [hK z.2 z.1]
  ring

/-- The form changes sign with `u`. -/
theorem nonlocalForm_neg_left (K : E → E → ℝ) (u φ : E → ℝ) :
    nonlocalForm K (fun x ↦ -u x) φ = -nonlocalForm K u φ := by
  unfold nonlocalForm nonlocalIntegrand
  rw [← mul_neg, ← integral_neg]
  congr 2
  funext z
  ring

/-- The form does not see additive constants in `u`. -/
theorem nonlocalForm_add_const_left (K : E → E → ℝ) (u φ : E → ℝ) (c : ℝ) :
    nonlocalForm K (fun x ↦ u x + c) φ = nonlocalForm K u φ := by
  unfold nonlocalForm nonlocalIntegrand
  simp only [add_sub_add_right_eq_sub]

/-- Local energy functions are stable under `u ↦ −u`. -/
theorem HasLocalEnergy.neg (h : HasLocalEnergy s Ω u) : HasLocalEnergy s Ω fun x ↦ -u x where
  weighted := h.weighted.neg
  memLp C hC hC' := (h.memLp C hC hC').neg
  energy C hC hC' := by
    have := fracDiffENorm_neg (μ := volume) (Ω := C) (p := 2) (s := s) u
    exact this ▸ h.energy C hC hC'

/-- `−u` is a subsolution for `−f` if `u` is a supersolution for `f`. -/
theorem IsNonlocalWeakSuper.neg (h : IsNonlocalWeakSuper s Ω K f u) :
    IsNonlocalWeakSub s Ω K (fun x ↦ -f x) (fun x ↦ -u x) := by
  refine ⟨h.1.neg, fun φ hφ h0 ↦ ?_⟩
  simp only [nonlocalForm_neg_left, neg_mul, integral_neg]
  exact neg_le_neg (h.2 φ hφ h0)

/-- `−u` is a supersolution for `−f` if `u` is a subsolution for `f`. -/
theorem IsNonlocalWeakSub.neg (h : IsNonlocalWeakSub s Ω K f u) :
    IsNonlocalWeakSuper s Ω K (fun x ↦ -f x) (fun x ↦ -u x) := by
  refine ⟨h.1.neg, fun φ hφ h0 ↦ ?_⟩
  simp only [nonlocalForm_neg_left, neg_mul, integral_neg]
  exact neg_le_neg (h.2 φ hφ h0)

/-- Weak solutions are stable under `u ↦ −u`. -/
theorem IsNonlocalWeakSol.neg (h : IsNonlocalWeakSol s Ω K f u) :
    IsNonlocalWeakSol s Ω K (fun x ↦ -f x) (fun x ↦ -u x) := by
  refine ⟨h.1.neg, fun φ hφ ↦ ?_⟩
  simp only [nonlocalForm_neg_left, neg_mul, integral_neg]
  exact congrArg _ (h.2 φ hφ)

/-- The form depends only on the a.e. class of `u`. -/
theorem nonlocalForm_congr_ae_left {v : E → ℝ} (h : u =ᵐ[volume] v) (K : E → E → ℝ) (φ : E → ℝ) :
    nonlocalForm K u φ = nonlocalForm K v φ := by
  unfold nonlocalForm nonlocalIntegrand
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z h1 h2
  rw [h1, h2]

/-- Local energy depends only on the a.e. class. -/
theorem HasLocalEnergy.congr_ae {v : E → ℝ} (hu : HasLocalEnergy s Ω u) (h : u =ᵐ[volume] v) :
    HasLocalEnergy s Ω v where
  weighted := hu.weighted.integrable.congr (h.mono fun x hx ↦ by simp only [hx])
  memLp C hC hC' := (hu.memLp C hC hC').ae_eq (ae_restrict_of_ae h)
  energy C hC hC' := by
    rw [← fracDiffENorm_congr_ae (ae_restrict_of_ae h)]
    exact hu.energy C hC hC'

/-- Being a weak solution depends only on the a.e. class. -/
theorem IsNonlocalWeakSol.congr_ae {v : E → ℝ} (hu : IsNonlocalWeakSol s Ω K f u)
    (h : u =ᵐ[volume] v) : IsNonlocalWeakSol s Ω K f v :=
  ⟨hu.1.congr_ae h, fun φ hφ ↦ by rw [← nonlocalForm_congr_ae_left h, hu.2 φ hφ]⟩

/-- Test functions in a smaller set are test functions in the larger one. -/
theorem IsNonlocalTest.mono {Ω' : Set E} (h : IsNonlocalTest s Ω' φ) (hΩ : Ω' ⊆ Ω) :
    IsNonlocalTest s Ω φ :=
  ⟨h.memLp, h.energy, h.compact, h.subset.trans hΩ⟩

/-- Restriction of local energy functions. -/
theorem HasLocalEnergy.mono {Ω' : Set E} (h : HasLocalEnergy s Ω u) (hΩ : Ω' ⊆ Ω) :
    HasLocalEnergy s Ω' u :=
  ⟨h.weighted, fun C hC ↦ h.memLp C (hC.trans hΩ), fun C hC ↦ h.energy C (hC.trans hΩ)⟩

/-- Restriction of weak subsolutions. -/
theorem IsNonlocalWeakSub.mono {Ω' : Set E} (h : IsNonlocalWeakSub s Ω K f u) (hΩ : Ω' ⊆ Ω) :
    IsNonlocalWeakSub s Ω' K f u :=
  ⟨h.1.mono hΩ, fun φ hφ ↦ h.2 φ (hφ.mono hΩ)⟩

/-- Restriction of weak supersolutions. -/
theorem IsNonlocalWeakSuper.mono {Ω' : Set E} (h : IsNonlocalWeakSuper s Ω K f u) (hΩ : Ω' ⊆ Ω) :
    IsNonlocalWeakSuper s Ω' K f u :=
  ⟨h.1.mono hΩ, fun φ hφ ↦ h.2 φ (hφ.mono hΩ)⟩

/-- Restriction of weak solutions. -/
theorem IsNonlocalWeakSol.mono {Ω' : Set E} (h : IsNonlocalWeakSol s Ω K f u) (hΩ : Ω' ⊆ Ω) :
    IsNonlocalWeakSol s Ω' K f u :=
  ⟨h.1.mono hΩ, fun φ hφ ↦ h.2 φ (hφ.mono hΩ)⟩

/-! ### Convergence of the form -/

/-- `|D^s g|² = |g(x) − g(y)|² |x − y|^{−d−2s}` for the fractional difference quotient `D^s g`. -/
theorem fracDiffQuot_two_sq (s : ℝ) (g : E → ℝ) (z : E × E) :
    fracDiffQuot 2 s g z ^ 2 = (g z.1 - g z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by
  rw [fracDiffQuot, smul_eq_mul, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul
    (norm_nonneg _), finrank_euclideanSpace_fin, mul_comm]
  congr 2
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_ofNat]
  ring

/-- Finite energy means that `|g(x) − g(y)|² |x − y|^{−d−2s}` is integrable on `S × S`. -/
theorem integrable_sq_sub_of_fracDiffENorm_lt_top {S : Set E} {g : E → ℝ}
    (h : fracDiffENorm volume S 2 s g < ⊤) :
    Integrable (fun z : E × E ↦ (g z.1 - g z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      ((volume.restrict S).prod (volume.restrict S)) := by
  have := (memLp_fracDiffQuot two_ne_zero h).integrable_sq
  simpa only [fracDiffQuot_two_sq] using this

/-- **Pointwise bound of the form** near the diagonal. -/
theorem abs_nonlocalIntegrand_le {k T : ℝ} {z : E × E} (hk : 0 ≤ k) (hT : 0 ≤ T) (hlam : 0 < lam)
    (h1 : lam * k ≤ K z.1 z.2) (h1' : lam * k ≤ K z.2 z.1)
    (h2 : K z.1 z.2 ≤ Lam * k) (h2' : K z.2 z.1 ≤ Lam * k)
    (hD : (K z.1 z.2 - K z.2 z.1) ^ 2 ≤ T * k) :
    |nonlocalIntegrand K u φ z| ≤ (Lam + 1) * ((u z.1 - u z.2) ^ 2 * k) +
      Lam * ((φ z.1 - φ z.2) ^ 2 * k) + (φ z.1 ^ 2 + φ z.2 ^ 2) * T := by
  set p := u z.1 - u z.2
  set q := φ z.1 - φ z.2
  set m := φ z.1 + φ z.2
  set D := K z.1 z.2 - K z.2 z.1
  have e : nonlocalIntegrand K u φ z = (K z.1 z.2 + K z.2 z.1) / 2 * (p * q) + D / 2 * (p * m) := by
    simp only [nonlocalIntegrand, p, q, m, D]
    ring
  have hlk : 0 ≤ lam * k := by positivity
  have hS0 : 0 ≤ (K z.1 z.2 + K z.2 z.1) / 2 := by linarith
  have hS1 : (K z.1 z.2 + K z.2 z.1) / 2 ≤ Lam * k := by linarith
  have h3 : |(K z.1 z.2 + K z.2 z.1) / 2 * (p * q)| ≤ Lam * k * (p ^ 2 + q ^ 2) := by
    rw [abs_mul, abs_of_nonneg hS0]
    refine mul_le_mul hS1 ?_ (abs_nonneg _) (hS0.trans hS1)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p + q), sq_nonneg (p - q)]
  have h4 : |D / 2 * (p * m)| ≤ p ^ 2 * k + m ^ 2 * T / 2 := by
    have hU : 0 ≤ p ^ 2 * k := by positivity
    have hV : 0 ≤ m ^ 2 * T / 2 := by positivity
    refine abs_le_of_sq_le_sq ?_ (add_nonneg hU hV)
    have h := mul_le_mul_of_nonneg_right hD (sq_nonneg (p * m))
    have h' : 0 ≤ T * k * (p * m) ^ 2 := by positivity
    nlinarith [sq_nonneg (p ^ 2 * k - m ^ 2 * T / 2)]
  have h5 : m ^ 2 * T / 2 ≤ (φ z.1 ^ 2 + φ z.2 ^ 2) * T := by
    have : m ^ 2 ≤ 2 * (φ z.1 ^ 2 + φ z.2 ^ 2) := by
      simp only [m]
      nlinarith [sq_nonneg (φ z.1 - φ z.2)]
    nlinarith [mul_le_mul_of_nonneg_right this hT]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The antisymmetric part `(K(x, y) − K(y, x))² |x − y|^{d+2s}` relative to the power kernel. -/
def kernelDrift (s : ℝ) (K : E → E → ℝ) (z : E × E) : ℝ :=
  (K z.1 z.2 - K z.2 z.1) ^ 2 * ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)

/-- The relative antisymmetric part is nonnegative. -/
theorem kernelDrift_nonneg (s : ℝ) (K : E → E → ℝ) (z : E × E) : 0 ≤ kernelDrift s K z := by
  unfold kernelDrift
  positivity

/-- The relative antisymmetric part is measurable. -/
theorem measurable_kernelDrift (hK : Measurable (Function.uncurry K)) (s : ℝ) :
    Measurable (kernelDrift s K) := by
  have h : Measurable fun z : E × E ↦ K z.1 z.2 := hK
  have h' : Measurable fun z : E × E ↦ K z.2 z.1 := hK.comp measurable_swap
  unfold kernelDrift
  fun_prop

/-- `(K(x, y) − K(y, x))²` is the relative antisymmetric part times the power kernel. -/
theorem sq_sub_eq_kernelDrift_mul (s : ℝ) (K : E → E → ℝ) (z : E × E) :
    (K z.1 z.2 - K z.2 z.1) ^ 2 = kernelDrift s K z * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by
  rcases eq_or_ne z.1 z.2 with h | h
  · simp [kernelDrift, h]
  · rw [kernelDrift, mul_assoc, ← Real.rpow_add (norm_pos_iff.2 (sub_ne_zero.2 h)), add_neg_cancel,
      Real.rpow_zero, mul_one]

/-- `∬ g(x)² (K(x, y) − K(y, x))² |x − y|^{d+2s} dy dx` converges for `g ∈ L²`. -/
theorem integrable_sq_mul_kernelDrift (hK : IsNonlocalKernel s lam Lam A K) {g : E → ℝ}
    (hg : MemLp g 2 volume) :
    Integrable (fun z : E × E ↦ g z.1 ^ 2 * kernelDrift s K z) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun z : E × E ↦ g z.1 ^ 2 * kernelDrift s K z)
      (volume.prod volume) :=
    (hg.aestronglyMeasurable.comp_fst.pow 2).mul
      (measurable_kernelDrift hK.measurable s).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦
    mul_nonneg (sq_nonneg _) (kernelDrift_nonneg s K z)),
    lintegral_prod _ hm.aemeasurable.ennreal_ofReal]
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (g x ^ 2) * ENNReal.ofReal A := by
        refine lintegral_mono_ae ?_
        filter_upwards [hK.drift] with x hx
        simp only [ENNReal.ofReal_mul (sq_nonneg _)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl hx
    _ < ⊤ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top hg.integrable_sq.lintegral_lt_top ENNReal.ofReal_lt_top

/-- A measurable bound for the kernel away from the diagonal, uniform for `x` in a bounded set. -/
theorem exists_kernel_le_weight (hs : 0 < s) {C : Set E} (hC : IsCompact C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ y, δ ≤ ‖x - y‖ →
      ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤ M * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) := by
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  refine ⟨((1 + max R 0 + δ) / δ) ^ ((d : ℝ) + 2 * s), by positivity, fun x hx y hy ↦ ?_⟩
  have h := nlKernel_le_weight (d := d) (σ := 2 * s) (by positivity) hδ x (y := x - y) (z := y) hy
    (by simpa using norm_sub_le x (x - y))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have := (hR x hx).trans (le_max_left R 0)
  gcongr

/-- `u φ` is integrable for `u` of local energy and `φ` a test function. -/
theorem HasLocalEnergy.integrable_mul (hu : HasLocalEnergy s Ω u) (hφ : IsNonlocalTest s Ω φ) :
    Integrable fun x ↦ u x * φ x := by
  have h : IntegrableOn (fun x ↦ u x * φ x) (tsupport φ) :=
    (hu.memLp _ hφ.subset hφ.compact).integrable_mul (hφ.memLp.restrict _)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).1 h
  by_contra hx'
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hx'])

/-- Test functions are integrable. -/
theorem IsNonlocalTest.integrable (hφ : IsNonlocalTest s Ω φ) : Integrable φ := by
  have : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
    ⟨by simpa using hφ.compact.measure_lt_top⟩
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1
    ((hφ.memLp.restrict _).integrable one_le_two)

/-- **Pointwise bound of the form** away from the diagonal, where `φ(y) = 0`. -/
theorem abs_nonlocalIntegrand_le_of_eq_zero {w : ℝ} {z : E × E} (h0 : φ z.2 = 0)
    (hK0 : 0 ≤ K z.1 z.2) (hw : K z.1 z.2 ≤ w) :
    |nonlocalIntegrand K u φ z| ≤ w * (|u z.1 * φ z.1| + |φ z.1| * |u z.2|) := by
  have e : nonlocalIntegrand K u φ z = K z.1 z.2 * (u z.1 * φ z.1 - φ z.1 * u z.2) := by
    simp only [nonlocalIntegrand, h0]
    ring
  rw [e, abs_mul, abs_of_nonneg hK0]
  refine mul_le_mul hw ?_ (abs_nonneg _) (hK0.trans hw)
  rw [← abs_mul (φ z.1)]
  exact abs_sub _ _

/-- The integrand of the form is symmetric in the two variables. -/
theorem nonlocalIntegrand_swap (K : E → E → ℝ) (u φ : E → ℝ) (z : E × E) :
    nonlocalIntegrand K u φ z.swap = nonlocalIntegrand K u φ z := by
  simp only [nonlocalIntegrand, Prod.fst_swap, Prod.snd_swap]
  ring

/-- The global energy integrand of a test function is integrable. -/
theorem IsNonlocalTest.integrable_sq_sub (hφ : IsNonlocalTest s Ω φ) :
    Integrable (fun z : E × E ↦ (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      (volume.prod volume) := by
  have h := integrable_sq_sub_of_fracDiffENorm_lt_top hφ.energy
  rwa [Measure.restrict_univ] at h

/-- The majorant `(|u(x) φ(x)| + |φ(x)| |u(y)|) (1 + |y|)^{−d−2s}` of the form far from the
diagonal. -/
def formTailMajorant (s : ℝ) (u φ : E → ℝ) (z : E × E) : ℝ :=
  |u z.1 * φ z.1| * (1 + ‖z.2‖) ^ (-((d : ℝ) + 2 * s)) +
    |φ z.1| * (|u z.2| * (1 + ‖z.2‖) ^ (-((d : ℝ) + 2 * s)))

/-- The far majorant is nonnegative. -/
theorem formTailMajorant_nonneg (s : ℝ) (u φ : E → ℝ) (z : E × E) :
    0 ≤ formTailMajorant s u φ z := by
  unfold formTailMajorant
  positivity

/-- The far majorant is integrable. -/
theorem integrable_formTailMajorant (hs : 0 < s) (hu : HasLocalEnergy s Ω u)
    (hφ : IsNonlocalTest s Ω φ) :
    Integrable (formTailMajorant s u φ) (volume.prod volume) := by
  have hw : Integrable fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) := by
    simpa only [one_mul] using (integrableWeighted_const (d := d)
      (show 0 < 2 * s by positivity) 1).integrable
  have huw : Integrable fun y : E ↦ |u y| * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) := by
    refine hu.weighted.integrable.norm.congr (.of_forall fun y ↦ ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)))]
  exact ((hu.integrable_mul hφ).abs.mul_prod hw).add (hφ.integrable.abs.mul_prod huw)

/-- The integrand of the form is measurable. -/
theorem aestronglyMeasurable_nonlocalIntegrand (hK : Measurable (Function.uncurry K))
    (hu : AEStronglyMeasurable u volume) (hφ : AEStronglyMeasurable φ volume) :
    AEStronglyMeasurable (nonlocalIntegrand K u φ) (volume.prod volume) := by
  have hK1 : Measurable fun z : E × E ↦ K z.1 z.2 := hK
  have hK2 : Measurable fun z : E × E ↦ K z.2 z.1 := hK.comp measurable_swap
  exact (hu.comp_fst.sub hu.comp_snd).mul ((hφ.comp_fst.mul hK1.aestronglyMeasurable).sub
    (hφ.comp_snd.mul hK2.aestronglyMeasurable))

/-- **Global pointwise bound of the form**: the energy near the diagonal, the antisymmetric part,
and the far majorant. Here `φ = 0` outside `C`, and `|x − y|^{−d−2s} ≤ M (1 + |y|)^{−d−2s}` for
`x ∈ C`, `y ∉ C'`. -/
theorem abs_nonlocalIntegrand_le_majorant {C C' : Set E} (hCC' : C ⊆ C') {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ C, ∀ y ∉ C',
      ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤ M * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)))
    (hφ : ∀ x ∉ C, φ x = 0) (hlam : 0 < lam) {z : E × E}
    (h1 : lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ≤ K z.1 z.2)
    (h1' : lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ≤ K z.2 z.1)
    (h2 : K z.1 z.2 ≤ |Lam| * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
    (h2' : K z.2 z.1 ≤ |Lam| * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) :
    |nonlocalIntegrand K u φ z| ≤ (|Lam| + 1) * (C' ×ˢ C').indicator (fun z : E × E ↦
        (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) z +
      |Lam| * ((φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) +
      (φ z.1 ^ 2 * kernelDrift s K z + φ z.2 ^ 2 * kernelDrift s K z) +
      |Lam| * M * (formTailMajorant s u φ z + formTailMajorant s u φ z.swap) := by
  set k := ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) with hkdef
  have hk : 0 ≤ k := by positivity
  have hL0 : 0 ≤ |Lam| := abs_nonneg _
  have hD := kernelDrift_nonneg s K z
  have hT := formTailMajorant_nonneg s u φ z
  have hT' := formTailMajorant_nonneg s u φ z.swap
  have hlk : 0 ≤ lam * k := by positivity
  have n1 : 0 ≤ (|Lam| + 1) * (C' ×ˢ C').indicator (fun z : E × E ↦
      (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) z :=
    mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) z)
  have n2 : 0 ≤ |Lam| * ((φ z.1 - φ z.2) ^ 2 * k) := by positivity
  have n3 : 0 ≤ φ z.1 ^ 2 * kernelDrift s K z + φ z.2 ^ 2 * kernelDrift s K z := by positivity
  have n4 : 0 ≤ |Lam| * M * formTailMajorant s u φ z := by positivity
  have n5 : 0 ≤ |Lam| * M * formTailMajorant s u φ z.swap := by positivity
  have hzero (h1 : z.1 ∉ C) (h2 : z.2 ∉ C) : nonlocalIntegrand K u φ z = 0 := by
    simp [nonlocalIntegrand, hφ _ h1, hφ _ h2]
  by_cases hz : z.1 ∈ C' ∧ z.2 ∈ C'
  · have h := abs_nonlocalIntegrand_le (u := u) (φ := φ) hk hD hlam h1 h1' h2 h2'
      (sq_sub_eq_kernelDrift_mul s K z).le
    rw [indicator_of_mem (mk_mem_prod hz.1 hz.2)]
    linarith
  by_cases hz1 : z.1 ∈ C
  · have hz2 : z.2 ∉ C' := fun h ↦ hz ⟨hCC' hz1, h⟩
    have h := abs_nonlocalIntegrand_le_of_eq_zero (u := u) (hφ _ fun h ↦ hz2 (hCC' h))
      (hlk.trans h1) (h2.trans (mul_le_mul_of_nonneg_left (hM _ hz1 _ hz2) hL0))
    have e : |Lam| * (M * (1 + ‖z.2‖) ^ (-((d : ℝ) + 2 * s))) *
        (|u z.1 * φ z.1| + |φ z.1| * |u z.2|) = |Lam| * M * formTailMajorant s u φ z := by
      unfold formTailMajorant
      ring
    linarith
  by_cases hz2 : z.2 ∈ C
  · have hz1' : z.1 ∉ C' := fun h ↦ hz ⟨h, hCC' hz2⟩
    have hM' := hM _ hz2 _ hz1'
    rw [norm_sub_rev, ← hkdef] at hM'
    have h := abs_nonlocalIntegrand_le_of_eq_zero (z := z.swap) (u := u) (φ := φ) (hφ _ hz1)
      (hlk.trans h1') (h2'.trans (mul_le_mul_of_nonneg_left hM' hL0))
    rw [nonlocalIntegrand_swap] at h
    have e : |Lam| * (M * (1 + ‖z.1‖) ^ (-((d : ℝ) + 2 * s))) *
        (|u z.swap.1 * φ z.swap.1| + |φ z.swap.1| * |u z.swap.2|) =
          |Lam| * M * formTailMajorant s u φ z.swap := by
      simp only [formTailMajorant, Prod.fst_swap, Prod.snd_swap]
      ring
    linarith
  rw [hzero hz1 hz2, abs_zero]
  linarith

/-- **Absolute convergence of the form** for `u` of local energy and `φ` a test function. -/
theorem integrable_nonlocalIntegrand (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hu : HasLocalEnergy s Ω u) (hΩ : IsOpen Ω) (hφ : IsNonlocalTest s Ω φ) :
    Integrable (nonlocalIntegrand K u φ) (volume.prod volume) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hφ.compact.exists_cthickening_subset_open hΩ hφ.subset
  have hC' : IsCompact (cthickening δ (tsupport φ)) := hφ.compact.cthickening
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight (d := d) hs hφ.compact hδ
  have hfar : ∀ x ∈ tsupport φ, ∀ y ∉ cthickening δ (tsupport φ), δ ≤ ‖x - y‖ :=
    fun x hx y hy ↦ by
      by_contra h
      exact hy (mem_cthickening_of_dist_le y x δ _ hx (by rw [dist_comm, dist_eq_norm]; linarith))
  have hG₁ : Integrable ((cthickening δ (tsupport φ) ×ˢ cthickening δ (tsupport φ)).indicator
      fun z : E × E ↦ (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      (volume.prod volume) := by
    rw [integrable_indicator_iff (hC'.measurableSet.prod hC'.measurableSet), IntegrableOn,
      ← Measure.prod_restrict]
    exact integrable_sq_sub_of_fracDiffENorm_lt_top (hu.energy _ hδΩ hC')
  have hH := integrable_sq_mul_kernelDrift hK hφ.memLp
  have hH' : Integrable (fun z : E × E ↦ φ z.2 ^ 2 * kernelDrift s K z) (volume.prod volume) := by
    refine hH.swap.congr (.of_forall fun z ↦ ?_)
    simp only [Function.comp_apply, kernelDrift, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2]
    ring
  have hF := integrable_formTailMajorant hs hu hφ
  refine Integrable.mono' (((hG₁.const_mul (|Lam| + 1)).add
    (hφ.integrable_sq_sub.const_mul |Lam|)).add (hH.add hH') |>.add
      ((hF.add hF.swap).const_mul (|Lam| * M)))
    (aestronglyMeasurable_nonlocalIntegrand hK.measurable hu.weighted.aestronglyMeasurable
      hφ.memLp.aestronglyMeasurable) ?_
  filter_upwards [hK.lower, hK.upper, hK.transpose.lower, hK.transpose.upper] with z h1 h2 h1' h2'
  have hL : ∀ {t}, t ≤ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) →
      t ≤ |Lam| * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := fun h ↦
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self Lam) (by positivity))
  exact abs_nonlocalIntegrand_le_majorant (self_subset_cthickening _) hM0
    (fun x hx y hy ↦ hM x hx y (hfar x hx y hy))
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx) hK.lam_pos h1 h1' (hL h2) (hL h2')

end EllipticRegularity
