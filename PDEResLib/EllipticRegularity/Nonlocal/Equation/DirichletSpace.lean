import PDEResLib.EllipticRegularity.Foundations.Geometry.QuadraticMean
import PDEResLib.EllipticRegularity.Nonlocal.Equation.SmoothTests
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.CrossExponentCompact
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Extension.Lipschitz

/-!
# The energy space of the nonlocal Dirichlet problem

For a bounded set `Ω` the energy space of the Dirichlet problem consists of the functions in
`H^s(ℝᵈ)` which vanish outside `Ω`. No regularity of `Ω` is needed.

## Main definitions

* `HasGlobalEnergy s φ`: `φ ∈ H^s(ℝᵈ)`.
* `IsDirichletTest s Ω φ`: `φ ∈ H^s(ℝᵈ)` and `φ = 0` outside `Ω`.
* `gagliardoSq s φ`: the energy `∬ |φ(x) − φ(y)|² |x − y|^{−d−2s} dy dx`.
* `dirichletSubmodule s Ω`: the closed subspace of the Hilbert space `H^s(ℝᵈ)` of functions
  vanishing outside `Ω`.

## Main results

* `exists_integral_sq_le_gagliardoSq`: the Poincaré inequality, for every `d ≥ 1` and `s`, from the
  far part of the kernel.
* `exists_subseq_tendsto_of_isDirichletTest`: bounded sequences have subsequences which converge
  in `L²(ℝᵈ)`.
* `isCompactOperator_dirichletToLp`: the embedding in `L²(ℝᵈ)` is compact.

## References

* M. Felsinger, M. Kassmann, P. Voigt, *The Dirichlet problem for nonlocal operators*, Math. Z. 279
  (2015).
-/

open MeasureTheory Metric Set Filter PDEResLib TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s : ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
  {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Functions of finite energy** on the whole space: `φ ∈ H^s(ℝᵈ)`. -/
structure HasGlobalEnergy (s : ℝ) (φ : E → ℝ) : Prop where
  /-- Square integrability. -/
  memLp : MemLp φ 2 volume
  /-- Finiteness of the energy. -/
  energy : fracDiffENorm volume univ 2 s φ < ⊤

/-- **Test functions of the Dirichlet problem**: `φ ∈ H^s(ℝᵈ)` with `φ = 0` outside `Ω`. -/
structure IsDirichletTest (s : ℝ) (Ω : Set E) (φ : E → ℝ) : Prop extends HasGlobalEnergy s φ where
  /-- The function vanishes outside `Ω`. -/
  zero : ∀ x ∉ Ω, φ x = 0

/-- The energy `∬ |φ(x) − φ(y)|² |x − y|^{−d−2s} dy dx`. -/
def gagliardoSq (s : ℝ) (φ : E → ℝ) : ℝ :=
  ∫ z : E × E, (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ∂(volume.prod volume)

/-- The energy is nonnegative. -/
theorem gagliardoSq_nonneg (s : ℝ) (φ : E → ℝ) : 0 ≤ gagliardoSq s φ :=
  integral_nonneg fun z ↦ by positivity

/-- The energy integrand is integrable. -/
theorem HasGlobalEnergy.integrable_sq_sub (hφ : HasGlobalEnergy s φ) :
    Integrable (fun z : E × E ↦ (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      (volume.prod volume) := by
  have h := integrable_sq_sub_of_fracDiffENorm_lt_top hφ.energy
  rwa [Measure.restrict_univ] at h

/-- The energy is the square of the Gagliardo seminorm. -/
theorem HasGlobalEnergy.gagliardoSq_eq (hφ : HasGlobalEnergy s φ) :
    gagliardoSq s φ = (fracDiffENorm volume univ 2 s φ).toReal ^ 2 :=
  integral_sq_sub_eq_toReal_sq hφ.energy

/-- Finite energy depends only on the a.e. class. -/
theorem HasGlobalEnergy.congr_ae (hφ : HasGlobalEnergy s φ) (h : φ =ᵐ[volume] ψ) :
    HasGlobalEnergy s ψ :=
  ⟨hφ.memLp.ae_eq h, by rw [← fracDiffENorm_congr_ae (ae_restrict_of_ae h)]; exact hφ.energy⟩

/-- Functions of finite energy form a vector space: negation. -/
theorem HasGlobalEnergy.neg (hφ : HasGlobalEnergy s φ) : HasGlobalEnergy s (-φ) :=
  ⟨hφ.memLp.neg, by rw [fracDiffENorm_neg]; exact hφ.energy⟩

/-- Functions of finite energy form a vector space: differences. -/
theorem HasGlobalEnergy.sub (hφ : HasGlobalEnergy s φ) (hψ : HasGlobalEnergy s ψ) :
    HasGlobalEnergy s (φ - ψ) :=
  ⟨hφ.memLp.sub hψ.memLp, (fracDiffENorm_sub_le one_le_two).trans_lt
    (ENNReal.add_lt_top.2 ⟨hφ.energy, hψ.energy⟩)⟩

/-- Functions of finite energy form a vector space: sums. -/
theorem HasGlobalEnergy.add (hφ : HasGlobalEnergy s φ) (hψ : HasGlobalEnergy s ψ) :
    HasGlobalEnergy s (φ + ψ) := by
  simpa using hφ.sub hψ.neg

/-- Functions of finite energy form a vector space: multiples. -/
theorem HasGlobalEnergy.const_mul (hφ : HasGlobalEnergy s φ) (c : ℝ) :
    HasGlobalEnergy s fun x ↦ c * φ x :=
  ⟨hφ.memLp.const_mul c, by
    have h := fracDiffENorm_const_smul (μ := volume) (Ω := univ) (p := 2) (s := s) c φ
    exact h ▸ ENNReal.mul_lt_top eNorm_lt_top hφ.energy⟩

/-- Functions of finite energy are of local energy in every set. -/
theorem HasGlobalEnergy.hasLocalEnergy (hs : 0 < s) (hφ : HasGlobalEnergy s φ) (Ω : Set E) :
    HasLocalEnergy s Ω φ where
  weighted := by
    have hw : Integrable fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) := by
      simpa using (integrableWeighted_const (d := d) (σ := 2 * s) (by positivity) 1).integrable
    refine (hφ.memLp.integrable_sq.add hw).mono' (hφ.memLp.aestronglyMeasurable.mul
      (continuous_weight _).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    have h1 : (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
        (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
    have h0 := weight_pos (2 * s) y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, Pi.add_apply, ← sq_abs (φ y)]
    nlinarith [sq_nonneg (|φ y| - (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))), abs_nonneg (φ y),
      sq_nonneg |φ y|]
  memLp C _ _ := hφ.memLp.restrict C
  energy C _ _ := (fracDiffENorm_mono_set (subset_univ C) φ).trans_lt hφ.energy

/-- Compactly supported test functions are test functions of the Dirichlet problem. -/
theorem IsNonlocalTest.isDirichletTest (hφ : IsNonlocalTest s Ω φ) : IsDirichletTest s Ω φ :=
  ⟨⟨hφ.memLp, hφ.energy⟩, fun _ hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ.subset h)⟩

/-- Test functions of the Dirichlet problem in a bounded set `Ω` are compactly supported test
functions in every open set containing the closure of `Ω`. -/
theorem IsDirichletTest.isNonlocalTest (hφ : IsDirichletTest s Ω φ)
    (hΩ : Bornology.IsBounded Ω) (hΩΩ' : closure Ω ⊆ Ω') : IsNonlocalTest s Ω' φ := by
  have h : tsupport φ ⊆ closure Ω := closure_mono fun x hx ↦ by
    by_contra h
    exact hx (hφ.zero x h)
  exact ⟨hφ.memLp, hφ.energy, hΩ.isCompact_closure.of_isClosed_subset (isClosed_tsupport φ) h,
    h.trans hΩΩ'⟩

/-! ### The Poincaré inequality -/

/-- **The Poincaré inequality**: `∫ φ² ≤ P ∬ |φ(x) − φ(y)|² |x − y|^{−d−2s} dy dx` for `φ ∈ H^s`
vanishing outside a bounded set `Ω`. -/
theorem exists_integral_sq_le_gagliardoSq (hd : 0 < d) (hs : 0 < s)
    (hΩ : Bornology.IsBounded Ω) :
    ∃ P : ℝ, 0 < P ∧ ∀ φ : E → ℝ, IsDirichletTest s Ω φ →
      ∫ x, φ x ^ 2 ≤ P * gagliardoSq s φ := by
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact hd
  obtain ⟨R, hR0, hR⟩ := hΩ.subset_ball_lt 0 0
  set p : ℝ := (d : ℝ) + 2 * s with hp
  have hp0 : 0 < p := by positivity
  -- the annulus `D` is outside `Ω`, at bounded distance
  set D : Set E := ball 0 (2 * R) \ ball 0 R
  have hDm : MeasurableSet D := measurableSet_ball.diff measurableSet_ball
  have hDfin : volume D ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hDpos : 0 < (volume D).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ ?_) hDfin
    obtain ⟨y, hy⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 3 / 2 * R by positivity)
    have hopen : IsOpen {y : E | R < ‖y‖ ∧ ‖y‖ < 2 * R} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    refine (hopen.measure_pos volume ⟨y, by rw [mem_ofPred_eq, hy]; constructor <;> linarith⟩).ne'
      (measure_mono_null (fun z hz ↦ ?_) h0)
    exact ⟨mem_ball_zero_iff.2 hz.2, fun h ↦ (mem_ball_zero_iff.1 h).not_gt hz.1⟩
  set c : ℝ := (3 * R) ^ (-p) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨(c * (volume D).toReal)⁻¹, by positivity, fun φ hφ ↦ ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hint : Integrable (fun z : E × E ↦ φ z.1 ^ 2 * D.indicator (fun _ ↦ c) z.2)
      (volume.prod volume) :=
    hφ.memLp.integrable_sq.mul_prod ((integrable_indicator_iff hDm).2 (integrableOn_const hDfin))
  have h1 : ∫ z : E × E, φ z.1 ^ 2 * D.indicator (fun _ ↦ c) z.2 ∂(volume.prod volume) =
      (∫ x, φ x ^ 2) * (c * (volume D).toReal) := by
    rw [integral_prod_mul (fun x ↦ φ x ^ 2) (D.indicator fun _ ↦ c), integral_indicator hDm,
      setIntegral_const, smul_eq_mul, mul_comm c]
    rfl
  rw [← h1]
  refine integral_mono hint hφ.integrable_sq_sub fun z ↦ ?_
  dsimp only
  by_cases hz2 : z.2 ∈ D
  · rw [indicator_of_mem hz2]
    have h2 : φ z.2 = 0 := hφ.zero _ fun h ↦ hz2.2 (hR h)
    by_cases hz1 : z.1 ∈ Ω
    · rw [h2, sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h3 := mem_ball_zero_iff.1 (hR hz1)
      have h4 := mem_ball_zero_iff.1 hz2.1
      have h5 : R ≤ ‖z.2‖ := not_lt.1 fun h ↦ hz2.2 (mem_ball_zero_iff.2 h)
      have h6 : 0 < ‖z.1 - z.2‖ := by
        have := norm_sub_norm_le z.2 z.1
        rw [norm_sub_rev] at this
        linarith
      exact Real.rpow_le_rpow_of_nonpos h6 ((norm_sub_le _ _).trans (by linarith)) (by linarith)
    · rw [hφ.zero _ hz1, zero_pow two_ne_zero, zero_mul]
      positivity
  · rw [indicator_of_notMem hz2, mul_zero]
    positivity

/-! ### Compactness -/

/-- **Compactness**: a sequence of test functions of the Dirichlet problem with bounded `L²` norms
and energies has a subsequence which converges in `L²(ℝᵈ)`. -/
theorem exists_subseq_tendsto_of_isDirichletTest (hs : 0 < s) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) {f : ℕ → E → ℝ} (hf : ∀ n, IsDirichletTest s Ω (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) 2 volume ≤ ENNReal.ofReal M)
    (hsM : ∀ n, fracDiffENorm volume univ 2 s (f n) ≤ ENNReal.ofReal M) :
    ∃ (g : E → ℝ) (θ : ℕ → ℕ), StrictMono θ ∧ MemLp g 2 volume ∧ (∀ x ∉ Ω, g x = 0) ∧
      Tendsto (fun n ↦ eLpNorm (f (θ n) - g) 2 volume) atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR0, hR⟩ := hΩ.subset_ball_lt 0 0
  obtain ⟨g, θ, hθ, hg, hlim⟩ := exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le_of_convex
    (μ := (volume : Measure E)) (Ω := ball (0 : E) R) (p := 2) ENNReal.ofNat_ne_top isOpen_ball
    (convex_ball 0 R) isBounded_ball hs (fun n ↦ (hf n).memLp.restrict _)
    (fun n ↦ (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hfM n))
    fun n ↦ (fracDiffENorm_mono_set (subset_univ _) _).trans (hsM n)
  have hgi : MemLp (Ω.indicator g) 2 volume := (memLp_indicator_iff_restrict
    hΩm.nullMeasurableSet).2 (hg.mono_measure (Measure.restrict_mono hR le_rfl))
  have hB : NullMeasurableSet (ball (0 : E) R) volume := measurableSet_ball.nullMeasurableSet
  have hle : ∀ n, eLpNorm (f (θ n) - Ω.indicator g) 2 volume ≤
      eLpNorm (f (θ n) - g) 2 (volume.restrict (ball 0 R)) := fun n ↦ by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB]
    refine eLpNorm_mono ((hf _).memLp.sub hgi).aestronglyMeasurable fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem (hR hx), Pi.sub_apply, Pi.sub_apply, indicator_of_mem hx]
    · rw [Pi.sub_apply, indicator_of_notMem hx, (hf _).zero x hx, sub_zero, norm_zero]
      exact norm_nonneg _
  refine ⟨Ω.indicator g, θ, hθ, hgi, fun x hx ↦ indicator_of_notMem hx _,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle⟩

/-! ### The Hilbert space -/

/-- The Hilbert space `H^s(ℝᵈ)` of real functions. -/
abbrev GlobalEnergySpace (d : ℕ) (s : ℝ) : Type :=
  WspSpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 s ℝ

/-- The restriction to the whole space does not change the measure. -/
theorem restrict_coe_top : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- Transfer of `L²` seminorms from the measure restricted to the whole space. -/
theorem eLpNorm_restrict_coe_top (g : E → ℝ) :
    eLpNorm g 2 (volume.restrict ((⊤ : Opens E) : Set E)) = eLpNorm g 2 volume := by
  rw [restrict_coe_top]

/-- Transfer of Gagliardo seminorms from the whole space as an open set. -/
theorem fracDiffENorm_coe_top (g : E → ℝ) :
    fracDiffENorm volume ((⊤ : Opens E) : Set E) 2 s g = fracDiffENorm volume univ 2 s g := by
  rw [Opens.coe_top]

/-- Transfer of a.e. properties from the measure restricted to the whole space. -/
theorem ae_restrict_coe_top {q : E → Prop} :
    (∀ᵐ x ∂volume.restrict ((⊤ : Opens E) : Set E), q x) ↔ ∀ᵐ x : E, q x := by
  rw [restrict_coe_top]

/-- Membership in `W^{s,2}` of the whole space is finiteness of the energy. -/
theorem memWsp_top_iff (hs : s ∈ Ioo (0 : ℝ) 1) :
    MemWsp (volume : Measure E) ⊤ 2 s φ ↔ HasGlobalEnergy s φ := by
  rw [memWsp_iff_of_mem_Ioo hs, restrict_coe_top, Opens.coe_top]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Elements of `H^s(ℝᵈ)` are functions of finite energy. -/
theorem hasGlobalEnergy_coe (hs : s ∈ Ioo (0 : ℝ) 1) (v : GlobalEnergySpace d s) :
    HasGlobalEnergy s (v : E → ℝ) :=
  (memWsp_top_iff hs).1 v.memWsp

/-- Functions of finite energy define elements of `H^s(ℝᵈ)`. -/
theorem HasGlobalEnergy.exists_coe_ae_eq (hs : s ∈ Ioo (0 : ℝ) 1) (hφ : HasGlobalEnergy s φ) :
    ∃ v : GlobalEnergySpace d s, (v : E → ℝ) =ᵐ[volume] φ := by
  have h : MemWsp (volume : Measure E) ⊤ 2 s φ := (memWsp_top_iff hs).2 hφ
  exact ⟨WspSpace.toWspSpace ⟨_, h.toLp_mem⟩, ae_restrict_coe_top.1 h.memLp.coeFn_toLp⟩

/-- The square of the `L²` seminorm as a Bochner integral. -/
theorem toReal_eLpNorm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : MemLp g 2 μ) : (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using (integral_norm_sq_eq_toReal_eLpNorm_sq hg).symm

/-- `∫ v² ≤ ‖v‖²` in `H^s(ℝᵈ)`. -/
theorem integral_sq_le_norm_sq (hs : s ∈ Ioo (0 : ℝ) 1) (v : GlobalEnergySpace d s) :
    ∫ x, (v : E → ℝ) x ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := WspSpace.eLpNorm_restrict_le_enorm v
  rw [eLpNorm_restrict_coe_top] at h
  rw [← toReal_eLpNorm_sq_eq_integral (hasGlobalEnergy_coe hs v).memLp]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
  rw [← toReal_eNorm v]
  exact ENNReal.toReal_mono eNorm_ne_top h

/-- The energy is at most `‖v‖²` in `H^s(ℝᵈ)`. -/
theorem gagliardoSq_le_norm_sq (hs : s ∈ Ioo (0 : ℝ) 1) (v : GlobalEnergySpace d s) :
    gagliardoSq s (v : E → ℝ) ≤ ‖v‖ ^ 2 := by
  rw [(hasGlobalEnergy_coe hs v).gagliardoSq_eq]
  have h := WspSpace.fracDiffENorm_le_enorm_of_mem_Ioo hs v
  rw [fracDiffENorm_coe_top] at h
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
  rw [← toReal_eNorm v]
  exact ENNReal.toReal_mono eNorm_ne_top h

/-- `‖v‖² ≤ 2 (∫ v² + ∬ |v(x) − v(y)|² |x − y|^{−d−2s})` in `H^s(ℝᵈ)`. -/
theorem norm_sq_le_two_mul (hs : s ∈ Ioo (0 : ℝ) 1) (v : GlobalEnergySpace d s) :
    ‖v‖ ^ 2 ≤ 2 * ((∫ x, (v : E → ℝ) x ^ 2) + gagliardoSq s (v : E → ℝ)) := by
  have h := WspSpace.enorm_le_of_mem_Ioo hs v
  rw [eLpNorm_restrict_coe_top, fracDiffENorm_coe_top] at h
  have hv := hasGlobalEnergy_coe hs v
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hv.memLp.eLpNorm_ne_top, hv.energy.ne⟩) h
  rw [ENNReal.toReal_add hv.memLp.eLpNorm_ne_top hv.energy.ne, toReal_eNorm] at h2
  rw [hv.gagliardoSq_eq, ← toReal_eLpNorm_sq_eq_integral hv.memLp]
  have h3 := pow_le_pow_left₀ (norm_nonneg v) h2 2
  exact h3.trans add_sq_le

/-- **The energy space of the Dirichlet problem**: the functions in `H^s(ℝᵈ)` which vanish a.e.
outside `Ω`, as a closed subspace. -/
def dirichletSubmodule (s : ℝ) (Ω : Set E) : Submodule ℝ (GlobalEnergySpace d s) :=
  LinearMap.ker ((LpToLpRestrictCLM E ℝ ℝ (volume.restrict ((⊤ : Opens E) : Set E)) 2 Ωᶜ).comp
    (WspSpace.toLpCLM ℝ (volume : Measure E) ⊤ 2 s ℝ) :
      GlobalEnergySpace d s →ₗ[ℝ] Lp ℝ 2 ((volume.restrict ((⊤ : Opens E) : Set E)).restrict Ωᶜ))

/-- The energy space is closed. -/
theorem isClosed_dirichletSubmodule (s : ℝ) (Ω : Set E) :
    IsClosed (dirichletSubmodule s Ω : Set (GlobalEnergySpace d s)) :=
  ContinuousLinearMap.isClosed_ker _

/-- The energy space of the Dirichlet problem is a Hilbert space. -/
instance (s : ℝ) (Ω : Set E) : CompleteSpace (dirichletSubmodule s Ω) :=
  (isClosed_dirichletSubmodule s Ω).completeSpace_coe

/-- Membership in the energy space: `v = 0` a.e. outside `Ω`. -/
theorem mem_dirichletSubmodule_iff (hΩ : MeasurableSet Ω) {v : GlobalEnergySpace d s} :
    v ∈ dirichletSubmodule s Ω ↔ ∀ᵐ x : E, x ∉ Ω → (v : E → ℝ) x = 0 := by
  have h := LpToLpRestrictCLM_coeFn ℝ (μ := volume.restrict ((⊤ : Opens E) : Set E)) (p := 2) Ωᶜ
    v.toLp
  have e : v ∈ dirichletSubmodule s Ω ↔
      LpToLpRestrictCLM E ℝ ℝ (volume.restrict ((⊤ : Opens E) : Set E)) 2 Ωᶜ v.toLp = 0 := Iff.rfl
  have h1 : (∀ᵐ x : E, x ∉ Ω → (v : E → ℝ) x = 0) ↔
      (v.toLp : E → ℝ) =ᵐ[(volume.restrict ((⊤ : Opens E) : Set E)).restrict Ωᶜ] 0 :=
    ae_restrict_coe_top.symm.trans (ae_restrict_iff' hΩ.compl).symm
  rw [e, Lp.eq_zero_iff_ae_eq_zero, h1]
  exact ⟨fun h0 ↦ h.symm.trans h0, fun h0 ↦ h.trans h0⟩

/-- Elements of the energy space, cut off outside `Ω`, are test functions of the Dirichlet
problem. -/
theorem isDirichletTest_indicator (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : MeasurableSet Ω)
    (v : dirichletSubmodule s Ω) :
    ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume]
        Ω.indicator ((v : GlobalEnergySpace d s) : E → ℝ) ∧
      IsDirichletTest s Ω (Ω.indicator ((v : GlobalEnergySpace d s) : E → ℝ)) := by
  have h : ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume]
      Ω.indicator ((v : GlobalEnergySpace d s) : E → ℝ) := by
    filter_upwards [(mem_dirichletSubmodule_iff hΩ).1 v.2] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [indicator_of_mem hxΩ]
    · rw [indicator_of_notMem hxΩ, hx hxΩ]
  exact ⟨h, (hasGlobalEnergy_coe hs _).congr_ae h, fun x hx ↦ indicator_of_notMem hx _⟩

/-- Test functions of the Dirichlet problem define elements of the energy space. -/
theorem IsDirichletTest.exists_coe_ae_eq (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : MeasurableSet Ω)
    (hφ : IsDirichletTest s Ω φ) :
    ∃ v : dirichletSubmodule s Ω, ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] φ := by
  obtain ⟨v, hv⟩ := hφ.toHasGlobalEnergy.exists_coe_ae_eq hs
  exact ⟨⟨v, (mem_dirichletSubmodule_iff hΩ).2 (hv.mono fun x hx h ↦ hx.trans (hφ.zero x h))⟩, hv⟩

/-- The embedding of the energy space in `L²(ℝᵈ)`. -/
def dirichletToLp (s : ℝ) (Ω : Set E) :
    dirichletSubmodule s Ω →L[ℝ] Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)) :=
  (WspSpace.toLpCLM ℝ (volume : Measure E) ⊤ 2 s ℝ).comp (dirichletSubmodule s Ω).subtypeL

/-- The embedding of the energy space is the inclusion. -/
theorem dirichletToLp_apply (v : dirichletSubmodule s Ω) :
    dirichletToLp s Ω v = (v : GlobalEnergySpace d s).toLp := rfl

/-- **The embedding of the energy space in `L²` is compact**, for a bounded set `Ω`. -/
theorem isCompactOperator_dirichletToLp (hs : s ∈ Ioo (0 : ℝ) 1)
    (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) :
    IsCompactOperator (dirichletToLp (d := d) s Ω) := by
  refine IsCompactOperator.of_forall_exists_subseq_tendsto (X := dirichletSubmodule s Ω)
    (Y := Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (T := dirichletToLp s Ω) fun u hu ↦ ?_
  have hrep := fun n ↦ isDirichletTest_indicator hs hΩm (u n)
  have hnorm : ∀ n, ‖(u n : GlobalEnergySpace d s)‖ₑ ≤ ENNReal.ofReal 1 := fun n ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hu n)
  obtain ⟨g, θ, hθ, hg, -, hlim⟩ := exists_subseq_tendsto_of_isDirichletTest hs.1 hΩ hΩm
    (fun n ↦ (hrep n).2) (M := 1)
    (fun n ↦ by
      rw [← eLpNorm_congr_ae (hrep n).1, ← eLpNorm_restrict_coe_top]
      exact (WspSpace.eLpNorm_restrict_le_enorm _).trans (hnorm n))
    fun n ↦ by
      rw [← fracDiffENorm_congr_ae (ae_restrict_of_ae (hrep n).1), ← fracDiffENorm_coe_top]
      exact (WspSpace.fracDiffENorm_le_enorm_of_mem_Ioo hs _).trans (hnorm n)
  have hg' : MemLp g 2 (volume.restrict ((⊤ : Opens E) : Set E)) := by rwa [restrict_coe_top]
  refine ⟨θ, hg'.toLp g, hθ, (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g hg').2 ?_⟩
  refine hlim.congr fun n ↦ ?_
  refine Eq.trans ?_ (eLpNorm_restrict_coe_top _).symm
  exact eLpNorm_congr_ae ((hrep (θ n)).1.symm.sub .rfl)

end EllipticRegularity
