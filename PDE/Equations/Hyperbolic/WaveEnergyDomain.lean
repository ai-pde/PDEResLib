import PDE.Equations.Parabolic.EnergyDecay
import PDE.Equations.Parabolic.DynamicBoundaryEnergy
import PDE.Methods.ODEMethods.GronwallInequalities
import PDE.Basics.Laplace.RobinUniqueness

/-!
# Energy of the wave equation on a bounded domain with Dirichlet data

For `u : Ω × (0,∞) → ℝ` with `u = 0` on `∂Ω` (hence `u_t = 0` there), the energy
`E(t) = ∫_Ω (u_t² + |∇u|²) dx` satisfies `E'(t) = 2 ∫_Ω u_t (u_tt − Δu) dx` (differentiate under the
integral and use Green's first identity for `∫ ∇u_t·∇u = −∫ u_t Δu`). Consequences: uniqueness for
`u_tt − Δu = f` (the difference has `E' = 0`, `E(0) = 0`), and for the damped equation
`u_tt − Δu + u_t = 0` (`E' = −2∫u_t² ≤ 0`).
-/

open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace
open GeneralizedDivergenceStandalone

namespace Hyperbolic

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- The wave energy `∫_Ω (u_t² + |∇u|²)`. -/
noncomputable def waveEnergy (Ω : Set (EN m)) (u : EN m → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, (deriv (u x) t ^ 2 + ‖gradient (fun y ↦ u y t) x‖ ^ 2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Regularity package** for a classical solution on `Ω̄ × [0,∞)` with zero Dirichlet data:
`C²` slices on a neighbourhood `O ⊇ Ω̄`, `C²` in time, all second derivatives jointly continuous. -/
structure IsWaveDirichletRegular (Ω O : Set (EN m)) (u : EN m → ℝ → ℝ) : Prop where
  slice : ∀ t : ℝ, 0 ≤ t → ContDiffOn ℝ 2 (fun y ↦ u y t) O
  time_slice : ∀ t : ℝ, 0 ≤ t → ContDiffOn ℝ 1 (fun y ↦ deriv (u y) t) O
  time : ∀ x ∈ O, ContDiff ℝ 2 (u x)
  bc : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 ≤ t → u x t = 0
  bc_t : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → deriv (u x) t = 0
  cont : ContinuousOn (fun p : EN m × ℝ ↦ u p.1 p.2) (closure Ω ×ˢ Ici 0)
  ut_cont : ContinuousOn (fun p : EN m × ℝ ↦ deriv (u p.1) p.2) (closure Ω ×ˢ Ici 0)
  utt_cont : ContinuousOn (fun p : EN m × ℝ ↦ deriv (deriv (u p.1)) p.2) (closure Ω ×ˢ Ici 0)
  grad_cont : ContinuousOn (fun p : EN m × ℝ ↦ gradient (fun y ↦ u y p.2) p.1) (closure Ω ×ˢ Ici 0)
  gradt_cont : ContinuousOn (fun p : EN m × ℝ ↦ gradient (fun y ↦ deriv (u y) p.2) p.1)
    (closure Ω ×ˢ Ici 0)
  lap_cont : ContinuousOn (fun p : EN m × ℝ ↦ laplacian (fun y ↦ u y p.2) p.1) (closure Ω ×ˢ Ici 0)
  /-- Commutation of `∂_t` with `∇`: the time derivative of the gradient
  field equals the gradient of the time derivative (mixed partial symmetry
  for `C²` functions — a consequence of smoothness, stated as a field to
  avoid rebuilding mixed-partial infrastructure). -/
  grad_time_commute : ∀ x ∈ O, ∀ t : ℝ, 0 < t →
    HasDerivAt (fun τ ↦ gradient (fun y ↦ u y τ) x) (gradient (fun y ↦ deriv (u y) t) x) t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The wave energy is continuous on `[0,∞)` given the regularity package. -/
private theorem energy_cont_of_regular (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {O : Set (EN m)} {u : EN m → ℝ → ℝ} (hu : IsWaveDirichletRegular Ω O u) :
    ContinuousOn (waveEnergy Ω u) (Ici 0) := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hcont : ContinuousOn (fun p : EN m × ℝ ↦ deriv (u p.1) p.2 ^ 2 +
      ‖gradient (fun y ↦ u y p.2) p.1‖ ^ 2) (closure Ω ×ˢ Ici 0) :=
    (hu.ut_cont.pow 2).add (hu.grad_cont.norm.pow 2)
  intro t₀ ht₀
  have hcI : ContinuousOn (waveEnergy Ω u) (Icc 0 (t₀ + 1)) :=
    Parabolic.continuousOn_setIntegral_of_continuousOn (f := fun x τ ↦
        deriv (u x) τ ^ 2 + ‖gradient (fun y ↦ u y τ) x‖ ^ 2)
      hcl subset_closure hΩ.measurableSet hb.measure_lt_top isCompact_Icc
      (hcont.mono (Set.prod_mono_right Icc_subset_Ici_self))
  have hmem : Icc 0 (t₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (t₀ + 1), isOpen_Iio, by simp, fun x hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
  exact (hcI.continuousWithinAt ⟨ht₀, le_add_of_nonneg_right one_pos.le⟩).mono_of_mem_nhdsWithin
    hmem

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Helper: dominated convergence gives `E'(t) = ∫_Ω (2 u_t u_tt + 2⟨∇u, ∇u_t⟩)`. -/
private theorem hasDerivAt_waveEnergy_raw (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u : EN m → ℝ → ℝ} (hu : IsWaveDirichletRegular Ω O u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (waveEnergy Ω u)
      (∫ x in Ω, (2 * deriv (u x) t * deriv (deriv (u x)) t +
        2 * ⟪gradient (fun y ↦ u y t) x, gradient (fun y ↦ deriv (u y) t) x⟫)) t := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  -- ### Step 1: neighborhood and compact set
  have hs_mem : Ioo (t / 2) (t + 1) ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hK : IsCompact (closure Ω ×ˢ Icc (t / 2) (t + 1)) := hcl.prod isCompact_Icc
  have hK_sub : closure Ω ×ˢ Icc (t / 2) (t + 1) ⊆ closure Ω ×ˢ Ici 0 :=
    Set.prod_mono_right (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith)))
  -- ### Step 2: bound for the derivative integrand
  have hGcont : ContinuousOn
      (fun p : EN m × ℝ ↦ 2 * deriv (u p.1) p.2 * deriv (deriv (u p.1)) p.2 +
        2 * ⟪gradient (fun y ↦ u y p.2) p.1, gradient (fun y ↦ deriv (u y) p.2) p.1⟫)
      (closure Ω ×ˢ Icc (t / 2) (t + 1)) :=
    ((continuousOn_const.mul (hu.ut_cont.mono hK_sub)).mul (hu.utt_cont.mono hK_sub)).add
      (continuousOn_const.mul ((hu.grad_cont.mono hK_sub).inner (hu.gradt_cont.mono hK_sub)))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hGcont
  -- ### Step 3: dominated convergence
  have hgradC : ContinuousOn (fun y ↦ gradient (fun y' ↦ u y' t) y) O :=
    (contDiffOn_gradient hO (hu.slice t ht.le)).continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ x ↦ deriv (u x) τ ^ 2 + ‖gradient (fun y ↦ u y τ) x‖ ^ 2)
      (F' := fun τ x ↦ 2 * deriv (u x) τ * deriv (deriv (u x)) τ +
        2 * ⟪gradient (fun y ↦ u y τ) x, gradient (fun y ↦ deriv (u y) τ) x⟫)
      (bound := fun _ ↦ M) (μ := volume.restrict Ω)
      hs_mem
      (by -- (a) AEStronglyMeasurable F τ for τ near t
        filter_upwards [Ioi_mem_nhds ht] with τ hτ
        exact ContinuousOn.aestronglyMeasurable
          ((((hu.time_slice τ hτ.le).continuousOn.mono hΩsub).pow 2).add
            (((contDiffOn_gradient hO (hu.slice τ hτ.le)).continuousOn.mono hΩsub).norm.pow 2))
          hΩ.measurableSet)
      (integrableOn_of_continuousOn hb hΩO -- (b) Integrable F t
        (((hu.time_slice t ht.le).continuousOn.pow 2).add (hgradC.norm.pow 2)))
      (ContinuousOn.aestronglyMeasurable (hGcont.comp (f := fun x : EN m ↦ (x, t)) -- (c) AEStronglyMeasurable F' t
        (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ mk_mem_prod (subset_closure hx)
          ⟨by linarith, by linarith⟩)) hΩ.measurableSet)
      (by -- (d) bound
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx τ hτ
        exact hM (x, τ) (mk_mem_prod (subset_closure hx) ⟨hτ.1.le, hτ.2.le⟩))
      (integrableOn_of_continuousOn hb hΩO continuousOn_const) -- (e) Integrable bound
      (by -- (f) pointwise HasDerivAt
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx τ hτ
        have hτ0 : 0 < τ := lt_trans (by linarith : (0 : ℝ) < t / 2) hτ.1
        have hxO : x ∈ O := hΩsub hx
        have hd2 : ContDiff ℝ 2 (u x) := hu.time x hxO
        have hdd : HasDerivAt (deriv (u x)) (deriv (deriv (u x)) τ) τ := by
          have h1 : ContDiff ℝ 1 (deriv (u x)) :=
            (contDiff_succ_iff_deriv (n := 1) |>.mp hd2).2.2
          exact (h1.differentiable one_ne_zero τ).hasDerivAt
        exact (by simpa [pow_one] using hdd.fun_pow 2 :
            HasDerivAt (fun τ ↦ deriv (u x) τ ^ 2)
              (2 * deriv (u x) τ * deriv (deriv (u x)) τ) τ).add
          ((hu.grad_time_commute x hxO τ hτ0).norm_sq :
            HasDerivAt (fun τ ↦ ‖gradient (fun y ↦ u y τ) x‖ ^ 2)
              (2 * ⟪gradient (fun y ↦ u y τ) x, gradient (fun y ↦ deriv (u y) τ) x⟫) τ))).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Pre-compute time-sliced continuity (scalar part 1). -/
private theorem wave_slice_scalar1
    {O : Set (EN m)} {u : EN m → ℝ → ℝ} (hu : IsWaveDirichletRegular Ω O u) {t : ℝ}
    (ht : 0 < t) :
    ContinuousOn (fun x ↦ deriv (u x) t) (closure Ω) ∧
    ContinuousOn (fun x ↦ deriv (deriv (u x)) t) (closure Ω) := by
  have ψ : ContinuousOn (fun x : EN m ↦ (x, t)) (closure Ω) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have φ : MapsTo (fun x : EN m ↦ (x, t)) (closure Ω) (closure Ω ×ˢ Ici (0 : ℝ)) :=
    fun _ hx ↦ mk_mem_prod hx ht.le
  exact ⟨hu.ut_cont.comp (f := fun x : EN m ↦ (x, t)) ψ φ,
    hu.utt_cont.comp (f := fun x : EN m ↦ (x, t)) ψ φ⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Pre-compute ∇u_t continuity on `closure Ω` (needs joint continuity, cannot use ContDiffOn). -/
private theorem wave_slice_gradt
    {O : Set (EN m)} {u : EN m → ℝ → ℝ} (hu : IsWaveDirichletRegular Ω O u) {t : ℝ}
    (ht : 0 < t) :
    ContinuousOn (fun x ↦ gradient (fun y ↦ deriv (u y) t) x) (closure Ω) := by
  have ψ : ContinuousOn (fun x : EN m ↦ (x, t)) (closure Ω) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have φ : MapsTo (fun x : EN m ↦ (x, t)) (closure Ω) (closure Ω ×ˢ Ici (0 : ℝ)) :=
    fun _ hx ↦ mk_mem_prod hx ht.le
  exact hu.gradt_cont.comp (f := fun x : EN m ↦ (x, t)) ψ φ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Helper: Green's identity rewrites the raw derivative into the final form. -/
private theorem hasDerivAt_waveEnergy_green (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u : EN m → ℝ → ℝ} (hu : IsWaveDirichletRegular Ω O u) {t : ℝ}
    (ht : 0 < t)
    (hd : HasDerivAt (waveEnergy Ω u)
      (∫ x in Ω, (2 * deriv (u x) t * deriv (deriv (u x)) t +
        2 * ⟪gradient (fun y ↦ u y t) x, gradient (fun y ↦ deriv (u y) t) x⟫)) t)
    (hG : (∫ x in Ω, (deriv (u x) t * laplacian (fun y ↦ u y t) x +
        ⟪gradient (fun y ↦ deriv (u y) t) x, gradient (fun y ↦ u y t) x⟫)) = 0) :
    HasDerivAt (waveEnergy Ω u)
      (2 * ∫ x in Ω, deriv (u x) t * (deriv (deriv (u x)) t - laplacian (fun y ↦ u y t) x)) t := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have intCl : ∀ {f : EN m → ℝ}, ContinuousOn f (closure Ω) → IntegrableOn f Ω volume :=
    fun hf ↦ (hf.integrableOn_compact hcl).mono_set subset_closure
  -- time-derivative slices (need joint continuity, hence separate helper)
  obtain ⟨cut, cutt⟩ := wave_slice_scalar1 hu ht
  -- spatial slices from ContDiffOn on O (no joint continuity comp needed)
  have clap : ContinuousOn (fun x ↦ laplacian (fun y ↦ u y t) x) (closure Ω) :=
    (continuousOn_div hO (contDiffOn_gradient hO (hu.slice t ht.le))).mono hΩO
  have cgrad : ContinuousOn (fun x ↦ gradient (fun y ↦ u y t) x) (closure Ω) :=
    (contDiffOn_gradient hO (hu.slice t ht.le)).continuousOn.mono hΩO
  have cgradt := wave_slice_gradt hu ht
  have h_rw : ∀ x ∈ Ω,
      2 * deriv (u x) t * deriv (deriv (u x)) t +
        2 * ⟪gradient (fun y ↦ u y t) x, gradient (fun y ↦ deriv (u y) t) x⟫ =
      2 * (deriv (u x) t * (deriv (deriv (u x)) t - laplacian (fun y ↦ u y t) x)) +
      2 * (deriv (u x) t * laplacian (fun y ↦ u y t) x +
        ⟪gradient (fun y ↦ deriv (u y) t) x, gradient (fun y ↦ u y t) x⟫) := by
    intro x _
    rw [show ⟪gradient (fun y ↦ u y t) x, gradient (fun y ↦ deriv (u y) t) x⟫ =
        ⟪gradient (fun y ↦ deriv (u y) t) x, gradient (fun y ↦ u y t) x⟫
      from real_inner_comm _ _]
    ring
  have hint1 : IntegrableOn
      (fun x ↦ 2 * (deriv (u x) t * (deriv (deriv (u x)) t - laplacian (fun y ↦ u y t) x))) Ω :=
    intCl (continuousOn_const.mul (cut.mul (cutt.sub clap)))
  have hint2 : IntegrableOn (fun x ↦
      2 * (deriv (u x) t * laplacian (fun y ↦ u y t) x +
        ⟪gradient (fun y ↦ deriv (u y) t) x, gradient (fun y ↦ u y t) x⟫)) Ω :=
    intCl (continuousOn_const.mul ((cut.mul clap).add (cgradt.inner cgrad)))
  have hval : (∫ x in Ω, (2 * deriv (u x) t * deriv (deriv (u x)) t +
        2 * ⟪gradient (fun y ↦ u y t) x, gradient (fun y ↦ deriv (u y) t) x⟫)) =
      2 * ∫ x in Ω, deriv (u x) t *
        (deriv (deriv (u x)) t - laplacian (fun y ↦ u y t) x) := by
    rw [setIntegral_congr_fun hΩ.measurableSet h_rw, integral_add hint1 hint2]
    have : ∫ x in Ω, 2 * (deriv (u x) t * laplacian (fun y ↦ u y t) x +
        ⟪gradient (fun y ↦ deriv (u y) t) x, gradient (fun y ↦ u y t) x⟫) = 0 := by
      rw [integral_const_mul, hG, mul_zero]
    rw [this, add_zero, ← integral_const_mul]
  rw [hval] at hd
  exact hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Energy identity** `E'(t) = 2∫_Ω u_t (u_tt − Δu)` for `t > 0`. -/
theorem hasDerivAt_waveEnergy (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {u : EN m → ℝ → ℝ} (hu : IsWaveDirichletRegular Ω O u) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (waveEnergy Ω u)
      (2 * ∫ x in Ω, deriv (u x) t * (deriv (deriv (u x)) t - laplacian (fun y ↦ u y t) x)) t := by
  have hd := hasDerivAt_waveEnergy_raw hΩ hb hO hΩO hu ht
  have hG := green_first_identity hm hΩ hb hC1 hO hΩO (hu.time_slice t ht.le) (hu.slice t ht.le) hν
  have hbdry : ∫ x in frontier Ω,
      deriv (u x) t * ⟪gradient (fun y ↦ u y t) x, ν x⟫ ∂μHE[m] = 0 := by
    rw [setIntegral_congr_fun isClosed_frontier.measurableSet (g := fun _ ↦ 0)
      fun x hx ↦ by simp [hu.bc_t x hx t ht]]
    simp
  rw [hbdry] at hG
  exact hasDerivAt_waveEnergy_green hΩ hb hO hΩO hu ht hd hG

/-- Pointwise estimate behind the Gronwall step: if `|v| ≤ K` then
`-2 v a b + 2 a b ≤ (2K + 2)(a² + b² + g²)`. -/
private lemma energy_pointwise_bound {K v : ℝ} (h1 : -K ≤ v) (h2 : v ≤ K) (a b g : ℝ) :
    -2 * (v * a) * b + 2 * a * b ≤ (2 * K + 2) * (a ^ 2 + (b ^ 2 + g ^ 2)) := by
  have hK : 0 ≤ K := by linarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K + v) (sq_nonneg (a + b)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ K + 2 - v) (sq_nonneg (a - b)),
    mul_nonneg hK (sq_nonneg g), mul_nonneg hK (sq_nonneg a), mul_nonneg hK (sq_nonneg b),
    sq_nonneg a, sq_nonneg b, sq_nonneg g]

set_option maxHeartbeats 800000 in
/-- **Uniqueness for the Dirichlet wave problem** `u_tt − Δu = f`, `u = g` on `∂Ω`, given data. -/
theorem wave_dirichlet_unique (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {u₁ u₂ : EN m → ℝ → ℝ} {f : EN m → ℝ → ℝ}
    (hw : IsWaveDirichletRegular Ω O (fun x t ↦ u₁ x t - u₂ x t))
    (ht₁ : ∀ x ∈ O, ContDiff ℝ 2 (u₁ x)) (ht₂ : ∀ x ∈ O, ContDiff ℝ 2 (u₂ x))
    (hpde₁ : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → deriv (deriv (u₁ x)) t - laplacian (fun y ↦ u₁ y t) x = f x t)
    (hpde₂ : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → deriv (deriv (u₂ x)) t - laplacian (fun y ↦ u₂ y t) x = f x t)
    (h0 : ∀ x ∈ closure Ω, u₁ x 0 = u₂ x 0) (h1 : ∀ x ∈ closure Ω, deriv (u₁ x) 0 = deriv (u₂ x) 0)
    (hsl₁ : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y ↦ u₁ y t) O)
    (hsl₂ : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y ↦ u₂ y t) O) :
    ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → u₁ x t = u₂ x t := by
  set w := fun x t ↦ u₁ x t - u₂ x t with hw_def
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  -- Derived regularity consequences (formerly structure fields)
  have h_init_vel : ∀ x ∈ closure Ω, deriv (w x) 0 = 0 := by
    intro x hx; have hxO := hΩO hx
    have hd : deriv (w x) 0 = deriv (u₁ x) 0 - deriv (u₂ x) 0 :=
      deriv_sub ((ht₁ x hxO).differentiable two_ne_zero 0)
        ((ht₂ x hxO).differentiable two_ne_zero 0)
    rw [hd, h1 x hx, sub_self]
  have h_energy_cont : ContinuousOn (waveEnergy Ω w) (Ici 0) :=
    energy_cont_of_regular hΩ hb hw
  have h_energy_dissipation : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      deriv (w x) t * (deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x) ≤ 0 := by
    intro x hx t ht
    have hxO := hΩsub hx
    have hw_deriv : deriv (w x) = deriv (u₁ x) - deriv (u₂ x) := by
      ext s; exact deriv_sub ((ht₁ x hxO).differentiable two_ne_zero s)
        ((ht₂ x hxO).differentiable two_ne_zero s)
    have hwtt : deriv (deriv (w x)) t = deriv (deriv (u₁ x)) t - deriv (deriv (u₂ x)) t := by
      rw [hw_deriv]; exact deriv_sub
        ((contDiff_succ_iff_deriv (n := 1) |>.mp (ht₁ x hxO)).2.2.differentiable one_ne_zero t)
        ((contDiff_succ_iff_deriv (n := 1) |>.mp (ht₂ x hxO)).2.2.differentiable one_ne_zero t)
    have hlap : laplacian (fun y ↦ w y t) x =
        laplacian (fun y ↦ u₁ y t) x - laplacian (fun y ↦ u₂ y t) x :=
      Laplace.laplacian_sub_of_contDiffOn hO (hsl₁ t ht) (hsl₂ t ht) (hΩsub hx)
    have h_eq : deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x = 0 := by
      rw [hwtt, hlap]; linarith [hpde₁ x hx t ht, hpde₂ x hx t ht]
    simp [h_eq]
  -- E(0) = 0
  have hE0 : waveEnergy Ω w 0 = 0 := by
    simp only [waveEnergy]
    have h_zero : ∀ x ∈ Ω,
        deriv (w x) 0 ^ 2 + ‖gradient (fun y ↦ w y 0) x‖ ^ 2 = (0 : ℝ) := by
      intro x hx
      have hd : deriv (w x) 0 = 0 := h_init_vel x (subset_closure hx)
      have heq : (fun y : EN m ↦ w y 0) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        exact sub_eq_zero.mpr (h0 y (subset_closure hy))
      have hg : gradient (fun y : EN m ↦ w y 0) x = 0 := by
        rw [heq.gradient_eq]; exact gradient_const x (0 : ℝ)
      rw [hd, hg, norm_zero]; ring
    rw [setIntegral_congr_fun hΩ.measurableSet h_zero]; simp
  -- E(t) ≤ E(0) via Gronwall
  have hEle : ∀ τ : ℝ, 0 ≤ τ → waveEnergy Ω w τ ≤ waveEnergy Ω w 0 := by
    intro τ hτ
    have hG := Gronwall.gronwall_of_hasDerivAt_le (C := 0) h_energy_cont
      (fun t ht ↦ hasDerivAt_waveEnergy hm hΩ hb hC1 hO hΩO hν hw ht)
      (fun t ht ↦ by
        simp only [zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
          (setIntegral_nonpos hΩ.measurableSet fun x hx ↦
            h_energy_dissipation x hx t ht)) hτ
    simp only [zero_mul, Real.exp_zero, mul_one] at hG; exact hG
  -- E(t) = 0 for t ≥ 0
  have hE_zero : ∀ τ : ℝ, 0 ≤ τ → waveEnergy Ω w τ = 0 :=
    fun τ hτ ↦ le_antisymm (hE0 ▸ hEle τ hτ)
      (setIntegral_nonneg hΩ.measurableSet fun x _ ↦
        add_nonneg (sq_nonneg _) (sq_nonneg _))
  -- From E(t) = 0: deriv (w x) t = 0 for x ∈ Ω, t > 0
  have hw_dt : ∀ x ∈ Ω, ∀ τ : ℝ, 0 < τ → deriv (w x) τ = 0 := by
    intro x hx τ hτ
    have cut_O := (hw.time_slice τ hτ.le).continuousOn
    have cgrad_O := (contDiffOn_gradient hO (hw.slice τ hτ.le)).continuousOn
    have hcO : ContinuousOn
        (fun x ↦ deriv (w x) τ ^ 2 + ‖gradient (fun y ↦ w y τ) x‖ ^ 2) O :=
      (cut_O.pow 2).add (cgrad_O.norm.pow 2)
    have hzero := Laplace.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ (hcO.mono hΩsub)
      (fun y _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (integrableOn_of_continuousOn hb hΩO hcO)
      (hE_zero τ hτ.le) x hx
    have : deriv (w x) τ ^ 2 = 0 := by
      linarith [sq_nonneg (deriv (w x) τ), sq_nonneg ‖gradient (fun y ↦ w y τ) x‖]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  -- Conclusion
  intro x hxcl t ht
  by_cases hxΩ : x ∈ Ω
  · -- x ∈ Ω: w x constant in time = w x 0 = 0
    have hxO := hΩsub hxΩ
    have hwt : w x t = w x 0 := Gronwall.eq_of_hasDerivAt_zero
      (hw.cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ mk_mem_prod (subset_closure hxΩ) hs))
      (fun s hs ↦ by
        have hda : HasDerivAt (w x) (deriv (w x) s) s :=
          ((hw.time x hxO).differentiable two_ne_zero).differentiableAt.hasDerivAt
        rwa [hw_dt x hxΩ s hs] at hda) ht
    exact sub_eq_zero.mp (hwt.trans (sub_eq_zero.mpr (h0 x (subset_closure hxΩ))))
  · -- x ∈ frontier Ω: boundary condition
    have hxf : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ.interior_eq]⟩
    exact sub_eq_zero.mp (hw.bc x hxf t ht)

set_option maxHeartbeats 800000 in
/-- **Uniqueness for the damped wave equation** `u_tt − Δu + u_t = 0` with zero Dirichlet data. -/
theorem damped_wave_dirichlet_unique (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {u₁ u₂ : EN m → ℝ → ℝ} {f : EN m → ℝ}
    (hw : IsWaveDirichletRegular Ω O (fun x t ↦ u₁ x t - u₂ x t))
    (ht₁ : ∀ x ∈ O, ContDiff ℝ 2 (u₁ x)) (ht₂ : ∀ x ∈ O, ContDiff ℝ 2 (u₂ x))
    (hpde₁ : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      deriv (deriv (u₁ x)) t - laplacian (fun y ↦ u₁ y t) x + deriv (u₁ x) t = 0)
    (hpde₂ : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      deriv (deriv (u₂ x)) t - laplacian (fun y ↦ u₂ y t) x + deriv (u₂ x) t = 0)
    (h0₁ : ∀ x ∈ closure Ω, u₁ x 0 = f x) (h0₂ : ∀ x ∈ closure Ω, u₂ x 0 = f x)
    (h1₁ : ∀ x ∈ closure Ω, deriv (u₁ x) 0 = 0) (h1₂ : ∀ x ∈ closure Ω, deriv (u₂ x) 0 = 0)
    (hsl₁ : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y ↦ u₁ y t) O)
    (hsl₂ : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y ↦ u₂ y t) O) :
    ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → u₁ x t = u₂ x t := by
  set w := fun x t ↦ u₁ x t - u₂ x t with hw_def
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  -- Derived regularity consequences (formerly structure fields)
  have h_init_vel : ∀ x ∈ closure Ω, deriv (w x) 0 = 0 := by
    intro x hx; have hxO := hΩO hx
    have hd : deriv (w x) 0 = deriv (u₁ x) 0 - deriv (u₂ x) 0 :=
      deriv_sub ((ht₁ x hxO).differentiable two_ne_zero 0)
        ((ht₂ x hxO).differentiable two_ne_zero 0)
    rw [hd, h1₁ x hx, h1₂ x hx, sub_self]
  have h_energy_cont : ContinuousOn (waveEnergy Ω w) (Ici 0) :=
    energy_cont_of_regular hΩ hb hw
  have h_energy_dissipation : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      deriv (w x) t * (deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x) ≤ 0 := by
    intro x hx t ht
    have hxO := hΩsub hx
    have hw_deriv : deriv (w x) = deriv (u₁ x) - deriv (u₂ x) := by
      ext s; exact deriv_sub ((ht₁ x hxO).differentiable two_ne_zero s)
        ((ht₂ x hxO).differentiable two_ne_zero s)
    have hwtt : deriv (deriv (w x)) t = deriv (deriv (u₁ x)) t - deriv (deriv (u₂ x)) t := by
      rw [hw_deriv]; exact deriv_sub
        ((contDiff_succ_iff_deriv (n := 1) |>.mp (ht₁ x hxO)).2.2.differentiable one_ne_zero t)
        ((contDiff_succ_iff_deriv (n := 1) |>.mp (ht₂ x hxO)).2.2.differentiable one_ne_zero t)
    have hlap : laplacian (fun y ↦ w y t) x =
        laplacian (fun y ↦ u₁ y t) x - laplacian (fun y ↦ u₂ y t) x :=
      Laplace.laplacian_sub_of_contDiffOn hO (hsl₁ t ht) (hsl₂ t ht) (hΩsub hx)
    -- damped wave: w_tt - Δw = -(w_t), so w_t * (w_tt - Δw) = -(w_t)² ≤ 0
    have hwt : deriv (w x) t = deriv (u₁ x) t - deriv (u₂ x) t :=
      deriv_sub ((ht₁ x hxO).differentiable two_ne_zero t)
        ((ht₂ x hxO).differentiable two_ne_zero t)
    have h_inner : deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x =
        -(deriv (u₁ x) t - deriv (u₂ x) t) := by
      rw [hwtt, hlap]; linarith [hpde₁ x hx t ht, hpde₂ x hx t ht]
    rw [hwt, h_inner]
    have : (deriv (u₁ x) t - deriv (u₂ x) t) * (-(deriv (u₁ x) t - deriv (u₂ x) t)) =
        -((deriv (u₁ x) t - deriv (u₂ x) t) ^ 2) := by ring
    rw [this]; exact neg_nonpos.mpr (sq_nonneg _)
  -- E(0) = 0
  have hE0 : waveEnergy Ω w 0 = 0 := by
    simp only [waveEnergy]
    have h_zero : ∀ x ∈ Ω,
        deriv (w x) 0 ^ 2 + ‖gradient (fun y ↦ w y 0) x‖ ^ 2 = (0 : ℝ) := by
      intro x hx
      have hd : deriv (w x) 0 = 0 := h_init_vel x (subset_closure hx)
      have heq : (fun y : EN m ↦ w y 0) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        show u₁ y 0 - u₂ y 0 = 0
        rw [h0₁ y (subset_closure hy), h0₂ y (subset_closure hy), sub_self]
      have hg : gradient (fun y : EN m ↦ w y 0) x = 0 := by
        rw [heq.gradient_eq]; exact gradient_const x (0 : ℝ)
      rw [hd, hg, norm_zero]; ring
    rw [setIntegral_congr_fun hΩ.measurableSet h_zero]; simp
  -- E(t) ≤ E(0) via Gronwall
  have hEle : ∀ τ : ℝ, 0 ≤ τ → waveEnergy Ω w τ ≤ waveEnergy Ω w 0 := by
    intro τ hτ
    have hG := Gronwall.gronwall_of_hasDerivAt_le (C := 0) h_energy_cont
      (fun t ht ↦ hasDerivAt_waveEnergy hm hΩ hb hC1 hO hΩO hν hw ht)
      (fun t ht ↦ by
        simp only [zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
          (setIntegral_nonpos hΩ.measurableSet fun x hx ↦
            h_energy_dissipation x hx t ht)) hτ
    simp only [zero_mul, Real.exp_zero, mul_one] at hG; exact hG
  -- E(t) = 0 for t ≥ 0
  have hE_zero : ∀ τ : ℝ, 0 ≤ τ → waveEnergy Ω w τ = 0 :=
    fun τ hτ ↦ le_antisymm (hE0 ▸ hEle τ hτ)
      (setIntegral_nonneg hΩ.measurableSet fun x _ ↦
        add_nonneg (sq_nonneg _) (sq_nonneg _))
  -- From E(t) = 0: deriv (w x) t = 0 for x ∈ Ω, t > 0
  have hw_dt : ∀ x ∈ Ω, ∀ τ : ℝ, 0 < τ → deriv (w x) τ = 0 := by
    intro x hx τ hτ
    have cut_O := (hw.time_slice τ hτ.le).continuousOn
    have cgrad_O := (contDiffOn_gradient hO (hw.slice τ hτ.le)).continuousOn
    have hcO : ContinuousOn
        (fun x ↦ deriv (w x) τ ^ 2 + ‖gradient (fun y ↦ w y τ) x‖ ^ 2) O :=
      (cut_O.pow 2).add (cgrad_O.norm.pow 2)
    have hzero := Laplace.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ (hcO.mono hΩsub)
      (fun y _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (integrableOn_of_continuousOn hb hΩO hcO)
      (hE_zero τ hτ.le) x hx
    have : deriv (w x) τ ^ 2 = 0 := by
      linarith [sq_nonneg (deriv (w x) τ), sq_nonneg ‖gradient (fun y ↦ w y τ) x‖]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  -- Conclusion
  intro x hxcl t ht
  by_cases hxΩ : x ∈ Ω
  · have hxO := hΩsub hxΩ
    have hwt : w x t = w x 0 := Gronwall.eq_of_hasDerivAt_zero
      (hw.cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ mk_mem_prod (subset_closure hxΩ) hs))
      (fun s hs ↦ by
        have hda : HasDerivAt (w x) (deriv (w x) s) s :=
          ((hw.time x hxO).differentiable two_ne_zero).differentiableAt.hasDerivAt
        rwa [hw_dt x hxΩ s hs] at hda) ht
    have h0_eq : w x 0 = 0 := by
      show u₁ x 0 - u₂ x 0 = 0
      rw [h0₁ x (subset_closure hxΩ), h0₂ x (subset_closure hxΩ), sub_self]
    exact sub_eq_zero.mp (hwt.trans h0_eq)
  · have hxf : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ.interior_eq]⟩
    exact sub_eq_zero.mp (hw.bc x hxf t ht)


set_option maxHeartbeats 800000 in
/-- **Uniqueness for the wave equation with a bounded potential**: two solutions of
`u_tt − Δu + V(x)u = f` with the same Dirichlet (zero) lateral data and the same Cauchy data agree.
Proof: for the difference `w`, `G = E(w) + ½∫w²` satisfies `G' ≤ C G` (energy identity plus
`|∫ V w w_t| ≤ ‖V‖_∞ ∫ (w² + w_t²)/2`), so Gronwall gives `G ≡ 0`. -/
theorem wave_potential_dirichlet_unique (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {V : EN m → ℝ} (hV : ContinuousOn V (closure Ω))
    {u₁ u₂ : EN m → ℝ → ℝ} {f : EN m → ℝ → ℝ} {g h : EN m → ℝ}
    (hw : IsWaveDirichletRegular Ω O (fun x t ↦ u₁ x t - u₂ x t))
    (ht₁ : ∀ x ∈ O, ContDiff ℝ 2 (u₁ x)) (ht₂ : ∀ x ∈ O, ContDiff ℝ 2 (u₂ x))
    (hpde₁ : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      deriv (deriv (u₁ x)) t - laplacian (fun y ↦ u₁ y t) x + V x * u₁ x t = f x t)
    (hpde₂ : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      deriv (deriv (u₂ x)) t - laplacian (fun y ↦ u₂ y t) x + V x * u₂ x t = f x t)
    (h0₁ : ∀ x ∈ closure Ω, u₁ x 0 = g x) (h0₂ : ∀ x ∈ closure Ω, u₂ x 0 = g x)
    (h1₁ : ∀ x ∈ closure Ω, deriv (u₁ x) 0 = h x) (h1₂ : ∀ x ∈ closure Ω, deriv (u₂ x) 0 = h x)
    (hsl₁ : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y ↦ u₁ y t) O)
    (hsl₂ : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y ↦ u₂ y t) O) :
    ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → u₁ x t = u₂ x t := by
  set w := fun x t ↦ u₁ x t - u₂ x t with hw_def
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  -- Abbreviation for integrability from continuity on closure
  have intCl : ∀ {f : EN m → ℝ}, ContinuousOn f (closure Ω) → IntegrableOn f Ω volume :=
    fun hf ↦ (hf.integrableOn_compact hcl).mono_set subset_closure
  -- ### Initial data: w(·,0) = 0, w_t(·,0) = 0
  have h_init : ∀ x ∈ closure Ω, w x 0 = 0 := by
    intro x hx; exact sub_eq_zero.mpr ((h0₁ x hx).trans (h0₂ x hx).symm)
  have h_init_vel : ∀ x ∈ closure Ω, deriv (w x) 0 = 0 := by
    intro x hx; have hxO := hΩO hx
    have hd : deriv (w x) 0 = deriv (u₁ x) 0 - deriv (u₂ x) 0 :=
      deriv_sub ((ht₁ x hxO).differentiable two_ne_zero 0)
        ((ht₂ x hxO).differentiable two_ne_zero 0)
    rw [hd, h1₁ x hx, h1₂ x hx, sub_self]
  -- ### PDE for the difference: w_tt − Δw = −V w on Ω × (0,∞)
  have hwpde : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x = -(V x * w x t) := by
    intro x hx t ht
    have hxO := hΩsub hx
    have hw_deriv : deriv (w x) = deriv (u₁ x) - deriv (u₂ x) := by
      ext s; exact deriv_sub ((ht₁ x hxO).differentiable two_ne_zero s)
        ((ht₂ x hxO).differentiable two_ne_zero s)
    have hwtt : deriv (deriv (w x)) t = deriv (deriv (u₁ x)) t - deriv (deriv (u₂ x)) t := by
      rw [hw_deriv]; exact deriv_sub
        ((contDiff_succ_iff_deriv (n := 1) |>.mp (ht₁ x hxO)).2.2.differentiable one_ne_zero t)
        ((contDiff_succ_iff_deriv (n := 1) |>.mp (ht₂ x hxO)).2.2.differentiable one_ne_zero t)
    have hlap : laplacian (fun y ↦ w y t) x =
        laplacian (fun y ↦ u₁ y t) x - laplacian (fun y ↦ u₂ y t) x :=
      Laplace.laplacian_sub_of_contDiffOn hO (hsl₁ t ht) (hsl₂ t ht) (hΩsub hx)
    rw [hwtt, hlap]
    have h1 := hpde₁ x hx t ht; have h2 := hpde₂ x hx t ht
    linarith
  -- ### Bound on V: |V x| ≤ K for x ∈ closure Ω
  obtain ⟨K₀, hK₀⟩ := hcl.exists_bound_of_continuousOn hV
  set K := max K₀ 0 with hK_def
  have hK : ∀ x ∈ closure Ω, |V x| ≤ K := fun x hx ↦
    le_max_of_le_left (hK₀ x hx)
  have hK0 : 0 ≤ K := le_max_right _ _
  -- ### Energy E is continuous on [0,∞)
  have h_energy_cont : ContinuousOn (waveEnergy Ω w) (Ici 0) :=
    energy_cont_of_regular hΩ hb hw
  -- ### Mass M(t) = ∫_Ω w² is continuous on [0,∞)
  have h_mass_cont : ContinuousOn (fun t ↦ ∫ x in Ω, w x t ^ 2) (Ici 0) := by
    intro t₀ ht₀
    have hI := Parabolic.continuousOn_setIntegral_of_continuousOn (μ := volume) (f := fun x τ ↦ w x τ ^ 2)
      hcl subset_closure hΩ.measurableSet hb.measure_lt_top isCompact_Icc
      ((hw.cont.mono (Set.prod_mono_right Icc_subset_Ici_self)).pow 2 :
        ContinuousOn (fun p : EN m × ℝ ↦ w p.1 p.2 ^ 2) (closure Ω ×ˢ Icc 0 (t₀ + 1)))
    have hmem : Icc 0 (t₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (t₀ + 1), isOpen_Iio, by simp, fun x hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
    exact (hI.continuousWithinAt ⟨ht₀, le_add_of_nonneg_right one_pos.le⟩).mono_of_mem_nhdsWithin
      hmem
  -- ### Combined G(t) = E(t) + M(t) is continuous on [0,∞)
  set G := fun t ↦ waveEnergy Ω w t + ∫ x in Ω, w x t ^ 2 with hG_def
  have hG_cont : ContinuousOn G (Ici 0) := h_energy_cont.add h_mass_cont
  -- ### G(0) = 0
  have hG0 : G 0 = 0 := by
    simp only [hG_def, waveEnergy]
    have hE0 : ∀ x ∈ Ω,
        deriv (w x) 0 ^ 2 + ‖gradient (fun y ↦ w y 0) x‖ ^ 2 = (0 : ℝ) := by
      intro x hx
      have hd : deriv (w x) 0 = 0 := h_init_vel x (subset_closure hx)
      have heq : (fun y : EN m ↦ w y 0) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        exact h_init y (subset_closure hy)
      have hg : gradient (fun y : EN m ↦ w y 0) x = 0 := by
        rw [heq.gradient_eq]; exact gradient_const x (0 : ℝ)
      rw [hd, hg, norm_zero]; ring
    have hM0 : ∀ x ∈ Ω, w x 0 ^ 2 = (0 : ℝ) := by
      intro x hx; rw [h_init x (subset_closure hx)]; ring
    rw [setIntegral_congr_fun hΩ.measurableSet hE0,
        setIntegral_congr_fun hΩ.measurableSet hM0]; simp
  -- ### HasDerivAt for the mass: M'(t) = 2∫ w·w_t
  have h_mass_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun τ ↦ ∫ x in Ω, w x τ ^ 2)
        (∫ x in Ω, 2 * w x t * deriv (w x) t) t := by
    intro t ht
    have hδ : (0 : ℝ) < t / 2 := by linarith
    have hI0 : Icc (t - t / 2) (t + t / 2) ⊆ Ici 0 := fun τ hτ ↦
      show 0 ≤ τ by linarith [hτ.1]
    have hwc : ContinuousOn (fun p : EN m × ℝ ↦ w p.1 p.2 ^ 2)
        (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) :=
      (hw.cont.mono (Set.prod_mono_right hI0)).fun_pow 2
    have hwtc : ContinuousOn (fun p : EN m × ℝ ↦ 2 * w p.1 p.2 * deriv (w p.1) p.2)
        (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) :=
      (continuousOn_const.fun_mul (hw.cont.mono (Set.prod_mono_right hI0))).fun_mul
        (hw.ut_cont.mono (Set.prod_mono_right hI0))
    exact Parabolic.hasDerivAt_setIntegral_of_continuousOn (f := fun x τ ↦ w x τ ^ 2)
      (f' := fun x τ ↦ 2 * w x τ * deriv (w x) τ) hcl subset_closure hΩ.measurableSet
      hb.measure_lt_top hδ hwc hwtc fun x hx τ hτ ↦ by
        have hτ0 : 0 < τ := by linarith [hτ.1]
        have hxcl : x ∈ closure Ω := subset_closure hx
        simpa using ((hw.time x (hΩO hxcl)).differentiable two_ne_zero).differentiableAt.hasDerivAt.fun_pow 2
  -- ### Combined G'(t) = E'(t) + M'(t), and G'(t) ≤ C·G(t)
  -- Choose constant C = 2K + 2 (works because |E'| ≤ 2K(E+M), |M'| ≤ E+M, up to factors)
  set C := 2 * K + 2 with hC_def
  -- ### G(t) ≤ G(0)·e^{Ct} by Gronwall
  have hGle : ∀ τ : ℝ, 0 ≤ τ → G τ ≤ G 0 * Real.exp (C * τ) := by
    intro τ hτ
    set G' : ℝ → ℝ := fun t ↦
      (2 * ∫ x in Ω, deriv (w x) t * (deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x)) +
      (∫ x in Ω, 2 * w x t * deriv (w x) t) with hG'_def
    have hGderiv : ∀ t, 0 < t → HasDerivAt G (G' t) t := fun t ht ↦
      (hasDerivAt_waveEnergy hm hΩ hb hC1 hO hΩO hν hw ht).add (h_mass_deriv t ht)
    have hGineq : ∀ t, 0 < t → G' t ≤ C * G t := fun t ht ↦ by
      -- E'(t) = 2∫ w_t(w_tt - Δw) = -2∫ V w w_t
      have hEderiv := hasDerivAt_waveEnergy hm hΩ hb hC1 hO hΩO hν hw ht
      -- Substituting the PDE: w_tt - Δw = -V w
      have hE'eq : (2 * ∫ x in Ω, deriv (w x) t *
          (deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x)) =
          -2 * ∫ x in Ω, V x * w x t * deriv (w x) t := by
        have : (∫ x in Ω, deriv (w x) t *
            (deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x)) =
            -(∫ x in Ω, V x * w x t * deriv (w x) t) := by
          rw [← integral_neg]
          refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
          rw [hwpde x hx t ht]; ring
        linarith
      -- Slice continuity
      obtain ⟨cut, cutt⟩ := wave_slice_scalar1 hw ht
      have cwcl : ContinuousOn (fun x ↦ w x t) (closure Ω) := by
        have ψ : ContinuousOn (fun x : EN m ↦ (x, t)) (closure Ω) :=
          (continuous_id.prodMk continuous_const).continuousOn
        have φ : MapsTo (fun x : EN m ↦ (x, t)) (closure Ω) (closure Ω ×ˢ Ici (0 : ℝ)) :=
          fun _ hx ↦ mk_mem_prod hx ht.le
        exact hw.cont.comp (f := fun x : EN m ↦ (x, t)) ψ φ
      have cVcl : ContinuousOn V (closure Ω) := hV
      -- |∫ V w w_t| ≤ K · ∫ (w² + w_t²)/2 ≤ K · (M + E) / 2 ... but we need to be careful
      -- We bound E' + M' ≤ C · G
      -- E' + M' = -2∫V w w_t + 2∫ w w_t
      -- |E'| ≤ 2∫|V||w||w_t| ≤ 2K∫|w||w_t| ≤ K∫(w² + w_t²) = K(M + ∫w_t²) ≤ K(M + E) ≤ K·G
      -- |M'| = |2∫ w w_t| ≤ 2∫|w||w_t| ≤ ∫(w² + w_t²) = M + ∫w_t² ≤ M + E ≤ G
      -- So E' + M' ≤ |E'| + |M'| ≤ (K+1)·G ... but we need the right form for Gronwall
      -- Actually Gronwall needs: derivative ≤ C * value
      -- G' = E' + M' and we need G' ≤ C · G
      -- But G' could be positive or negative.
      -- E' = -2∫Vww_t, M' = 2∫ww_t
      -- G' = -2∫Vww_t + 2∫ww_t
      -- |G'| ≤ 2(K+1)∫|w||w_t| ≤ (K+1)∫(w² + w_t²) ≤ (K+1)(M + E) = (K+1)G... not quite
      -- We need G' ≤ C·G. Since G' ≤ |G'| and we have |G'| ≤ (K+1)·(M + E):
      -- Note ∫w_t² ≤ E, so ∫(w² + w_t²) ≤ M + E ≤ G.
      -- So G' ≤ |G'| ≤ 2(K+1)∫|w||w_t| ≤ (K+1)∫(w² + w_t²) ≤ (K+1)G
      -- Wait, 2∫|w||w_t| ≤ ∫(w² + w_t²) by AM-GM (2ab ≤ a² + b²)
      -- So |E'| = |−2∫Vww_t| ≤ 2∫|V||w||w_t| ≤ 2K∫|w||w_t| ≤ K∫(w² + w_t²)
      -- |M'| = |2∫ww_t| ≤ 2∫|w||w_t| ≤ ∫(w² + w_t²)
      -- G' ≤ |G'| ≤ |E'| + |M'| ≤ (K+1)∫(w² + w_t²)
      -- ∫(w² + w_t²) = M + ∫w_t² ≤ M + E ≤ G (since E = ∫(w_t² + ‖∇w‖²) ≥ ∫w_t²)
      -- So G' ≤ (K+1)·G. But C = 2K+2 is safe too.
      -- Let me use a direct approach: bound each integral term.
      -- The derivative of G at t is:
      -- 2∫ w_t(w_tt - Δw) + 2∫ w w_t = -2∫V w w_t + 2∫ w w_t
      -- = 2∫ w_t(w - Vw) = 2∫ w_t · w · (1 - V)
      -- Hmm, let me just go with the bound approach.
      -- For integrals: use abs_integral_le_integral_abs and pointwise bounds.
      -- Key fact: for reals a, b: 2|a||b| ≤ a² + b² (AM-GM)
      -- Pointwise bound: for each x ∈ Ω,
      -- -2 V(x) w w_t + 2 w w_t ≤ 2(K+1)|w||w_t| ≤ (K+1)(w² + w_t²)
      -- Also w_t² ≤ w_t² + ‖∇w‖², so (K+1)(w² + w_t²) ≤ (K+1)(w² + w_t² + ‖∇w‖²)
      -- ≤ C(w² + w_t² + ‖∇w‖²) since C = 2K+2 ≥ K+1
      -- Integrability helpers
      have cgradcl : ContinuousOn (fun x ↦ gradient (fun y ↦ w y t) x) (closure Ω) :=
        hw.grad_cont.comp (f := fun x : EN m ↦ (x, t)) ((continuous_id.prodMk continuous_const).continuousOn)
          (fun _ hx ↦ mk_mem_prod hx ht.le)
      -- Pointwise bound: G' ≤ C * ∫ (w² + w_t² + ‖∇w‖²) = C * G
      -- First show G' ≤ ∫ C * (w² + w_t² + ‖∇w‖²)
      have hpw : ∀ x ∈ Ω,
          -2 * (V x * w x t) * deriv (w x) t + 2 * w x t * deriv (w x) t ≤
          C * (w x t ^ 2 + (deriv (w x) t ^ 2 + ‖gradient (fun y ↦ w y t) x‖ ^ 2)) := by
        intro x hx
        have hVK : |V x| ≤ K := hK x (subset_closure hx)
        have hVle : V x ≤ K := le_trans (le_abs_self _) hVK
        have hVge : -(K : ℝ) ≤ V x := by linarith [neg_le_of_abs_le hVK]
        exact energy_pointwise_bound hVge hVle _ _ _
      -- G' t = (2∫ wt(wtt - Δw)) + (∫ 2 w wt)
      --      = (-2∫ V w wt) + (∫ 2 w wt)   by hE'eq
      -- Rewrite G' using the PDE
      have hG'rw : G' t = ∫ x in Ω, (-2 * (V x * w x t) * deriv (w x) t + 2 * w x t * deriv (w x) t) := by
        simp only [hG'_def]
        have h1 : (2 * ∫ x in Ω, deriv (w x) t *
            (deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x)) =
            ∫ x in Ω, (-2 * (V x * w x t) * deriv (w x) t) := by
          rw [show (2 : ℝ) * ∫ x in Ω, deriv (w x) t *
              (deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x) =
              ∫ x in Ω, 2 * (deriv (w x) t *
              (deriv (deriv (w x)) t - laplacian (fun y ↦ w y t) x)) from by
            rw [← integral_const_mul]]
          refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
          rw [hwpde x hx t ht]; ring
        rw [h1, ← integral_add
          (intCl (show ContinuousOn (fun x ↦ -2 * (V x * w x t) * deriv (w x) t) (closure Ω) from
            ((continuousOn_const.fun_mul (cVcl.fun_mul cwcl)).fun_mul cut)))
          (intCl (show ContinuousOn (fun x ↦ 2 * w x t * deriv (w x) t) (closure Ω) from
            (continuousOn_const.fun_mul cwcl).fun_mul cut))]
      rw [hG'rw]
      -- Now show ∫ pointwise ≤ C * G
      have hint_lhs : IntegrableOn
          (fun x ↦ -2 * (V x * w x t) * deriv (w x) t + 2 * w x t * deriv (w x) t) Ω :=
        intCl (((continuousOn_const.fun_mul (cVcl.fun_mul cwcl)).fun_mul cut).add
          ((continuousOn_const.fun_mul cwcl).fun_mul cut))
      have hint_rhs : IntegrableOn
          (fun x ↦ C * (w x t ^ 2 + (deriv (w x) t ^ 2 + ‖gradient (fun y ↦ w y t) x‖ ^ 2))) Ω :=
        intCl (continuousOn_const.fun_mul ((cwcl.fun_pow 2).fun_add ((cut.fun_pow 2).fun_add (cgradcl.norm.fun_pow 2))))
      calc ∫ x in Ω, (-2 * (V x * w x t) * deriv (w x) t + 2 * w x t * deriv (w x) t)
          ≤ ∫ x in Ω, C * (w x t ^ 2 + (deriv (w x) t ^ 2 + ‖gradient (fun y ↦ w y t) x‖ ^ 2)) :=
            setIntegral_mono_on hint_lhs hint_rhs hΩ.measurableSet hpw
        _ = C * ∫ x in Ω, (w x t ^ 2 + (deriv (w x) t ^ 2 + ‖gradient (fun y ↦ w y t) x‖ ^ 2)) := by
            rw [← integral_const_mul]
        _ = C * G t := by
            congr 1
            simp only [hG_def, waveEnergy]
            have h1 := integral_add (intCl (cwcl.fun_pow 2))
              (intCl ((cut.fun_pow 2).fun_add (cgradcl.norm.fun_pow 2)))
            rw [show (∫ x in Ω, (w x t ^ 2 + (deriv (w x) t ^ 2 + ‖gradient (fun y ↦ w y t) x‖ ^ 2)))
                = (∫ x in Ω, w x t ^ 2) + (∫ x in Ω, (deriv (w x) t ^ 2 + ‖gradient (fun y ↦ w y t) x‖ ^ 2))
                from h1]
            ring
    exact Gronwall.gronwall_of_hasDerivAt_le hG_cont hGderiv hGineq hτ
  -- ### G(0) = 0, G(t) ≤ 0 for t ≥ 0, so G ≡ 0
  have hG_zero : ∀ τ : ℝ, 0 ≤ τ → G τ = 0 := by
    intro τ hτ
    have hle := hGle τ hτ
    rw [hG0, zero_mul] at hle
    exact le_antisymm hle (add_nonneg
      (setIntegral_nonneg hΩ.measurableSet fun x _ ↦
        add_nonneg (sq_nonneg _) (sq_nonneg _))
      (setIntegral_nonneg hΩ.measurableSet fun x _ ↦ sq_nonneg _))
  -- ### From G ≡ 0: ∫ w² = 0, hence w = 0 on Ω
  have hw_zero_int : ∀ x ∈ Ω, ∀ τ : ℝ, 0 < τ → w x τ = 0 := by
    intro x hx τ hτ
    have hGτ := hG_zero τ hτ.le
    -- G = E + M = 0, both nonneg, so M = ∫w² = 0
    have hEnonneg : 0 ≤ waveEnergy Ω w τ :=
      setIntegral_nonneg hΩ.measurableSet fun x _ ↦
        add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hMnonneg : 0 ≤ ∫ x in Ω, w x τ ^ 2 :=
      setIntegral_nonneg hΩ.measurableSet fun x _ ↦ sq_nonneg _
    have hM_zero : ∫ x in Ω, w x τ ^ 2 = 0 := by linarith
    -- w(·,τ) is continuous on O, so continuous on Ω
    have cwO : ContinuousOn (fun y ↦ w y τ) O := (hw.slice τ hτ.le).continuousOn
    have hcwsq : ContinuousOn (fun y ↦ w y τ ^ 2) O := cwO.pow 2
    have hval := Laplace.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ (hcwsq.mono hΩsub)
      (fun y _ ↦ sq_nonneg _)
      (integrableOn_of_continuousOn hb hΩO hcwsq)
      hM_zero x hx
    exact sq_eq_zero_iff.mp hval
  -- ### Extend to Ω × {0} using continuity and initial data
  have hw_dt : ∀ x ∈ Ω, ∀ τ : ℝ, 0 < τ → deriv (w x) τ = 0 := by
    intro x hx τ hτ
    have hGτ := hG_zero τ hτ.le
    have hEnonneg : 0 ≤ waveEnergy Ω w τ :=
      setIntegral_nonneg hΩ.measurableSet fun y _ ↦
        add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hMnonneg : 0 ≤ ∫ y in Ω, w y τ ^ 2 :=
      setIntegral_nonneg hΩ.measurableSet fun y _ ↦ sq_nonneg _
    have hE_zero : waveEnergy Ω w τ = 0 := by linarith
    have cut_O := (hw.time_slice τ hτ.le).continuousOn
    have cgrad_O := (contDiffOn_gradient hO (hw.slice τ hτ.le)).continuousOn
    have hcO : ContinuousOn
        (fun x ↦ deriv (w x) τ ^ 2 + ‖gradient (fun y ↦ w y τ) x‖ ^ 2) O :=
      (cut_O.pow 2).add (cgrad_O.norm.pow 2)
    have hzero := Laplace.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ (hcO.mono hΩsub)
      (fun y _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (integrableOn_of_continuousOn hb hΩO hcO)
      hE_zero x hx
    have : deriv (w x) τ ^ 2 = 0 := by
      linarith [sq_nonneg (deriv (w x) τ), sq_nonneg ‖gradient (fun y ↦ w y τ) x‖]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  -- ### Conclusion: w = 0 on closure Ω × [0,∞)
  intro x hxcl t ht
  by_cases hxΩ : x ∈ Ω
  · have hxO := hΩsub hxΩ
    have hwt : w x t = w x 0 := Gronwall.eq_of_hasDerivAt_zero
      (hw.cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ mk_mem_prod (subset_closure hxΩ) hs))
      (fun s hs ↦ by
        have hda : HasDerivAt (w x) (deriv (w x) s) s :=
          ((hw.time x hxO).differentiable two_ne_zero).differentiableAt.hasDerivAt
        rwa [hw_dt x hxΩ s hs] at hda) ht
    exact sub_eq_zero.mp (hwt.trans (h_init x (subset_closure hxΩ)))
  · have hxf : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ.interior_eq]⟩
    exact sub_eq_zero.mp (hw.bc x hxf t ht)

end Hyperbolic
