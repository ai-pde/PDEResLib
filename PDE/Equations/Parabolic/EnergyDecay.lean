import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.CompletePartialOrder
import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.GeneralizedDivergence

/-!
# Energy decay for the Dirichlet heat equation on a bounded C¹ domain in ℝⁿ

For a classical solution `u` of the homogeneous Dirichlet heat equation

    u_t = Δu  in  Ω × (0,∞),    u = 0  on  ∂Ω × (0,∞),

on a bounded open `C¹` domain `Ω ⊆ ℝⁿ` (ambient space
`GeneralizedDivergenceStandalone.EN m`, `n = m + 1 ≥ 2`), the squared
`L²`-energy `E(t) = ∫_Ω u(x,t)² dx` satisfies

* `Parabolic.heat_energy_dissipation` — the **energy dissipation identity**
  `E'(t) = −2 ∫_Ω ‖∇u(·,t)‖²`: differentiation under the set integral
  (dominated, via a sup bound on the compact `closure Ω × [t/2, t+1]`),
  substitution of the PDE `u_t = Δu`, and Green's first identity
  (`GeneralizedDivergenceStandalone.green_first_identity`) with both slots
  equal to the time slice `u(·,t)`; the boundary flux
  `∫_{∂Ω} u ⟪∇u, ν⟫ dμHE[m]` vanishes because the factor `u` is zero on
  `∂Ω` (Dirichlet condition), leaving `∫_Ω u·Δu = −∫_Ω ‖∇u‖²`.
* `Parabolic.heat_energy_decay` — the **Grönwall exponential bound**
  `E(t) ≤ E(t₀) e^{−2λ(t−t₀)}` for `0 < t₀ ≤ t`, given the Poincaré
  inequality `λ ∫_Ω φ² ≤ ∫_Ω ‖∇φ‖²` for the slices (hypothesis
  `hPoincare` — a property of the bounded domain `Ω`, currently a library
  gap, documented as in `Problems/GraduateTrain/Problem554.lean`).
  The Grönwall step is the antitone-weighted-function argument of
  `Heat.energy_le_exp` (`PDE/Basics/Heat/HeatEnergyDecay.lean`, the 1D
  analogue): `g(τ) = E(τ) e^{2λτ}` has nonpositive derivative, hence is
  antitone on `[t₀, ∞)`.

These lemmas are consumed by `Problems/GraduateTrain/Problem1440.lean`.
-/

noncomputable section

open MeasureTheory Set Bornology Filter
open scoped RealInnerProductSpace ENNReal Topology
open GeneralizedDivergenceStandalone

namespace Parabolic

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- **Energy dissipation for the Dirichlet heat equation**: if `u` solves
`u_t = Δu` on `Ω × (0,∞)` with `u = 0` on `∂Ω × (0,∞)`, each time slice
`u(·,t)` is `C²` on an open neighborhood `O ⊇ closure Ω`, and `u` and the
Laplacian slice are jointly continuous on `closure Ω × (0,∞)`, then for
`t > 0` the energy `E(t) = ∫_Ω u(x,t)² dx` has derivative

    E'(t) = −2 ∫_Ω ‖∇u(·,t)(x)‖² dx.

Route: dominated differentiation under the set integral (`E' = ∫ 2 u u_t`,
with the dominating constant a sup of `|2 u Δu|` on the compact
`closure Ω × [t/2, t+1]`), the PDE (`u_t = Δu`), and Green's first identity
with both slots the slice `u(·,t)` — the boundary flux `∫_{∂Ω} u ⟪∇u, ν⟫`
dies since `u = 0` on `∂Ω`, so `∫_Ω u·Δu = −∫_Ω ‖∇u‖²`. -/
theorem heat_energy_dissipation (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) (hν : IsOutwardNormal Ω ν)
    {u : EN m → ℝ → ℝ}
    (hu_slice : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => u y t) O)
    (hbc : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → u x t = 0)
    (hheat : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      HasDerivAt (u x) (laplacian (fun y => u y t) x) t)
    (hu_cont : ContinuousOn (fun p : EN m × ℝ => u p.1 p.2)
      (closure Ω ×ˢ Ioi 0))
    (hlap_cont : ContinuousOn
      (fun p : EN m × ℝ => laplacian (fun y => u y p.2) p.1)
      (closure Ω ×ˢ Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ x in Ω, u x τ ^ 2)
      (-2 * ∫ x in Ω, ‖gradient (fun y => u y t) x‖ ^ 2) t := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  -- ### Step 1: differentiation under the set integral, E' = ∫ 2 u u_t
  have hs_mem : Ioo (t / 2) (t + 1) ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  -- compact bound for the τ-derivative on `closure Ω × [t/2, t+1]`
  have hK : IsCompact (closure Ω ×ˢ Icc (t / 2) (t + 1)) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      hb.closure).prod isCompact_Icc
  have hK_sub : closure Ω ×ˢ Icc (t / 2) (t + 1) ⊆ closure Ω ×ˢ Ioi 0 :=
    Set.prod_mono_right fun τ hτ =>
      lt_of_lt_of_le (by linarith : (0:ℝ) < t / 2) hτ.1
  have hGcont : ContinuousOn
      (fun p : EN m × ℝ => 2 * u p.1 p.2 * laplacian (fun y => u y p.2) p.1)
      (closure Ω ×ˢ Icc (t / 2) (t + 1)) :=
    (continuousOn_const.mul (hu_cont.mono hK_sub)).mul (hlap_cont.mono hK_sub)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hGcont
  -- continuity of the slice Laplacian on O (for measurability at t)
  have hlapC : ContinuousOn (laplacian (fun y => u y t)) O :=
    continuousOn_div hO (contDiffOn_gradient hO (hu_slice t ht))
  -- apply the dominated differentiation lemma over the restricted measure
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ x => u x τ ^ 2)
      (F' := fun τ x => 2 * u x τ * laplacian (fun y => u y τ) x)
      (bound := fun _ => M) (μ := volume.restrict Ω)
      hs_mem
      (by
        filter_upwards [Ioi_mem_nhds ht] with τ hτ
        exact (((hu_slice τ hτ).continuousOn.mono hΩsub).pow 2)
          |>.aestronglyMeasurable hΩ.measurableSet)
      (integrableOn_of_continuousOn hb hΩO
        ((hu_slice t ht).continuousOn.pow 2))
      (((continuousOn_const.mul (hu_slice t ht).continuousOn).mul
          hlapC).mono hΩsub |>.aestronglyMeasurable hΩ.measurableSet)
      (by
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx τ hτ
        exact hM (x, τ) (Set.mk_mem_prod (subset_closure hx)
          ⟨hτ.1.le, hτ.2.le⟩))
      (integrableOn_of_continuousOn hb hΩO continuousOn_const)
      (by
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx τ hτ
        have hτ0 : 0 < τ := lt_trans (by linarith : (0:ℝ) < t / 2) hτ.1
        simpa using (hheat x hx τ hτ0).fun_pow 2)
  have hd := key.2
  -- ### Step 2: Green's first identity kills the boundary flux
  have hv2 : ContDiffOn ℝ 2 (fun y => u y t) O := hu_slice t ht
  have hG := green_first_identity hm hΩ hb hC1 hO hΩO
    (hv2.of_le one_le_two) hv2 hν
  -- the boundary integrand `u ⟪∇u, ν⟫` vanishes pointwise (Dirichlet BC)
  have hbdry : ∫ x in frontier Ω,
      u x t * ⟪gradient (fun y => u y t) x, ν x⟫ ∂μHE[m] = 0 := by
    rw [setIntegral_congr_fun isClosed_frontier.measurableSet
      (g := fun _ => (0:ℝ)) fun x hx => by
        simp [hbc x hx t ht]]
    simp
  -- rewrite the inner product as a squared norm and split the integral
  have hnormsq : ∫ x in Ω, (u x t * laplacian (fun y => u y t) x
        + ⟪gradient (fun y => u y t) x, gradient (fun y => u y t) x⟫)
      = ∫ x in Ω, (u x t * laplacian (fun y => u y t) x
        + ‖gradient (fun y => u y t) x‖ ^ 2) :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ => by
      rw [real_inner_self_eq_norm_sq]
  have hgradC : ContinuousOn (fun y => gradient (fun y' => u y' t) y) O :=
    (contDiffOn_gradient hO hv2).continuousOn
  have hint1 : IntegrableOn
      (fun x => u x t * laplacian (fun y => u y t) x) Ω volume :=
    integrableOn_of_continuousOn hb hΩO (hv2.continuousOn.mul hlapC)
  have hint2 : IntegrableOn
      (fun x => ‖gradient (fun y => u y t) x‖ ^ 2) Ω volume :=
    integrableOn_of_continuousOn hb hΩO (hgradC.norm.pow 2)
  have hsplit : ∫ x in Ω, (u x t * laplacian (fun y => u y t) x
        + ‖gradient (fun y => u y t) x‖ ^ 2)
      = (∫ x in Ω, u x t * laplacian (fun y => u y t) x)
        + ∫ x in Ω, ‖gradient (fun y => u y t) x‖ ^ 2 :=
    integral_add hint1 hint2
  have hparts : ∫ x in Ω, u x t * laplacian (fun y => u y t) x
      = -∫ x in Ω, ‖gradient (fun y => u y t) x‖ ^ 2 := by
    rw [hnormsq, hbdry, hsplit] at hG
    linarith
  -- ### Step 3: identify the derivative value
  have hval : (∫ x in Ω, 2 * u x t * laplacian (fun y => u y t) x)
      = -2 * ∫ x in Ω, ‖gradient (fun y => u y t) x‖ ^ 2 := by
    have h2 : (∫ x in Ω, 2 * u x t * laplacian (fun y => u y t) x)
        = 2 * ∫ x in Ω, u x t * laplacian (fun y => u y t) x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ => by ring
    rw [h2, hparts]; ring
  rw [hval] at hd
  exact hd

/-- **Grönwall exponential energy decay for the Dirichlet heat equation**:
under the hypotheses of `heat_energy_dissipation`, if additionally the
Poincaré inequality `λ ∫_Ω φ² ≤ ∫_Ω ‖∇φ‖²` holds for the time slices
(hypothesis `hPoincare` — a property of the bounded domain `Ω`, a library
gap documented as in `Problems/GraduateTrain/Problem554.lean`) with
`λ = lam > 0`, then for `0 < t₀ ≤ t`

    E(t) ≤ E(t₀) e^{−2λ(t−t₀)},   E(τ) = ∫_Ω u(x,τ)² dx.

The proof is the antitone-weighted-function Grönwall argument of
`Heat.energy_le_exp`: `g(τ) = E(τ) e^{2λτ}` has derivative
`E'(τ) e^{2λτ} + 2λ E(τ) e^{2λτ} ≤ (−2λE + 2λE) e^{2λτ} = 0` by the
dissipation identity + Poincaré, hence `g` is antitone on `[t₀, ∞)`. -/
theorem heat_energy_decay (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) (hν : IsOutwardNormal Ω ν)
    {u : EN m → ℝ → ℝ}
    (hu_slice : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => u y t) O)
    (hbc : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → u x t = 0)
    (hheat : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      HasDerivAt (u x) (laplacian (fun y => u y t) x) t)
    (hu_cont : ContinuousOn (fun p : EN m × ℝ => u p.1 p.2)
      (closure Ω ×ˢ Ioi 0))
    (hlap_cont : ContinuousOn
      (fun p : EN m × ℝ => laplacian (fun y => u y p.2) p.1)
      (closure Ω ×ˢ Ioi 0))
    {lam : ℝ} (_hlam : 0 < lam)
    (hPoincare : ∀ t : ℝ, 0 < t →
      lam * ∫ x in Ω, u x t ^ 2
        ≤ ∫ x in Ω, ‖gradient (fun y => u y t) x‖ ^ 2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (∫ x in Ω, u x t ^ 2)
      ≤ (∫ x in Ω, u x t₀ ^ 2) * Real.exp (-2 * lam * (t - t₀)) := by
  set g : ℝ → ℝ := fun τ => (∫ x in Ω, u x τ ^ 2) * Real.exp (2 * lam * τ)
    with hg
  -- g has nonpositive derivative on (0, ∞)
  have hgderiv : ∀ τ, 0 < τ → HasDerivAt g
      ((-2 * ∫ x in Ω, ‖gradient (fun y => u y τ) x‖ ^ 2)
          * Real.exp (2 * lam * τ)
        + (∫ x in Ω, u x τ ^ 2) * (2 * lam * Real.exp (2 * lam * τ))) τ := by
    intro τ hτ
    have hE := heat_energy_dissipation hm hΩ hb hC1 hO hΩO hν hu_slice hbc
      hheat hu_cont hlap_cont hτ
    have hexp : HasDerivAt (fun τ => Real.exp (2 * lam * τ))
        (2 * lam * Real.exp (2 * lam * τ)) τ := by
      have h1 : HasDerivAt (fun τ : ℝ => 2 * lam * τ) (2 * lam) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * lam)
      simpa [mul_comm] using h1.exp
    exact hE.mul hexp
  have hgderiv_nonpos : ∀ τ, 0 < τ →
      (-2 * ∫ x in Ω, ‖gradient (fun y => u y τ) x‖ ^ 2)
          * Real.exp (2 * lam * τ)
        + (∫ x in Ω, u x τ ^ 2) * (2 * lam * Real.exp (2 * lam * τ))
      ≤ 0 := by
    intro τ hτ
    have h1 := hPoincare τ hτ
    have h2 : (0:ℝ) < Real.exp (2 * lam * τ) := Real.exp_pos _
    -- −2∫‖∇u‖² ≤ −2λ E, multiply by the positive exponential
    have h3 : (-2 * ∫ x in Ω, ‖gradient (fun y => u y τ) x‖ ^ 2)
        ≤ -2 * (lam * ∫ x in Ω, u x τ ^ 2) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 h2.le]
  -- g is antitone on [t₀, ∞)
  have hanti : AntitoneOn g (Set.Ici t₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t₀)
    · intro τ hτ
      exact (hgderiv τ (lt_of_lt_of_le ht₀ hτ)).continuousAt.continuousWithinAt
    · intro τ hτ
      rw [interior_Ici] at hτ
      exact (hgderiv τ (lt_trans ht₀ hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Ici] at hτ
      have hτ0 : 0 < τ := lt_trans ht₀ hτ
      rw [(hgderiv τ hτ0).deriv]
      exact hgderiv_nonpos τ hτ0
  have hgle : g t ≤ g t₀ := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  -- unfold and rearrange
  have h2 : (∫ x in Ω, u x t ^ 2) * Real.exp (2 * lam * t)
      ≤ (∫ x in Ω, u x t₀ ^ 2) * Real.exp (2 * lam * t₀) := hgle
  calc (∫ x in Ω, u x t ^ 2)
      = ((∫ x in Ω, u x t ^ 2) * Real.exp (2 * lam * t))
          * Real.exp (-(2 * lam * t)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ ((∫ x in Ω, u x t₀ ^ 2) * Real.exp (2 * lam * t₀))
          * Real.exp (-(2 * lam * t)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (∫ x in Ω, u x t₀ ^ 2) * Real.exp (-2 * lam * (t - t₀)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 1
        ring_nf

/-- **Exponential decay from `t = 0`**: `∫_Ω u(t)² ≤ e^{−2λt} ∫_Ω g²` for `t ≥ 0`, from
`heat_energy_decay` by letting `t₀ → 0⁺` (continuity of `u` on `Ω̄ × [0,∞)` gives continuity of the
energy at `0` by dominated convergence). -/
theorem heat_energy_decay_from_zero (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) (hν : IsOutwardNormal Ω ν) {u : EN m → ℝ → ℝ} {g : EN m → ℝ}
    (hu_slice : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => u y t) O)
    (hbc : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → u x t = 0)
    (hheat : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → HasDerivAt (u x) (laplacian (fun y => u y t) x) t)
    (hu_cont : ContinuousOn (fun p : EN m × ℝ => u p.1 p.2) (closure Ω ×ˢ Ici 0))
    (hlap_cont : ContinuousOn (fun p : EN m × ℝ => laplacian (fun y => u y p.2) p.1)
      (closure Ω ×ˢ Ioi 0))
    (hinit : ∀ x ∈ closure Ω, u x 0 = g x)
    {lam : ℝ} (hlam : 0 < lam)
    (hPoincare : ∀ t : ℝ, 0 < t → lam * ∫ x in Ω, u x t ^ 2 ≤ ∫ x in Ω, ‖gradient (fun y => u y t) x‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ω, u x t ^ 2) ≤ (∫ x in Ω, g x ^ 2) * Real.exp (-2 * lam * t) := by
  obtain rfl | htpos := ht.eq_or_lt
  · -- t = 0: exp(0) = 1, and ∫ u(0)² = ∫ g² by hinit
    simp only [mul_zero, Real.exp_zero, mul_one]
    exact le_of_eq (setIntegral_congr_fun hΩ.measurableSet
      fun x hx => by rw [hinit x (subset_closure hx)])
  · -- t > 0: letting t₀ → 0⁺ in decay_from
    have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
    have hcl : IsCompact (closure Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
    have hu_pos : ContinuousOn (fun p : EN m × ℝ => u p.1 p.2) (closure Ω ×ˢ Ioi 0) :=
      hu_cont.mono (prod_mono_right (Ioi_subset_Ici le_rfl))
    have hfinΩ := (measure_mono (μ := volume) subset_closure).trans_lt hcl.measure_lt_top
    have hKsub : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Ici 0 :=
      prod_mono_right Icc_subset_Ici_self
    obtain ⟨B, hB⟩ := (hcl.prod isCompact_Icc).exists_bound_of_continuousOn
      (hu_cont.mono hKsub)
    -- Energy E(s) = ∫_Ω u(·,s)² is continuous at s = 0 from the right
    -- via dominated convergence with the uniform bound B² on closure Ω × [0,1]
    have hE_cont : Tendsto (fun s => ∫ x in Ω, u x s ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ x in Ω, u x 0 ^ 2)) := by
      apply continuousWithinAt_of_dominated (bound := fun _ => B ^ 2)
      · -- ae-strongly measurable (eventually, for s ∈ (0,1))
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s ⟨hs, _⟩
        exact ((hu_slice s hs).continuousOn.mono hΩsub).pow 2
          |>.aestronglyMeasurable hΩ.measurableSet
      · -- norm bound: ‖u(x,s)²‖ ≤ B² for (x,s) ∈ Ω × (0,1)
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s ⟨hs0, hs1⟩
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
        exact (norm_pow_le (u x s) 2).trans
          (pow_le_pow_left₀ (norm_nonneg _)
            (hB (x, s) (mk_mem_prod (subset_closure hx) ⟨hs0.le, hs1.le⟩)) 2)
      · -- constant bound integrable on finite-measure set Ω
        exact integrableOn_of_continuousOn hb hΩO continuousOn_const
      · -- pointwise continuity: s ↦ u(x,s)² continuous at 0 within Ioi 0
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
        exact ((hu_cont (x, (0 : ℝ)) (mk_mem_prod (subset_closure hx) self_mem_Ici)).comp
          (continuousWithinAt_const.prodMk continuousWithinAt_id)
          (fun s hs => mk_mem_prod (subset_closure hx) (Ioi_subset_Ici_self hs))).pow 2
    -- ∫ u(·,0)² = ∫ g² by initial condition
    have hE0 : (∫ x in Ω, u x 0 ^ 2) = ∫ x in Ω, g x ^ 2 :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx => by rw [hinit x (subset_closure hx)]
    -- exp(-2λ(t-t₀)) → exp(-2λt) as t₀ → 0⁺
    have hexp : Tendsto (fun t₀ => Real.exp (-2 * lam * (t - t₀)))
        (nhdsWithin 0 (Ioi 0)) (nhds (Real.exp (-2 * lam * t))) := by
      have hc : Continuous (fun t₀ : ℝ => Real.exp (-2 * lam * (t - t₀))) := by fun_prop
      have h : Tendsto (fun t₀ : ℝ => Real.exp (-2 * lam * (t - t₀)))
          (nhdsWithin 0 (Ioi 0)) (nhds (Real.exp (-2 * lam * (t - 0)))) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simp only [sub_zero] at h; exact h
    -- product converges to (∫ g²) · exp(-2λt)
    have hprod := hE_cont.mul hexp
    rw [hE0] at hprod
    -- decay_from applies eventually as t₀ → 0⁺ (for t₀ ∈ (0,t))
    exact ge_of_tendsto hprod (by
      filter_upwards [Ioo_mem_nhdsGT htpos] with t₀ ⟨ht₀, ht₀t⟩
      exact heat_energy_decay hm hΩ hb hC1 hO hΩO hν hu_slice hbc hheat hu_pos
        hlap_cont hlam hPoincare ht₀ ht₀t.le)


end Parabolic
