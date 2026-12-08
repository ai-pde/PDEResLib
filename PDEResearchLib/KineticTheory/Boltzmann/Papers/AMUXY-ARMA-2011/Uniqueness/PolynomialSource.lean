import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.PolynomialSlices
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianGraphSource

/-! # Collision sources for polynomial velocity bounds -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff WeakSolutions

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "D" => VelocityDissipationSpace
local notation "W" => PlainCollisionGraph
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- An essential uniform bound on the weighted velocity L² norm and a
square-integrable time majorant of the weighted Sobolev norm. -/
def HasPolynomialVelocitySlices (T a w : ℝ) (F : ℝ → Phase → ℝ) : Prop :=
  Measurable (fun y : ℝ × Phase => F y.1 y.2) ∧
    ∃ (M : ℝ) (B : ℝ → ℝ), MemLp B 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        WeightedVelocitySobolevBound 0 w (fun v => F t (x, v)) M ∧
          WeightedVelocitySobolevBound a w (fun v => F t (x, v)) (B t)

theorem HasPolynomialVelocitySlices.sub {T a w : ℝ} {F G : ℝ → Phase → ℝ}
    (hF : HasPolynomialVelocitySlices T a w F) (hG : HasPolynomialVelocitySlices T a w G) :
    HasPolynomialVelocitySlices T a w (F - G) := by
  obtain ⟨hmF, M, A, hA, hFS⟩ := hF
  obtain ⟨hmG, N, B, hB, hGS⟩ := hG
  refine ⟨hmF.sub hmG, M + N, A + B, hA.add hB, ?_⟩
  filter_upwards [hFS, hGS] with t ht hu
  filter_upwards [ht, hu] with x hx hy
  exact ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

theorem HasPolynomialVelocitySlices.mono {T a b w z : ℝ} (hab : a ≤ b) (hwz : w ≤ z)
    {F : ℝ → Phase → ℝ} (hF : HasPolynomialVelocitySlices T b z F) :
    HasPolynomialVelocitySlices T a w F := by
  obtain ⟨hm, M, B, hB, hS⟩ := hF
  let C := ‖velocitySobolevInclusion hab hwz‖
  refine ⟨hm, ‖velocitySobolevInclusion (a := 0) le_rfl hwz‖ * M, C • B, hB.const_smul C, ?_⟩
  exact hS.mono fun _ ht => ht.mono fun _ hx => ⟨hx.1.mono le_rfl hwz, hx.2.mono hab hwz⟩

theorem ae_eLpNorm_polynomialSlice_le {T w M : ℝ} {F : ℝ → Phase → ℝ}
    (hF : Measurable (fun y : ℝ × Phase => F y.1 y.2)) (hw : 0 ≤ w)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      WeightedVelocitySobolevBound 0 w (fun v => F t (x, v)) M) :
    ∀ᵐ p : ℝ × V ∂(volume.restrict (Ioo 0 T)).prod volume,
      eLpNorm (fun v => F p.1 (p.2, v)) 2 volume ≤ ENNReal.ofReal M :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (measurable_slice_eLpNorm hF) measurable_const)).2
      (hS.mono fun _ ht => ht.mono fun _ hx => hx.eLpNorm_le le_rfl hw)

private theorem exists_polynomialL2Field {T w M : ℝ} {F : ℝ → Phase → ℝ}
    (hF : Measurable (fun y : ℝ × Phase => F y.1 y.2)) (hw : 0 ≤ w)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      WeightedVelocitySobolevBound 0 w (fun v => F t (x, v)) M) :
    ∃ u : ℝ × V → L², AEStronglyMeasurable u ((volume.restrict (Ioo 0 T)).prod volume) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        (u (t, x) : V → ℝ) =ᵐ[volume] (fun v => F t (x, v)) ∧ ‖u (t, x)‖ ≤ max M 0 := by
  let f (y : (ℝ × V) × V) := F y.1.1 (y.1.2, y.2)
  have hf : Measurable f :=
    hF.comp (show Measurable (fun y : (ℝ × V) × V => (y.1.1, y.1.2, y.2)) by fun_prop)
  let u := sectionLp 2 volume f
  refine ⟨u, aestronglyMeasurable_sectionLp (by norm_num) hf.aestronglyMeasurable, ?_⟩
  filter_upwards [hS] with t ht
  filter_upwards [ht] with x hx
  have hn := hx.eLpNorm_le le_rfl hw
  have hMem : MemLp (fun v => f ((t, x), v)) 2 volume :=
    ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, hn.trans_lt ENNReal.ofReal_lt_top⟩
  change (sectionLp 2 volume f (t, x) : V → ℝ) =ᵐ[volume] _ ∧ ‖sectionLp 2 volume f (t, x)‖ ≤ _
  rw [sectionLp_of_memLp hMem, Lp.norm_toLp]
  exact ⟨hMem.coeFn_toLp,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq ENNReal.toReal_ofReal'⟩

set_option maxHeartbeats 3200000 in
/-- On polynomial slices the graph-dual collision source and the compact angular
limit are evaluations of the same continuous velocity pairing. -/
theorem exists_polynomialModifiedCollisionSource
    {K : CollisionKernel 3} {s γ α ℓ ρ κ T a w : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (hα : 3 / 2 < α) (hw : 0 ≤ w)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    {weight : Phase → ℝ} (hweight : ContDiff ℝ ∞ weight)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hR : ∀ x d, ‖R x d‖ ≤ C * bracket x ^ (-α) * ‖d‖)
    (hRep : ∀ x d, (weightedSobolevToL2 hK.s_pos.le (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - ℓ) *
        (weight (x, v) * d.toL2 v) : ℝ) : ℂ)))
    (Γ : Icc (0 : ℝ) T → L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s (γ / 2 - ℓ) →L[ℝ] ℝ)
    (hΓ : ∀ t f g h, ‖Γ t f g h‖ ≤ A * ‖f‖ * ‖g‖ * ‖h‖)
    (hΓS : ∀ t (f g h : S), Γ t (f.toLp 2) (jH s w g) (jH s (γ / 2 - ℓ) h) =
      modifiedWeakCollision K ρ κ t f g h)
    (hΓm : ∀ {f : ℝ × V → L²} {g : ℝ × V → Hᵣ s w} {h : ℝ × V → Hᵣ s (γ / 2 - ℓ)},
      let μ := (volume.restrict (Ioo 0 T)).prod (volume : Measure V)
      AEStronglyMeasurable f μ → AEStronglyMeasurable g μ → AEStronglyMeasurable h μ →
      AEStronglyMeasurable (fun p => Γ (projIcc 0 T hT.le p.1) (f p) (g p) (h p)) μ)
    {F G : ℝ → Phase → ℝ} (hF : HasPolynomialVelocitySlices T a w F)
    (hG : HasPolynomialVelocitySlices T s w G) :
    let ν := volume.restrict (Ioo 0 T)
    ∃ (Q : ℝ → StrongDual ℝ (W K)) (u : ℝ × V → L²) (U : ℝ × V → Hᵣ s w),
      MemLp Q 2 ν ∧
      (∀ᵐ t ∂ν, ∀ h : W K,
        let B (x : V) :=
          Γ (projIcc 0 T hT.le t) (u (t, x)) (U (t, x)) (R x ((plainGraphSections K h) x))
        Integrable B volume ∧ Q t h = ∫ x, B x) ∧
      (∀ᵐ t ∂ν, ∀ᵐ x : V, (u (t, x) : V → ℝ) =ᵐ[volume] (fun v => F t (x, v)) ∧
        ∃ v : L², (v : V → ℝ) =ᵐ[volume] (fun v => G t (x, v)) ∧
          (U (t, x)).1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
            TemperedDistribution V ℂ)) ∧
      ∀ (φ : smoothCollisionCore) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
        (hηc : HasCompactSupport η) (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0),
        compactModifiedCollision K ρ κ (fun y => F y.1 y.2) (fun y => G y.1 y.2)
          (weightPhaseTest (separatedPhaseTest φ η hη hηc hEnd) weight hweight) =
          ∫ t in Ioo 0 T, Q t (hK.smoothGraphLinear 0 0 0 φ) * η t := by
  intro ν
  let time := projIcc 0 T hT.le
  let g (y : (ℝ × V) × V) := G y.1.1 (y.1.2, y.2)
  obtain ⟨hFm, M, Mf, hMf, hFS⟩ := hF
  obtain ⟨hGm, N, Ng, hNg, hGS⟩ := hG
  have hF₀ := hFS.mono fun _ ht => ht.mono fun _ hx => hx.1
  have hG₀ := hGS.mono fun _ ht => ht.mono fun _ hx => hx.1
  have hgm : Measurable g :=
    hGm.comp (show Measurable (fun y : (ℝ × V) × V => (y.1.1, y.1.2, y.2)) by fun_prop)
  have hs := hK.s_pos.le
  obtain ⟨u, hum, hu⟩ := exists_polynomialL2Field hFm hw hF₀
  obtain ⟨U, hUm, hU⟩ := exists_aestronglyMeasurable_weightedVelocityField
    (μ := ν.prod volume) hgm hs (w := w)
  have hUr : ∀ᵐ t ∂ν, ∀ᵐ x : V, ∃ v : L², (v : V → ℝ) =ᵐ[volume] (fun v => G t (x, v)) ∧
      (U (t, x)).1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
        TemperedDistribution V ℂ) ∧ ‖U (t, x)‖ ≤ ‖Ng t‖ := by
    filter_upwards [hGS] with t ht
    filter_upwards [ht] with x hx
    obtain ⟨v, Z, hv, hZ, hN⟩ := hx.2
    have hz : (weightedSobolevToL2 hs Z.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ w * g ((t, x), v) : ℝ) : ℂ)) :=
      (weightedSobolevToL2_ae_of_real_repr hs hZ).trans (hv.mono fun v hv' => by simp [hv', g])
    rw [hU (t, x) Z hz]
    exact ⟨v, hv, hZ, hN.trans (le_abs_self _)⟩
  have hNorm : ∀ᵐ t ∂ν, ∀ᵐ x : V, ‖u (t, x)‖ ≤ max M 0 ∧ ‖U (t, x)‖ ≤ ‖Ng t‖ :=
    (hu.and hUr).mono fun _ ht => (ht.1.and ht.2).mono fun _ hx =>
      ⟨hx.1.2, hx.2.choose_spec.2.2⟩
  obtain ⟨Q, hQ, hEval⟩ := exists_memLp_modifiedCollisionSource hs hα hC hA
    hweight R hR hRep time Γ hΓ hum hUm (hΓm hum hUm) (le_max_right _ _) hNg hNorm
  have hEval' := hEval.mono fun _ ht h => (ht h).2
  have hRe : ∀ᵐ t ∂ν, ∀ᵐ x : V, (u (t, x) : V → ℝ) =ᵐ[volume] (fun v => F t (x, v)) ∧
      ∃ v : L², (v : V → ℝ) =ᵐ[volume] (fun v => G t (x, v)) ∧
        (U (t, x)).1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
          TemperedDistribution V ℂ) :=
    (hu.and hUr).mono fun _ ht => (ht.1.and ht.2).mono fun _ hx =>
      ⟨hx.1.1, hx.2.choose, hx.2.choose_spec.1, hx.2.choose_spec.2.1⟩
  refine ⟨Q, u, U, hQ, hEval, hRe, ?_⟩
  let B (p : ℝ × V) := Γ (time p.1) (u p) (U p)
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  have hCut : ∀ᵐ t ∂ν, ∀ᵐ x : V, ∀ ψ : S, HasCompactSupport (ψ : V → ℝ) →
      Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t
        (fun v => F t (x, v)) (fun v => G t (x, v)) ψ) (𝓝[>] 0)
        (𝓝 (B (t, x) (jH s (γ / 2 - ℓ) ψ))) := by
    filter_upwards [hRe, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have hti : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht'
    have he : time t = ⟨t, hti⟩ := projIcc_of_mem _ hti
    filter_upwards [ht] with x hx
    intro ψ hψ
    obtain ⟨hu', v, hv, hV⟩ := hx
    simpa only [B, he, Function.comp_def] using modifiedCutoff_tendsto_of_polynomial_repr
      hK hβ hκ hT.le hρT hti hs hw (Γ ⟨t, hti⟩) (hΓS ⟨t, hti⟩)
      ((hFm.comp measurable_prodMk_left).comp measurable_prodMk_left)
      ((hGm.comp measurable_prodMk_left).comp measurable_prodMk_left) hu' hv hV ψ hψ
  exact compactModifiedCollision_weight_separated_of_graphSource hK hκ hρT hweight R hRep hFm hGm
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ((ae_eLpNorm_polynomialSlice_le hFm hw hF₀).and (ae_eLpNorm_polynomialSlice_le hGm hw hG₀))
    B hCut hEval'

end KineticTheory.Boltzmann.AMUXY.ARMA
