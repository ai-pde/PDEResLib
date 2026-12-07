import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # Identification of a diagonal cutoff limit from dense collision tests -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Assume `∀ᶠ i in L, ‖U i‖ ≤ D`, `0 ≤ D`, `‖V‖ ≤ D`, `j` has dense range, and `∀ x, Tendsto (fun
i => U i (j x)) L (𝓝 (V (j x)))`. Then the map `fun i => U i y` converges to `V y` along `L`. -/
private theorem tendsto_clm_on_dense_range {ι E F X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Filter ι} {U : ι → E →L[ℝ] F} {V : E →L[ℝ] F} {D : ℝ}
    (hU : ∀ᶠ i in L, ‖U i‖ ≤ D) (hD : 0 ≤ D) (hV : ‖V‖ ≤ D)
    {j : X → E} (hj : DenseRange j)
    (h : ∀ x, Tendsto (fun i => U i (j x)) L (𝓝 (V (j x)))) (y : E) :
    Tendsto (fun i => U i y) L (𝓝 (V y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : 0 < ε / (4 * (D + 1)) := by positivity
  obtain ⟨x, hx⟩ := hj.exists_dist_lt y hd
  rw [dist_eq_norm, lt_div_iff₀ (by positivity : 0 < 4 * (D + 1))] at hx
  filter_upwards [hU, Metric.tendsto_nhds.1 (h x) (ε / 2) (by positivity)] with i hi hix
  rw [dist_eq_norm] at hix ⊢
  have h₁ := (U i).le_of_opNorm_le hi (y - j x)
  have h₂ := V.le_of_opNorm_le hV (j x - y)
  rw [norm_sub_rev (j x)] at h₂
  calc
    _ = ‖U i (y - j x) + (U i (j x) - V (j x)) + V (j x - y)‖ := by
      congr 1
      simp only [map_sub]
      abel
    _ ≤ ‖U i (y - j x)‖ + ‖U i (j x) - V (j x)‖ + ‖V (j x - y)‖ := norm_add₃_le
    _ < ε := by linarith [norm_nonneg (y - j x)]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 1024 in
/-- Uniform boundedness and convergence on dense ranges imply pointwise convergence of the
trilinear maps. -/
private theorem tendsto_trilinear_on_dense_ranges {ι A B C X Y Z : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {L : Filter ι} {U : ι → A →L[ℝ] B →L[ℝ] C →L[ℝ] ℂ}
    {V : A →L[ℝ] B →L[ℝ] C →L[ℝ] ℂ} {D : ℝ}
    (hD : 0 ≤ D)
    (hU : ∀ᶠ i in L, ∀ a b c, ‖U i a b c‖ ≤ D * ‖a‖ * ‖b‖ * ‖c‖)
    (hV : ∀ a b c, ‖V a b c‖ ≤ D * ‖a‖ * ‖b‖ * ‖c‖)
    {j₁ : X → A} {j₂ : Y → B} {j₃ : Z → C}
    (h₁ : DenseRange j₁) (h₂ : DenseRange j₂) (h₃ : DenseRange j₃)
    (h : ∀ x y z, Tendsto (fun i => U i (j₁ x) (j₂ y) (j₃ z)) L
      (𝓝 (V (j₁ x) (j₂ y) (j₃ z)))) (a : A) (b : B) (c : C) :
    Tendsto (fun i => U i a b c) L (𝓝 (V a b c)) := by
  have ht (x : X) (y : Y) (c : C) :
      Tendsto (fun i => U i (j₁ x) (j₂ y) c) L (𝓝 (V (j₁ x) (j₂ y) c)) := by
    refine tendsto_clm_on_dense_range (D := D * ‖j₁ x‖ * ‖j₂ y‖)
      ?_ (by positivity) ?_ h₃ (h x y) c
    · exact hU.mono fun i hi =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hi _ _)
    · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hV _ _)
  have hm (x : X) (b : B) (c : C) :
      Tendsto (fun i => U i (j₁ x) b c) L (𝓝 (V (j₁ x) b c)) := by
    let ev := ContinuousLinearMap.apply ℝ ℂ c
    let T (i : ι) := ev.comp (U i (j₁ x))
    let T₀ := ev.comp (V (j₁ x))
    change Tendsto (fun i => T i b) L (𝓝 (T₀ b))
    refine tendsto_clm_on_dense_range (D := D * ‖j₁ x‖ * ‖c‖)
      ?_ (by positivity) ?_ h₂ (fun y => ht x y c) b
    · refine hU.mono fun i hi => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
      exact (hi _ b c).trans_eq (by ring)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
      exact (hV _ b c).trans_eq (by ring)
  let ev := ContinuousLinearMap.apply ℝ ℂ c
  let evb := ContinuousLinearMap.apply ℝ (C →L[ℝ] ℂ) b
  let T (i : ι) := ev.comp (evb.comp (U i))
  let T₀ := ev.comp (evb.comp V)
  change Tendsto (fun i => T i a) L (𝓝 (T₀ a))
  refine tendsto_clm_on_dense_range (D := D * ‖b‖ * ‖c‖)
    ?_ (by positivity) ?_ h₁ (fun x => hm x b c) a
  · refine hU.mono fun i hi => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    exact (hi a b c).trans_eq (by ring)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    exact (hV a b c).trans_eq (by ring)

set_option synthInstance.maxSize 1024 in
/-- A uniform cutoff bound and convergence on dense collision tests identify the
extended diagonal pairing with the real part of the continuous collision form. -/
theorem extendedWeightedSelfCollision_eq_of_cutoff_core_limit
    {K : CollisionKernel 3} {s γ k : ℝ} {C : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s C) (hfwd : NonCutoff.IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hk₁ : 9 / 2 ≤ k) {g f : Vel 3 → ℝ}
    (hg : Measurable g) (hf : Measurable f)
    (hsmall : eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * g v) 1 volume ≤ 1)
    (hgn : eLpNorm (fun v => bracket v ^ (k + γ / 2) * g v) 2 volume ≠ ⊤)
    (hfn : eLpNorm (fun v => bracket v ^ (k + γ / 2) * f v) 2 volume ≠ ⊤)
    (hpos : ∀ᵐ v ∂volume, 0 ≤ stdMaxwellian 3 v + g v)
    {A B D X Y Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : ℝ → A →L[ℝ] B →L[ℝ] D →L[ℝ] ℂ} {Q : A →L[ℝ] B →L[ℝ] D →L[ℝ] ℂ}
    {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b d, ‖U ε a b d‖ ≤ M * ‖a‖ * ‖b‖ * ‖d‖)
    (hQ : ∀ a b d, ‖Q a b d‖ ≤ M * ‖a‖ * ‖b‖ * ‖d‖)
    {j₁ : X → A} {j₂ : Y → B} {j₃ : Z → D}
    (h₁ : DenseRange j₁) (h₂ : DenseRange j₂) (h₃ : DenseRange j₃)
    (hcore : ∀ x y z, Tendsto (fun ε => U ε (j₁ x) (j₂ y) (j₃ z)) (𝓝[>] 0)
      (𝓝 (Q (j₁ x) (j₂ y) (j₃ z)))) (a : A) (b : B) (d : D)
    (hcut : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (U ε a b d).re =
      Cutoff.weakCollision (K.angularTruncation ε) (fun v => stdMaxwellian 3 v + g v) f
        (fun v => bracket v ^ k * (bracket v ^ k * f v))) :
    extendedWeightedSelfCollision K γ k (fun v => stdMaxwellian 3 v + g v) f =
      Real.toEReal (Q a b d).re := by
  have hlim := tendsto_trilinear_on_dense_ranges hM hU hQ h₁ h₂ h₃ hcore a b d
  have hr := (Complex.continuous_re.tendsto _).comp hlim
  have he := (EReal.tendsto_coe.mpr hr).congr' (hcut.mono fun ε hε => congrArg Real.toEReal hε)
  exact tendsto_nhds_unique
    (tendsto_cutoff_extendedWeightedSelfCollision_maxwellian_add hK hfwd hk hkin
      hγ hγ₁ hs₀ hs hk₁ hg hf hsmall hgn hfn hpos) he

/-- For continuous forms that agree with the indicated collision operators on
Schwartz functions, convergence on the core follows from angular truncation. -/
theorem tendsto_collision_forms_of_schwartz_agreement
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 < γ) (hs₀ : 0 ≤ s) (hs : s < 1)
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : ℝ → A →L[ℝ] B →L[ℝ] D →L[ℝ] ℂ} {Q : A →L[ℝ] B →L[ℝ] D →L[ℝ] ℂ}
    {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b d, ‖U ε a b d‖ ≤ M * ‖a‖ * ‖b‖ * ‖d‖)
    (hQ : ∀ a b d, ‖Q a b d‖ ≤ M * ‖a‖ * ‖b‖ * ‖d‖)
    {j₁ : 𝓢(Vel 3, ℝ) → A} {j₂ : 𝓢(Vel 3, ℝ) → B} {j₃ : 𝓢(Vel 3, ℝ) → D}
    (h₁ : DenseRange j₁) (h₂ : DenseRange j₂) (h₃ : DenseRange j₃)
    (hcore : ∀ x y z : 𝓢(Vel 3, ℝ),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), U ε (j₁ x) (j₂ y) (j₃ z) =
        (Cutoff.weakCollision (K.angularTruncation ε) x y z : ℝ))
    (hfull : ∀ x y z : 𝓢(Vel 3, ℝ),
      Q (j₁ x) (j₂ y) (j₃ z) = (weakCollision K x y z : ℝ))
    (a : A) (b : B) (d : D) :
    Tendsto (fun ε => U ε a b d) (𝓝[>] 0) (𝓝 (Q a b d)) := by
  refine tendsto_trilinear_on_dense_ranges hM hU hQ h₁ h₂ h₃ (fun x y z => ?_) a b d
  rw [hfull]
  exact ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin x y z)).congr'
    ((hcore x y z).mono fun _ h => h.symm)

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) e volume`. -/
local notation "N[" w "," e "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) e volume

/-- A fixed Schwartz velocity test sees the non-cutoff limit for measurable
collision inputs with the hard-potential product moments. -/
theorem tendsto_cutoff_pairing_of_weighted_integrable {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {F f : V → ℝ}
    (hF : Measurable F) (hf : Measurable f) (H : S)
    (hFi : ∀ q ∈ ({γ + 1, γ + 2 * s} : Set ℝ),
      Integrable (fun w => bracket w ^ q * |F w|))
    (hfi : ∀ q ∈ ({γ + 1, γ + 2 * s} : Set ℝ),
      Integrable (fun v => bracket v ^ q * |f v|)) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) F f H) (𝓝[>] 0)
      (𝓝 (weakCollision K F f H)) := by
  have hi {q : ℝ} (hq : 0 ≤ q) (hmq : q ∈ ({γ + 1, γ + 2 * s} : Set ℝ)) :
      Integrable (fun p : V × V => F p.2 * f p.1 * ‖p.1 - p.2‖ ^ q)
        ((volume : Measure V).prod volume) := by
    have hm : Measurable (fun p : V × V => F p.2 * f p.1 * ‖p.1 - p.2‖ ^ q) :=
      ((hF.comp measurable_snd).mul (hf.comp measurable_fst)).mul
        ((measurable_fst.sub measurable_snd).norm.pow_const _)
    refine ((hfi q hmq).mul_prod (hFi q hmq)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h := Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_bracket_mul p.1 p.2) hq
    rw [Real.mul_rpow (bracket_pos _).le (bracket_pos _).le] at h
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
      (by ring)
  let D := SchwartzMap.fderivCLM ℝ V ℝ H
  let D₂ := SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℝ) D
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  have hLip : LipschitzWith L (fderiv ℝ H) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable fun v => ?_
    change ‖D₂ v‖₊ ≤ L
    exact_mod_cast SchwartzMap.norm_le_seminorm ℝ D₂ v
  apply hK.tendsto_weakCollision_angularTruncation (by norm_num) hs hk
    hF.aemeasurable hf.aemeasurable H.differentiable
    (SchwartzMap.norm_le_seminorm ℝ H) (SchwartzMap.norm_le_seminorm ℝ D) hLip
  refine ((hi (q := γ + 1) (by linarith) (by simp)).add
    (hi (q := γ + 2 * s) (by linarith) (by simp))).congr (ae_of_all _ fun p => ?_)
  let r := ‖p.1 - p.2‖
  change F p.2 * f p.1 * r ^ (γ + 1) + F p.2 * f p.1 * r ^ (γ + 2 * s) =
    F p.2 * f p.1 * (K.kin r * (r + r ^ (2 * s)))
  have hr : 0 ≤ r := norm_nonneg _
  rw [hkin r hr, Real.rpow_add' hr (by linarith : γ + 1 ≠ 0),
    Real.rpow_add' hr (by linarith : γ + 2 * s ≠ 0), Real.rpow_one]
  ring

set_option maxHeartbeats 850000 in
/-- A smooth velocity test in the energy identity can be identified with
the weak collision pairing even for a measurable background. -/
theorem extendedWeightedSelfCollision_eq_weakCollision_schwartz_solution
    {K : CollisionKernel 3} {s γ k : ℝ} {C : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s C) (hfwd : NonCutoff.IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hk₁ : 9 / 2 ≤ k) {g : V → ℝ} (hg : Measurable g)
    (hsmall : N[3 + γ + 2 * s,1,g] ≤ 1) (hgn : N[k + γ / 2,2,g] ≠ ⊤) (f : S)
    (hpos : ∀ᵐ v ∂volume, 0 ≤ stdMaxwellian 3 v + g v) :
    let F (v : V) := stdMaxwellian 3 v + g v
    extendedWeightedSelfCollision K γ k F f = Real.toEReal
      (weakCollision K F f (weightedSchwartzCLM k (weightedSchwartzCLM k f))) := by
  intro F
  let H := weightedSchwartzCLM k (weightedSchwartzCLM k f)
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hM (v : V) : M v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hF : Measurable F := continuous_maxwellian.measurable.add hg
  have hG {q : ℝ} (hq : q ≤ 3 + γ + 2 * s) :
      Integrable (fun v => bracket v ^ q * |g v|) := by
    have hf := ne_top_of_le_ne_top ENNReal.one_ne_top ((weightedNorm_mono hq 1 g).trans hsmall)
    have hi : MemLp (fun v => bracket v ^ q * g v) 1 volume :=
      ⟨((continuous_bracket_rpow _).measurable.mul hg).aestronglyMeasurable, hf.lt_top⟩
    simpa only [abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)] using
      (memLp_one_iff_integrable.mp hi).abs
  have hW (q : ℝ) (p : S) : Integrable (fun v => bracket v ^ q * |p v|) := by
    simpa only [weightedSchwartzCLM_apply, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)]
      using ((weightedSchwartzCLM q p).integrable (μ := volume)).abs
  have hFi {q : ℝ} (hq : q ≤ 3 + γ + 2 * s) :
      Integrable (fun w => bracket w ^ q * |F w|) := by
    refine ((hW q M).add (hG hq)).mono'
      (((continuous_bracket_rpow _).measurable.mul
        (continuous_abs.measurable.comp hF)).aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (bracket_rpow_nonneg w q) (abs_nonneg _))]
    simpa only [Pi.add_apply, F, hM, mul_add] using
      mul_le_mul_of_nonneg_left (abs_add_le (stdMaxwellian 3 w) (g w)) (bracket_rpow_nonneg w q)
  have ht := tendsto_cutoff_pairing_of_weighted_integrable hK hs₀ hs hγ hk hkin
    hF f.continuous.measurable H (fun q hq => hFi (by
      simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl <;> linarith)) (fun q _ => hW q f)
  have hlim := tendsto_cutoff_extendedWeightedSelfCollision_maxwellian_add hK hfwd hk hkin
    hγ hγ₁ hs₀ hs hk₁ hg f.continuous.measurable hsmall hgn
      (weightedSchwartz_eLpNorm_ne_top _ _ f) hpos
  have he : (H : V → ℝ) = fun v => bracket v ^ k * (bracket v ^ k * f v) :=
    funext fun v => by simp only [H, weightedSchwartzCLM_apply]
  rw [← he] at hlim
  exact tendsto_nhds_unique hlim (EReal.tendsto_coe.mpr ht)

end KineticTheory.Boltzmann.AMSY
