import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Upper
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Commutator

/-! # Extension of the modified pairing to real velocity Sobolev spaces -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Ω" => sphere (0 : V) 1
local notation "Z" => (V × V) × Ω
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

private def modifiedCutoffDensity (K : CollisionKernel 3) (ε ρ κ t : ℝ) (f g h : S)
    (z : Z) : ℝ :=
  let m := muKappa ρ κ t
  (K.angularTruncation ε).B (z.1.1 - z.1.2) z.2 * f z.1.2 * g z.1.1 *
    (m (postVelStar z.1.1 z.1.2 z.2) * h (postVel z.1.1 z.1.2 z.2) - m z.1.2 * h z.1.1)

/-- A real trilinear map representing the modified pairing on the
Schwartz core. -/
theorem exists_modifiedWeakCollision_schwartz_trilinear
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∃ Q : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℝ,
      ∀ f g h, Q f g h = modifiedWeakCollision K ρ κ t f g h := by
  obtain ⟨R, hR, hk, hkin, _, hang⟩ := hK.exists_kinetic_representative_eq_ang
  let μ : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  have ht' : 0 < ρ - κ * t :=
    hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ)
  let D := fun ε => modifiedCutoffDensity R ε ρ κ t
  have hi (ε : ℝ) (hε : 0 < ε) (f g h : S) : Integrable (D ε f g h) μ :=
    integrable_modified_cutoff_density hR hk hkin hε ht'.le f g h
  let C (ε : ℝ) (f g h : S) := ∫ z, D ε f g h z ∂μ
  have hC (ε : ℝ) (hε : 0 < ε) (f g h : S) :
      modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h = C ε f g h := by
    rw [modifiedCutoffWeakCollision_eq_gain_loss]
    unfold C
    rw [← integral_integral_integral_eq_integral_prod (hi ε hε f g h)]
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume v] with u hu
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have hr : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
    simp only [D, modifiedCutoffDensity, CollisionKernel.B, CollisionKernel.angularTruncation,
      hang, hkin _ hr.le, hK.kinetic_power _ hr]
  let P := modifiedWeakCollision K ρ κ t
  have hlim (f g h : S) : Tendsto (fun ε => C ε f g h) (𝓝[>] 0) (𝓝 (P f g h)) := by
    apply (tendsto_modifiedWeakCollision hK hβ hκ hT₀ hT t ht f g h).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε using hC ε hε f g h
  have hAdd (f g h f₁ g₁ h₁ f₂ g₂ h₂ : S)
      (he : ∀ ε z, D ε f g h z = D ε f₁ g₁ h₁ z + D ε f₂ g₂ h₂ z) :
      P f g h = P f₁ g₁ h₁ + P f₂ g₂ h₂ := by
    apply tendsto_nhds_unique (hlim f g h)
    apply ((hlim f₁ g₁ h₁).add (hlim f₂ g₂ h₂)).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [C]
    simp_rw [he]
    exact (integral_add (hi ε hε f₁ g₁ h₁) (hi ε hε f₂ g₂ h₂)).symm
  have hSmul (r : ℝ) (f g h f₁ g₁ h₁ : S)
      (he : ∀ ε z, D ε f g h z = r * D ε f₁ g₁ h₁ z) :
      P f g h = r • P f₁ g₁ h₁ := by
    apply tendsto_nhds_unique (hlim f g h)
    apply ((hlim f₁ g₁ h₁).const_mul r).congr'
    exact Eventually.of_forall fun ε => by
      dsimp only [C]
      simp_rw [he, integral_const_mul]
  let Q (f g : S) : S →ₗ[ℝ] ℝ :=
    { toFun := P f g
      map_add' := fun h₁ h₂ => hAdd f g (h₁ + h₂) f g h₁ f g h₂ (by
        intro ε z
        simp only [D, modifiedCutoffDensity, add_apply]
        ring)
      map_smul' := fun r h => hSmul r f g (r • h) f g h (by
        intro ε z
        simp only [D, modifiedCutoffDensity, smul_apply, smul_eq_mul]
        ring) }
  refine ⟨LinearMap.mk₂' ℝ ℝ Q ?_ ?_ ?_ ?_, fun f g h => rfl⟩
  · intro f₁ f₂ g
    ext h
    exact hAdd (f₁ + f₂) g h f₁ g h f₂ g h (by
      intro ε z
      simp only [D, modifiedCutoffDensity, add_apply]
      ring)
  · intro r f g
    ext h
    exact hSmul r (r • f) g h f g h (by
      intro ε z
      simp only [D, modifiedCutoffDensity, smul_apply, smul_eq_mul]
      ring)
  · intro f g₁ g₂
    ext h
    exact hAdd f (g₁ + g₂) h f g₁ h f g₂ h (by
      intro ε z
      simp only [D, modifiedCutoffDensity, add_apply]
      ring)
  · intro r f g
    ext h
    exact hSmul r f (r • g) h f g h (by
      intro ε z
      simp only [D, modifiedCutoffDensity, smul_apply, smul_eq_mul]
      ring)

set_option maxHeartbeats 400000 in
/-- The mixed velocity space extensions of Lemma 4.7 admit a bound uniform in time. -/
theorem exists_uniform_modifiedWeakCollision_extension
    {K : CollisionKernel 3} {s γ ρ κ T ℓ m : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ s) :
    let w := ℓ + max (γ + 2 * s) 0
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∃ Γ : L² →L[ℝ] Hᵣ (s + m) w →L[ℝ] Hᵣ (s - m) (-ℓ)
      →L[ℝ] ℝ,
      (∀ f g h, ‖Γ f g h‖ ≤ C * ‖f‖ * ‖g‖ * ‖h‖) ∧
      ∀ f g h : S, Γ (f.toLp 2) (jH (s + m) w g) (jH (s - m) (-ℓ) h) =
        modifiedWeakCollision K ρ κ t f g h := by
  intro w
  have hδ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨C, hC, hb⟩ := exists_enorm_modifiedWeakCollision_upper (ℓ :=
    ℓ) hK hγ hκ hT₀ hT hm₀ hm₁
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun t ht => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_modifiedWeakCollision_schwartz_trilinear hK hδ hκ hT₀ hT t ht
  let i := (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)).toLinearMap
  have hi : DenseRange i := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have he (f : S) : (eLpNorm f 2 (volume : Measure V)).toReal = ‖i f‖ := by
    rw [← toReal_enorm, Lp.enorm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ _ _).symm)
  have hn (f g h : S) :
      ‖Q f g h‖ ≤ C.toReal * ‖i f‖ * ‖jH (s + m) w g‖ * ‖jH (s - m) (-ℓ) h‖ :=
        by
    have hN : eLpNorm f 2 (volume : Measure V) ≠ ⊤ := (f.memLp 2 _).eLpNorm_ne_top
    have hh := ENNReal.toReal_mono (by
      dsimp only [weightedSobolevENorm]
      finiteness) (hb t ht f g h)
    simpa only [hQ, toReal_enorm, ENNReal.toReal_mul, weightedSobolevENorm, he,
      WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ] using hh
  obtain ⟨Γ, hΓ, hΓeq⟩ := exists_extend_trilinear_of_bound Q i
    (jH (s + m) w) (jH (s - m) (-ℓ)) hi
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ _ _)
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ _ _) ENNReal.toReal_nonneg hn
  exact ⟨Γ, hΓ, fun f g h => (hΓeq f g h).trans (hQ f g h)⟩

/-- A continuous realization of the modified collision on the mixed
weighted velocity spaces used in Lemma 4.7. -/
theorem exists_modifiedWeakCollision_extension
    {K : CollisionKernel 3} {s γ ρ κ T ℓ m : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ s) (t : ℝ) (ht : t ∈ Icc 0 T) :
    let w := ℓ + max (γ + 2 * s) 0
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Γ : L² →L[ℝ] Hᵣ (s + m) w →L[ℝ] Hᵣ (s - m) (-ℓ)
      →L[ℝ] ℝ,
      (∀ f g h, ‖Γ f g h‖ ≤ C * ‖f‖ * ‖g‖ * ‖h‖) ∧
      ∀ f g h : S, Γ (f.toLp 2) (jH (s + m) w g) (jH (s - m) (-ℓ) h) =
        modifiedWeakCollision K ρ κ t f g h := by
  obtain ⟨C, hC, hΓ⟩ := exists_uniform_modifiedWeakCollision_extension (ℓ := ℓ)
    hK hγ hκ hT₀ hT hm₀ hm₁
  exact ⟨C, hC, hΓ t ht⟩

/-- Identification with the physical cutoff limit along Schwartz approximations
that converge in the weighted Sobolev space and in velocity L². -/
theorem tendsto_modifiedCutoffWeakCollision_eq_extension
    {K : CollisionKernel 3} {s γ ρ κ T a b w z t : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hδ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (ht : t ∈ Icc 0 T)
    (Γ : L² →L[ℝ] Hᵣ a w →L[ℝ] Hᵣ b z →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, Γ (f.toLp 2) (jH a w g) (jH b z h) =
      modifiedWeakCollision K ρ κ t f g h)
    {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (G : Hᵣ a w) (h : S) (hh : HasCompactSupport (h : V → ℝ))
    (Fₙ Gₙ : ℕ → S)
    (hF : Tendsto (fun n => (Fₙ n).toLp 2) atTop (𝓝 (hf₂.toLp f)))
    (hG : Tendsto (fun n => jH a w (Gₙ n)) atTop (𝓝 G))
    (hG₂ : Tendsto (fun n => eLpNorm ((Gₙ n : V → ℝ) - g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h)
      (𝓝[>] 0) (𝓝 (Γ (hf₂.toLp f) G (jH b z h))) := by
  have ht' := hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ)
  obtain ⟨A, hA, U, hU, hb⟩ := exists_modifiedCutoffWeakCollision_compact_density hK ht' h hh
  let μ : Measure (V × V) := volume.prod volume
  let W (f g : V → ℝ) (x : V × V) := f x.2 * g x.1 * U x
  obtain ⟨hI, hlim, _⟩ := hb hf hg hf₂ hg₂
  have hc (n : ℕ) : Γ ((Fₙ n).toLp 2) (jH a w (Gₙ n)) (jH b z h) =
      ∫ x, W (Fₙ n) (Gₙ n) x ∂μ := by
    rw [hΓ]
    obtain ⟨_, he, _⟩ := hb (Fₙ n).continuous.measurable (Gₙ n).continuous.measurable
      ((Fₙ n).memLp 2 volume) ((Gₙ n).memLp 2 volume)
    exact tendsto_nhds_unique
      (tendsto_modifiedWeakCollision hK hδ hκ hT₀ hT t ht (Fₙ n) (Gₙ n) h) he
  have hF₂ : Tendsto (fun n => eLpNorm ((Fₙ n : V → ℝ) - f) 2 volume) atTop (𝓝 0) := by
    have h' := (hF.sub_const (hf₂.toLp f)).enorm
    rw [sub_self, enorm_zero] at h'
    apply h'.congr
    intro n
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      (((Fₙ n).coeFn_toLp 2 volume).sub hf₂.coeFn_toLp))
  have hN := tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (Gₙ n).continuous.aestronglyMeasurable) hg₂ hG₂
  have hsmall (n : ℕ) :
      ‖(∫ x, W (Fₙ n) (Gₙ n) x ∂μ) - ∫ x, W f g x ∂μ‖ₑ ≤
        A * eLpNorm ((Fₙ n : V → ℝ) - f) 2 volume * eLpNorm (Gₙ n) 2 volume +
        A * eLpNorm f 2 volume * eLpNorm ((Gₙ n : V → ℝ) - g) 2 volume := by
    obtain ⟨h₁, _, h₁b⟩ := hb ((Fₙ n).continuous.measurable.sub hf)
      (Gₙ n).continuous.measurable (((Fₙ n).memLp 2 _).sub hf₂) ((Gₙ n).memLp 2 _)
    obtain ⟨h₂, _, h₂b⟩ := hb hf ((Gₙ n).continuous.measurable.sub hg)
      hf₂ (((Gₙ n).memLp 2 _).sub hg₂)
    obtain ⟨h₀, _, _⟩ := hb (Fₙ n).continuous.measurable (Gₙ n).continuous.measurable
      ((Fₙ n).memLp 2 _) ((Gₙ n).memLp 2 _)
    rw [← integral_sub h₀ hI]
    have he : (fun x => W (Fₙ n) (Gₙ n) x - W f g x) =
        fun x => W ((Fₙ n : V → ℝ) - f) (Gₙ n) x + W f ((Gₙ n : V → ℝ) - g) x := by
      funext x
      dsimp only [W, Pi.sub_apply]
      ring
    rw [he, integral_add h₁ h₂]
    exact (enorm_add_le _ _).trans (add_le_add
      ((enorm_integral_le_lintegral_enorm _).trans h₁b)
      ((enorm_integral_le_lintegral_enorm _).trans h₂b))
  have hzero : Tendsto (fun n =>
      ‖(∫ x, W (Fₙ n) (Gₙ n) x ∂μ) - ∫ x, W f g x ∂μ‖ₑ) atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hF₂ (Or.inr hA))
      (Or.inr hg₂.eLpNorm_ne_top) hN (Or.inr (by rw [mul_zero]; exact ENNReal.zero_ne_top))
    have h₂ := ENNReal.Tendsto.const_mul (a := A * eLpNorm f 2 volume) hG₂
      (Or.inr (ENNReal.mul_ne_top hA hf₂.eLpNorm_ne_top))
    have he := h₁.add h₂
    simp only [mul_zero, zero_mul, add_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => bot_le) hsmall
  have hconv : Tendsto (fun n => ∫ x, W (Fₙ n) (Gₙ n) x ∂μ) atTop
      (𝓝 (∫ x, W f g x ∂μ)) := tendsto_iff_enorm_sub_tendsto_zero.mpr hzero
  let P (x : L² × Hᵣ a w) := Γ x.1 x.2 (jH b z h)
  have hP : Continuous P :=
    ((Γ.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_const
  have htend := (hP.tendsto (hf₂.toLp f, G)).comp (hF.prodMk_nhds hG)
  have he := tendsto_nhds_unique (htend.congr hc) hconv
  change Tendsto _ _ (𝓝 (P (hf₂.toLp f, G)))
  rw [he]
  exact hlim

end KineticTheory.Boltzmann.AMUXY.ARMA
