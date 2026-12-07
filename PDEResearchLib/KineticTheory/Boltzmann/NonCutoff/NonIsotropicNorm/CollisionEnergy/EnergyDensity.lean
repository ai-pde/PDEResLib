import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CompactSupportEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.EnergyVelocityCutoff

/-!
# Density for the non-isotropic energy
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal Topology SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open NonCutoff

variable {d : ℕ}

/-- Real velocity space of dimension `d`. -/
local notation "V" => Vel d
/-- Local notation for `((V × V) × sphere (0 : V) 1)`. -/
local notation "Z" => ((V × V) × sphere (0 : V) 1)
/-- The standard Maxwellian in dimension `d`. -/
local notation "M" => stdMaxwellian d

/-- The two weighted increments whose squared Euclidean norm gives the collision energy density.
-/
private def collisionEnergyVector (g : V → ℝ) (x : Z) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (Real.sqrt (M x.1.2) * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1),
    g x.1.2 * (Real.sqrt (M (postVel x.1.1 x.1.2 x.2)) - Real.sqrt (M x.1.1)))

/-- If `g` is measurable, then `collisionEnergyVector g` is measurable. -/
private theorem measurable_collisionEnergyVector {g : V → ℝ} (hg : Measurable g) :
    Measurable (collisionEnergyVector g) := by
  apply (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable.comp
  simp only [stdMaxwellian_def]
  fun_prop

/-- If `g` is measurable, then the $L^2$ seminorm of `collisionEnergyVector g` for
`K.collisionMeasure` equals `(nonIsotropicEnergy K g) ^ (1 / 2 : ℝ)`. -/
private theorem eLpNorm_collisionEnergyVector_eq (K : CollisionKernel d) {g : V → ℝ}
    (hg : Measurable g) :
    eLpNorm (collisionEnergyVector g) 2 K.collisionMeasure =
      (nonIsotropicEnergy K g) ^ (1 / 2 : ℝ) := by
  have h (x : Z) : ‖collisionEnergyVector g x‖ₑ ^ 2 =
      ENNReal.ofReal (M x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) +
      ENNReal.ofReal (g x.1.2 ^ 2 *
        (Real.sqrt (M (postVel x.1.1 x.1.2 x.2)) - Real.sqrt (M x.1.1)) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [collisionEnergyVector, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (stdMaxwellian_pos _).le]
    exact ENNReal.ofReal_add (mul_nonneg (stdMaxwellian_pos _).le (sq_nonneg _)) (by positivity)
  have hM : Measurable (fun x : Z =>
      ENNReal.ofReal (M x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)) := by
    simp only [stdMaxwellian_def]
    fun_prop
  have hE : eLpNorm (collisionEnergyVector g) 2 K.collisionMeasure ^ 2 =
      nonIsotropicEnergy K g := by
    rw [eLpNorm_two_sq]
    simp_rw [h]
    rw [lintegral_add_left hM]
    rfl
  rw [← hE, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The square root of the non-isotropic energy satisfies Minkowski's inequality. -/
theorem nonIsotropicEnergy_rpow_half_add_le (K : CollisionKernel d)
    {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (nonIsotropicEnergy K (f + g)) ^ (1 / 2 : ℝ) ≤
      (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ) + (nonIsotropicEnergy K g) ^ (1 / 2 : ℝ) := by
  rw [← eLpNorm_collisionEnergyVector_eq K (hf.add hg), ← eLpNorm_collisionEnergyVector_eq K hf,
    ← eLpNorm_collisionEnergyVector_eq K hg]
  have h : collisionEnergyVector (f + g) = collisionEnergyVector f + collisionEnergyVector g := by
    funext x
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [collisionEnergyVector] <;> ring
  rw [h]
  exact eLpNorm_add_le (measurable_collisionEnergyVector hf).aestronglyMeasurable
    (measurable_collisionEnergyVector hg).aestronglyMeasurable (by norm_num)

/-- The square root of the non-isotropic energy is unchanged by negation. -/
theorem nonIsotropicEnergy_rpow_half_neg (K : CollisionKernel d)
    {g : V → ℝ} (hg : Measurable g) :
    (nonIsotropicEnergy K (-g)) ^ (1 / 2 : ℝ) = (nonIsotropicEnergy K g) ^ (1 / 2 : ℝ) := by
  rw [← eLpNorm_collisionEnergyVector_eq K hg.neg, ← eLpNorm_collisionEnergyVector_eq K hg]
  have h : collisionEnergyVector (-g) = -collisionEnergyVector g := by
    funext x
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [collisionEnergyVector]
    ring
  rw [h, eLpNorm_neg]

/-- Schwartz functions are dense in the finite non-isotropic energy.
For inputs in ordinary L² the approximants can converge there as well. -/
theorem exists_schwartz_approx_nonIsotropicEnergy
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hb : Measurable K.ang) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {g : Vel 3 → ℝ} (hg : Measurable g) (hE : nonIsotropicEnergy K g ≠ ⊤) :
    ∃ F : ℕ → 𝓢(Vel 3, ℝ),
      (∀ n, nonIsotropicEnergy K (F n) ≠ ⊤) ∧
      Tendsto (fun n => (nonIsotropicEnergy K (fun v => F n v - g v)) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) ∧
      (MemLp g 2 volume →
        Tendsto (fun n => eLpNorm (fun v => F n v - g v) 2 volume) atTop (𝓝 0)) := by
  classical
  let J (f : Vel 3 → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
  have hJfin (f : Vel 3 → ℝ) : J f ≠ ⊤ ↔ nonIsotropicEnergy K f ≠ ⊤ := by
    constructor
    · intro h ht
      exact h (by unfold J; rw [ht, ENNReal.top_rpow_of_pos (by norm_num)])
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
  obtain ⟨C, hC, a, ha, haπ, b, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨M₀, hM₀, hweight⟩ :=
    exists_lintegral_weighted_sq_le_nonIsotropicEnergy hb (by decide) hs.le ha haπ hc hlo hkin
  have hW := ne_top_of_le_ne_top (ENNReal.mul_ne_top hM₀ hE) (hweight g hg)
  obtain ⟨f, hf, hfsupp, hcut, hcut₂⟩ :=
    hC.exists_compactlySupported_approx_nonIsotropicEnergy (by decide) hs'
      (by linarith : -(3 : ℝ) < γ + 2 * s) hk hkin hg hE hW
  have hcutJ : Tendsto (fun n => J (g - f n)) atTop (𝓝 0) := by
    have hh := hcut.ennrpow_const (1 / 2)
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hh
    exact hh
  have hcutL (δ : ℝ≥0∞) (hδ : 0 < δ) : ∀ᶠ n in atTop,
      MemLp g 2 volume → eLpNorm (g - f n) 2 volume ≤ δ := by
    by_cases hmem : MemLp g 2 volume
    · exact ((ENNReal.tendsto_nhds_zero.mp (hcut₂ hmem)) δ hδ).mono
        fun n hn _ => hn
    · exact Eventually.of_forall fun n h => (hmem h).elim
  have hApprox (δ : ℝ≥0∞) (hδ : 0 < δ) (hδt : δ ≠ ⊤) :
      ∃ U : 𝓢(Vel 3, ℝ), nonIsotropicEnergy K U ≠ ⊤ ∧
        J ((U : Vel 3 → ℝ) - g) ≤ δ ∧
        (MemLp g 2 volume → eLpNorm ((U : Vel 3 → ℝ) - g) 2 volume ≤ δ) := by
    have hhalf : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
    obtain ⟨n, h₁, h₂⟩ :=
      (((ENNReal.tendsto_nhds_zero.mp hcutJ) (δ / 2) hhalf).and (hcutL _ hhalf)).exists
    have h₁f : J (g - f n) ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.div_ne_top hδt (by norm_num)) h₁
    have hfn : nonIsotropicEnergy K (f n) ≠ ⊤ := by
      apply (hJfin _).mp
      have he : f n = g + -(g - f n) := by
        funext v
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
        ring
      rw [he]
      refine ne_top_of_le_ne_top ?_ (nonIsotropicEnergy_rpow_half_add_le K hg (hg.sub (hf n)).neg)
      change J g + J (-(g - f n)) ≠ ⊤
      unfold J
      rw [nonIsotropicEnergy_rpow_half_neg K (hg.sub (hf n))]
      exact ENNReal.add_ne_top.mpr ⟨(hJfin g).mpr hE, h₁f⟩
    obtain ⟨U, hU, hU₂⟩ := exists_schwartz_approx_nonIsotropicEnergy_of_support
      K hs hs' hγ hb₀ (R := (n : ℝ) + 1) (by positivity)
      hfwd hk hb hkin hmass hasymp (hf n)
      (fun v hv => hfsupp n v hv.le) hfn
    have hU' : Tendsto (fun m => J ((U m : Vel 3 → ℝ) - f n)) atTop (𝓝 0) := by
      have hh := hU.ennrpow_const (1 / 2)
      rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hh
      exact hh
    obtain ⟨m, h₃, h₄⟩ := (((ENNReal.tendsto_nhds_zero.mp hU') (δ / 2) hhalf).and
      ((ENNReal.tendsto_nhds_zero.mp hU₂) (δ / 2) hhalf)).exists
    have hu : Measurable (U m : Vel 3 → ℝ) := (U m).continuous.measurable
    have he : (U m : Vel 3 → ℝ) - g = ((U m : Vel 3 → ℝ) - f n) + -(g - f n) := by
      funext v
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    have hUbound : J ((U m : Vel 3 → ℝ) - g) ≤ δ := by
      rw [he]
      refine (nonIsotropicEnergy_rpow_half_add_le K (hu.sub (hf n)) (hg.sub (hf n)).neg).trans ?_
      rw [nonIsotropicEnergy_rpow_half_neg K (hg.sub (hf n)), ← ENNReal.add_halves δ]
      exact add_le_add h₃ h₁
    have hUf : nonIsotropicEnergy K (U m) ≠ ⊤ := by
      apply (hJfin _).mp
      have he : (U m : Vel 3 → ℝ) = ((U m : Vel 3 → ℝ) - g) + g := by
        funext v
        simp
      rw [he]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
        ⟨ne_top_of_le_ne_top hδt hUbound, (hJfin g).mpr hE⟩)
        (nonIsotropicEnergy_rpow_half_add_le K (hu.sub hg) hg)
    refine ⟨U m, hUf, hUbound, fun hmem => ?_⟩
    rw [he]
    refine (eLpNorm_add_le (hu.sub (hf n)).aestronglyMeasurable
      (hg.sub (hf n)).neg.aestronglyMeasurable (by norm_num)).trans ?_
    rw [eLpNorm_neg, ← ENNReal.add_halves δ]
    exact add_le_add h₄ (h₂ hmem)
  let δ (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hδ (n : ℕ) : 0 < δ n := ENNReal.ofReal_pos.mpr (by positivity)
  have hδt (n : ℕ) : δ n ≠ ⊤ := ENNReal.ofReal_ne_top
  choose F hF h₁ h₂ using fun n => hApprox (δ n) (hδ n) (hδt n)
  have hlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨F, hF, ?_, fun hmem => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) h₁
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      (fun n => h₂ n hmem)

/-- Strong convergence in the non-isotropic energy implies convergence
of the square roots of the energies. -/
theorem tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub
    (K : CollisionKernel d) {ι : Type*} {l : Filter ι} {F : ι → V → ℝ} {g : V → ℝ}
    (hF : ∀ i, Measurable (F i)) (hg : Measurable g)
    (hfin : ∀ i, nonIsotropicEnergy K (F i) ≠ ⊤) (hE : nonIsotropicEnergy K g ≠ ⊤)
    (hlim : Tendsto (fun n => (nonIsotropicEnergy K (F n - g)) ^ (1 / 2 : ℝ)) l (𝓝 0)) :
    Tendsto (fun n => (nonIsotropicEnergy K (F n)) ^ (1 / 2 : ℝ)) l
      (𝓝 ((nonIsotropicEnergy K g) ^ (1 / 2 : ℝ))) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hm (f : V → ℝ) (hf : Measurable f) (h : nonIsotropicEnergy K f ≠ ⊤) :
      MemLp (collisionEnergyVector f) 2 K.collisionMeasure :=
    ⟨(measurable_collisionEnergyVector hf).aestronglyMeasurable,
      (eLpNorm_collisionEnergyVector_eq K hf).symm ▸
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h)⟩
  have he (i : ι) : collisionEnergyVector (F i - g) =
      collisionEnergyVector (F i) - collisionEnergyVector g := by
    funext x
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [collisionEnergyVector] <;> ring
  have hlim' : Tendsto (fun n => eLpNorm
      (collisionEnergyVector (F n) - collisionEnergyVector g) 2 K.collisionMeasure) l (𝓝 0) := by
    simp_rw [← he, fun n => eLpNorm_collisionEnergyVector_eq K ((hF n).sub hg)]
    exact hlim
  have h := tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (hm _ (hF n) (hfin n)).1) (hm _ hg hE) hlim'
  simpa only [fun i => eLpNorm_collisionEnergyVector_eq K (hF i),
    eLpNorm_collisionEnergyVector_eq K hg] using h

end KineticTheory.Boltzmann
