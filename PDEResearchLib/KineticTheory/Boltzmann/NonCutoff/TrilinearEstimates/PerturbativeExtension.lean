import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.PerturbativeTrilinear
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.EnergyDensity

/-!
# Energy-space extension of the perturbative pairing
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- The square root of the nonisotropic collision energy. -/
private def energySize (K : CollisionKernel 3) (f : V → ℝ) : ℝ≥0∞ :=
  (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)

/-- The velocity $L^2$ seminorm after multiplication by the bracket weight of exponent $β/2$. -/
private def weightedSize (β : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun v => bracket v ^ (β / 2) * f v) 2 volume

/-- The collision energy seminorm, augmented by the unweighted $L^2$ seminorm when requested. -/
private def inputSize (K : CollisionKernel 3) (unweighted : Bool) (f : V → ℝ) : ℝ≥0∞ :=
  energySize K f + if unweighted then eLpNorm f 2 volume else 0

/-- `energySize K f` is finite if and only if `nonIsotropicEnergy K f` is finite. -/
private theorem energySize_ne_top_iff (K : CollisionKernel 3) (f : V → ℝ) :
    energySize K f ≠ ⊤ ↔ nonIsotropicEnergy K f ≠ ⊤ := by
  constructor
  · intro h ht
    exact h (by unfold energySize; rw [ht, ENNReal.top_rpow_of_pos (by norm_num)])
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)

/-- Assume `f` is measurable, `g` is measurable, and `r` is measurable. Then `energySize K (f -
g)` is bounded above by `energySize K (f - r) + energySize K (g - r)`. -/
private theorem energySize_sub_le (K : CollisionKernel 3) {f g r : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hr : Measurable r) :
    energySize K (f - g) ≤ energySize K (f - r) + energySize K (g - r) := by
  have he : f - g = (f - r) + -(g - r) := by
    funext v
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [he]
  refine (nonIsotropicEnergy_rpow_half_add_le K (hf.sub hr) (hg.sub hr).neg).trans_eq ?_
  unfold energySize
  rw [nonIsotropicEnergy_rpow_half_neg K (hg.sub hr)]

/-- Assume `f` is measurable, `g` is measurable, and `r` is measurable. Then `inputSize K
unweighted (f - g)` is bounded above by `inputSize K unweighted (f - r) + inputSize K unweighted
(g - r)`. -/
private theorem inputSize_sub_le (K : CollisionKernel 3) (unweighted : Bool)
    {f g r : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hr : Measurable r) :
    inputSize K unweighted (f - g) ≤
      inputSize K unweighted (f - r) + inputSize K unweighted (g - r) := by
  unfold inputSize
  cases unweighted
  · simpa only [Bool.false_eq_true, if_false, add_zero] using energySize_sub_le K hf hg hr
  · simp only [if_true]
    rw [add_add_add_comm]
    refine add_le_add (energySize_sub_le K hf hg hr) ?_
    have he : f - g = (f - r) + -(g - r) := by
      funext v
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [he]
    exact (eLpNorm_add_le (hf.sub hr).aestronglyMeasurable
      (hg.sub hr).neg.aestronglyMeasurable (by norm_num)).trans_eq (by rw [eLpNorm_neg])

/-- Assume `fun n => energySize K ((F n : V → ℝ) - f)` converges to `0` along `l` and `unweighted
= true → Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f) 2 volume) l (𝓝 0)`. Then `fun n =>
inputSize K unweighted ((F n : V → ℝ) - f)` converges to `0` along `l`. -/
private theorem inputSize_tendsto_sub_zero
    (K : CollisionKernel 3) {ι : Type*} {l : Filter ι} {f : V → ℝ}
    {F : ι → 𝓢(V, ℝ)} (unweighted : Bool)
    (hJ : Tendsto (fun n => energySize K ((F n : V → ℝ) - f)) l (𝓝 0))
    (hL : unweighted = true →
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f) 2 volume) l (𝓝 0)) :
    Tendsto (fun n => inputSize K unweighted ((F n : V → ℝ) - f)) l (𝓝 0) := by
  cases unweighted
  · simpa only [inputSize, Bool.false_eq_true, if_false, add_zero] using hJ
  · simpa only [inputSize, if_true, add_zero] using hJ.add (hL rfl)

/-- Approximation in the input seminorm implies convergence of the input sizes. -/
private theorem inputSize_tendsto
    (K : CollisionKernel 3) {ι : Type*} {l : Filter ι} {f : V → ℝ}
    {F : ι → 𝓢(V, ℝ)} (hf : Measurable f) (hE : nonIsotropicEnergy K f ≠ ⊤)
    (hF : ∀ n, nonIsotropicEnergy K (F n) ≠ ⊤) (unweighted : Bool)
    (hJ : Tendsto (fun n => energySize K ((F n : V → ℝ) - f)) l (𝓝 0))
    (hm : unweighted = true → MemLp f 2 volume)
    (hL : unweighted = true →
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f) 2 volume) l (𝓝 0)) :
    Tendsto (fun n => inputSize K unweighted (F n)) l (𝓝 (inputSize K unweighted f)) := by
  have hu := tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
    (fun n => (F n).continuous.measurable) hf hF hE hJ
  cases unweighted
  · simpa only [inputSize, Bool.false_eq_true, if_false, add_zero, energySize] using hu
  · letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hl := tendsto_eLpNorm_of_tendsto_eLpNorm_sub
      (fun n => (F n).continuous.aestronglyMeasurable)
      (hm rfl) (hL rfl)
    exact hu.add hl

/-- Assume `∀ f : V → ℝ, Measurable f → (∫⁻ v : V, ENNReal.ofReal (bracket v ^ β * f v ^ 2)) ≤ A *
nonIsotropicEnergy K f` and `f` is measurable. Then `weightedSize β f` is bounded above by `A ^ (1
/ 2 : ℝ) * energySize K f`. -/
private theorem weightedSize_le_energySize (K : CollisionKernel 3) {β : ℝ}
    {A : ℝ≥0∞}
    (h : ∀ f : V → ℝ, Measurable f →
      (∫⁻ v : V, ENNReal.ofReal (bracket v ^ β * f v ^ 2)) ≤ A * nonIsotropicEnergy K f)
    (f : V → ℝ) (hf : Measurable f) :
    weightedSize β f ≤ A ^ (1 / 2 : ℝ) * energySize K f := by
  unfold weightedSize energySize
  rw [eLpNorm_two_bracket_mul_eq, two_mul, add_halves,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (h f hf) (by norm_num)

/-- The weighted velocity seminorms converge along an approximation converging in the indicated
weighted norm. -/
private theorem tendsto_weightedSize
    (K : CollisionKernel 3) {β : ℝ} {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (h : ∀ f : V → ℝ, Measurable f →
      (∫⁻ v : V, ENNReal.ofReal (bracket v ^ β * f v ^ 2)) ≤ A * nonIsotropicEnergy K f)
    {ι : Type*} {l : Filter ι} {f : V → ℝ}
    {F : ι → 𝓢(V, ℝ)} (hf : Measurable f) (hE : nonIsotropicEnergy K f ≠ ⊤)
    (hF : ∀ n, nonIsotropicEnergy K (F n) ≠ ⊤)
    (hJ : Tendsto (fun n => energySize K ((F n : V → ℝ) - f)) l (𝓝 0)) :
    Tendsto (fun n => weightedSize β (F n)) l (𝓝 (weightedSize β f)) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let W (f : V → ℝ) (v : V) := bracket v ^ (β / 2) * f v
  have hAr : A ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA
  have hm (f : V → ℝ) (hf : Measurable f) (hE : nonIsotropicEnergy K f ≠ ⊤) :
      MemLp (W f) 2 volume := by
    refine ⟨((continuous_bracket_rpow _).measurable.mul hf).aestronglyMeasurable, ?_⟩
    exact (weightedSize_le_energySize K h f hf).trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top hAr ((energySize_ne_top_iff K f).2 hE)))
  have hzero := ENNReal.Tendsto.const_mul hJ (a := A ^ (1 / 2 : ℝ)) (Or.inr hAr)
  rw [mul_zero] at hzero
  have hdiff : Tendsto (fun n => eLpNorm (W (F n) - W f) 2 volume) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ => bot_le) (fun n => ?_)
    have he : W (F n) - W f = W ((F n : V → ℝ) - f) := by
      funext v
      simp only [W, Pi.sub_apply, mul_sub]
    rw [he]
    exact weightedSize_le_energySize K h _ ((F n).continuous.measurable.sub hf)
  exact tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (hm _ (F n).continuous.measurable (hF n)).1) (hm _ hf hE) hdiff

/-- The angularly truncated symmetric perturbation pairings converge to `p` as the cutoff tends to
zero from above. -/
private def IsAngularPairingLimit (K : CollisionKernel 3)
    (f g u : 𝓢(V, ℝ)) (p : ℝ) : Prop :=
  Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f g u)
    (𝓝[>] (0 : ℝ)) (𝓝 p)

/-- Approximation by Schwartz functions in the collision energy seminorm, with the additional
unweighted control specified by the flag. -/
private structure Approximation (K : CollisionKernel 3) {ι : Type*}
    (l : Filter ι) (unweighted : Bool) (f : V → ℝ) (F : ι → 𝓢(V, ℝ)) : Prop where
  /-- For every `i`, `nonIsotropicEnergy K (F i)` is finite. -/
  finite_energy : ∀ i, nonIsotropicEnergy K (F i) ≠ ⊤
  /-- `fun i => inputSize K unweighted ((F i : V → ℝ) - f)` converges to `0` along `l`. -/
  error_tendsto : Tendsto (fun i => inputSize K unweighted ((F i : V → ℝ) - f)) l (𝓝 0)
  /-- The map `fun i => inputSize K unweighted (F i)` converges to `inputSize K unweighted f`
  along `l`. -/
  size_tendsto : Tendsto (fun i => inputSize K unweighted (F i)) l (𝓝 (inputSize K unweighted f))

/-- Reindexing a Schwartz approximation along a map tending to its filter preserves approximation.
-/
private theorem Approximation.comp {ι κ : Type*} {l : Filter ι} {m : Filter κ}
    {K : CollisionKernel 3} {flag : Bool} {f : V → ℝ} {F : ι → 𝓢(V, ℝ)}
    (h : Approximation K l flag f F) {j : κ → ι} (hj : Tendsto j m l) :
    Approximation K m flag f (F ∘ j) :=
  ⟨fun n => h.finite_energy (j n), h.error_tendsto.comp hj, h.size_tendsto.comp hj⟩

/-- Assume `f` is measurable, `Approximation K l flag f F`, and `Approximation K l flag f G`. Then
`fun i => inputSize K flag (((F i - G i : 𝓢(V, ℝ)) : V → ℝ))` converges to `0` along `l`. -/
private theorem tendsto_inputSize_sub_zero_of_approximation
    {K : CollisionKernel 3} {ι : Type*} {l : Filter ι} {flag : Bool} {f : V → ℝ}
    {F G : ι → 𝓢(V, ℝ)} (hf : Measurable f)
    (hF : Approximation K l flag f F) (hG : Approximation K l flag f G) :
    Tendsto (fun i => inputSize K flag (((F i - G i : 𝓢(V, ℝ)) : V → ℝ))) l (𝓝 0) := by
  have h := hF.error_tendsto.add hG.error_tendsto
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun i => inputSize_sub_le K flag (F i).continuous.measurable (G i).continuous.measurable hf)

/-- If `nonIsotropicEnergy K f ≠ ⊤` and `nonIsotropicEnergy K g ≠ ⊤`, then `nonIsotropicEnergy K
((f - g : 𝓢(V, ℝ)) : V → ℝ)` is finite. -/
private theorem finite_energy_sub (K : CollisionKernel 3) {f g : 𝓢(V, ℝ)}
    (hf : nonIsotropicEnergy K f ≠ ⊤) (hg : nonIsotropicEnergy K g ≠ ⊤) :
    nonIsotropicEnergy K ((f - g : 𝓢(V, ℝ)) : V → ℝ) ≠ ⊤ := by
  apply (energySize_ne_top_iff K _).mp
  have h := inputSize_sub_le K false f.continuous.measurable g.continuous.measurable
    (measurable_const (a := 0) : Measurable (0 : V → ℝ))
  change inputSize K false ((f : V → ℝ) - g) ≤
    inputSize K false ((f : V → ℝ) - 0) + inputSize K false ((g : V → ℝ) - 0) at h
  simp only [inputSize, Bool.false_eq_true, if_false, add_zero, sub_zero] at h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨(energySize_ne_top_iff K _).2 hf, (energySize_ne_top_iff K _).2 hg⟩) h

/-- The difference between the two approximating collision pairings tends to zero under the mixed
continuity and convergence estimates. -/
private theorem pairing_sub_tendsto_zero
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hγ : -3 < γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (flag : Bool) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hP : ∀ f g u : 𝓢(V, ℝ), nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K u ≠ ⊤ → ∃ p, IsAngularPairingLimit K f g u p ∧
        ‖p‖ₑ ≤ D * inputSize K flag f * inputSize K (!flag) g * inputSize K false u)
    {ι : Type*} {l : Filter ι} {f g u : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u)
    (hf₀ : inputSize K flag f ≠ ⊤) (hg₀ : inputSize K (!flag) g ≠ ⊤)
    (hu₀ : inputSize K false u ≠ ⊤)
    {F G U F' G' U' : ι → 𝓢(V, ℝ)}
    (hF : Approximation K l flag f F) (hG : Approximation K l (!flag) g G)
    (hU : Approximation K l false u U)
    (hF' : Approximation K l flag f F') (hG' : Approximation K l (!flag) g G')
    (hU' : Approximation K l false u U')
    {p p' : ι → ℝ}
    (hp : ∀ i, IsAngularPairingLimit K (F i) (G i) (U i) (p i))
    (hp' : ∀ i, IsAngularPairingLimit K (F' i) (G' i) (U' i) (p' i)) :
    Tendsto (fun i => ‖p i - p' i‖ₑ) l (𝓝 0) := by
  have hδF := tendsto_inputSize_sub_zero_of_approximation hf hF hF'
  have hδG := tendsto_inputSize_sub_zero_of_approximation hg hG hG'
  have hδU := tendsto_inputSize_sub_zero_of_approximation hu hU hU'
  have h₁ := ENNReal.Tendsto.mul
    (ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hδF (a := D) (Or.inr hD))
      (Or.inr hg₀) hG.size_tendsto (Or.inr (by simp)))
    (Or.inr hu₀) hU.size_tendsto (Or.inr (by simp))
  have h₂ := ENNReal.Tendsto.mul
    (ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hF'.size_tendsto (a := D) (Or.inr hD))
      (Or.inr ENNReal.zero_ne_top) hδG (Or.inr (ENNReal.mul_ne_top hD hf₀)))
    (Or.inr hu₀) hU.size_tendsto (Or.inr (by simp))
  have h₃ := ENNReal.Tendsto.mul
    (ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hF'.size_tendsto (a := D) (Or.inr hD))
      (Or.inr hg₀) hG'.size_tendsto (Or.inr (ENNReal.mul_ne_top hD hf₀)))
    (Or.inr ENNReal.zero_ne_top) hδU (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD hf₀) hg₀))
  simp only [mul_zero, zero_mul] at h₁ h₂ h₃
  have hsum := (h₁.add h₂).add h₃
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro i
  obtain ⟨a, ha, hAbnd⟩ := hP (F i - F' i) (G i) (U i)
    (finite_energy_sub K (hF.finite_energy i) (hF'.finite_energy i))
    (hG.finite_energy i) (hU.finite_energy i)
  obtain ⟨b, hb, hBbnd⟩ := hP (F' i) (G i - G' i) (U i) (hF'.finite_energy i)
    (finite_energy_sub K (hG.finite_energy i) (hG'.finite_energy i)) (hU.finite_energy i)
  obtain ⟨c, hc, hCbnd⟩ := hP (F' i) (G' i) (U i - U' i)
    (hF'.finite_energy i) (hG'.finite_energy i)
    (finite_energy_sub K (hU.finite_energy i) (hU'.finite_energy i))
  have he := angularPerturbationPairing_sub_eq_sum h hγ hk hkin (hp i) (hp' i) ha hb hc
  dsimp only
  rw [he]
  exact (enorm_add_le _ _).trans (add_le_add
    ((enorm_add_le _ _).trans (add_le_add hAbnd hBbnd)) hCbnd)

/-- The product of an unweighted and a weighted velocity seminorm. The flag selects which input
carries the weight. -/
private def oneSidedTerm (β : ℝ) (left : Bool) (f g : V → ℝ) : ℝ≥0∞ :=
  if left then eLpNorm f 2 volume * weightedSize β g
  else weightedSize β f * eLpNorm g 2 volume

/-- If `f` is measurable and `weightedSize β f = 0`, then the $L^2$ seminorm of `f` for `volume`
vanishes. -/
private theorem eLpNorm_eq_zero_of_weightedSize_eq_zero {β : ℝ} {f : V → ℝ}
    (hf : Measurable f) (h : weightedSize β f = 0) : eLpNorm f 2 volume = 0 := by
  have hm := (continuous_bracket_rpow (β / 2)).measurable.mul hf
  have hz := (eLpNorm_eq_zero_iff hm.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp h
  refine (eLpNorm_eq_zero_iff hf.aestronglyMeasurable (by norm_num)).mpr ?_
  filter_upwards [hz] with v hv
  exact (mul_eq_zero.mp hv).resolve_left (bracket_rpow_pos _ _).ne'

/-- One of the two orientations of the one-sided term realizes the smaller of the two mixed
weighted products. -/
private theorem exists_oneSidedTerm_eq_min (β : ℝ) {f g : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hm : MemLp f 2 volume ∨ MemLp g 2 volume) :
    ∃ left : Bool, (left = true → MemLp f 2 volume) ∧ (left = false → MemLp g 2 volume) ∧
      oneSidedTerm β left f g =
        min (eLpNorm f 2 volume * weightedSize β g) (weightedSize β f * eLpNorm g 2 volume) := by
  by_cases hF : MemLp f 2 volume
  · by_cases hG : MemLp g 2 volume
    · rcases le_total (eLpNorm f 2 volume * weightedSize β g)
          (weightedSize β f * eLpNorm g 2 volume) with h | h
      · exact ⟨true, fun _ => hF, (by intro h; cases h), by rw [min_eq_left h]; rfl⟩
      · exact ⟨false, (by intro h; cases h), fun _ => hG, by rw [min_eq_right h]; rfl⟩
    · have ht : eLpNorm g 2 volume = ⊤ := by
        by_contra! hv
        exact hG ⟨hg.aestronglyMeasurable, hv.lt_top⟩
      refine ⟨true, fun _ => hF, (by intro h; cases h), ?_⟩
      unfold oneSidedTerm
      simp only [if_true]
      by_cases h : weightedSize β f = 0
      · rw [eLpNorm_eq_zero_of_weightedSize_eq_zero hf h, zero_mul, h, zero_mul, min_self]
      · rw [ht, ENNReal.mul_top h, min_eq_left le_top]
  · have hG := hm.resolve_left hF
    have ht : eLpNorm f 2 volume = ⊤ := by
      by_contra! hv
      exact hF ⟨hf.aestronglyMeasurable, hv.lt_top⟩
    refine ⟨false, (by intro h; cases h), fun _ => hG, ?_⟩
    unfold oneSidedTerm
    simp only [Bool.false_eq_true, if_false]
    by_cases h : weightedSize β g = 0
    · rw [eLpNorm_eq_zero_of_weightedSize_eq_zero hg h, mul_zero, h, mul_zero, min_self]
    · rw [ht, ENNReal.top_mul h, min_eq_right le_top]

/-- A finite-energy Schwartz sequence approximating a measurable velocity
function. When the target has finite ordinary L² norm, the same
sequence also approximates in ordinary L². -/
structure IsSchwartzEnergyApproximation (K : CollisionKernel 3) (f : V → ℝ)
    (F : ℕ → 𝓢(V, ℝ)) : Prop where
  /-- For every `n`, `nonIsotropicEnergy K (F n)` is finite. -/
  finite_energy : ∀ n, nonIsotropicEnergy K (F n) ≠ ⊤
  /-- `fun n => (nonIsotropicEnergy K ((F n : V → ℝ) - f)) ^ (1 / 2 : ℝ)` converges to `0` at
  infinity. -/
  energy_tendsto : Tendsto (fun n => (nonIsotropicEnergy K ((F n : V → ℝ) - f)) ^ (1 / 2 : ℝ))
    atTop (𝓝 0)
  /-- If `f` belongs to $L^2$ with respect to `volume`, then `fun n => eLpNorm ((F n : V → ℝ) - f)
  2 volume` converges to `0` at infinity. -/
  lp_tendsto : MemLp f 2 volume →
    Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f) 2 volume) atTop (𝓝 0)

/-- A Schwartz energy approximation also gives an approximation for the input size under the
stated unweighted integrability condition. -/
private theorem IsSchwartzEnergyApproximation.approximation
    {K : CollisionKernel 3} {f : V → ℝ} {F : ℕ → 𝓢(V, ℝ)}
    (h : IsSchwartzEnergyApproximation K f F) (hf : Measurable f)
    (hE : nonIsotropicEnergy K f ≠ ⊤) (flag : Bool) (hm : flag = true → MemLp f 2 volume) :
    Approximation K atTop flag f F :=
  ⟨h.finite_energy,
    inputSize_tendsto_sub_zero K flag h.energy_tendsto (fun h' => h.lp_tendsto (hm h')),
    inputSize_tendsto K hf hE h.finite_energy flag h.energy_tendsto hm
      (fun h' => h.lp_tendsto (hm h'))⟩

/-- If `nonIsotropicEnergy K f ≠ ⊤` and `flag = true → MemLp f 2 volume`, then `inputSize K flag
f` is finite. -/
private theorem inputSize_ne_top (K : CollisionKernel 3) {f : V → ℝ}
    (hE : nonIsotropicEnergy K f ≠ ⊤) (flag : Bool) (hm : flag = true → MemLp f 2 volume) :
    inputSize K flag f ≠ ⊤ := by
  have hJ := (energySize_ne_top_iff K f).2 hE
  cases flag
  · simpa only [inputSize, Bool.false_eq_true, if_false, add_zero] using hJ
  · exact ENNReal.add_ne_top.mpr ⟨hJ, (hm rfl).2.ne⟩

/-- The angularly truncated pairings admit a limit controlled by the energy and weighted velocity
seminorms of the inputs. -/
private theorem exists_angularPairingLimit_with_norm_bound
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g u : 𝓢(V, ℝ),
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K u ≠ ⊤ → ∃ p, IsAngularPairingLimit K f g u p ∧ ∀ left : Bool,
        ‖p‖ₑ ≤ D * (weightedSize β f * energySize K g + weightedSize β g * energySize K f +
          oneSidedTerm β left f g) * energySize K u := by
  intro β
  obtain ⟨D, hD, h⟩ := exists_tendsto_symmetricPerturbationPairing_and_enorm_le_weighted
    K hs hs' hγ hβ hb₀ hfwd hb hmass hk hkin hasymp
  obtain ⟨C, hC, a, ha, haπ, b, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨A, hA, hL⟩ :=
    exists_lintegral_weighted_sq_le_nonIsotropicEnergy hb (by decide) hs.le ha haπ hc hlo hkin
  refine ⟨D, hD, fun f g u hf hg hu => ?_⟩
  let L (p : ℝ) (f : V → ℝ) := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ p * f v ^ 2)
  have hβt (v : 𝓢(V, ℝ)) (hv : nonIsotropicEnergy K v ≠ ⊤) : L β v ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hv) (hL v v.continuous.measurable)
  have h₀t (v : 𝓢(V, ℝ)) : L 0 v ≠ ⊤ := by
    unfold L
    simp only [Real.rpow_zero, one_mul]
    have hI := (v.memLp 2 volume).integrable_norm_pow two_ne_zero
    apply ne_top_of_le_ne_top (hasFiniteIntegral_iff_enorm.mp hI.hasFiniteIntegral).ne
    refine (lintegral_congr fun w => ?_).le
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have hsum : L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
      min (L 0 f * L β g) (L β f * L 0 g) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (hβt f hf) hg, ENNReal.mul_ne_top (hβt g hg) hf⟩,
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (h₀t f) (hβt g hg)) (min_le_left _ _)⟩
  obtain ⟨p, hp, hbound⟩ := h f g u hsum hu
  refine ⟨p, hp, fun left => hbound.trans ?_⟩
  have he : s + γ / 2 = β / 2 := by unfold β; ring
  simp only [he, weightedSize, energySize, oneSidedTerm]
  apply mul_le_mul_left
  apply mul_le_mul_right
  apply add_le_add_right
  cases left
  · exact min_le_right _ _
  · exact min_le_left _ _

set_option maxHeartbeats 1000000 in
/-- AMUXY JFA (2012), Theorem 1.2 on finite-energy inputs. The extended
pairing is the common limit of the Schwartz pairings along every
energy approximation of the three inputs. The ordinary L² norm is
needed on at least one of the first two input factors. -/
theorem exists_energyPerturbationPairing_and_enorm_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g u : V → ℝ}, Measurable f → Measurable g → Measurable u →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K u ≠ ⊤ → (MemLp f 2 volume ∨ MemLp g 2 volume) →
      ∃! p : ℝ, ‖p‖ₑ ≤ D * (N f * J g + N g * J f +
          min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume)) * J u ∧
        ∀ {F G U : ℕ → 𝓢(V, ℝ)}, IsSchwartzEnergyApproximation K f F →
          IsSchwartzEnergyApproximation K g G → IsSchwartzEnergyApproximation K u U →
          ∀ pSeq : ℕ → ℝ, (∀ n, Tendsto
            (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) (F n) (G n) (U n))
            (𝓝[>] (0 : ℝ)) (𝓝 (pSeq n))) → Tendsto pSeq atTop (𝓝 p) := by
  classical
  intro N J
  let β := γ + 2 * s
  obtain ⟨D, hD, hBound⟩ := exists_angularPairingLimit_with_norm_bound K
    hs hs' hγ hβ hb₀ hfwd hb hmass hk hkin hasymp
  obtain ⟨C, hC, a, ha, haπ, b, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨A, hA, hweight⟩ :=
    exists_lintegral_weighted_sq_le_nonIsotropicEnergy hb (by decide) hs.le ha haπ hc hlo hkin
  let R := A ^ (1 / 2 : ℝ)
  have hR : R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA
  let B := D * (R + R + R)
  have hB : B ≠ ⊤ := by unfold B; finiteness
  refine ⟨D, hD, fun {f g u} hf hg hu hfE hgE huE hmem => ?_⟩
  obtain ⟨flag, hmF, hmG, hmin⟩ := exists_oneSidedTerm_eq_min β hf hg hmem
  have hmG' (h : (!flag) = true) : MemLp g 2 volume := by
    apply hmG
    cases flag <;> simp_all
  have hP (F G U : 𝓢(V, ℝ)) (hF : nonIsotropicEnergy K F ≠ ⊤)
      (hG : nonIsotropicEnergy K G ≠ ⊤) (hU : nonIsotropicEnergy K U ≠ ⊤) :
      ∃ p, IsAngularPairingLimit K F G U p ∧
        ‖p‖ₑ ≤ B * inputSize K flag F * inputSize K (!flag) G * inputSize K false U := by
    obtain ⟨p, hp, hbnd⟩ := hBound F G U hF hG hU
    refine ⟨p, hp, (hbnd flag).trans ?_⟩
    let X := inputSize K flag F
    let Y := inputSize K (!flag) G
    have hF₀ : energySize K F ≤ X := le_self_add
    have hG₀ : energySize K G ≤ Y := le_self_add
    have hWF := (weightedSize_le_energySize K hweight F F.continuous.measurable).trans
      (mul_le_mul_right hF₀ R)
    have hWG := (weightedSize_le_energySize K hweight G G.continuous.measurable).trans
      (mul_le_mul_right hG₀ R)
    have h₁ : weightedSize β F * energySize K G ≤ R * (X * Y) := by
      rw [← mul_assoc]
      exact mul_le_mul' hWF hG₀
    have h₂ : weightedSize β G * energySize K F ≤ R * (X * Y) := by
      rw [mul_comm (weightedSize β G), mul_left_comm]
      exact mul_le_mul' hF₀ hWG
    have h₃ : oneSidedTerm β flag F G ≤ R * (X * Y) := by
      cases flag
      · have hL : eLpNorm G 2 volume ≤ Y := le_add_self
        change weightedSize β F * eLpNorm G 2 volume ≤ _
        rw [← mul_assoc]
        exact mul_le_mul' hWF hL
      · have hL : eLpNorm F 2 volume ≤ X := le_add_self
        change eLpNorm F 2 volume * weightedSize β G ≤ _
        rw [mul_left_comm]
        exact mul_le_mul' hL hWG
    have hsum := add_le_add (add_le_add h₁ h₂) h₃
    rw [← add_mul, ← add_mul] at hsum
    refine (mul_le_mul_left (mul_le_mul_right hsum D) _).trans_eq ?_
    change D * ((R + R + R) * (X * Y)) * energySize K U =
      (D * (R + R + R)) * X * Y * (energySize K U + if false then eLpNorm U 2 volume else 0)
    simp only [Bool.false_eq_true, if_false, add_zero, mul_assoc]
  have hmake (r : V → ℝ) (hr : Measurable r) (hE : nonIsotropicEnergy K r ≠ ⊤) :
      ∃ F : ℕ → 𝓢(V, ℝ), IsSchwartzEnergyApproximation K r F := by
    obtain ⟨F, h₁, h₂, h₃⟩ := exists_schwartz_approx_nonIsotropicEnergy K
      hs hs' hγ hb₀ hfwd hk hb hkin hmass hasymp hr hE
    exact ⟨F, ⟨h₁, h₂, h₃⟩⟩
  obtain ⟨F, hF⟩ := hmake f hf hfE
  obtain ⟨G, hG⟩ := hmake g hg hgE
  obtain ⟨U, hU⟩ := hmake u hu huE
  have hFA := hF.approximation hf hfE flag hmF
  have hGA := hG.approximation hg hgE (!flag) hmG'
  have hUA := hU.approximation hu huE false (by intro h; cases h)
  have hF₀ := inputSize_ne_top K hfE flag hmF
  have hG₀ := inputSize_ne_top K hgE (!flag) hmG'
  have hU₀ := inputSize_ne_top K huE false (by intro h; cases h)
  choose pSeq hpSeq hpBnd using fun n => hBound (F n) (G n) (U n)
    (hF.finite_energy n) (hG.finite_energy n) (hU.finite_energy n)
  have hfst : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hcauchy : CauchySeq pSeq := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h := pairing_sub_tendsto_zero hC hγ hk hkin flag hB hP hf hg hu hF₀ hG₀ hU₀
      (hFA.comp hfst) (hGA.comp hfst) (hUA.comp hfst)
      (hFA.comp hsnd) (hGA.comp hsnd) (hUA.comp hsnd)
      (fun n : ℕ × ℕ => hpSeq n.1) (fun n : ℕ × ℕ => hpSeq n.2)
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa only [Real.dist_eq, ← Real.norm_eq_abs, Function.comp_def, toReal_enorm,
      ENNReal.toReal_zero] using hh
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · have hJF := tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
      (fun n => (F n).continuous.measurable) hf hF.finite_energy hfE hF.energy_tendsto
    have hJG := tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
      (fun n => (G n).continuous.measurable) hg hG.finite_energy hgE hG.energy_tendsto
    have hJU := tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
      (fun n => (U n).continuous.measurable) hu hU.finite_energy huE hU.energy_tendsto
    have hWF := tendsto_weightedSize K hA hweight hf hfE hF.finite_energy hF.energy_tendsto
    have hWG := tendsto_weightedSize K hA hweight hg hgE hG.finite_energy hG.energy_tendsto
    have hjF := (energySize_ne_top_iff K f).2 hfE
    have hjG := (energySize_ne_top_iff K g).2 hgE
    have hjU := (energySize_ne_top_iff K u).2 huE
    have hwF := ne_top_of_le_ne_top (ENNReal.mul_ne_top hR hjF)
      (weightedSize_le_energySize K hweight f hf)
    have hwG := ne_top_of_le_ne_top (ENNReal.mul_ne_top hR hjG)
      (weightedSize_le_energySize K hweight g hg)
    letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hMin : Tendsto (fun n => oneSidedTerm β flag (F n) (G n)) atTop
        (𝓝 (oneSidedTerm β flag f g)) := by
      cases hflag : flag
      · have he := hmG hflag
        have hl := tendsto_eLpNorm_of_tendsto_eLpNorm_sub
          (fun n => (G n).continuous.aestronglyMeasurable)
          he (hG.lp_tendsto he)
        exact ENNReal.Tendsto.mul hWF (Or.inr he.2.ne) hl (Or.inr hwF)
      · have he := hmF hflag
        have hl := tendsto_eLpNorm_of_tendsto_eLpNorm_sub
          (fun n => (F n).continuous.aestronglyMeasurable)
          he (hF.lp_tendsto he)
        exact ENNReal.Tendsto.mul hl (Or.inr hwG) hWG (Or.inr he.2.ne)
    have hfinMin : oneSidedTerm β flag f g ≠ ⊤ := by
      cases hflag : flag
      · exact ENNReal.mul_ne_top hwF (hmG hflag).2.ne
      · exact ENNReal.mul_ne_top (hmF hflag).2.ne hwG
    have hSum := ((ENNReal.Tendsto.mul hWF (Or.inr hjG) hJG (Or.inr hwF)).add
      (ENNReal.Tendsto.mul hWG (Or.inr hjF) hJF (Or.inr hwG))).add hMin
    have hSumFin := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hwF hjG, ENNReal.mul_ne_top hwG hjF⟩, hfinMin⟩
    have hlim := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hSum (a := D) (Or.inr hD))
      (Or.inr hjU) hJU (Or.inr (ENNReal.mul_ne_top hD hSumFin))
    have hle := le_of_tendsto_of_tendsto hp.enorm hlim (Eventually.of_forall fun n => hpBnd n flag)
    have he : s + γ / 2 = β / 2 := by unfold β; ring
    simpa only [hmin, N, J, he, weightedSize, energySize] using hle
  · intro F' G' U' hF' hG' hU' seq hSeq
    have h := pairing_sub_tendsto_zero hC hγ hk hkin flag hB hP hf hg hu hF₀ hG₀ hU₀
      (hF'.approximation hf hfE flag hmF) (hG'.approximation hg hgE (!flag) hmG')
      (hU'.approximation hu huE false (by intro h; cases h)) hFA hGA hUA hSeq hpSeq
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    have he : Tendsto (fun n => seq n - pSeq n) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero, sub_zero] using hh
    simpa only [zero_add, sub_add_cancel] using he.add hp
  · intro q hq
    exact tendsto_nhds_unique (hq.2 hF hG hU pSeq hpSeq) hp

/-- AMUXY JFA (2012), Theorem 1.2 for the natural finite-energy extension.
The velocity diagonal has zero collision measure and the kinetic power is
specified only at positive relative speeds. -/
theorem exists_energyPerturbationPairing_and_enorm_le_of_kineticPower
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g u : V → ℝ}, Measurable f → Measurable g → Measurable u →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K u ≠ ⊤ →
      min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume) ≠ ⊤ →
      ∃! p : ℝ, ‖p‖ₑ ≤ D * (N f * J g + N g * J f +
          min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume)) * J u ∧
        ∀ {F G U : ℕ → 𝓢(V, ℝ)}, IsSchwartzEnergyApproximation K f F →
          IsSchwartzEnergyApproximation K g G → IsSchwartzEnergyApproximation K u U →
          ∀ pSeq : ℕ → ℝ, (∀ n, Tendsto
            (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) (F n) (G n) (U n))
            (𝓝[>] (0 : ℝ)) (𝓝 (pSeq n))) → Tendsto pSeq atTop (𝓝 p) := by
  let R : CollisionKernel 3 :=
    ⟨fun r => |r| ^ γ, K.ang, fun r => Real.rpow_nonneg (abs_nonneg r) _, K.ang_nonneg⟩
  have hr (r : ℝ) (h : 0 ≤ r) : R.kin r = r ^ γ := by simp [R, abs_of_nonneg h]
  have hkm : Measurable R.kin := continuous_abs.measurable.pow_const _
  have hkin' (r : ℝ) (h : 0 < r) : K.kin r = R.kin r := (hkin r h).trans (hr r h.le).symm
  have hm : K.collisionMeasure = R.collisionMeasure := collisionMeasure_congr_kin_of_pos hkin' rfl
  have hcut (ε : ℝ) : (K.angularTruncation ε).collisionMeasure =
      (R.angularTruncation ε).collisionMeasure := collisionMeasure_congr_kin_of_pos hkin' rfl
  have hE (f : V → ℝ) : nonIsotropicEnergy K f = nonIsotropicEnergy R f := by
    unfold nonIsotropicEnergy
    rw [hm]
  have hp (ε : ℝ) (f g u : V → ℝ) :
      symmetricPerturbationPairing (K.angularTruncation ε) f g u =
        symmetricPerturbationPairing (R.angularTruncation ε) f g u := by
    unfold symmetricPerturbationPairing
    rw [hcut]
  have hApprox (f : V → ℝ) (F : ℕ → 𝓢(V, ℝ)) :
      IsSchwartzEnergyApproximation K f F ↔ IsSchwartzEnergyApproximation R f F := by
    constructor
    · intro h
      exact ⟨by simpa only [hE] using h.finite_energy,
        by simpa only [hE] using h.energy_tendsto, h.lp_tendsto⟩
    · intro h
      exact ⟨by simpa only [hE] using h.finite_energy,
        by simpa only [hE] using h.energy_tendsto, h.lp_tendsto⟩
  intro N J
  obtain ⟨D, hD, h⟩ := exists_energyPerturbationPairing_and_enorm_le
    R hs hs' hγ hβ hb₀ hfwd hb hmass hkm hr hasymp
  refine ⟨D, hD, fun {f g u} hf hg hu hfE hgE huE hmin => ?_⟩
  have hmem : MemLp f 2 volume ∨ MemLp g 2 volume := by
    by_contra! h'
    have ht (v : V → ℝ) (hv : Measurable v) (hL : ¬MemLp v 2 volume) :
        eLpNorm v 2 volume = ⊤ := by
      by_contra! hh
      exact hL ⟨hv.aestronglyMeasurable, hh.lt_top⟩
    have hn (v : V → ℝ) (hv : Measurable v) (hL : ¬MemLp v 2 volume) : N v ≠ 0 := by
      intro hn
      have he : weightedSize (2 * (s + γ / 2)) v = 0 := by
        unfold weightedSize
        rw [show 2 * (s + γ / 2) / 2 = s + γ / 2 by ring]
        exact hn
      exact hL ⟨hv.aestronglyMeasurable,
        (eLpNorm_eq_zero_of_weightedSize_eq_zero hv he).symm ▸ ENNReal.zero_lt_top⟩
    rw [ht f hf h'.1, ht g hg h'.2, ENNReal.top_mul (hn g hg h'.2),
      ENNReal.mul_top (hn f hf h'.1), min_self] at hmin
    exact hmin rfl
  have h' := h hf hg hu (by simpa only [hE] using hfE) (by simpa only [hE] using hgE)
    (by simpa only [hE] using huE) hmem
  simpa only [N, J, hE, hApprox, hp] using h'

end KineticTheory.Boltzmann.NonCutoff
