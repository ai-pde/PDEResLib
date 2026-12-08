import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.SignPartConvergence
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace

/-! # Strong velocity collision-form convergence under one-sided truncation -/

open Filter MeasureTheory Metric
open scoped ENNReal Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1

private theorem abs_sub_comp_le {p : ℝ → ℝ} (hp : LipschitzWith 1 p) (a b : ℝ) :
    |p a - p b| ≤ |a - b| := by
  simpa [Real.dist_eq] using hp.dist_le_mul a b

theorem norm_velocityCollisionVector_comp_le {p : ℝ → ℝ} (hp : LipschitzWith 1 p)
    (h₀ : p 0 = 0) (g : V → ℝ) (z : Z) :
    ‖velocityCollisionVector (p ∘ g) z‖ ≤ ‖velocityCollisionVector g z‖ := by
  have hd (a b : ℝ) : (p a - p b) ^ 2 ≤ (a - b) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_sub_comp_le hp a b) 2
  have hs (a : ℝ) : p a ^ 2 ≤ a ^ 2 := by simpa only [h₀, sub_zero] using hd a 0
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [velocityCollisionVector, phaseCollisionVector, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, Function.comp_apply, mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left (hd _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (hs _) (sq_nonneg _))

theorem velocityCollisionVector_sub (f g : V → ℝ) :
    velocityCollisionVector (f - g) = velocityCollisionVector f - velocityCollisionVector g := by
  funext z
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp [velocityCollisionVector, phaseCollisionVector] <;> ring

private theorem tendsto_eLpNorm_sub_of_contraction {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure X} {C F : ℕ → X → E} {D G : X → E}
    (hC : ∀ n, Measurable (C n)) (hD : Measurable D)
    (hF : ∀ n, Measurable (F n)) (hG : Measurable G) (h₂ : MemLp G 2 μ)
    (hCn : ∀ n x, ‖C n x‖ ≤ ‖F n x‖) (hDn : ∀ x, ‖D x‖ ≤ ‖G x‖)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => C n x) atTop (𝓝 (D x)))
    (hL : Tendsto (fun n => eLpNorm (F n - G) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (C n - D) 2 μ) atTop (𝓝 0) := by
  let e (n : ℕ) (x : X) := ‖(F n - G) x‖
  let b (x : X) := 2 * ‖G x‖
  have he n : Measurable (e n) := ((hF n).sub hG).norm
  have hb : Measurable b := hG.norm.const_mul 2
  have hb₂ : MemLp b 2 μ := h₂.norm.const_mul 2
  have hpt' : ∀ᵐ x ∂μ, Tendsto (fun n => ‖(C n - D) x‖) atTop (𝓝 0) :=
    hpt.mono fun x hx => tendsto_iff_norm_sub_tendsto_zero.mp hx
  have hbd (n : ℕ) (x : X) : ‖(C n - D) x‖ ≤ b x + e n x := calc
    _ ≤ ‖C n x‖ + ‖D x‖ := norm_sub_le _ _
    _ ≤ ‖F n x‖ + ‖G x‖ := add_le_add (hCn n x) (hDn x)
    _ ≤ _ := by
      have hn := norm_add_le ((F n - G) x) (G x)
      simp only [Pi.sub_apply, sub_add_cancel] at hn
      dsimp only [b, e, Pi.sub_apply]
      linarith
  simpa only [eLpNorm_norm] using tendsto_eLpNorm_two_of_ae_of_le_add
    (fun n => ((hC n).sub hD).norm) he hb hb₂ (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    (fun _ => by dsimp only [b]; positivity) hbd hpt' (by simpa only [e, eLpNorm_norm] using hL)

theorem tendsto_eLpNorm_sub_comp_of_lipschitz {f : ℕ → V → ℝ} {g : V → ℝ}
    {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hp : ∀ n, LipschitzWith 1 (p n)) (hq : LipschitzWith 1 q)
    (hp₀ : ∀ n, p n 0 = 0) (hq₀ : q 0 = 0)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (h₂ : MemLp g 2 volume)
    (hpt : ∀ᵐ v : V, Tendsto (fun n => p n (f n v)) atTop (𝓝 (q (g v))))
    (hL : Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (p n ∘ f n - q ∘ g) 2 volume) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_contraction
    (fun n => (hp n).continuous.measurable.comp (hf n)) (hq.continuous.measurable.comp hg)
    hf hg h₂ (fun n v => ?_) (fun v => ?_) hpt hL
  · simpa only [Function.comp_apply, Real.norm_eq_abs, hp₀ n, sub_zero] using
      abs_sub_comp_le (hp n) (f n v) 0
  · simpa only [Function.comp_apply, Real.norm_eq_abs, hq₀, sub_zero] using
      abs_sub_comp_le hq (g v) 0

theorem tendsto_velocityCollisionVector_comp_of_lipschitz {K : CollisionKernel 3}
    {f : ℕ → V → ℝ} {g : V → ℝ} {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hp : ∀ n, LipschitzWith 1 (p n)) (hq : LipschitzWith 1 q)
    (hp₀ : ∀ n, p n 0 = 0) (hq₀ : q 0 = 0)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h₂ : MemLp (velocityCollisionVector g) 2 K.collisionMeasure)
    (hpt : ∀ᵐ v : V, Tendsto (fun n => p n (f n v)) atTop (𝓝 (q (g v))))
    (hL : Tendsto (fun n => eLpNorm (velocityCollisionVector (f n) - velocityCollisionVector g)
      2 K.collisionMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (velocityCollisionVector (p n ∘ f n) -
      velocityCollisionVector (q ∘ g)) 2 K.collisionMeasure) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_contraction
    (fun n => measurable_velocityCollisionVector ((hp n).continuous.measurable.comp (hf n)))
    (measurable_velocityCollisionVector (hq.continuous.measurable.comp hg))
    (fun n => measurable_velocityCollisionVector (hf n)) (measurable_velocityCollisionVector hg)
    h₂ (fun n => norm_velocityCollisionVector_comp_le (hp n) (hp₀ n) (f n))
    (norm_velocityCollisionVector_comp_le hq hq₀ g) ?_ hL
  filter_upwards [ae_collision_velocities K hpt] with z hz
  let m (v : V) := Real.sqrt (stdMaxwellian 3 v)
  let v' := postVel z.1.1 z.1.2 z.2
  exact ((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp
    (((hz.2.2.sub hz.1).const_mul (m z.1.2)).prodMk_nhds
      (hz.2.1.mul_const (m v' - m z.1.1)))

end KineticTheory.Boltzmann.AMUXY.ARMA
