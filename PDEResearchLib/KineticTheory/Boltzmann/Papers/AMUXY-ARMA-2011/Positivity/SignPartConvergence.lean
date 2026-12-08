import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.NegativePart
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-! # Continuity of sign truncation in the Boltzmann collision graph -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA

theorem tendsto_eLpNorm_two_of_ae_of_le_add {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f e : ℕ → X → ℝ} {b : X → ℝ}
    (hm : ∀ n, Measurable (f n)) (hem : ∀ n, Measurable (e n)) (hb : Measurable b)
    (h₂ : MemLp b 2 μ) (h₀ : ∀ n x, 0 ≤ f n x) (he₀ : ∀ n x, 0 ≤ e n x)
    (hb₀ : ∀ x, 0 ≤ b x)
    (h : ∀ n x, f n x ≤ b x + e n x)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0))
    (he : Tendsto (fun n => eLpNorm (e n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  let a (n : ℕ) (x : X) := min (f n x) (b x)
  have ha (n : ℕ) : Measurable (a n) := (hm n).min hb
  have hle (n : ℕ) (x : X) : ‖a n x‖ ≤ ‖b x‖ := by
    rw [Real.norm_of_nonneg (le_min (h₀ n x) (hb₀ x)), Real.norm_of_nonneg (hb₀ x)]
    exact min_le_right _ _
  have ha₂ (n : ℕ) : MemLp (a n) 2 μ :=
    h₂.of_le (ha n).aestronglyMeasurable (ae_of_all _ (hle n))
  have hpt' : ∀ᵐ x ∂μ, Tendsto (fun n => a n x ^ 2) atTop (𝓝 0) := by
    filter_upwards [hpt] with x hx
    simpa only [a, min_eq_left (hb₀ x), zero_pow (by decide : 2 ≠ 0)] using
      (hx.min (tendsto_const_nhds (x := b x))).pow 2
  have hlim : Tendsto (fun n => ∫ x, a n x ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x => b x ^ 2) (fun n => ((ha n).pow_const 2).aestronglyMeasurable)
      h₂.integrable_sq
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq₀ (le_min (h₀ n x) (hb₀ x)) (hb₀ x) |>.2 (min_le_right _ _))
      hpt'
  have haL := L2Convergence.tendsto_eLpNorm_two_of_tendsto_integral_sq
    (Eventually.of_forall ha₂) hlim
  have hh := haL.add he
  rw [add_zero] at hh
  have hptBound (n : ℕ) (x : X) : ‖f n x‖ ≤ ‖(a n + e n) x‖ := by
    rw [Real.norm_of_nonneg (h₀ n x), Pi.add_apply, Real.norm_eq_abs]
    apply le_trans _ (le_abs_self (a n x + e n x))
    by_cases hx : f n x ≤ b x
    · rw [show a n x = f n x from min_eq_left hx]
      exact le_add_of_nonneg_right (he₀ n x)
    · rw [show a n x = b x from min_eq_right (le_of_not_ge hx)]
      exact h n x
  have hBound (n : ℕ) : eLpNorm (f n) 2 μ ≤ eLpNorm (a n) 2 μ + eLpNorm (e n) 2 μ :=
    (eLpNorm_mono_ae (ae_of_all _ (hptBound n))).trans
      (eLpNorm_add_le (ha n).aestronglyMeasurable (hem n).aestronglyMeasurable (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le) hBound

private theorem norm_collisionVector_negativePart_le (f : Phase → ℝ) (z : PhaseCollision) :
    ‖phaseCollisionVector (fun y => min (f y) 0) z‖ ≤ ‖phaseCollisionVector f z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [phaseCollisionVector, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    Real.norm_eq_abs, sq_abs]
  have hd (a b : ℝ) : (min a 0 - min b 0) ^ 2 ≤ (a - b) ^ 2 :=
    le_trans (le_add_of_nonneg_left (sq_nonneg _)) (signParts_sub_sq_add_le a b)
  have hs (a : ℝ) : min a 0 ^ 2 ≤ a ^ 2 := by simpa using hd a 0
  simp only [mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left (hd _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (hs _) (sq_nonneg _))

private theorem tendsto_collisionVector_negativePart {K : CollisionKernel 3}
    {f : ℕ → Phase → ℝ} {g : Phase → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h₂ : MemLp (phaseCollisionVector g) 2 (phaseCollisionMeasure K))
    (hpt : ∀ᵐ z : Phase, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hL : Tendsto (fun n => eLpNorm (phaseCollisionVector (f n) - phaseCollisionVector g)
      2 (phaseCollisionMeasure K)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (phaseCollisionVector (fun y => min (f n y) 0) -
      phaseCollisionVector (fun y => min (g y) 0)) 2 (phaseCollisionMeasure K)) atTop (𝓝 0) := by
  let C (n : ℕ) := phaseCollisionVector (fun y => min (f n y) 0)
  let D := phaseCollisionVector (fun y => min (g y) 0)
  let e (n : ℕ) (z : PhaseCollision) := ‖(phaseCollisionVector (f n) - phaseCollisionVector g) z‖
  let b (z : PhaseCollision) := 2 * ‖phaseCollisionVector g z‖
  have hC n : Measurable (C n) := measurable_phaseCollisionVector ((hf n).min measurable_const)
  have hD : Measurable D := measurable_phaseCollisionVector (hg.min measurable_const)
  have he n : Measurable (e n) :=
    ((measurable_phaseCollisionVector (hf n)).sub (measurable_phaseCollisionVector hg)).norm
  have hb : Measurable b := (measurable_phaseCollisionVector hg).norm.const_mul 2
  have hb₂ : MemLp b 2 (phaseCollisionMeasure K) := h₂.norm.const_mul 2
  have hpt' : ∀ᵐ z ∂phaseCollisionMeasure K, Tendsto (fun n => ‖(C n - D) z‖) atTop (𝓝 0) := by
    filter_upwards [ae_phaseCollision_velocities K hpt] with z hz
    have hpost := hz.2.2.min (tendsto_const_nhds (x := (0 : ℝ)))
    have hpre := hz.1.min (tendsto_const_nhds (x := (0 : ℝ)))
    have hstar := hz.2.1.min (tendsto_const_nhds (x := (0 : ℝ)))
    have hi := ((hpost.sub hpre).const_mul (Real.sqrt (stdMaxwellian 3 z.2.1.2))).prodMk_nhds
      (hstar.mul_const (Real.sqrt (stdMaxwellian 3 (postVel z.2.1.1 z.2.1.2 z.2.2)) -
        Real.sqrt (stdMaxwellian 3 z.2.1.1)))
    have ht : Tendsto (fun n => C n z) atTop (𝓝 (D z)) :=
      ((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp hi
    simpa only [Pi.sub_apply] using tendsto_iff_norm_sub_tendsto_zero.mp ht
  have hbd (n : ℕ) (z : PhaseCollision) : ‖(C n - D) z‖ ≤ b z + e n z := calc
    _ ≤ ‖C n z‖ + ‖D z‖ := norm_sub_le _ _
    _ ≤ ‖phaseCollisionVector (f n) z‖ + ‖phaseCollisionVector g z‖ :=
      add_le_add (norm_collisionVector_negativePart_le _ _)
        (norm_collisionVector_negativePart_le _ _)
    _ ≤ _ := by
      have hn := norm_add_le ((phaseCollisionVector (f n) - phaseCollisionVector g) z)
        (phaseCollisionVector g z)
      simp only [Pi.sub_apply, sub_add_cancel] at hn
      dsimp only [b, e, Pi.sub_apply]
      linarith
  simpa only [eLpNorm_norm] using tendsto_eLpNorm_two_of_ae_of_le_add
    (fun n => ((hC n).sub hD).norm) he hb hb₂ (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    (fun _ => by dsimp only [b]; positivity) hbd hpt' (by simpa only [e, eLpNorm_norm] using hL)

private theorem collisionVector_sub (f g : Phase → ℝ) :
    phaseCollisionVector (f - g) = phaseCollisionVector f - phaseCollisionVector g := by
  funext z
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp [phaseCollisionVector] <;> ring

private theorem enorm_collisionCoordinate_eq {K : CollisionKernel 3}
    (u : PlainCollisionGraph K) :
    ‖u.coordinates.snd‖ₑ =
      eLpNorm (phaseCollisionVector (plainFieldL2 K u)) 2 (phaseCollisionMeasure K) := by
  have hm : Measurable (plainFieldL2 K u : Phase → ℝ) := (Lp.stronglyMeasurable _).measurable
  rw [plainCollisionGraph_norm_eq u hm
      (Filter.EventuallyEq.of_eq (plainFieldL2_representative u).symm),
    sliceDissipation_eq_eLpNorm_sq K hm, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem enorm_collisionCoordinate_sub_eq {K : CollisionKernel 3}
    (u v : PlainCollisionGraph K) :
    ‖(u - v).coordinates.snd‖ₑ =
      eLpNorm (phaseCollisionVector (plainFieldL2 K u) - phaseCollisionVector (plainFieldL2 K v))
        2 (phaseCollisionMeasure K) := by
  rw [enorm_collisionCoordinate_eq, ← collisionVector_sub, map_sub]
  exact eLpNorm_congr_ae (phaseCollisionVector_congr_ae K (Lp.coeFn_sub _ _))

theorem ae_plainNegativePart_min {K : CollisionKernel 3} (u : PlainCollisionGraph K) :
    (plainFieldL2 K (plainNegativePart u) : Phase → ℝ) =ᵐ[volume]
      fun z => min (plainFieldL2 K u z) 0 := by
  rw [plainFieldL2_representative, plainFieldL2_representative]
  exact plainNegativePart_representative u

/-- The negative part is strongly continuous in the collision graph. -/
theorem continuous_plainNegativePart {K : CollisionKernel 3} :
    Continuous (plainNegativePart (K := K)) := by
  apply continuous_iff_seqContinuous.mpr
  intro u v hv
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  by_contra! hbad
  choose φ hφ hφbad using hbad
  have hφt : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  let p := plainFieldL2 K
  have hz := ((p.continuous.tendsto v).comp hv).comp hφt
  obtain ⟨j, hj, hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  let w (n : ℕ) := u (φ (j n))
  have hw : Tendsto w atTop (𝓝 v) := (hv.comp hφt).comp hj.tendsto_atTop
  have hp : Continuous (fun g : PhaseL2 3 3 => g ⊓ 0) := continuous_id.inf continuous_const
  have hPivot := tendsto_iff_norm_sub_tendsto_zero.mp ((hp.tendsto (p v)).comp
    ((p.continuous.tendsto v).comp hw))
  have hC : Tendsto (fun n => ‖(w n - v).coordinates.snd‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_enorm_sub_tendsto_zero.mp hw) (fun _ => bot_le) fun n => ?_
    simp only [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
    exact WithLp.norm_snd_le _ (w n - v).coordinates
  have hvM : Measurable (p v : Phase → ℝ) := (Lp.stronglyMeasurable _).measurable
  have h₂ : MemLp (phaseCollisionVector (p v)) 2 (phaseCollisionMeasure K) :=
    ⟨(measurable_phaseCollisionVector hvM).aestronglyMeasurable,
      by rw [← enorm_collisionCoordinate_eq]; exact enorm_lt_top⟩
  simp only [enorm_collisionCoordinate_sub_eq] at hC
  have hTrunc := tendsto_collisionVector_negativePart
    (fun n => (Lp.stronglyMeasurable (p (w n))).measurable) hvM h₂ hpt hC
  have hSec : Tendsto (fun n => ‖(plainNegativePart (w n) - plainNegativePart v).coordinates.snd‖)
      atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hTrunc).congr fun n => ?_
    simp only [Function.comp_apply, ← toReal_enorm, enorm_collisionCoordinate_sub_eq]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      ((phaseCollisionVector_congr_ae K (ae_plainNegativePart_min (w n)).symm).sub
        (phaseCollisionVector_congr_ae K (ae_plainNegativePart_min v).symm)))
  have hSq : Tendsto (fun n => ‖plainNegativePart (w n) - plainNegativePart v‖ ^ 2)
      atTop (𝓝 0) := by
    simp only [plainGraph_norm_sq, map_sub, plainFieldL2_plainNegativePart]
    simpa only [Function.comp_apply, p, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hPivot.pow 2).add (hSec.pow 2)
  have hLe : ∀ n, ε ^ 2 ≤ ‖plainNegativePart (w n) - plainNegativePart v‖ ^ 2 := fun n =>
    pow_le_pow_left₀ hε.le
      (by simpa only [dist_eq_norm, Function.comp_apply, w] using hφbad (j n)) 2
  have := ge_of_tendsto hSq (Eventually.of_forall hLe)
  exact (sq_pos_of_pos hε).not_ge this

/-- Sign testing in the Toolkit's Gelfand triple formulation. -/
def plainCollisionNegPart (K : CollisionKernel 3) : NegPart (plainFieldL2 K) where
  negPart := plainNegativePart
  continuous_negPart := continuous_plainNegativePart
  negPartConst := 1
  norm_negPart_le u := by simpa only [one_mul] using norm_plainNegativePart_le u
  ι_negPart := plainFieldL2_plainNegativePart

end KineticTheory.Boltzmann.AMUXY.ARMA
