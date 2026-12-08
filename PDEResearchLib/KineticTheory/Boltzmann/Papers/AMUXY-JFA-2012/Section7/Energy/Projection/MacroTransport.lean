import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.MacroProfileDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.TransportCommutator

/-! # Gaussian moment pairings in the microscopic transport equation

The commutator `[P, v·∇ₓ] g` in `K₃` produces terms
`∫ (velocity moment of f against ψ)(x) φ(v) h(x, v)` with fixed Schwartz profiles `ψ`, `φ` (p.
1003). Since the moment already integrates out the velocity, any polynomial weight on `f` or `h` is
harmless. Such a term is bounded by weighted `L²` norms of both fields with arbitrary weights, and
in particular by their collision norms.

## Main results

* `exists_weighted_velocityMoment_pairing_le`: the bound by `‖⟨v⟩^r f‖ ‖⟨v⟩^q h‖`.
* `IsPowerLawNonCutoff.exists_velocityMoment_pairing_le_collisionRoots`: the bound by the two
  collision norms.

## Implementation notes

The polynomial weights of the velocity norms are arbitrary, since the Gaussian profiles absorb any
weight. With `r = q = s + γ/2` the weighted `L²` norms are bounded by the collision norms through
(4.5) (`exists_phaseVelocityNorm_le_collisionRoot`).
-/

open MeasureTheory Filter PDEResLib
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "D" =>
  fun (K : CollisionKernel 3) (f : Phase → ℝ) => sliceDissipation K f ^ (1 / 2 : ℝ)

/-- Multiplication by `⟨v⟩^r` as a continuous linear map on velocity Schwartz space. -/
private def AMUXY.JFA.bracketMulSchwartz (r : ℝ) : S →L[ℝ] S :=
  SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ r)

/-- Pointwise value of `bracketMulSchwartz`. -/
private theorem AMUXY.JFA.bracketMulSchwartz_apply (r : ℝ) (u : S) (v : V) :
    bracketMulSchwartz r u v = bracket v ^ r * u v := by
  have hr : (fun v : V => bracket v ^ r).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  exact SchwartzMap.smulLeftCLM_apply_apply hr u v

/-- A Gaussian moment paired against a Gaussian velocity profile is controlled by the
velocity-weighted norms of both phase fields. This covers the differentiated projection commutator
in (6.12). The moment is `∫ f(x, w) ψ(w) dw = ∫ ⟨w⟩^r f · ⟨w⟩^{-r} ψ`, so
`|moment(x)| ≤ ‖⟨·⟩^{-r} ψ‖ ‖⟨·⟩^r f(x, ·)‖` by Cauchy–Schwarz. Similarly the `v` integral against
`ϕ h` is bounded by `‖⟨·⟩^{-q} ϕ‖ ‖⟨·⟩^q h(x, ·)‖`. A final Cauchy–Schwarz in `x` finishes the
proof. -/
theorem AMUXY.JFA.exists_weighted_velocityMoment_pairing_le
    (r q : ℝ) (ψ ϕ : S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f h : Phase → ℝ},
      MemLp (phaseBracketMul r f) 2 volume → MemLp (phaseBracketMul q h) 2 volume →
      ‖∫ z : Phase, velocityMoment volume f ψ z.1 * ϕ z.2 * h z‖ₑ ≤
        C * eLpNorm (phaseBracketMul r f) 2 volume *
          eLpNorm (phaseBracketMul q h) 2 volume := by
  let Ψ := bracketMulSchwartz (-r) ψ
  let Φ := bracketMulSchwartz (-q) ϕ
  let U := Ψ.toLp 2 volume
  let W := Φ.toLp 2 volume
  refine ⟨‖U‖ₑ * ‖W‖ₑ, ENNReal.mul_ne_top enorm_ne_top enorm_ne_top, fun {f h} hf hh => ?_⟩
  let F := hf.toLp (phaseBracketMul r f)
  let H := hh.toLp (phaseBracketMul q h)
  let a := velocityMomentCLM U F
  let b := velocityMomentCLM W H
  have hMoment (p : ℝ) (g : Phase → ℝ) (ξ : S) (hg : MemLp (phaseBracketMul p g) 2 volume) :
      (velocityMomentCLM ((bracketMulSchwartz (-p) ξ).toLp 2 volume)
        (hg.toLp (phaseBracketMul p g)) : V → ℝ) =ᵐ[volume] velocityMoment volume g ξ := by
    refine (velocityMomentCLM_apply_ae _ _).trans ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (MemLp.coeFn_toLp hg),
      ae_of_all (volume : Measure V) fun _ => (bracketMulSchwartz (-p) ξ).coeFn_toLp 2 volume]
      with x hx hξ
    refine integral_congr_ae ?_
    filter_upwards [hx, hξ] with v hv hv'
    rw [hv, hv', bracketMulSchwartz_apply]
    unfold phaseBracketMul
    change (bracket v ^ p * g (x, v)) * (bracket v ^ (-p) * ξ v) = _
    rw [mul_mul_mul_comm, ← Real.rpow_add (bracket_pos v), add_neg_cancel, Real.rpow_zero, one_mul]
  have ha : (a : V → ℝ) =ᵐ[volume] velocityMoment volume f ψ := hMoment r f ψ hf
  have hb : (b : V → ℝ) =ᵐ[volume] velocityMoment volume h ϕ := hMoment q h ϕ hh
  have hProd : Integrable (fun z : Phase => a z.1 * Φ z.2 * H z) := by
    have haΦ := (Lp.memLp a).mul_prod (by norm_num) (Φ.memLp 2 volume)
    exact memLp_one_iff_integrable.mp ((Lp.memLp H).mul' haΦ)
  have hProd' : Integrable (fun z : Phase => velocityMoment volume f ψ z.1 * ϕ z.2 * h z) := by
    refine hProd.congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume :
      Measure V)) (ν := volume)).ae ha, MemLp.coeFn_toLp hh] with z hz hH
    rw [hz, hH, bracketMulSchwartz_apply]
    unfold phaseBracketMul
    rw [mul_assoc, mul_mul_mul_comm, ← Real.rpow_add (bracket_pos _),
      neg_add_cancel, Real.rpow_zero, one_mul, mul_assoc]
  have hEq : (∫ z : Phase, velocityMoment volume f ψ z.1 * ϕ z.2 * h z) =
      ∫ x : V, a x * b x := by
    change (∫ z : Phase, velocityMoment volume f ψ z.1 * ϕ z.2 * h z
      ∂((volume : Measure V).prod volume)) = _
    rw [integral_prod _ hProd']
    apply integral_congr_ae
    filter_upwards [ha, hb] with x hx hy
    rw [hx, hy]
    change (∫ v, velocityMoment volume f ψ x * ϕ v * h (x, v)) =
      velocityMoment volume f ψ x * ∫ v, h (x, v) * ϕ v
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  have h₁ : ‖a‖ₑ ≤ ‖U‖ₑ * ‖F‖ₑ := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_velocityMomentCLM_le U F)
  have h₂ : ‖b‖ₑ ≤ ‖W‖ₑ * ‖H‖ₑ := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_velocityMomentCLM_le W H)
  have he : inner ℝ a b = (∫ x : V, a x * b x) := by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm (b x) (a x))
  rw [hEq, ← he]
  have hInner := ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm a b)
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm] at hInner
  refine (show ‖inner ℝ a b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ by
    simpa only [← ofReal_norm, Real.norm_eq_abs] using hInner).trans ?_
  refine (mul_le_mul' h₁ h₂).trans_eq ?_
  rw [Lp.enorm_toLp, Lp.enorm_toLp]
  ac_rfl

/-- The moment terms of `K₃` can be charged to the unweighted spatial dissipation of the source and
to the weighted microscopic dissipation of the test. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_velocityMoment_pairing_le_collisionRoots
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ψ ϕ : S) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f h : Phase → ℝ}, Measurable f → Measurable h →
      sliceDissipation K f ≠ ⊤ → sliceDissipation K h ≠ ⊤ →
      ‖∫ z : Phase, velocityMoment volume f ψ z.1 * ϕ z.2 * h z‖ₑ ≤ A * D K f * D K h := by
  let r := s + γ / 2
  obtain ⟨A, hA, hPair⟩ := exists_weighted_velocityMoment_pairing_le r r ψ ϕ
  obtain ⟨B, hB, hN⟩ := hK.exists_phaseVelocityNorm_le_collisionRoot
  refine ⟨(A * B) * B, by finiteness, fun {f h} hf hh hfD hhD => ?_⟩
  have hLp {u : Phase → ℝ} (hu : Measurable u) (huD : sliceDissipation K u ≠ ⊤) :
      MemLp (phaseBracketMul r u) 2 volume :=
    ⟨(((continuous_bracket_rpow _).measurable.comp measurable_snd).mul hu).aestronglyMeasurable,
      (hN hu).trans_lt (ENNReal.mul_lt_top hB.lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) huD))⟩
  exact (hPair (hLp hf hfD) (hLp hh hhD)).trans
    ((mul_le_mul' (mul_le_mul' le_rfl (hN hf)) (hN hh)).trans_eq (by ac_rfl))

end KineticTheory.Boltzmann
