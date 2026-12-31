import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Moments.MacroProjection
import PDEResLib.Toolkit.FunctionalAnalysis.Hypocoercivity.Dissipation

/-! # Transport on the real and imaginary parts of a velocity Fourier mode -/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.Hypocoercivity

/-- The real velocity Hilbert space for the normalized perturbation. -/
abbrev ModeVelocity := Lp ℝ 2 (volume : Measure (Vel 3))

/-- Real and imaginary parts of the Fourier coefficient at one spatial frequency. -/
abbrev VelocityMode := WithLp 2 (ModeVelocity × ModeVelocity)

/-- The real multiplier underlying Fourier-transformed transport. -/
def modeSpeed (ξ v : Vel 3) : ℝ := ⟪ξ, v⟫

/-- The domain of multiplication by the relative Fourier speed. -/
def modeSpeedDomain (ξ : Vel 3) : Submodule ℝ ModeVelocity where
  carrier := {f | MemLp (fun v ↦ modeSpeed ξ v * f v) 2 volume}
  zero_mem' := (MemLp.zero (μ := (volume : Measure (Vel 3))) (p := 2) (ε := ℝ)).ae_eq <|
    (Lp.coeFn_zero ℝ 2 (volume : Measure (Vel 3))).mono fun v hv ↦ by
      change 0 = modeSpeed ξ v * (0 : ModeVelocity) v
      rw [hv, Pi.zero_apply, mul_zero]
  add_mem' := by
    intro f g hf hg
    exact (hf.add hg).ae_eq ((Lp.coeFn_add f g).mono fun v hv ↦ by
      change modeSpeed ξ v * f v + modeSpeed ξ v * g v = modeSpeed ξ v * (f + g) v
      rw [hv, Pi.add_apply, mul_add])
  smul_mem' := by
    intro a f hf
    exact (hf.const_smul a).ae_eq ((Lp.coeFn_smul a f).mono fun v hv ↦ by
      change a * (modeSpeed ξ v * f v) = modeSpeed ξ v * (a • f) v
      rw [hv, Pi.smul_apply, smul_eq_mul, mul_left_comm])

/-- Multiplication by `v · ξ` on its square-integrable domain. -/
def modeSpeedOp (ξ : Vel 3) : ModeVelocity →ₗ.[ℝ] ModeVelocity where
  domain := modeSpeedDomain ξ
  toFun :=
    { toFun := fun f ↦ f.property.toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(f + g : modeSpeedDomain ξ).property.coeFn_toLp,
          f.property.coeFn_toLp, g.property.coeFn_toLp,
          Lp.coeFn_add (f.property.toLp _) (g.property.toLp _),
          Lp.coeFn_add (f : ModeVelocity) (g : ModeVelocity)] with v h₁ h₂ h₃ h₄ h₅
        change _ = _ at h₁
        rw [h₁, h₄, Pi.add_apply, h₂, h₃]
        change modeSpeed ξ v * ((f : ModeVelocity) + (g : ModeVelocity)) v = _
        rw [h₅, Pi.add_apply, mul_add]
      map_smul' := fun a f ↦ by
        apply Lp.ext
        filter_upwards [(a • f : modeSpeedDomain ξ).property.coeFn_toLp,
          f.property.coeFn_toLp, Lp.coeFn_smul a (f.property.toLp _),
          Lp.coeFn_smul a (f : ModeVelocity)] with v h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply]
        rw [h₁, h₃, Pi.smul_apply, h₂]
        change modeSpeed ξ v * (a • (f : ModeVelocity)) v =
          a * (modeSpeed ξ v * (f : ModeVelocity) v)
        rw [h₄, Pi.smul_apply, smul_eq_mul, mul_left_comm] }

/-- The multiplier acts by the physical velocity polynomial on representatives. -/
theorem modeSpeedOp_apply_ae (ξ : Vel 3) (f : (modeSpeedOp ξ).domain) :
    ((modeSpeedOp ξ f : ModeVelocity) : Vel 3 → ℝ) =ᵐ[volume]
      fun v ↦ modeSpeed ξ v * (f : ModeVelocity) v :=
  f.property.coeFn_toLp

/-- Multiplication by the real speed is symmetric. -/
theorem inner_modeSpeedOp_eq (ξ : Vel 3) (f g : (modeSpeedOp ξ).domain) :
    ⟪modeSpeedOp ξ f, (g : ModeVelocity)⟫ = ⟪(f : ModeVelocity), modeSpeedOp ξ g⟫ := by
  simp only [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [modeSpeedOp_apply_ae ξ f, modeSpeedOp_apply_ae ξ g] with v hf hg
  rw [hf, hg, Real.inner_apply, Real.inner_apply]
  ring

/-- Multiplying a Schwartz velocity function by the speed gives a Schwartz function. -/
def modeSpeedSchwartz (ξ : Vel 3) : 𝓢(Vel 3, ℝ) →L[ℝ] 𝓢(Vel 3, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (modeSpeed ξ)

/-- Multiplication by the speed of a mode on Schwartz functions. -/
theorem modeSpeedSchwartz_apply (ξ : Vel 3) (f : 𝓢(Vel 3, ℝ)) (v : Vel 3) :
    modeSpeedSchwartz ξ f v = modeSpeed ξ v * f v := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    ((innerSL ℝ ξ).hasTemperateGrowth) f v

/-- The transport domain contains the Schwartz velocity tests. -/
theorem schwartz_mem_modeSpeedDomain (ξ : Vel 3) (f : 𝓢(Vel 3, ℝ)) :
    f.toLp 2 volume ∈ (modeSpeedOp ξ).domain := by
  change MemLp (fun v ↦ modeSpeed ξ v * f.toLp 2 volume v) 2 volume
  exact ((modeSpeedSchwartz ξ f).memLp 2 two_ne_zero volume).ae_eq <|
    (f.coeFn_toLp two_ne_zero volume).mono fun v hv ↦ by
      change modeSpeedSchwartz ξ f v = modeSpeed ξ v * (f.toLp 2 volume) v
      rw [modeSpeedSchwartz_apply, hv]

/-- The graph multiplier on a Schwartz test agrees with multiplication inside the Schwartz class. -/
theorem modeSpeedOp_schwartz (ξ : Vel 3) (f : 𝓢(Vel 3, ℝ)) :
    modeSpeedOp ξ ⟨f.toLp 2 volume, schwartz_mem_modeSpeedDomain ξ f⟩ =
      (modeSpeedSchwartz ξ f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [modeSpeedOp_apply_ae ξ ⟨f.toLp 2 volume, schwartz_mem_modeSpeedDomain ξ f⟩,
    f.coeFn_toLp two_ne_zero volume, (modeSpeedSchwartz ξ f).coeFn_toLp two_ne_zero volume] with v
    h₁ h₂ h₃
  rw [h₁, h₃, modeSpeedSchwartz_apply]
  exact congrArg (modeSpeed ξ v * ·) h₂

/-- The real-pair transport domain requires both components to have an integrable multiplier. -/
def modeTransportDomain (ξ : Vel 3) : Submodule ℝ VelocityMode :=
  ((modeSpeedDomain ξ).prod (modeSpeedDomain ξ)).comap (WithLp.linearEquiv 2 ℝ _).toLinearMap

/-- The first component of an element of the transport domain, as an element of the domain of the
speed operator. -/
private def modeDomainFst (ξ : Vel 3) :
    modeTransportDomain ξ →ₗ[ℝ] (modeSpeedOp ξ).domain where
  toFun f := ⟨(f : VelocityMode).fst, f.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The second component of an element of the transport domain, as an element of the domain of the
speed operator. -/
private def modeDomainSnd (ξ : Vel 3) :
    modeTransportDomain ξ →ₗ[ℝ] (modeSpeedOp ξ).domain where
  toFun f := ⟨(f : VelocityMode).snd, f.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Fourier-transformed transport, with multiplication by `i` represented by a real rotation. -/
def modeTransport (ξ : Vel 3) : VelocityMode →ₗ.[ℝ] VelocityMode where
  domain := modeTransportDomain ξ
  toFun := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((-((modeSpeedOp ξ).toFun.comp (modeDomainSnd ξ))).prod
      ((modeSpeedOp ξ).toFun.comp (modeDomainFst ξ)))

/-- On the multiplier domain the mode transport is skew in the real Hilbert inner product. -/
theorem inner_modeTransport_add_eq_zero (ξ : Vel 3) (f g : (modeTransport ξ).domain) :
    ⟪modeTransport ξ f, (g : VelocityMode)⟫ + ⟪(f : VelocityMode), modeTransport ξ g⟫ = 0 := by
  let x : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).fst, f.property.1⟩
  let y : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).snd, f.property.2⟩
  let z : (modeSpeedOp ξ).domain := ⟨(g : VelocityMode).fst, g.property.1⟩
  let w : (modeSpeedOp ξ).domain := ⟨(g : VelocityMode).snd, g.property.2⟩
  simp only [WithLp.prod_inner_apply]
  change ⟪-modeSpeedOp ξ y, (z : ModeVelocity)⟫ +
      ⟪modeSpeedOp ξ x, (w : ModeVelocity)⟫ +
      (⟪(x : ModeVelocity), -modeSpeedOp ξ w⟫ + ⟪(y : ModeVelocity), modeSpeedOp ξ z⟫) = 0
  rw [inner_neg_left, inner_neg_right, inner_modeSpeedOp_eq ξ y z, inner_modeSpeedOp_eq ξ x w]
  abel

end KineticTheory.Boltzmann.Hypocoercivity
