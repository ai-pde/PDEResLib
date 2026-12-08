import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.GaussianSpace
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.TorusParsevalHilbert
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.OrderEquivalence
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Conjugation

/-! # Periodic spaces for the weighted local Boltzmann problem -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal Topology SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The spatial torus with normalized Haar measure. -/
abbrev Position := UnitAddTorus (Fin 3)

/-- Spatially square-integrable functions with values in the weighted velocity Sobolev space. -/
abbrev PhaseL2 (s w : ℝ) :=
  Lp (WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) 2 (volume : Measure Position)

/-- Spatial derivatives of order at most two. The mixed second derivatives occur once,
as in the multi-index sum defining the norm in AMSY (1.6). -/
abbrev SpatialDerivative :=
  Option (Fin 3 ⊕ {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2})

/-- The order of the spatial derivative. -/
def SpatialDerivative.order : SpatialDerivative → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

/-- `a.order` is bounded above by `2`. -/
theorem SpatialDerivative.order_le_two (a : SpatialDerivative) : a.order ≤ 2 := by
  rcases a with _ | (i | ij) <;> simp [SpatialDerivative.order]

/-- The velocity weight for a derivative of order `a.order`. The paper's parameter
`l` corresponds to `k = m₀ * l`. -/
def derivativeWeight (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative) : ℝ :=
  k - m₀ * a.order

/-- The physical spatial derivative multiplier on the normalized unit torus. -/
def SpatialDerivative.symbol (a : SpatialDerivative) (n : Fin 3 → ℤ) : ℂ :=
  let coordinate (i : Fin 3) : ℂ := 2 * Real.pi * Complex.I * (n i : ℂ)
  match a with
  | none => 1
  | some (.inl i) => coordinate i
  | some (.inr ij) => coordinate ij.val.1 * coordinate ij.val.2

theorem SpatialDerivative.symbol_neg (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    a.symbol (-n) = (starRingEnd ℂ) (a.symbol n) := by
  rcases a with _ | (i | ij) <;>
    simp only [SpatialDerivative.symbol, map_one, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_intCast, Pi.neg_apply, Int.cast_neg] <;> ring

/-- The phase-space Fourier coefficient: `torusModeCoeff` on `L²(𝕋³; H^s_w)`
(`phaseFourierCoeff_eq_torusModeCoeff`). -/
def phaseFourierCoeff (s w : ℝ) (n : Fin 3 → ℤ) :
    PhaseL2 s w →L[ℂ] WeightedBesselPotentialSpace (Vel 3) ℂ s w 2 :=
  torusModeCoeff _ n

/-- The phase-space Fourier coefficient is the torus Fourier coefficient. -/
theorem phaseFourierCoeff_eq_torusModeCoeff (s w : ℝ) (n : Fin 3 → ℤ) :
    phaseFourierCoeff s w n = torusModeCoeff _ n :=
  rfl

/-- The phase-space Fourier coefficient is the Fourier coefficient of the field. -/
theorem phaseFourierCoeff_eq (s w : ℝ) (n : Fin 3 → ℤ) (f : PhaseL2 s w) :
    phaseFourierCoeff s w n f = UnitAddTorus.mFourierCoeff (⇑f) n :=
  torusModeCoeff_apply n f

/-- A phase field is determined by its Fourier coefficients. -/
theorem phaseFourierCoeff_injective (s w : ℝ) :
    Function.Injective (fun f : PhaseL2 s w => fun n => phaseFourierCoeff s w n f) :=
  torusModeCoeff_injective

/-- The phase Sobolev field, with each spatial derivative in its own velocity weight. -/
def PhaseDerivativeProduct (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Type :=
  PiLp 2 (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a))

/-! The instances of the derivative product are declared once, by name, so that instance
search does not rebuild them through the `PiLp` structure of `L²` spaces at every use. -/

instance PhaseDerivativeProduct.instNormedAddCommGroup (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup (PhaseDerivativeProduct s m₀ k) :=
  inferInstanceAs (NormedAddCommGroup
    (PiLp 2 (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a))))

instance PhaseDerivativeProduct.instInnerProductSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℂ (PhaseDerivativeProduct s m₀ k) :=
  inferInstanceAs (InnerProductSpace ℂ
    (PiLp 2 (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a))))

instance PhaseDerivativeProduct.instCompleteSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    CompleteSpace (PhaseDerivativeProduct s m₀ k) :=
  inferInstanceAs (CompleteSpace
    (PiLp 2 (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a))))

instance PhaseDerivativeProduct.instNormedSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℂ (PhaseDerivativeProduct s m₀ k) :=
  (PhaseDerivativeProduct.instInnerProductSpace s m₀ k).toNormedSpace

instance PhaseDerivativeProduct.instModule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Module ℂ (PhaseDerivativeProduct s m₀ k) :=
  (PhaseDerivativeProduct.instNormedSpace s m₀ k).toModule

instance PhaseDerivativeProduct.instSMul (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    SMul ℂ (PhaseDerivativeProduct s m₀ k) :=
  (PhaseDerivativeProduct.instModule s m₀ k).toSMul

instance PhaseDerivativeProduct.instCoeFun (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    CoeFun (PhaseDerivativeProduct s m₀ k)
      (fun _ => ∀ a : SpatialDerivative, PhaseL2 s (derivativeWeight m₀ k a)) :=
  inferInstanceAs (CoeFun
    (PiLp 2 (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a))) _)

/-- The derivative product with the given components. -/
def PhaseDerivativeProduct.ofComponents {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (x : ∀ a : SpatialDerivative, PhaseL2 s (derivativeWeight m₀ k a)) :
    PhaseDerivativeProduct s m₀ k :=
  WithLp.toLp 2 x

@[simp]
theorem PhaseDerivativeProduct.ofComponents_apply {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (x : ∀ a : SpatialDerivative, PhaseL2 s (derivativeWeight m₀ k a)) (a : SpatialDerivative) :
    PhaseDerivativeProduct.ofComponents x a = x a :=
  rfl

/-- The component of the derivative product at a given spatial derivative. -/
def PhaseDerivativeProduct.proj (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative) :
    PhaseDerivativeProduct s m₀ k →L[ℂ] PhaseL2 s (derivativeWeight m₀ k a) :=
  PiLp.proj 2 (𝕜 := ℂ) (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a)) a

@[simp]
theorem PhaseDerivativeProduct.proj_apply {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (a : SpatialDerivative)
    (x : PhaseDerivativeProduct s m₀ k) : PhaseDerivativeProduct.proj s m₀ k a x = x a :=
  rfl

theorem PhaseDerivativeProduct.norm_sq_eq {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (x : PhaseDerivativeProduct s m₀ k) : ‖x‖ ^ 2 = ∑ a, ‖x a‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _
    (show PiLp 2 (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a)) from x)

/-- The second-order weight is bounded above by each of the derivative weights. -/
theorem commonWeight_le (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative) :
    k - 2 * m₀ ≤ derivativeWeight m₀ k a := by
  have ha : (a.order : ℝ) ≤ 2 := by exact_mod_cast a.order_le_two
  unfold derivativeWeight
  exact sub_le_sub_left ((mul_le_mul_of_nonneg_left ha m₀.property).trans_eq (mul_comm _ _)) k

private def derivativeCoeff (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    PhaseDerivativeProduct s m₀ k →L[ℂ] WeightedBesselPotentialSpace (Vel 3) ℂ s (k - 2 * m₀) 2 :=
  (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)).comp
    ((phaseFourierCoeff s (derivativeWeight m₀ k a) n).comp
      (PhaseDerivativeProduct.proj s m₀ k a))

/-- The closed graph of the spatial derivatives at the assigned weights.
The coefficient identities impose the distributional derivative relations. -/
def phaseSobolevSubmodule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Submodule ℂ (PhaseDerivativeProduct s m₀
    k) :=
  ⨅ (a : SpatialDerivative) (n : Fin 3 → ℤ),
    (derivativeCoeff s m₀ k a n - a.symbol n • derivativeCoeff s m₀ k none n).ker

theorem isClosed_phaseSobolevSubmodule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed (phaseSobolevSubmodule s m₀ k : Set (PhaseDerivativeProduct s m₀ k)) := by
  unfold phaseSobolevSubmodule
  simp only [Submodule.coe_iInf]
  change IsClosed (⋂ (a : SpatialDerivative) (n : Fin 3 → ℤ),
    ((derivativeCoeff s m₀ k a n - a.symbol n • derivativeCoeff s m₀ k none n).ker :
      Set (PhaseDerivativeProduct s m₀ k)))
  exact isClosed_iInter fun a => isClosed_iInter fun n =>
    (derivativeCoeff s m₀ k a n - a.symbol n • derivativeCoeff s m₀ k none n).isClosed_ker

/-- The phase Sobolev space. At velocity order zero this is the complex version
of the paper's `Y_l`. At order `s` and weight `k + γ / 2` it is the space in (1.9). -/
def PhaseSobolev (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Type :=
  ↥(phaseSobolevSubmodule s m₀ k)

/-! The instances of the phase Sobolev space are declared once, by name, so that instance
search does not rebuild them through the submodule and `PiLp` structure at every use. -/

instance PhaseSobolev.instNormedAddCommGroup (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup (PhaseSobolev s m₀ k) :=
  inferInstanceAs (NormedAddCommGroup (↥(phaseSobolevSubmodule s m₀ k)))

instance PhaseSobolev.instInnerProductSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℂ (PhaseSobolev s m₀ k) :=
  inferInstanceAs (InnerProductSpace ℂ (↥(phaseSobolevSubmodule s m₀ k)))

instance PhaseSobolev.instNormedSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℂ (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instInnerProductSpace s m₀ k).toNormedSpace

instance PhaseSobolev.instModule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Module ℂ (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instNormedSpace s m₀ k).toModule

/-- The real structure obtained by restricting scalars, as on the underlying submodule. -/
instance PhaseSobolev.instNormedSpaceReal (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ (PhaseSobolev s m₀ k) :=
  inferInstanceAs (NormedSpace ℝ (↥(phaseSobolevSubmodule s m₀ k)))

instance PhaseSobolev.instModuleReal (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Module ℝ (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instNormedSpaceReal s m₀ k).toModule

instance PhaseSobolev.instAddCommGroup (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    AddCommGroup (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instNormedAddCommGroup s m₀ k).toAddCommGroup

instance PhaseSobolev.instNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Norm (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instNormedAddCommGroup s m₀ k).toNorm

instance PhaseSobolev.instSeminormedAddCommGroup (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    SeminormedAddCommGroup (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instNormedAddCommGroup s m₀ k).toSeminormedAddCommGroup

instance PhaseSobolev.instAddCommMonoid (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    AddCommMonoid (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instAddCommGroup s m₀ k).toAddCommMonoid

instance PhaseSobolev.instSub (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Sub (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instAddCommGroup s m₀ k).toSub

instance PhaseSobolev.instNeg (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Neg (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instAddCommGroup s m₀ k).toNeg

instance PhaseSobolev.instSMul (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : SMul ℂ (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instModule s m₀ k).toSMul

instance PhaseSobolev.instInner (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Inner ℂ (PhaseSobolev s m₀ k) :=
  (PhaseSobolev.instInnerProductSpace s m₀ k).toInner

instance instCompletePhaseSobolev (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    CompleteSpace (PhaseSobolev s m₀ k) :=
  have : CompleteSpace (↥(phaseSobolevSubmodule s m₀ k)) :=
    (isClosed_phaseSobolevSubmodule s m₀ k).completeSpace_coe
  inferInstanceAs (CompleteSpace (↥(phaseSobolevSubmodule s m₀ k)))

/-! ### The underlying field of spatial derivatives -/

/-- The field of spatial derivatives underlying a phase Sobolev field. -/
def PhaseSobolev.val {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev s m₀ k) :
    PhaseDerivativeProduct s m₀ k :=
  Subtype.val (p := fun x => x ∈ phaseSobolevSubmodule s m₀ k) f

/-- The underlying field satisfies the derivative relations. -/
theorem PhaseSobolev.property {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev s m₀ k) :
    f.val ∈ phaseSobolevSubmodule s m₀ k :=
  Subtype.property (p := fun x => x ∈ phaseSobolevSubmodule s m₀ k) f

/-- A field of spatial derivatives satisfying the derivative relations. -/
def PhaseSobolev.mk {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (x : PhaseDerivativeProduct s m₀ k)
    (hx : x ∈ phaseSobolevSubmodule s m₀ k) : PhaseSobolev s m₀ k :=
  ⟨x, hx⟩

@[simp]
theorem PhaseSobolev.val_mk {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (x : PhaseDerivativeProduct s m₀ k)
    (hx : x ∈ phaseSobolevSubmodule s m₀ k) : (PhaseSobolev.mk x hx).val = x :=
  rfl

@[ext]
theorem PhaseSobolev.ext {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} {f g : PhaseSobolev s m₀ k}
    (h : f.val = g.val) : f = g :=
  Subtype.ext h

theorem PhaseSobolev.val_injective {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} :
    Function.Injective (PhaseSobolev.val : PhaseSobolev s m₀ k → _) :=
  fun _ _ => PhaseSobolev.ext

@[simp] theorem PhaseSobolev.val_zero {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} :
    (0 : PhaseSobolev s m₀ k).val = 0 := rfl
@[simp] theorem PhaseSobolev.val_add {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f g : PhaseSobolev s m₀ k) :
    (f + g).val = f.val + g.val := rfl
@[simp] theorem PhaseSobolev.val_sub {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f g : PhaseSobolev s m₀ k) :
    (f - g).val = f.val - g.val := rfl
@[simp] theorem PhaseSobolev.val_neg {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev s m₀ k) :
    (-f).val = -f.val := rfl
@[simp] theorem PhaseSobolev.val_smul {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (c : ℂ)
    (f : PhaseSobolev s m₀ k) :
    (c • f).val = (c • f.val : PhaseDerivativeProduct s m₀ k) := rfl

theorem PhaseSobolev.norm_def {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev s m₀ k) :
    ‖f‖ = ‖f.val‖ := rfl

theorem PhaseSobolev.inner_def {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f g : PhaseSobolev s m₀ k) :
    inner ℂ f g = inner ℂ f.val g.val := rfl

/-- The inclusion of the phase Sobolev space into the product of its derivative fields. -/
def PhaseSobolev.valL (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    PhaseSobolev s m₀ k →L[ℂ] PhaseDerivativeProduct s m₀ k :=
  (phaseSobolevSubmodule s m₀ k).subtypeL

@[simp]
theorem PhaseSobolev.valL_apply {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev s m₀ k) :
    PhaseSobolev.valL s m₀ k f = f.val := rfl

/-- The spatial derivative of the requested order. `none` recovers the function itself. -/
def PhaseSobolev.derivative {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (a : SpatialDerivative) :
    PhaseSobolev s m₀ k →L[ℂ] PhaseL2 s (derivativeWeight m₀ k a) :=
  (PiLp.proj 2 (𝕜 := ℂ)
    (fun a : SpatialDerivative => PhaseL2 s (derivativeWeight m₀ k a)) a).comp
    (PhaseSobolev.valL s m₀ k)

theorem PhaseSobolev.norm_sq_eq {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev s m₀ k) :
    ‖f‖ ^ 2 = ∑ a : SpatialDerivative, ‖f.derivative a‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ f.val

/-- The spatial Fourier derivative relation in the ambient distribution space. -/
theorem PhaseSobolev.toDistribution_phaseFourierCoeff_derivative {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : PhaseSobolev s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a)).toDistribution =
      a.symbol n •
        (phaseFourierCoeff s (derivativeWeight m₀ k none) n
          (f.derivative none)).toDistribution := by
  have ha := (Submodule.mem_iInf _).mp f.property a
  have hn := (Submodule.mem_iInf _).mp ha n
  have hz : derivativeCoeff s m₀ k a n f.val - a.symbol n • derivativeCoeff s m₀ k none n f.val =
      0 := hn
  have he := congrArg
    (WeightedBesselPotentialSpace.toDistribution (E := Vel 3) (F := ℂ)
      (m := s) (ℓ := k - 2 * m₀) (p := 2)) (sub_eq_zero.mp hz)
  change
    (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
      (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a))).toDistribution =
    (a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ
      (commonWeight_le m₀ k none)
      (phaseFourierCoeff s (derivativeWeight m₀ k none) n
        (f.derivative none))).toDistribution at he
  exact he.trans (WeightedBesselPotentialSpace.toDistribution_smul _ _)

/-- The distribution of a phase Sobolev field is determined by its zeroth-order component. -/
theorem PhaseSobolev.derivative_none_injective (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Function.Injective (PhaseSobolev.derivative (s := s) (m₀ := m₀) (k := k) none) := by
  intro f g h
  apply Subtype.ext
  apply PiLp.ext
  intro a
  change f.derivative a = g.derivative a
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k a)
  funext n
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [f.toDistribution_phaseFourierCoeff_derivative a n,
    g.toDistribution_phaseFourierCoeff_derivative a n, h]

/-- A real phase Sobolev field has real-valued velocity distributions almost everywhere in space. -/
def PhaseSobolev.IsReal {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev s m₀ k) : Prop :=
  ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
    (f.derivative a x).toDistribution.IsReal

theorem phaseFourierCoeff_mode (s w : ℝ) (n j : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) :
    phaseFourierCoeff s w j (UnitAddTorus.mFourierModeLp n u) = if n = j then u else 0 := by
  classical
  let L := UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3)
    (H := WeightedBesselPotentialSpace (Vel 3) ℂ s w 2)
  have he : UnitAddTorus.mFourierModeLp n u = L.linearIsometryEquiv.symm (lp.single 2 n u) := by
    rw [L.linearIsometryEquiv_symm_apply_single]
  rw [he]
  change L.linearIsometryEquiv (L.linearIsometryEquiv.symm (lp.single 2 n u)) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  by_cases h : n = j
  · subst j
    simp
  · rw [if_neg h]
    exact lp.single_apply_ne
      (E := fun _ : Fin 3 → ℤ => WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) 2 n u (Ne.symm h)

/-- The single spatial Fourier mode of a phase Sobolev field, in the original
derivative-dependent velocity weights. -/
def PhaseSobolev.spatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev s m₀ k)
    (n : Fin 3 → ℤ) : PhaseSobolev s m₀ k := by
  classical
  let c (a : SpatialDerivative) := phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a)
  let p : PhaseDerivativeProduct s m₀ k := WithLp.toLp 2 (fun a => UnitAddTorus.mFourierModeLp n (c
      a))
  refine ⟨p, ?_⟩
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro j
  apply sub_eq_zero.mpr
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a))
      (phaseFourierCoeff s (derivativeWeight m₀ k a) j (UnitAddTorus.mFourierModeLp n (c a))) =
    a.symbol j •
      (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none))
        (phaseFourierCoeff s (derivativeWeight m₀ k none) j
          (UnitAddTorus.mFourierModeLp n (c none)))
  simp only [phaseFourierCoeff_mode]
  by_cases h : n = j
  · subst j
    simp only [if_true]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simpa only [WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
      WeightedBesselPotentialSpace.toDistribution_smul] using
        f.toDistribution_phaseFourierCoeff_derivative a n
  · simp [if_neg h]

set_option synthInstance.maxHeartbeats 100000 in
/-- Finite spatial Fourier sums converge in the full phase Sobolev field norm.
Each derivative stays in its own velocity space during this approximation. -/
theorem PhaseSobolev.hasSum_spatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : PhaseSobolev s m₀ k) : HasSum f.spatialMode f := by
  classical
  have hcomp (a : SpatialDerivative) : HasSum (fun n => (f.spatialMode n).derivative a)
      (f.derivative a) := by
    let L := UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3)
      (H := WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k a) 2)
    let U := L.linearIsometryEquiv
    have h := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top (U (f.derivative a))).map
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap U.symm.continuous
    change HasSum (fun n => U.symm (lp.single 2 n (U (f.derivative a) n)))
      (U.symm (U (f.derivative a))) at h
    have he (n : Fin 3 → ℤ) : U.symm (lp.single 2 n (U (f.derivative a) n)) =
        (f.spatialMode n).derivative a := by
      change L.linearIsometryEquiv.symm (lp.single 2 n (U (f.derivative a) n)) = _
      rw [L.linearIsometryEquiv_symm_apply_single]
      rfl
    simpa only [he, U.symm_apply_apply] using h
  change Filter.Tendsto (fun B : Finset (Fin 3 → ℤ) => ∑ n ∈ B, f.spatialMode n) _ (𝓝 f)
  apply tendsto_subtype_rng.mpr
  apply (PiLp.homeomorph (2 : ℝ≥0∞) _).isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.2
  intro a
  change Filter.Tendsto (fun B : Finset (Fin 3 → ℤ) =>
    PhaseSobolev.derivative a (∑ n ∈ B, f.spatialMode n)) _ (𝓝 (f.derivative a))
  simp only [map_sum]
  exact hcomp a

/-- A phase component whose Fourier coefficients vanish outside a finite
set is exactly the corresponding finite Fourier sum. -/
theorem PhaseSobolev.derivative_eq_sum_spatialMode {s k : ℝ} {m₀ : ℝ≥0}
    (f : PhaseSobolev s m₀ k) (a : SpatialDerivative) (D : Finset (Fin 3 → ℤ))
    (hD : ∀ n ∉ D, phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a) = 0) :
    f.derivative a = ∑ n ∈ D, (f.spatialMode n).derivative a := by
  classical
  let w := derivativeWeight m₀ k a
  apply phaseFourierCoeff_injective s w
  funext n
  change phaseFourierCoeff s w n (f.derivative a) =
    phaseFourierCoeff s w n (∑ j ∈ D, (f.spatialMode j).derivative a)
  rw [map_sum (phaseFourierCoeff s w n)]

  have h (j : Fin 3 → ℤ) :
      phaseFourierCoeff s w n ((f.spatialMode j).derivative a) =
        if j = n then phaseFourierCoeff s w j (f.derivative a) else 0 :=
    phaseFourierCoeff_mode s w j n _
  simp only [h, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · exact hD n hn

/-- `derivativeWeight m₀ k a` is bounded above by `derivativeWeight m₀ k none`. -/
private theorem derivativeWeight_le_none (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative) :
    derivativeWeight m₀ k a ≤ derivativeWeight m₀ k none := by
  simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
  exact sub_le_self _ (mul_nonneg m₀.property (Nat.cast_nonneg _))

/-- Construct a phase Sobolev field from one Fourier mode with a prescribed velocity
coefficient. Differentiation in space only multiplies the velocity coefficient. -/
def PhaseSobolev.singleSpatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (n : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2) :
    PhaseSobolev s m₀ k := by
  classical
  let c (a : SpatialDerivative) := a.symbol n •
    WeightedBesselPotentialSpace.inclusionWeight ℂ (derivativeWeight_le_none m₀ k a) u
  let p : PhaseDerivativeProduct s m₀ k := WithLp.toLp 2 (fun a => UnitAddTorus.mFourierModeLp n (c
      a))
  refine ⟨p, ?_⟩
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro j
  apply sub_eq_zero.mpr
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a))
      (phaseFourierCoeff s (derivativeWeight m₀ k a) j (UnitAddTorus.mFourierModeLp n (c a))) =
    a.symbol j •
      (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none))
        (phaseFourierCoeff s (derivativeWeight m₀ k none) j
          (UnitAddTorus.mFourierModeLp n (c none)))
  simp only [phaseFourierCoeff_mode]
  by_cases h : n = j
  · subst j
    simp only [if_true]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [c, WeightedBesselPotentialSpace.toDistribution_smul,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight, SpatialDerivative.symbol,
      one_smul]
  · simp [if_neg h]

/-- The mode constructor recovers its prescribed top coefficient and
has zero top coefficients at every other frequency. -/
theorem PhaseSobolev.phaseFourierCoeff_singleSpatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (n j : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2) :
    phaseFourierCoeff s (derivativeWeight m₀ k none) j
      ((PhaseSobolev.singleSpatialMode n u).derivative none) = if n = j then u else 0 := by
  have h : WeightedBesselPotentialSpace.inclusionWeight ℂ
      (derivativeWeight_le_none m₀ k none) u = u := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  change phaseFourierCoeff s (derivativeWeight m₀ k none) j (UnitAddTorus.mFourierModeLp n
    (SpatialDerivative.symbol none n • WeightedBesselPotentialSpace.inclusionWeight ℂ
      (derivativeWeight_le_none m₀ k none) u)) = _
  rw [h, SpatialDerivative.symbol, one_smul, phaseFourierCoeff_mode]

theorem continuous_singleSpatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (n : Fin 3 → ℤ) :
    Continuous (PhaseSobolev.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n) := by
  let c (a : SpatialDerivative)
      (u : WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2) :=
    a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ (derivativeWeight_le_none m₀ k a) u
  have hc (a : SpatialDerivative) : Continuous (c a) := by
    exact (WeightedBesselPotentialSpace.inclusionWeight ℂ
      (derivativeWeight_le_none m₀ k a) :
      WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2 →L[ℂ] _).continuous
        |>.const_smul (a.symbol n)
  have hp : Continuous (fun u => (WithLp.toLp 2 fun a => UnitAddTorus.mFourierModeLp n (c a u)) :
      _ → PhaseDerivativeProduct s m₀ k) := by
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (UnitAddTorus.mFourierModeLp n).continuous.comp (hc a))
  exact hp.subtype_mk _

theorem PhaseSobolev.spatialMode_eq_singleSpatialMode {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : PhaseSobolev s m₀ k) (n : Fin 3 → ℤ) :
    f.spatialMode n = PhaseSobolev.singleSpatialMode n
      (phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.derivative none)) := by
  apply PhaseSobolev.derivative_none_injective s m₀ k
  let u := phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.derivative none)
  change UnitAddTorus.mFourierModeLp n u = UnitAddTorus.mFourierModeLp n
    ((SpatialDerivative.symbol none n) •
      WeightedBesselPotentialSpace.inclusionWeight ℂ (derivativeWeight_le_none m₀ k none) u)
  congr 1
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simp only [SpatialDerivative.symbol, one_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight]

/-- Finite sums of periodic modes with Schwartz velocity coefficients are
dense in the full phase Sobolev space, including all the derivative weights. -/
theorem PhaseSobolev.dense_span_schwartz_modes (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Dense (↑(Submodule.span ℂ {f : PhaseSobolev s m₀ k | ∃ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
      f = PhaseSobolev.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ)}) :
        Set (PhaseSobolev s m₀ k)) := by
  let S₀ := {f : PhaseSobolev s m₀ k | ∃ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
    f = PhaseSobolev.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ)}
  let P := Submodule.span ℂ S₀
  haveI : ContinuousAdd (PhaseSobolev s m₀ k) :=
    @IsTopologicalAddGroup.toContinuousAdd _ _ _ SeminormedAddCommGroup.toIsTopologicalAddGroup
  haveI : ContinuousConstSMul ℂ (PhaseSobolev s m₀ k) :=
    UniformContinuousConstSMul.instContinuousConstSMul ℂ _
  let Pc := P.topologicalClosure
  have hPc : IsClosed (Pc : Set (PhaseSobolev s m₀ k)) := P.isClosed_topologicalClosure
  intro f
  change f ∈ closure (P : Set _)
  have hmode (n : Fin 3 → ℤ) : f.spatialMode n ∈ Pc := by
    rw [f.spatialMode_eq_singleSpatialMode n]
    let L := PhaseSobolev.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n
    let T := Set.range (WeightedBesselPotentialSpace.ofSchwartz : 𝓢(Vel 3, ℂ) →
      WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k none) 2)
    have hT : Dense T := WeightedBesselPotentialSpace.denseRange_ofSchwartz (by norm_num)
    apply closure_mono (s := L '' T) ?_
      (image_closure_subset_closure_image (continuous_singleSpatialMode n) ⟨_, hT _, rfl⟩)
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨n, φ, rfl⟩
  have hsum (B : Finset (Fin 3 → ℤ)) : (∑ n ∈ B, f.spatialMode n) ∈ Pc :=
    Submodule.sum_mem _ fun n _ => hmode n
  exact hPc.mem_of_tendsto f.hasSum_spatialMode
    (Filter.Eventually.of_forall hsum)

/-- `phaseFourierCoeff t z n (A.compLpL 2 volume f)` equals `A (phaseFourierCoeff s w n f)`. -/
theorem phaseFourierCoeff_compLp {s t w z : ℝ}
    (A : WeightedBesselPotentialSpace (Vel 3) ℂ s w 2 →L[ℂ]
      WeightedBesselPotentialSpace (Vel 3) ℂ t z 2)
    (f : PhaseL2 s w) (n : Fin 3 → ℤ) :
    phaseFourierCoeff t z n (A.compLpL 2 volume f) = A (phaseFourierCoeff s w n f) := by
  rw [phaseFourierCoeff_eq, phaseFourierCoeff_eq]
  unfold UnitAddTorus.mFourierCoeff
  have hi := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hj : Integrable (fun x : Position => UnitAddTorus.mFourier (-n) x • f x) := by
    refine hi.norm.mono' ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.smul
      hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have h := ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-n)) x
    rw [UnitAddTorus.mFourier_norm] at h
    exact (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) h)
  rw [← A.integral_comp_comm hj]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLpL f] with x hx
  rw [hx, map_smul]

variable {s t k l : ℝ} {m₀ : ℝ≥0}

/-- The velocity inclusion lowering regularity and weight for a fixed derivative index. -/
private def inclusionVelocity (hs : s ≤ t) (hk : k ≤ l) (a : SpatialDerivative) :
    WeightedBesselPotentialSpace (Vel 3) ℂ t (derivativeWeight m₀ l a) 2 →L[ℂ]
      WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k a) 2 :=
  (WeightedBesselPotentialSpace.inclusionWeight ℂ (sub_le_sub_right hk _)).comp
    (WeightedBesselPotentialSpace.inclusion ℂ hs)

/-- If `s ≤ t` and `k ≤ l`, then `(inclusionVelocity hs hk a u).toDistribution` equals
`u.toDistribution`. -/
private theorem toDistribution_inclusionVelocity (hs : s ≤ t) (hk : k ≤ l)
    (a : SpatialDerivative)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ t (derivativeWeight m₀ l a) 2) :
    (inclusionVelocity hs hk a u).toDistribution = u.toDistribution := by
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ (sub_le_sub_right hk _)
    (WeightedBesselPotentialSpace.inclusion ℂ hs u)).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  exact WeightedBesselPotentialSpace.toDistribution_inclusion hs u

/-- Inclusion of phase Sobolev fields under a decrease of velocity order and velocity
weight. The inclusion preserves the velocity distribution in every component. -/
def PhaseSobolev.inclusion (hs : s ≤ t) (hk : k ≤ l) :
    PhaseSobolev t m₀ l →L[ℂ] PhaseSobolev s m₀ k := by
  let A (a : SpatialDerivative) :
      PhaseL2 t (derivativeWeight m₀ l a) →L[ℂ] PhaseL2 s (derivativeWeight m₀ k a) :=
    (inclusionVelocity (m₀ := m₀) hs hk a).compLpL 2 (volume : Measure Position)
  let U : PhaseSobolev t m₀ l →L[ℂ] PhaseDerivativeProduct s m₀ k :=
    (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a => (A a).comp (PhaseSobolev.derivative a))
  refine U.codRestrict _ fun f => ?_
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro n
  apply sub_eq_zero.mpr
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
      (phaseFourierCoeff s _ n (A a (f.derivative a)))) =
    a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none)
      (phaseFourierCoeff s _ n (A none (f.derivative none)))
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simp only [A, phaseFourierCoeff_compLp, WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight, toDistribution_inclusionVelocity]
  exact f.toDistribution_phaseFourierCoeff_derivative a n

theorem PhaseSobolev.toDistribution_derivative_inclusion (hs : s ≤ t) (hk : k ≤ l)
    (f : PhaseSobolev t m₀ l) (a : SpatialDerivative) :
    ∀ᵐ x : Position ∂volume,
      (((PhaseSobolev.inclusion hs hk f).derivative a) x).toDistribution =
        (f.derivative a x).toDistribution := by
  change ∀ᵐ x : Position ∂volume, (((inclusionVelocity hs hk a).compLpL 2 volume
    (f.derivative a)) x).toDistribution = _
  filter_upwards [(inclusionVelocity hs hk a).coeFn_compLpL (f.derivative a)] with x hx
  rw [hx, toDistribution_inclusionVelocity]

theorem PhaseSobolev.toDistribution_coeff_inclusion (hs : s ≤ t) (hk : k ≤ l)
    (f : PhaseSobolev t m₀ l) (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    (phaseFourierCoeff s _ n ((PhaseSobolev.inclusion hs hk f).derivative a)).toDistribution =
      (phaseFourierCoeff t _ n (f.derivative a)).toDistribution := by
  change (phaseFourierCoeff s _ n ((inclusionVelocity hs hk a).compLpL 2 volume
    (f.derivative a))).toDistribution = _
  rw [phaseFourierCoeff_compLp, toDistribution_inclusionVelocity]

theorem PhaseSobolev.inclusion_injective (hs : s ≤ t) (hk : k ≤ l) :
    Function.Injective (PhaseSobolev.inclusion (m₀ := m₀) hs hk) := by
  intro f g h
  apply PhaseSobolev.derivative_none_injective t m₀ l
  apply phaseFourierCoeff_injective t (derivativeWeight m₀ l none)
  funext n
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [← PhaseSobolev.toDistribution_coeff_inclusion hs hk f none n,
    ← PhaseSobolev.toDistribution_coeff_inclusion hs hk g none n, h]

private theorem inclusion_singleSpatialMode (hs : s ≤ t) (hk : k ≤ l)
    (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)) :
    PhaseSobolev.inclusion hs hk (PhaseSobolev.singleSpatialMode (m₀ := m₀) n
      (WeightedBesselPotentialSpace.ofSchwartz φ)) =
        PhaseSobolev.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ) := by
  apply PhaseSobolev.derivative_none_injective s m₀ k
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
  funext j
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [PhaseSobolev.toDistribution_coeff_inclusion]
  change (phaseFourierCoeff t _ j (UnitAddTorus.mFourierModeLp n
    (SpatialDerivative.symbol none n • WeightedBesselPotentialSpace.inclusionWeight ℂ
      (derivativeWeight_le_none m₀ l none)
      (WeightedBesselPotentialSpace.ofSchwartz φ)))).toDistribution =
    (phaseFourierCoeff s _ j (UnitAddTorus.mFourierModeLp n
      (SpatialDerivative.symbol none n • WeightedBesselPotentialSpace.inclusionWeight ℂ
        (derivativeWeight_le_none m₀ k none)
        (WeightedBesselPotentialSpace.ofSchwartz φ)))).toDistribution
  classical
  by_cases hn : n = j
  · simp only [phaseFourierCoeff_mode, hn, if_true, SpatialDerivative.symbol, one_smul,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  · simp only [phaseFourierCoeff_mode, if_neg hn, WeightedBesselPotentialSpace.toDistribution_zero]

/-- Stronger phase Sobolev fields are dense in the weaker space, by the common
finite Fourier–Schwartz core. -/
theorem PhaseSobolev.inclusion_denseRange (hs : s ≤ t) (hk : k ≤ l) :
    DenseRange (PhaseSobolev.inclusion (m₀ := m₀) hs hk) := by
  let L := PhaseSobolev.inclusion (m₀ := m₀) hs hk
  have hS : {f : PhaseSobolev s m₀ k | ∃ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
      f = PhaseSobolev.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ)} ⊆
      (L.toLinearMap.range : Set _) := by
    rintro f ⟨n, φ, rfl⟩
    exact ⟨PhaseSobolev.singleSpatialMode n (WeightedBesselPotentialSpace.ofSchwartz φ),
      inclusion_singleSpatialMode hs hk n φ⟩
  exact (PhaseSobolev.dense_span_schwartz_modes s m₀ k).mono (Submodule.span_le.mpr hS)

/-- The Fourier projection used to regularize in space is contractive at
every velocity order and in all the derivative-dependent weights. -/
theorem PhaseSobolev.norm_sum_spatialMode_le (f : PhaseSobolev s m₀ k)
    (S : Finset (Fin 3 → ℤ)) : ‖∑ n ∈ S, f.spatialMode n‖ ≤ ‖f‖ := by
  classical
  let g := ∑ n ∈ S, f.spatialMode n
  have hcomp (a : SpatialDerivative) : ‖g.derivative a‖ ^ 2 ≤ ‖f.derivative a‖ ^ 2 := by
    let c (n : Fin 3 → ℤ) := phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a)
    let d (n : Fin 3 → ℤ) := phaseFourierCoeff s (derivativeWeight m₀ k a) n (g.derivative a)
    have he (j : Fin 3 → ℤ) : d j = if j ∈ S then c j else 0 := by
      unfold d g
      simp only [map_sum]
      change (∑ n ∈ S, phaseFourierCoeff s _ j (UnitAddTorus.mFourierModeLp n (c n))) = _
      simp only [phaseFourierCoeff_mode, Finset.sum_ite_eq']
    have hsum (u : PhaseL2 s (derivativeWeight m₀ k a)) :
        HasSum (fun n => ‖phaseFourierCoeff s _ n u‖ ^ 2) (‖u‖ ^ 2) := by
      simpa only [phaseFourierCoeff_eq] using UnitAddTorus.hasSum_sq_norm_mFourierCoeff u
    calc
      _ = ∑' n, ‖d n‖ ^ 2 := (hsum (g.derivative a)).tsum_eq.symm
      _ = ∑ n ∈ S, ‖d n‖ ^ 2 := tsum_eq_sum (fun n hn => by simp [he, hn])
      _ = ∑ n ∈ S, ‖c n‖ ^ 2 := Finset.sum_congr rfl fun n hn => by rw [he, if_pos hn]
      _ ≤ ‖f.derivative a‖ ^ 2 :=
        ((hsum (f.derivative a)).summable.sum_le_tsum S fun _ _ => sq_nonneg _).trans_eq
          (hsum (f.derivative a)).tsum_eq
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖g‖ ^ 2 ≤ ‖f‖ ^ 2
  rw [g.norm_sq_eq, f.norm_sq_eq]
  exact Finset.sum_le_sum fun a _ => hcomp a

theorem PhaseSobolev.continuous_spatialMode (n : Fin 3 → ℤ) :
    Continuous (fun f : PhaseSobolev s m₀ k => f.spatialMode n) := by
  simp only [PhaseSobolev.spatialMode_eq_singleSpatialMode]
  exact (continuous_singleSpatialMode n).comp
    ((phaseFourierCoeff s (derivativeWeight m₀ k none) n).continuous.comp
      (PhaseSobolev.derivative none).continuous)

end KineticTheory.Boltzmann.AMSY
