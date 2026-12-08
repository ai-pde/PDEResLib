import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace

/-! # Real phase Sobolev fields

Reality of the velocity distributions is a closed real-linear condition on the phase Sobolev
space. The real fields form the real Hilbert space `RealPhaseSobolev`.
-/

open MeasureTheory PDEResLib Set
open scoped ENNReal NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Almost-everywhere membership in a closed set is a closed condition in `L²`. -/
theorem isClosed_ae_mem_Lp {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] {A : Set E} (hA : IsClosed A) :
    IsClosed {u : Lp E 2 ν | ∀ᵐ x ∂ν, u x ∈ A} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u v hu hconv
  have hn := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u v).mp hconv
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun n => Lp.aestronglyMeasurable (u n)) (Lp.aestronglyMeasurable v) hn
  obtain ⟨ns, _, h⟩ := hm.exists_seq_tendsto_ae
  have hu' : ∀ᵐ x ∂ν, ∀ j, u (ns j) x ∈ A := ae_all_iff.mpr fun j => hu (ns j)
  filter_upwards [h, hu'] with x hx hux
  exact hA.mem_of_tendsto hx (Filter.Eventually.of_forall hux)

theorem PhaseSobolev.isReal_zero (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    (0 : PhaseSobolev s m₀ k).IsReal := by
  intro a
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero
    (WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k a) 2)
    (2 : ℝ≥0∞) (volume : Measure Position)] with x hx
  change (⇑(0 : PhaseL2 s (derivativeWeight m₀ k a))) x = _ at hx
  rw [hx, Pi.zero_apply, WeightedBesselPotentialSpace.toDistribution_zero]
  exact TemperedDistribution.isReal_zero

theorem PhaseSobolev.IsReal.add {s k : ℝ} {m₀ : ℝ≥0} {f g : PhaseSobolev s m₀ k}
    (hf : f.IsReal) (hg : g.IsReal) : (f + g).IsReal := by
  intro a
  rw [map_add]
  filter_upwards [Lp.coeFn_add (f.derivative a) (g.derivative a), hf a, hg a] with x hx hfx hgx
  rw [hx, Pi.add_apply, WeightedBesselPotentialSpace.toDistribution_add]
  exact hfx.add hgx

theorem PhaseSobolev.IsReal.real_smul {s k : ℝ} {m₀ : ℝ≥0} {f : PhaseSobolev s m₀ k}
    (hf : f.IsReal) (r : ℝ) : (((r : ℂ) • f) : PhaseSobolev s m₀ k).IsReal := by
  intro a
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (r : ℂ) (f.derivative a), hf a] with x hx hfx
  rw [hx, Pi.smul_apply, WeightedBesselPotentialSpace.toDistribution_smul]
  exact hfx.real_smul r

private abbrev phaseSobolevModuleReal (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Module ℝ (PhaseSobolev s m₀ k) :=
  Module.restrictScalars ℝ ℂ (PhaseSobolev s m₀ k)

/-- The real linear subspace used as the domain for the viscous solution. -/
def PhaseSobolev.realSubmodule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    @Submodule ℝ (PhaseSobolev s m₀ k) _ _ (phaseSobolevModuleReal s m₀ k) where
  carrier := {f | f.IsReal}
  zero_mem' := PhaseSobolev.isReal_zero s m₀ k
  add_mem' hf hg := PhaseSobolev.IsReal.add hf hg
  smul_mem' r _ hf := PhaseSobolev.IsReal.real_smul hf r

/-- Reality of the velocity distributions is closed in the phase Sobolev field norm. -/
theorem PhaseSobolev.isClosed_isReal (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed {f : PhaseSobolev s m₀ k | f.IsReal} := by
  let A (a : SpatialDerivative) :=
    WeightedBesselPotentialSpace.realSubmodule (Vel 3) s (derivativeWeight m₀ k a)
  let B (a : SpatialDerivative) : Set (PhaseSobolev s m₀ k) :=
    {f | ∀ᵐ x : Position ∂volume, f.derivative a x ∈ A a}
  have h (a : SpatialDerivative) : IsClosed (B a) := by
    exact (isClosed_ae_mem_Lp (ν := (volume : Measure Position))
      (WeightedBesselPotentialSpace.isClosed_realSubmodule (E := Vel 3) s
        (derivativeWeight m₀ k a))).preimage
        (PhaseSobolev.derivative (s := s) (m₀ := m₀) (k := k) a).continuous
  have he : {f : PhaseSobolev s m₀ k | f.IsReal} = ⋂ a : SpatialDerivative, B a := by
    ext f
    rw [Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter h

instance PhaseSobolev.realSubmoduleInnerProductSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (PhaseSobolev.realSubmodule s m₀ k) := by
  letI : InnerProductSpace ℝ (PhaseSobolev s m₀ k) :=
    InnerProductSpace.rclikeToReal ℂ (PhaseSobolev s m₀ k)
  exact Submodule.innerProductSpace (PhaseSobolev.realSubmodule s m₀ k)

instance PhaseSobolev.realSubmoduleCompleteSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    CompleteSpace (PhaseSobolev.realSubmodule s m₀ k) :=
  (PhaseSobolev.isClosed_isReal s m₀ k).isComplete.completeSpace_coe

/-! ### The real phase Sobolev space as a type

The real fields form a closed real subspace of the complex phase Sobolev space. It is
given its own type, with its normed, inner product and completeness instances declared once
here, so that elaboration never searches for them through the submodule structure. -/

/-- The real phase Sobolev space of [11, §1]: phase Sobolev fields whose velocity
distributions are real almost everywhere in space. A real Hilbert space. -/
def RealPhaseSobolev (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Type :=
  PhaseSobolev.realSubmodule s m₀ k

namespace RealPhaseSobolev

variable {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}

instance instNormedAddCommGroup (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup (RealPhaseSobolev s m₀ k) :=
  inferInstanceAs (NormedAddCommGroup (PhaseSobolev.realSubmodule s m₀ k))

instance instInnerProductSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (RealPhaseSobolev s m₀ k) :=
  inferInstanceAs (InnerProductSpace ℝ (PhaseSobolev.realSubmodule s m₀ k))

instance instCompleteSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    CompleteSpace (RealPhaseSobolev s m₀ k) :=
  inferInstanceAs (CompleteSpace (PhaseSobolev.realSubmodule s m₀ k))

/-- The real field as a complex phase Sobolev field. -/
def toComplex (f : RealPhaseSobolev s m₀ k) : PhaseSobolev s m₀ k :=
  Subtype.val (p := fun g : PhaseSobolev s m₀ k => g.IsReal) f

/-- The inclusion of the real fields into the complex space, as a real continuous linear map. -/
def toComplexL (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    letI : Module ℝ (PhaseSobolev s m₀ k) := Module.restrictScalars ℝ ℂ _
    RealPhaseSobolev s m₀ k →L[ℝ] PhaseSobolev s m₀ k :=
  letI : Module ℝ (PhaseSobolev s m₀ k) := Module.restrictScalars ℝ ℂ _
  (PhaseSobolev.realSubmodule s m₀ k).subtypeL

/-- A complex field with real velocity distributions, as a real field. -/
def ofReal (f : PhaseSobolev s m₀ k) (hf : f.IsReal) : RealPhaseSobolev s m₀ k :=
  ⟨f, hf⟩

@[simp]
theorem toComplex_ofReal (f : PhaseSobolev s m₀ k) (hf : f.IsReal) :
    toComplex (ofReal f hf) = f :=
  rfl

theorem isReal_toComplex (f : RealPhaseSobolev s m₀ k) : (toComplex f).IsReal :=
  Subtype.property (p := fun g : PhaseSobolev s m₀ k => g.IsReal) f

theorem toComplex_injective : Function.Injective (toComplex : RealPhaseSobolev s m₀ k → _) :=
  Subtype.val_injective

@[simp]
theorem norm_toComplex (f : RealPhaseSobolev s m₀ k) : ‖toComplex f‖ = ‖f‖ :=
  rfl

theorem isometry_toComplex : Isometry (toComplex : RealPhaseSobolev s m₀ k → _) :=
  AddMonoidHomClass.isometry_of_norm (toComplexL s m₀ k) fun f => norm_toComplex f

/-- A path of complex fields that is real almost everywhere has a real representative. -/
theorem exists_ae_eq_toComplex {ν : Measure ℝ} {f : ℝ → PhaseSobolev s m₀ k}
    (h : ∀ᵐ t ∂ν, (f t).IsReal) :
    ∃ g : ℝ → RealPhaseSobolev s m₀ k, (fun t => toComplex (g t)) =ᵐ[ν] f := by
  classical
  refine ⟨fun t => if ht : (f t).IsReal then ofReal (f t) ht else 0, ?_⟩
  filter_upwards [h] with t ht
  simp only [dif_pos ht, toComplex_ofReal]

@[ext]
theorem ext {f g : RealPhaseSobolev s m₀ k} (h : toComplex f = toComplex g) : f = g :=
  toComplex_injective h

theorem continuous_toComplex : Continuous (toComplex : RealPhaseSobolev s m₀ k → _) :=
  isometry_toComplex.continuous

/-- A map into the real fields is continuous when its complex fields are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → RealPhaseSobolev s m₀ k} :
    Continuous g ↔ Continuous fun x => toComplex (g x) :=
  isometry_toComplex.isUniformInducing.isInducing.continuous_iff

/-- The real field as an element of the real submodule of the complex space. -/
def toSubmodule (f : RealPhaseSobolev s m₀ k) : PhaseSobolev.realSubmodule s m₀ k :=
  f

/-- An element of the real submodule of the complex space, as a real field. -/
def ofSubmodule (f : PhaseSobolev.realSubmodule s m₀ k) : RealPhaseSobolev s m₀ k :=
  f

/-- A continuous real-linear map into the complex fields with real values, as a continuous
linear map into the real fields. -/
def mkCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → PhaseSobolev s m₀ k)
    (hreal : ∀ x, (g x).IsReal) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (r : ℝ) x, g (r • x) = (r : ℂ) • g x) (hcont : Continuous g) :
    E →L[ℝ] RealPhaseSobolev s m₀ k where
  toFun x := ofReal (g x) (hreal x)
  map_add' x y := ext (hadd x y)
  map_smul' r x := ext (hsmul r x)
  cont := continuous_iff.mpr hcont

/-- A complex operator between phase Sobolev spaces that preserves reality, restricted to the
real fields. -/
def restrictL {s' k' : ℝ} {m₀' : ℝ≥0} (A : PhaseSobolev s m₀ k →L[ℂ] PhaseSobolev s' m₀' k')
    (hA : ∀ f, f.IsReal → (A f).IsReal) :
    RealPhaseSobolev s m₀ k →L[ℝ] RealPhaseSobolev s' m₀' k' :=
  mkCLM (fun f => A (toComplex f)) (fun f => hA _ (isReal_toComplex f))
    (fun _ _ => A.map_add _ _) (fun r _ => A.map_smul (r : ℂ) _)
    (A.continuous.comp continuous_toComplex)

/-- A complex continuous linear map on the phase Sobolev space, applied to the real fields. -/
def compL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : PhaseSobolev s m₀ k →L[ℂ] F) : RealPhaseSobolev s m₀ k →L[ℝ] F where
  toFun f := A (toComplex f)
  map_add' _ _ := A.map_add _ _
  map_smul' r _ := (A.map_smul (r : ℂ) _).trans (Complex.coe_smul r _)
  cont := A.continuous.comp continuous_toComplex

@[simp]
theorem compL_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : PhaseSobolev s m₀ k →L[ℂ] F) (f : RealPhaseSobolev s m₀ k) :
    compL A f = A (toComplex f) :=
  rfl

end RealPhaseSobolev

end KineticTheory.Boltzmann.AMSY
