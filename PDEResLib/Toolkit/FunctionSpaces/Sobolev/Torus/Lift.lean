import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.L2
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.PoissonSummation

/-!
# Periodic lifts of functions on the torus

The quotient map `π : ℝᵈ → 𝕋ᵈ = ℝᵈ/ℤᵈ` (`TorusSobolev.toTorus`, on `EuclideanSpace ℝ d`) and the
measure theory of periodic lifts `ũ = u ∘ π` of functions `u` on the torus `UnitAddTorus d`
(normalized Haar measure, `open scoped PDEResLib.TorusSobolev`). This is the measure-theoretic
layer of the bridge between `Hˢ(𝕋ᵈ)` and the weak derivatives of the Sobolev core
(`Core/Torus/WeakDeriv.lean`).

## Main definitions

* `TorusSobolev.toTorus x = (xᵢ mod 1)ᵢ`, the quotient map `ℝᵈ → 𝕋ᵈ`;
* `TorusSobolev.cellRep θ`: the representative of `θ ∈ 𝕋ᵈ` in the unit cell `(0, 1]ᵈ`, a
  measurable section of `toTorus` (Mathlib's `UnitAddTorus.measurableEquivPiIoc`);
* `TorusSobolev.cellIndex x = (⌈xᵢ⌉ - 1)ᵢ ∈ ℤᵈ`, the index of the lattice cell `z + (0, 1]ᵈ`
  containing `x`, so that `x = cellRep (toTorus x) + z` (`cellRep_toTorus_add_latticePt`).

## Main statements

* `measurePreserving_cellRep_add`: `θ ↦ cellRep θ + z` maps the measure of `𝕋ᵈ` to Lebesgue
  measure on the cell `z + (0, 1]ᵈ`; consequently `setIntegral_cell_comp_toTorus`:
  `∫_{(0,1]ᵈ} F(π x) dx = ∫_{𝕋ᵈ} F`.
* `quasiMeasurePreserving_toTorus`: lifts of a.e. equal functions are a.e. equal
  (`comp_toTorus_ae_eq`).
* `memLp_comp_toTorus`, `locallyIntegrable_comp_toTorus`: the lift of `F ∈ Lᵖ(𝕋ᵈ)` lies in
  `Lᵖ(Ω)` for every bounded `Ω` (`Lᵖ_loc`).
* `integral_eq_integral_sum_cellRep` (**unfolding**): for `G` integrable on `ℝᵈ` and supported
  in the cells indexed by a finite `S ⊆ ℤᵈ`, `∫ G = ∫_{𝕋ᵈ} Σ_{z ∈ S} G(cellRep θ + z) dθ`.
* `exists_mFourierCoeff_eq_integral`: for `K ∈ L²(ℝᵈ)` with bounded support, the numbers
  `∫ e^{-2πi m·x} K(x) dx` are the Fourier coefficients of a function in `L²(𝕋ᵈ)` (the
  periodization of `K`).
* `inner_eq_tsum_mFourierCoeff` (Parseval): `⟪f, g⟫ = Σₘ conj(f̂(m)) ĝ(m)` in `L²(𝕋ᵈ)`.

## Implementation notes

The lattice points are `PoissonSummation.latticePt z = (zᵢ)ᵢ ∈ EuclideanSpace ℝ d`. The measure of
the torus is the scoped normalized Haar measure of `Core/Torus/Basic.lean`, which is the measure of
Mathlib's `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, so that
`UnitAddTorus.measurePreserving_equivPiIoc` applies directly.
-/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace PDEResLib

namespace TorusSobolev

variable {d : Type*} [Fintype d]

/-! ### The quotient map -/

/-- The quotient map `π : ℝᵈ → 𝕋ᵈ = ℝᵈ/ℤᵈ`, `π(x) = (xᵢ mod 1)ᵢ`. -/
def toTorus (x : EuclideanSpace ℝ d) : UnitAddTorus d := fun i ↦ (x i : UnitAddCircle)

omit [Fintype d] in
/-- `π(x)ᵢ = xᵢ mod 1`. -/
@[simp] theorem toTorus_apply (x : EuclideanSpace ℝ d) (i : d) :
    toTorus x i = (x i : UnitAddCircle) := rfl

omit [Fintype d] in
/-- `π` is continuous. -/
theorem continuous_toTorus : Continuous (toTorus : EuclideanSpace ℝ d → UnitAddTorus d) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (EuclideanSpace.proj i).continuous

omit [Fintype d] in
/-- `π` is measurable. -/
theorem measurable_toTorus [Finite d] :
    Measurable (toTorus : EuclideanSpace ℝ d → UnitAddTorus d) := by
  have := Fintype.ofFinite d
  exact continuous_toTorus.measurable

omit [Fintype d] in
/-- `π` is `ℤᵈ`-periodic. -/
@[simp] theorem toTorus_add_latticePt (x : EuclideanSpace ℝ d) (z : d → ℤ) :
    toTorus (x + PoissonSummation.latticePt z) = toTorus x := by
  funext i
  simp

omit [Fintype d] in
/-- `π x = π y` iff `y - x ∈ ℤᵈ`. -/
theorem toTorus_eq_toTorus_iff (x y : EuclideanSpace ℝ d) :
    toTorus x = toTorus y ↔ ∃ z : d → ℤ, y = x + PoissonSummation.latticePt z := by
  have h := PoissonSummation.proj_eq_iff x.ofLp y.ofLp
  change PoissonSummation.proj x.ofLp = PoissonSummation.proj y.ofLp ↔ _
  rw [h]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by ext i; simpa using congrFun hz i⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by ext i; simp⟩

/-! ### The unit cell -/

/-- The representative of `θ ∈ 𝕋ᵈ` in the unit cell `(0, 1]ᵈ`. -/
def cellRep (θ : UnitAddTorus d) : EuclideanSpace ℝ d :=
  WithLp.toLp 2 (measurableEquivPiIoc (0 : d → ℝ) θ : d → ℝ)

omit [Fintype d] in
/-- The coordinates of `cellRep θ` are the representatives of `θᵢ` in `(0, 1]`. -/
theorem cellRep_apply (θ : UnitAddTorus d) (i : d) :
    cellRep θ i = (AddCircle.equivIoc 1 0 (θ i) : ℝ) := by
  simp [cellRep]

omit [Fintype d] in
/-- `cellRep θ ∈ (0, 1]ᵈ`. -/
theorem cellRep_mem (θ : UnitAddTorus d) (i : d) : cellRep θ i ∈ Ioc (0 : ℝ) 1 := by
  rw [cellRep_apply]
  simpa using (AddCircle.equivIoc 1 0 (θ i)).property

omit [Fintype d] in
/-- `cellRep` is a section of `π`. -/
@[simp] theorem toTorus_cellRep (θ : UnitAddTorus d) : toTorus (cellRep θ) = θ := by
  funext i
  rw [toTorus_apply, cellRep_apply, AddCircle.coe_equivIoc]

omit [Fintype d] in
/-- `cellRep (π x) = x` for `x ∈ (0, 1]ᵈ`. -/
theorem cellRep_toTorus_of_mem {x : EuclideanSpace ℝ d} (hx : ∀ i, x i ∈ Ioc (0 : ℝ) 1) :
    cellRep (toTorus x) = x := by
  ext i
  rw [cellRep_apply, toTorus_apply]
  exact AddCircle.equivIoc_coe_of_mem (by simpa using hx i)

/-- The index `(⌈xᵢ⌉ - 1)ᵢ ∈ ℤᵈ` of the lattice cell `z + (0, 1]ᵈ` containing `x`. -/
def cellIndex (x : EuclideanSpace ℝ d) : d → ℤ := fun i ↦ ⌈x i⌉ - 1

omit [Fintype d] in
/-- `x` lies in the cell `z + (0, 1]ᵈ` iff `z` is its cell index. -/
theorem forall_mem_Ioc_iff_cellIndex_eq (x : EuclideanSpace ℝ d) (z : d → ℤ) :
    (∀ i, x i ∈ Ioc (z i : ℝ) (z i + 1)) ↔ cellIndex x = z := by
  simp only [funext_iff, cellIndex, mem_Ioc, sub_eq_iff_eq_add, Int.ceil_eq_iff, Int.cast_add,
    Int.cast_one, add_sub_cancel_right]

omit [Fintype d] in
/-- `x - z ∈ (0, 1]ᵈ` for the cell index `z` of `x`. -/
theorem sub_latticePt_cellIndex_mem (x : EuclideanSpace ℝ d) (i : d) :
    (x - PoissonSummation.latticePt (cellIndex x)) i ∈ Ioc (0 : ℝ) 1 := by
  have h := (forall_mem_Ioc_iff_cellIndex_eq x (cellIndex x)).2 rfl i
  simp only [PiLp.sub_apply, PoissonSummation.latticePt_apply, mem_Ioc] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Fintype d] in
/-- `x = cellRep (π x) + z` for the cell index `z` of `x`. -/
theorem cellRep_toTorus_add_latticePt (x : EuclideanSpace ℝ d) :
    cellRep (toTorus x) + PoissonSummation.latticePt (cellIndex x) = x := by
  have h := cellRep_toTorus_of_mem (sub_latticePt_cellIndex_mem x)
  have e : toTorus (x - PoissonSummation.latticePt (cellIndex x)) = toTorus x := by
    rw [← toTorus_add_latticePt _ (cellIndex x), sub_add_cancel]
  rw [e] at h
  rw [h, sub_add_cancel]

omit [Fintype d] in
/-- The cell index of `cellRep θ + z` is `z`. -/
@[simp] theorem cellIndex_cellRep_add (θ : UnitAddTorus d) (z : d → ℤ) :
    cellIndex (cellRep θ + PoissonSummation.latticePt z) = z := by
  refine (forall_mem_Ioc_iff_cellIndex_eq _ z).1 fun i ↦ ?_
  have h := cellRep_mem θ i
  simp only [PiLp.add_apply, PoissonSummation.latticePt_apply, mem_Ioc] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The lattice cell `z + (0, 1]ᵈ`. -/
private def cell (z : d → ℤ) : Set (EuclideanSpace ℝ d) := {x | cellIndex x = z}

omit [Fintype d] in
/-- `x` belongs to `cell z` if and only if for every `i`, `x i` belongs to `Ioc (z i : ℝ) (z i +
1)`. -/
private theorem mem_cell {z : d → ℤ} {x : EuclideanSpace ℝ d} :
    x ∈ cell z ↔ ∀ i, x i ∈ Ioc (z i : ℝ) (z i + 1) :=
  (forall_mem_Ioc_iff_cellIndex_eq x z).symm

omit [Fintype d] in
/-- `cell z` is measurable. -/
private theorem measurableSet_cell [Finite d] (z : d → ℤ) : MeasurableSet (cell z) := by
  have := Fintype.ofFinite d
  have : cell z = ⋂ i, (fun x : EuclideanSpace ℝ d ↦ x i) ⁻¹' Ioc (z i : ℝ) (z i + 1) := by
    ext x; simp [mem_cell]
  rw [this]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj i).continuous.measurable

omit [Fintype d] in
/-- The unit cell at `0` is the half-open unit cube. -/
private theorem cell_zero :
    cell (0 : d → ℤ) = {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
  ext x; simp [mem_cell]

omit [Fintype d] in
/-- `cellRep` is a measurable embedding. -/
theorem measurableEmbedding_cellRep [Finite d] :
    MeasurableEmbedding (cellRep : UnitAddTorus d → _) := by
  have := Fintype.ofFinite d
  have hs : MeasurableSet {x : d → ℝ | ∀ i, x i ∈ Ioc ((0 : d → ℝ) i) ((0 : d → ℝ) i + 1)} :=
    MeasurableSet.univ_pi' fun i ↦ measurableSet_Ioc
  exact (MeasurableEquiv.toLp 2 (d → ℝ)).measurableEmbedding.comp
    ((MeasurableEmbedding.subtypeVal hs).comp (measurableEquivPiIoc 0).measurableEmbedding)

/-- `cellRep` maps the measure of `𝕋ᵈ` to Lebesgue measure on `(0, 1]ᵈ`. -/
theorem measurePreserving_cellRep :
    MeasurePreserving (cellRep : UnitAddTorus d → _) volume
      (volume.restrict {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (0 : ℝ) 1}) := by
  have hs : MeasurableSet {x : d → ℝ | ∀ i, x i ∈ Ioc ((0 : d → ℝ) i) ((0 : d → ℝ) i + 1)} :=
    MeasurableSet.univ_pi' fun i ↦ measurableSet_Ioc
  have h2 : MeasurePreserving
      (Subtype.val : {x : d → ℝ // ∀ i, x i ∈ Ioc ((0 : d → ℝ) i) ((0 : d → ℝ) i + 1)} → _)
      (Measure.comap Subtype.val volume) (volume.restrict _) :=
    ⟨measurable_subtypeVal, map_comap_subtypeVal hs _⟩
  have h3 := (PiLp.volume_preserving_toLp d).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (d → ℝ)).measurableEmbedding
    {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (0 : ℝ) 1}
  have e : (WithLp.toLp 2 ⁻¹' {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (0 : ℝ) 1}) =
      {x : d → ℝ | ∀ i, x i ∈ Ioc ((0 : d → ℝ) i) ((0 : d → ℝ) i + 1)} := by
    ext x; simp
  rw [e] at h3
  exact h3.comp (h2.comp (measurePreserving_equivPiIoc 0))

omit [Fintype d] in
/-- `θ ↦ cellRep θ + z` is a measurable embedding. -/
theorem measurableEmbedding_cellRep_add [Finite d] (z : d → ℤ) :
    MeasurableEmbedding fun θ : UnitAddTorus d ↦ cellRep θ + PoissonSummation.latticePt z := by
  have := Fintype.ofFinite d
  exact (measurableEmbedding_addRight (PoissonSummation.latticePt z)).comp
    measurableEmbedding_cellRep

/-- `θ ↦ cellRep θ + z` maps the measure of `𝕋ᵈ` to Lebesgue measure on the cell
`z + (0, 1]ᵈ`. -/
theorem measurePreserving_cellRep_add (z : d → ℤ) :
    MeasurePreserving (fun θ : UnitAddTorus d ↦ cellRep θ + PoissonSummation.latticePt z) volume
      (volume.restrict {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (z i : ℝ) (z i + 1)}) := by
  have h := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ d))
    (PoissonSummation.latticePt z)).restrict_preimage_emb
    (measurableEmbedding_addRight (PoissonSummation.latticePt z))
    {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (z i : ℝ) (z i + 1)}
  have e : ((fun x ↦ x + PoissonSummation.latticePt z) ⁻¹'
      {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (z i : ℝ) (z i + 1)}) =
      {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, PiLp.add_apply, PoissonSummation.latticePt_apply,
      mem_Ioc]
    refine forall_congr' fun i ↦ ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e] at h
  exact h.comp measurePreserving_cellRep

/-- `(fun θ : UnitAddTorus d ↦ cellRep θ + PoissonSummation.latticePt z)` pushes `volume` forward
to `volume.restrict (cell z)`. -/
private theorem measurePreserving_cellRep_add' (z : d → ℤ) :
    MeasurePreserving (fun θ : UnitAddTorus d ↦ cellRep θ + PoissonSummation.latticePt z) volume
      (volume.restrict (cell z)) := by
  have e : cell z = {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (z i : ℝ) (z i + 1)} := by
    ext x; exact mem_cell
  rw [e]
  exact measurePreserving_cellRep_add z

/-- `∫_{𝕋ᵈ} G(cellRep θ + z) dθ = ∫_{z + (0,1]ᵈ} G`. -/
theorem integral_comp_cellRep_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z : d → ℤ) (G : EuclideanSpace ℝ d → F) :
    ∫ θ, G (cellRep θ + PoissonSummation.latticePt z) =
      ∫ x in {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (z i : ℝ) (z i + 1)}, G x :=
  (measurePreserving_cellRep_add z).integral_comp (measurableEmbedding_cellRep_add z) G

/-- `∫_{(0,1]ᵈ} F(π x) dx = ∫_{𝕋ᵈ} F`: the lift of a function on the torus, integrated over the
unit cell. -/
theorem setIntegral_cell_comp_toTorus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : UnitAddTorus d → F) :
    ∫ x in {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (0 : ℝ) 1}, f (toTorus x) = ∫ θ, f θ := by
  rw [← measurePreserving_cellRep.integral_comp measurableEmbedding_cellRep]
  simp

/-- `∫⁻_{(0,1]ᵈ} F(π x) dx = ∫⁻_{𝕋ᵈ} F`. -/
theorem setLIntegral_cell_comp_toTorus (f : UnitAddTorus d → ℝ≥0∞) :
    ∫⁻ x in {x : EuclideanSpace ℝ d | ∀ i, x i ∈ Ioc (0 : ℝ) 1}, f (toTorus x) = ∫⁻ θ, f θ := by
  rw [← measurePreserving_cellRep.lintegral_comp_emb measurableEmbedding_cellRep]
  simp

/-- The lattice cell of `z` has the measure of the torus: `|π⁻¹(A) ∩ (z + (0,1]ᵈ)| = |A|`. -/
private theorem volume_preimage_inter_cell {A : Set (UnitAddTorus d)} (hA : MeasurableSet A)
    (z : d → ℤ) : volume (toTorus ⁻¹' A ∩ cell z) = volume A := by
  rw [← Measure.restrict_apply (measurable_toTorus hA),
    ← (measurePreserving_cellRep_add' z).measure_preimage
      (measurable_toTorus hA).nullMeasurableSet]
  congr 1
  ext θ
  simp

/-! ### Lifts are well defined and locally `Lᵖ` -/

/-- `π` is quasi-measure-preserving: preimages of null sets are null. -/
theorem quasiMeasurePreserving_toTorus :
    QuasiMeasurePreserving (toTorus : EuclideanSpace ℝ d → UnitAddTorus d) := by
  refine ⟨measurable_toTorus.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply measurable_toTorus hA]
  have hsub : toTorus ⁻¹' A ⊆ ⋃ z : d → ℤ, toTorus ⁻¹' A ∩ cell z := fun x hx ↦
    mem_iUnion.2 ⟨cellIndex x, hx, rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun z ↦ ?_)
  rw [volume_preimage_inter_cell hA, h0]

/-- Lifts of a.e. equal functions are a.e. equal. -/
theorem comp_toTorus_ae_eq {α : Type*} {f g : UnitAddTorus d → α} (h : f =ᵐ[volume] g) :
    f ∘ toTorus =ᵐ[volume] g ∘ toTorus :=
  quasiMeasurePreserving_toTorus.ae_eq_comp h

/-- The finite set of cell indices of the points of norm `≤ R`. -/
private def cellBox (R : ℝ) : Finset (d → ℤ) := by
  classical exact Fintype.piFinset fun _ ↦ Finset.Icc (-⌈R⌉ - 1) ⌈R⌉

/-- If `‖x‖ ≤ R`, then `cellIndex x` belongs to `cellBox R`. -/
private theorem cellIndex_mem_cellBox {R : ℝ} {x : EuclideanSpace ℝ d} (hx : ‖x‖ ≤ R) :
    cellIndex x ∈ cellBox R := by
  classical
  rw [cellBox, Fintype.mem_piFinset]
  intro i
  have h1 : |x i| ≤ R := by
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    exact this.trans hx
  have h2 := abs_le.1 h1
  simp only [cellIndex, Finset.mem_Icc]
  constructor
  · have : -⌈R⌉ ≤ ⌈x i⌉ := by
      rw [neg_le, ← Int.floor_neg]
      exact (Int.floor_le_floor (by linarith)).trans (Int.floor_le_ceil _)
    omega
  · have : ⌈x i⌉ ≤ ⌈R⌉ := Int.ceil_mono h2.2
    omega

/-- The image of Lebesgue measure on a bounded set under `π` is dominated by a multiple of the
measure of the torus. -/
theorem exists_map_toTorus_restrict_le {s : Set (EuclideanSpace ℝ d)}
    (hs : Bornology.IsBounded s) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ Measure.map toTorus (volume.restrict s) ≤ C • volume := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hs
  refine ⟨(cellBox (d := d) R).card, ENNReal.natCast_ne_top _, Measure.le_iff.2 fun A hA ↦ ?_⟩
  rw [Measure.map_apply measurable_toTorus hA, Measure.restrict_apply (measurable_toTorus hA),
    smul_apply, smul_eq_mul]
  have hsub : toTorus ⁻¹' A ∩ s ⊆ ⋃ z ∈ cellBox (d := d) R, toTorus ⁻¹' A ∩ cell z :=
    fun x hx ↦ mem_biUnion (cellIndex_mem_cellBox (by simpa using hR hx.2)) ⟨hx.1, rfl⟩
  calc volume (toTorus ⁻¹' A ∩ s)
      ≤ ∑ z ∈ cellBox (d := d) R, volume (toTorus ⁻¹' A ∩ cell z) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = (cellBox (d := d) R).card * volume A := by
        simp [volume_preimage_inter_cell hA]

/-- **Lifts are `Lᵖ_loc`**: the lift `F ∘ π` of `F ∈ Lᵖ(𝕋ᵈ)` lies in `Lᵖ(s)` for every bounded
`s ⊆ ℝᵈ`. -/
theorem memLp_comp_toTorus {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {F : UnitAddTorus d → E} (hF : MemLp F p volume) {s : Set (EuclideanSpace ℝ d)}
    (hs : Bornology.IsBounded s) : MemLp (F ∘ toTorus) p (volume.restrict s) := by
  obtain ⟨C, hC, hle⟩ := exists_map_toTorus_restrict_le hs
  have hac : Measure.map toTorus (volume.restrict s) ≪ volume :=
    (Measure.absolutelyContinuous_of_le_smul hle)
  exact (memLp_map_measure_iff (hF.aestronglyMeasurable.mono_ac hac)
    measurable_toTorus.aemeasurable).1 (hF.of_measure_le_smul hC hle)

/-- The lift of an integrable function on the torus is locally integrable. -/
theorem locallyIntegrable_comp_toTorus {E : Type*} [NormedAddCommGroup E]
    {F : UnitAddTorus d → E} (hF : Integrable F) : LocallyIntegrable (F ∘ toTorus) volume :=
  locallyIntegrable_iff.2 fun _ hk ↦ (memLp_one_iff_integrable.1
    (memLp_comp_toTorus (memLp_one_iff_integrable.2 hF) hk.isBounded))

/-! ### Unfolding integrals over `ℝᵈ` -/

/-- **Unfolding**: an integrable `G` on `ℝᵈ` supported in the lattice cells indexed by a finite set
`S ⊆ ℤᵈ` satisfies `∫ G = ∫_{𝕋ᵈ} Σ_{z ∈ S} G(cellRep θ + z) dθ`. -/
theorem integral_eq_integral_sum_cellRep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ d → F} (hG : Integrable G) {S : Finset (d → ℤ)}
    (hS : ∀ x, G x ≠ 0 → cellIndex x ∈ S) :
    ∫ x, G x = ∫ θ, ∑ z ∈ S, G (cellRep θ + PoissonSummation.latticePt z) := by
  have hint : ∀ z,
      Integrable fun θ : UnitAddTorus d ↦ G (cellRep θ + PoissonSummation.latticePt z) :=
    fun z ↦ ((measurePreserving_cellRep_add' z).integrable_comp_emb
      (measurableEmbedding_cellRep_add z)).2 hG.integrableOn
  rw [integral_finsetSum _ fun z _ ↦ hint z]
  have hsplit : G = fun x ↦ ∑ z ∈ S, (cell z).indicator G x := by
    funext x
    by_cases hx : G x = 0
    · rw [hx]
      exact (Finset.sum_eq_zero fun z _ ↦ indicator_apply_eq_zero.2 fun _ ↦ hx).symm
    · rw [Finset.sum_eq_single (cellIndex x)]
      · simp [cell]
      · intro z _ hz
        simp [cell, Ne.symm hz]
      · exact fun h ↦ absurd (hS x hx) h
  conv_lhs => rw [hsplit]
  rw [integral_finsetSum _ fun z _ ↦ hG.indicator (measurableSet_cell z)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_indicator (measurableSet_cell z),
    (measurePreserving_cellRep_add' z).integral_comp (measurableEmbedding_cellRep_add z) G]

/-- Every function supported in the closed ball of radius `R` is supported in the cells indexed by
a finite set. -/
theorem exists_finset_cellIndex_mem (R : ℝ) :
    ∃ S : Finset (d → ℤ), ∀ x : EuclideanSpace ℝ d, ‖x‖ ≤ R → cellIndex x ∈ S :=
  ⟨cellBox R, fun _ hx ↦ cellIndex_mem_cellBox hx⟩

/-! ### Fourier coefficients of periodizations -/

/-- `L²(𝕋ᵈ)` for the normalised Haar measure. -/
local notation "L²(𝕋)" => Lp ℂ 2 (volume : Measure (UnitAddTorus d))

/-- **Periodization**: for `K ∈ L²(ℝᵈ)` with bounded support, the integrals
`∫ e^{-2πi m·x} K(x) dx` are the Fourier coefficients of a function in `L²(𝕋ᵈ)`. -/
theorem exists_mFourierCoeff_eq_integral {K : EuclideanSpace ℝ d → ℂ} (hK : MemLp K 2 volume)
    {R : ℝ} (hR : ∀ x, K x ≠ 0 → ‖x‖ ≤ R) :
    ∃ g : L²(𝕋), ∀ m : d → ℤ, mFourierCoeff (g : UnitAddTorus d → ℂ) m =
      ∫ x, mFourier (-m) (toTorus x) * K x := by
  obtain ⟨S, hS⟩ := exists_finset_cellIndex_mem (d := d) R
  set P : UnitAddTorus d → ℂ := fun θ ↦ ∑ z ∈ S, K (cellRep θ + PoissonSummation.latticePt z)
  have hterm : ∀ z, MemLp (fun θ : UnitAddTorus d ↦ K (cellRep θ + PoissonSummation.latticePt z))
      2 volume := fun z ↦
    (hK.restrict _).comp_measurePreserving (measurePreserving_cellRep_add z)
  have hP : MemLp P 2 volume := memLp_finsetSum S fun z _ ↦ hterm z
  refine ⟨hP.toLp P, fun m ↦ ?_⟩
  have hKi : Integrable K := by
    have hKR : K = (Metric.closedBall (0 : EuclideanSpace ℝ d) R).indicator K := by
      funext x
      by_cases hx : K x = 0
      · rw [hx]
        exact (indicator_apply_eq_zero.2 fun _ ↦ hx).symm
      · simp [hR x hx]
    rw [hKR, integrable_indicator_iff measurableSet_closedBall]
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ d) R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    exact (hK.restrict _).integrable one_le_two
  have hGi : Integrable fun x ↦ mFourier (-m) (toTorus x) * K x :=
    hKi.bdd_mul ((mFourier (-m)).continuous.comp continuous_toTorus).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦
        ((mFourier (-m)).norm_coe_le_norm _).trans_eq mFourier_norm :
        ∀ᵐ x ∂volume, ‖mFourier (-m) (toTorus x)‖ ≤ 1)
  rw [integral_eq_integral_sum_cellRep hGi (S := S) fun x hx ↦
      hS x (hR x (right_ne_zero_of_mul hx))]
  unfold mFourierCoeff
  refine integral_congr_ae ((hP.coeFn_toLp).mono fun θ hθ ↦ ?_)
  simp only [smul_eq_mul, hθ, P, Finset.mul_sum, toTorus_add_latticePt, toTorus_cellRep]

/-! ### Parseval -/

/-- **Parseval**: `⟪f, g⟫_{L²(𝕋ᵈ)} = Σₘ conj(f̂(m)) ĝ(m)`. -/
theorem inner_eq_tsum_mFourierCoeff (f g : L²(𝕋)) :
    ⟪f, g⟫_ℂ = ∑' m, conj (mFourierCoeff (f : UnitAddTorus d → ℂ) m) *
      mFourierCoeff (g : UnitAddTorus d → ℂ) m := by
  rw [← mFourierBasis.tsum_inner_mul_inner f g]
  refine tsum_congr fun m ↦ ?_
  rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
    mFourierBasis_repr, mFourierBasis_repr]

end TorusSobolev

end PDEResLib
