import PDEResLib.Toolkit.FunctionSpaces.BMO.Basic

/-!
# Functions of vanishing mean oscillation

A function `f ∈ BMO(ℝⁿ)` has **vanishing mean oscillation** if its mean oscillation over cubes of
half-side `r ≤ δ` tends to zero as `δ → 0`, uniformly in the position of the cube. The space `VMO`
is a closed subspace of `BMO` and contains the uniformly continuous functions in `BMO`.

## Main definitions

* `BMO.oscModulus f δ`: the supremum of the mean oscillations over cubes of half-side at most `δ`;
* `BMO.MemVMO f`: `f ∈ BMO` and `oscModulus f δ → 0` as `δ → 0`;
* `BMO.vmo n F`: `VMO` as a submodule of `BMO.Space n F`.

## Main results

* `BMO.oscModulus_add_le`, `BMO.oscModulus_le_seminorm`;
* `BMO.MemVMO.of_tendsto`, `BMO.isClosed_vmo`: `VMO` is closed in `BMO`;
* `BMO.memVMO_of_uniformContinuous`: uniformly continuous functions in `BMO` are in `VMO`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : EuclideanSpace ℝ (Fin n) → F}

/-- The supremum of the mean oscillations of `f` over cubes of half-side at most `δ`. -/
def oscModulus (f : EuclideanSpace ℝ (Fin n) → F) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r) (_ : r ≤ δ), meanOsc f (cube c r)

/-- `f ∈ VMO`: `f` has bounded mean oscillation, and its mean oscillation over small cubes tends to
zero uniformly. -/
structure MemVMO (f : EuclideanSpace ℝ (Fin n) → F) : Prop where
  /-- The function has bounded mean oscillation. -/
  memBMO : MemBMO f
  /-- The mean oscillation over small cubes tends to zero. -/
  tendsto_oscModulus : Tendsto (oscModulus f) (𝓝[>] 0) (𝓝 0)

/-- The mean oscillation over a cube of half-side `r ≤ δ` is at most `oscModulus f δ`. -/
theorem meanOsc_le_oscModulus (c : EuclideanSpace ℝ (Fin n)) {r δ : ℝ} (hr : 0 < r) (h : r ≤ δ) :
    meanOsc f (cube c r) ≤ oscModulus f δ :=
  le_iSup₂_of_le c r <| le_iSup₂_of_le (f := fun _ _ ↦ meanOsc f (cube c r)) hr h le_rfl

/-- The modulus is bounded by any bound on the mean oscillations over small cubes. -/
theorem oscModulus_le_of_forall {δ : ℝ} {A : ℝ≥0∞}
    (h : ∀ c r, 0 < r → r ≤ δ → meanOsc f (cube c r) ≤ A) : oscModulus f δ ≤ A :=
  iSup₂_le fun c r ↦ iSup₂_le fun hr hδ ↦ h c r hr hδ

/-- The modulus is monotone in the size of the cubes. -/
theorem oscModulus_mono (f : EuclideanSpace ℝ (Fin n) → F) : Monotone (oscModulus f) :=
  fun _ _ h ↦ oscModulus_le_of_forall fun c _ hr hδ ↦ meanOsc_le_oscModulus c hr (hδ.trans h)

variable [CompleteSpace F]

omit [CompleteSpace F] in
/-- The modulus is at most the `BMO` seminorm. -/
theorem oscModulus_le_seminorm (f : EuclideanSpace ℝ (Fin n) → F) (δ : ℝ) :
    oscModulus f δ ≤ seminorm f :=
  oscModulus_le_of_forall fun _ _ hr _ ↦ meanOsc_le_seminormOn hr (subset_univ _)

omit [CompleteSpace F] in
/-- Functions in `BMO` are integrable on cubes. -/
theorem MemBMO.integrableOn_cube (hf : MemBMO f) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IntegrableOn f (cube c r) :=
  (MemBMOOn.integrableOn hf c (max r 1) (by positivity) (subset_univ _)).mono_set
    (cube_mono c (le_max_left _ _))

omit [CompleteSpace F] in
/-- The seminorm of a function in `BMO` is finite. -/
theorem MemBMO.seminorm_ne_top (hf : MemBMO f) : seminorm f ≠ ⊤ :=
  (MemBMOOn.seminormOn_lt_top hf).ne

omit [CompleteSpace F] in
/-- The modulus is subadditive. -/
theorem oscModulus_add_le (hf : MemBMO f) (hg : MemBMO g) (δ : ℝ) :
    oscModulus (f + g) δ ≤ oscModulus f δ + oscModulus g δ :=
  oscModulus_le_of_forall fun c r hr hδ ↦
    (meanOsc_add_le hr (hf.integrableOn_cube c r) (hg.integrableOn_cube c r)).trans
      (add_le_add (meanOsc_le_oscModulus c hr hδ) (meanOsc_le_oscModulus c hr hδ))

omit [CompleteSpace F] in
/-- The modulus is homogeneous. -/
theorem oscModulus_smul_le (a : ℝ) (f : EuclideanSpace ℝ (Fin n) → F) (δ : ℝ) :
    oscModulus (a • f) δ ≤ ‖a‖ₑ * oscModulus f δ := by
  refine oscModulus_le_of_forall fun c r hr hδ ↦ ?_
  rw [meanOsc_smul]
  gcongr
  exact meanOsc_le_oscModulus c hr hδ

omit [CompleteSpace F] in
/-- The modulus only depends on the almost everywhere class. -/
theorem oscModulus_congr_ae (h : f =ᵐ[volume] g) (δ : ℝ) : oscModulus f δ = oscModulus g δ := by
  simp only [oscModulus, meanOsc_congr_ae (ae_restrict_of_ae h)]

omit [CompleteSpace F] in
/-- `f ∈ VMO` iff `f ∈ BMO` and for every `ε > 0` the mean oscillation over cubes of half-side at
most `δ` is at most `ε`, for some `δ > 0`. -/
theorem memVMO_iff (hf : MemBMO f) :
    MemVMO f ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ oscModulus f δ ≤ ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ⟨hf, ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, h1, h2⟩ := (((ENNReal.tendsto_nhds_zero.1 h.tendsto_oscModulus) ε hε).and
      self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  · obtain ⟨δ, hδ, h1⟩ := h ε hε
    filter_upwards [Ioc_mem_nhdsGT hδ] with s hs
    exact (oscModulus_mono f hs.2).trans h1

omit [CompleteSpace F] in
/-- `VMO` only depends on the almost everywhere class. -/
theorem MemVMO.congr (hf : MemVMO f) (h : f =ᵐ[volume] g) : MemVMO g :=
  ⟨MemBMO.congr hf.memBMO h, by
    rw [← funext (oscModulus_congr_ae h)]
    exact hf.tendsto_oscModulus⟩

omit [CompleteSpace F] in
/-- `VMO` is closed under addition. -/
theorem MemVMO.add (hf : MemVMO f) (hg : MemVMO g) : MemVMO (f + g) := by
  refine ⟨MemBMO.add hf.memBMO hg.memBMO, ?_⟩
  have h := hf.tendsto_oscModulus.add hg.tendsto_oscModulus
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (oscModulus_add_le hf.memBMO hg.memBMO)

omit [CompleteSpace F] in
/-- `VMO` is closed under multiplication by real numbers. -/
theorem MemVMO.smul (hf : MemVMO f) (a : ℝ) : MemVMO (a • f) := by
  refine ⟨MemBMO.smul hf.memBMO a, ?_⟩
  have h := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) hf.tendsto_oscModulus (.inr eNorm_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (oscModulus_smul_le a f)

omit [CompleteSpace F] in
/-- A function in `BMO` which is approximated in `BMO` by functions in `VMO` is in `VMO`. -/
theorem MemVMO.of_forall_exists (hf : MemBMO f)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ g, MemVMO g ∧ seminorm (f - g) ≤ ε) : MemVMO f := by
  refine (memVMO_iff hf).2 fun ε hε ↦ ?_
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨δ, hδ, h1⟩ := (memVMO_iff hg.memBMO).1 hg (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨δ, hδ, ?_⟩
  calc oscModulus f δ = oscModulus ((f - g) + g) δ := by rw [sub_add_cancel]
    _ ≤ oscModulus (f - g) δ + oscModulus g δ :=
        oscModulus_add_le (MemBMO.sub hf hg.memBMO) hg.memBMO δ
    _ ≤ ε / 2 + ε / 2 := add_le_add ((oscModulus_le_seminorm _ _).trans hfg) h1
    _ = ε := ENNReal.add_halves ε

omit [CompleteSpace F] in
/-- `VMO` is closed under limits in `BMO`. -/
theorem MemVMO.of_tendsto {u : ℕ → EuclideanSpace ℝ (Fin n) → F} (hu : ∀ k, MemVMO (u k))
    (hf : MemBMO f) (h : Tendsto (fun k ↦ seminorm (f - u k)) atTop (𝓝 0)) : MemVMO f :=
  .of_forall_exists hf fun ε hε ↦
    let ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 h) ε hε).exists
    ⟨u k, hu k, hk⟩

/-- Constants are in `VMO`. -/
theorem memVMO_const (a : F) : MemVMO (fun _ : EuclideanSpace ℝ (Fin n) ↦ a) := by
  refine (memVMO_iff (memBMO_const a)).2 fun ε _ ↦ ⟨1, one_pos, ?_⟩
  refine (oscModulus_le_seminorm _ 1).trans ?_
  rw [seminorm, seminormOn_const]
  exact zero_le

/-- Uniformly continuous functions in `BMO` are in `VMO`. -/
theorem memVMO_of_uniformContinuous (hf : MemBMO f) (hu : UniformContinuous f) : MemVMO f := by
  refine (memVMO_iff hf).2 fun ε hε ↦ ?_
  obtain ⟨d, hd, hdf⟩ := EMetric.uniformContinuous_iff.1 hu (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨η, -, hη, hηd⟩ := ENNReal.lt_iff_exists_real_btwn.1 hd
  refine ⟨η / (√n + 1), div_pos (ENNReal.ofReal_pos.1 hη) (by positivity),
    oscModulus_le_of_forall fun c r hr hrd ↦ ?_⟩
  rw [← ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top (b := ε)]
  refine meanOsc_cube_le_of_lintegral_le hr (hf.integrableOn_cube c r) (f c) ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx ↦ ?_
  rw [← eDist_eq_eNorm_sub]
  refine (hdf (lt_of_le_of_lt ?_ hηd)).le
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ((dist_le_of_mem_cube hr.le hx).trans ?_)
  rw [le_div_iff₀ (by positivity)] at hrd
  linarith

variable (n F) in
/-- `VMO(ℝⁿ)` as a subspace of `BMO(ℝⁿ)`. -/
def vmo : Submodule ℝ (Space n F) where
  carrier := {f | MemVMO f.toFun}
  add_mem' {f g} hf hg := (MemVMO.add hf hg).congr (Space.toFun_add f g).symm
  zero_mem' := (memVMO_const 0).congr Space.toFun_zero.symm
  smul_mem' a f hf := (MemVMO.smul hf a).congr (Space.toFun_smul a f).symm

/-- Membership in the subspace `vmo`. -/
theorem mem_vmo {f : Space n F} : f ∈ vmo n F ↔ MemVMO f.toFun := Iff.rfl

/-- **`VMO` is a closed subspace of `BMO`.** -/
theorem isClosed_vmo : IsClosed (vmo n F : Set (Space n F)) := by
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  refine MemVMO.of_forall_exists f.memBMO fun ε hε ↦ ?_
  obtain ⟨g, hg, hfg⟩ := EMetric.mem_closure_iff.1 hf ε hε
  refine ⟨g.toFun, hg, ?_⟩
  rw [edist_dist, Space.dist_eq, ENNReal.ofReal_toReal
    (MemBMO.seminorm_ne_top (MemBMO.sub f.memBMO g.memBMO))] at hfg
  exact hfg.le

end BMO
