import PDEResLib.Galerkin.BasisExistence
import PDEResLib.Galerkin.Hyperbolic.FirstOrder.Pointwise
import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.Energy
import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.EnergyIdentity
import PDEResLib.Toolkit.ODE.AbsolutelyContinuous

/-!
# The linearized problem `∂ₜu + Σₖ Aₖ(v(t)) ∂ₖu = f` on `ℝⁿ`

For `s > n/2 + 1`, a real coefficient field `v : ℝ → Hˢ` (strongly measurable, `‖v(t)‖ ≤ K`), a
forcing `f ∈ L²(0,T; Hˢ)` and data `u₀ ∈ Hˢ` (all real-valued):

* **existence** (`lin_existence`) of `u ∈ L²(0,T; Hˢ)` with `u(t) = u₀ − ∫₀ᵗ (Σₖ Aₖ(v)∂ₖu − f)` in
  `H^{s−1}` for a.e. `t` (`IsLinSolution`), and
  `‖u(t)‖²_{Hˢ} ≤ e^{(2CK+1)T} (‖u₀‖² + ∫₀ᵀ ‖f‖²)` a.e., `C = quasiEnergyConst a hs`;
* **uniqueness** (`lin_uniqueness`), by the `L²` energy identity, the `L²` bound and Grönwall.

The `ℝⁿ` counterpart of `FluidEquations/…/LinearizedTorusHs/{Existence, Uniqueness}.lean`. Proof of
existence: the Gelfand triple `H^{s+1}_ℝ ⊂ Hˢ_ℝ` of real fields (`realTriple`) with an abstract
Galerkin basis (`exists_realBasis`); the form `b(t; h, w) = Re ⟨Σₖ Aₖ(v(t))∂ₖh, w⟩_{Hˢ}` is a
`HyperbolicForm` (`hyperbolicForm_lin`, from `re_inner_quasiOp_ge`); then
`AbstractGalerkin.exists_pointwiseSolution_hyperbolic`, and pointwise ⇒ strong via
`BesselPotentialSpace.eq_zero_of_re_pair_of_isRealVector`.
-/

open MeasureTheory Set AbstractGalerkin PDEResLib PDEResLib.BesselPotentialSpace

open scoped InnerProductSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

variable (n m) in
/-- The Gelfand triple `H^{s+1} ⊂ Hˢ` of real fields. -/
def realTriple (s : ℝ) : GelfandTriple (𝐇ᵣ[n, m] (s + 1)) (𝐇ᵣ[n, m] s) :=
  ⟨realInclusion (by linarith), realInclusion_injective _, denseRange_realInclusion _⟩

/-- If `0 < n` and `0 < m`, then `Basis (realTriple n m s)` is nonempty. -/
theorem exists_realBasis (hn : 0 < n) (hm : 0 < m) : Nonempty (Basis (realTriple n m s)) := by
  haveI : Nontrivial (Sp n) :=
    ⟨⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1, 0, by simp⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_basis _ not_finiteDimensional_realSubmodule

/-- The drift `h ↦ Σₖ Aₖ(v)∂ₖh : Hˢ_ℝ → H^{s−1}`. -/
def drift (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇ᵣ[n, m] s) :
    𝐇ᵣ[n, m] s →L[ℝ] 𝐇[n, m] (s - 1) :=
  (((quasiOp a (r := s - 1) (by linarith) (by linarith)
      (v : 𝐇[n, m] s)).restrictScalars ℝ).comp
    ((inclusion _ (s' := s - 1 + 1) (s := s) (by linarith)).restrictScalars ℝ)).comp
    (realSubmodule (Sp n) s (Fin m)).subtypeL

/-- The drift in the real Gelfand triple is the quasilinear operator on the underlying Sobolev
fields, with one derivative lost. -/
theorem drift_apply (hs : (n : ℝ) / 2 + 1 < s) (v h : 𝐇ᵣ[n, m] s) :
    drift a hs v h = quasiOp a (r := s - 1) (by linarith) (by linarith) (v : 𝐇[n, m] s)
      (inclusion _ (s' := s - 1 + 1) (by linarith) (h : 𝐇[n, m] s)) := rfl

/-- If `(n : ℝ) / 2 + 1 < s`, then there exists `C₀ C₁ : ℝ` such that `C₀` is nonnegative and `C₁`
is nonnegative and for every `v h : 𝐇ᵣ[n, m] s`, the norm of `drift a hs v h` is bounded above by
`(C₀ + C₁ * ‖v‖) * ‖h‖`. -/
theorem exists_norm_drift_le (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ v h : 𝐇ᵣ[n, m] s, ‖drift a hs v h‖ ≤ (C₀ + C₁ * ‖v‖) * ‖h‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_opConst_le a
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_opVar_le a (r := s - 1) (s := s) (by linarith) (by linarith)
  refine ⟨C₀, C₁, hC₀, hC₁, fun v h => ?_⟩
  set X := inclusion _ (s' := s - 1 + 1) (by linarith) (h : 𝐇[n, m] s) with hX
  have hi : ‖X‖ ≤ ‖h‖ := norm_inclusion_apply_le _ _
  have e1 : ‖opConst a (s - 1) X‖ ≤ C₀ * ‖X‖ := h₀ _ _
  have e2 : ‖opVar a (r := s - 1) (by linarith) (by linarith) (v : 𝐇[n, m] s) X‖
      ≤ C₁ * ‖v‖ * ‖X‖ := h₁ _ _
  have e3 := norm_add_le (opConst a (s - 1) X)
    (opVar a (r := s - 1) (by linarith) (by linarith) (v : 𝐇[n, m] s) X)
  have hv : 0 ≤ ‖v‖ := norm_nonneg _
  have hX0 : 0 ≤ ‖X‖ := norm_nonneg _
  have e4 : ‖drift a hs v h‖ = ‖opConst a (s - 1) X
      + opVar a (r := s - 1) (by linarith) (by linarith) (v : 𝐇[n, m] s) X‖ := by
    rw [drift_apply, quasiOp_apply]
  rw [e4]
  nlinarith [mul_le_mul_of_nonneg_left hi (mul_nonneg hC₁ hv)]

/-- If `(n : ℝ) / 2 + 1 < s`, then `drift a hs v h` is real. -/
theorem isReal_drift (hs : (n : ℝ) / 2 + 1 < s) (v h : 𝐇ᵣ[n, m] s) :
    IsRealVector (drift a hs v h) := by
  rw [drift_apply]
  exact IsRealVector.quasiOp a _ _ (mem_realSubmodule.1 v.2) ((mem_realSubmodule.1 h.2).inclusion _)

/-- The form `b(t; h, w) = Re ⟨Σₖ Aₖ(v(t))∂ₖh, w⟩_{Hˢ}` on `Hˢ_ℝ × H^{s+1}_ℝ`. -/
def linForm (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) (v : ℝ → 𝐇ᵣ[n, m] s) (t : ℝ) :
    𝐇ᵣ[n, m] s →L[ℝ] 𝐇ᵣ[n, m] (s + 1) →L[ℝ] ℝ :=
  (rpair (E := Sp n) (F := EuclideanSpace ℂ (Fin m)) (s := s)).bilinearComp (drift a hs (v t))
    (realSubmodule (Sp n) (s + 1) (Fin m)).subtypeL

/-- If `(n : ℝ) / 2 + 1 < s`, then `linForm a hs v t h w` equals `(pair (drift a hs (v t) h) (w :
𝐇[n, m] (s + 1))).re`. -/
theorem linForm_apply (hs : (n : ℝ) / 2 + 1 < s) (v : ℝ → 𝐇ᵣ[n, m] s) (t : ℝ)
    (h : 𝐇ᵣ[n, m] s) (w : 𝐇ᵣ[n, m] (s + 1)) :
    linForm a hs v t h w = (pair (drift a hs (v t) h) (w : 𝐇[n, m] (s + 1))).re := by
  rw [linForm, ContinuousLinearMap.bilinearComp_apply]
  exact rpair_apply _ _

/-- The embedding in the real Gelfand triple is the ordinary inclusion lowering the Sobolev order
by one. -/
theorem realTriple_ι (w : 𝐇ᵣ[n, m] (s + 1)) :
    ((realTriple n m s).ι w : 𝐇[n, m] s) = inclusion _ (by linarith) (w : 𝐇[n, m] (s + 1))
    := coe_realInclusion _ _

/-- The form is a `HyperbolicForm` on `H^{s+1}_ℝ ⊂ Hˢ_ℝ`. -/
theorem hyperbolicForm_lin (hs : (n : ℝ) / 2 + 1 < s) {v : ℝ → 𝐇ᵣ[n, m] s}
    (hv : StronglyMeasurable v) {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) :
    ∃ M : ℝ, HyperbolicForm (realTriple n m s) (linForm a hs v) M (quasiEnergyConst a hs * K) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hD⟩ := exists_norm_drift_le a hs (m := m)
  have hC0 := quasiEnergyConst_nonneg a hs
  refine ⟨C₀ + C₁ * K, fun h w => ?_, fun t h w => ?_, fun t w => ?_⟩
  · -- measurability
    have hc : Continuous fun x : 𝐇ᵣ[n, m] s =>
        rpair (drift a hs x h) (w : 𝐇[n, m] (s + 1)) := by
      simp only [drift_apply, quasiOp_apply]
      fun_prop
    exact (hc.comp_stronglyMeasurable hv).measurable
  · -- bound
    rw [linForm_apply]
    calc |(pair (drift a hs (v t) h) (w : 𝐇[n, m] (s + 1))).re|
        ≤ ‖pair (drift a hs (v t) h) (w : 𝐇[n, m] (s + 1))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖drift a hs (v t) h‖ * ‖(w : 𝐇[n, m] (s + 1))‖ := norm_pair_le _ _
      _ ≤ ((C₀ + C₁ * ‖v t‖) * ‖h‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hD _ _) (norm_nonneg _)
      _ ≤ (C₀ + C₁ * K) * ‖h‖ * ‖w‖ := by
          gcongr
          exact hK t
  · -- lower bound
    have hvt := mem_realSubmodule.1 (v t).2
    have key : drift a hs (v t) ((realTriple n m s).ι w)
        = inclusion _ (s' := s - 1) (by linarith)
            (quasiOp a (r := s) (by linarith) le_rfl (v t : 𝐇[n, m] s)
              (w : 𝐇[n, m] (s + 1))) := by
      rw [incl_quasiOp a (by linarith) le_rfl (by linarith) (by linarith), drift_apply,
        realTriple_ι, BesselPotentialSpace.inclusion_inclusion]
    rw [linForm_apply, key, pair_inclusion_left]
    have h1 := re_inner_quasiOp_ge a hs hvt (mem_realSubmodule.1 w.2)
    have h2 : ‖(realTriple n m s).ι w‖
        = ‖(inclusion _ (s' := s) (by linarith) (w : 𝐇[n, m] (s + 1)))‖ := by
      rw [← realTriple_ι]; rfl
    rw [h2]
    refine le_trans ?_ h1
    have : 0 ≤ ‖(inclusion _ (s' := s) (by linarith) (w : 𝐇[n, m] (s + 1)))‖ ^ 2 := by positivity
    have : quasiEnergyConst a hs * ‖(v t : 𝐇[n, m] s)‖ ≤ quasiEnergyConst a hs * K :=
      mul_le_mul_of_nonneg_left (hK t) hC0
    nlinarith

/-- The right-hand side `Σₖ Aₖ(v)∂ₖu − f` in `H^{s−1}`. -/
def linRhs (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) (v f u : ℝ → 𝐇ᵣ[n, m] s)
    (t : ℝ) : 𝐇[n, m] (s - 1) :=
  drift a hs (v t) (u t) - inclusion _ (s' := s - 1) (by linarith) (f t : 𝐇[n, m] s)

/-- `u ∈ L²(0,T; Hˢ_ℝ)` solves `∂ₜu + Σₖ Aₖ(v)∂ₖu = f`, `u(0) = u₀`:
`u(t) = u₀ − ∫₀ᵗ (Σₖ Aₖ(v)∂ₖu − f)` in `H^{s−1}` for a.e. `t ∈ (0,T]`. -/
def IsLinSolution (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) (v f : ℝ → 𝐇ᵣ[n, m] s)
    (u₀ : 𝐇ᵣ[n, m] s) (T : ℝ) (u : ℝ → 𝐇ᵣ[n, m] s) : Prop :=
  MemLp u 2 (volume.restrict (Ioc 0 T)) ∧ IntegrableOn (linRhs a hs v f u) (Ioc 0 T) ∧
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      inclusion _ (s' := s - 1) (by linarith) (u t : 𝐇[n, m] s)
        = inclusion _ (s' := s - 1) (by linarith) (u₀ : 𝐇[n, m] s)
          - ∫ τ in (0 : ℝ)..t, linRhs a hs v f u τ

/-- `⟪x, ι w⟫_{Hˢ} = Re pair(incl x, w)`. -/
theorem inner_eq_rpair_lin (x : 𝐇ᵣ[n, m] s) (w : 𝐇ᵣ[n, m] (s + 1)) :
    ⟪x, (realTriple n m s).ι w⟫_ℝ
      = rpair (inclusion _ (s' := s - 1) (by linarith) (x : 𝐇[n, m] s))
          (w : 𝐇[n, m] (s + 1)) := by
  rw [rpair_apply, pair_inclusion_left, ← realTriple_ι]
  rfl

/-- The interval integral of a function with values in `realSubmodule` lies in `realSubmodule`. -/
theorem intervalIntegral_mem_realSubmodule {r a b : ℝ} {g : ℝ → 𝐇[n, m] r}
    (hg : ∀ τ, g τ ∈ realSubmodule (Sp n) r (Fin m)) :
    ∫ τ in a..b, g τ ∈ realSubmodule (Sp n) r (Fin m) := by
  by_cases hgi : IntervalIntegrable g volume a b
  · set P := (realSubmodule (Sp n) r (Fin m)).starProjection
    have h0 : (ContinuousLinearMap.id ℝ (𝐇[n, m] r) - P) (∫ τ in a..b, g τ) = 0 := by
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hgi]
      have : ∀ τ, (ContinuousLinearMap.id ℝ (𝐇[n, m] r) - P) (g τ) = 0 := fun τ => by
        rw [sub_apply, ContinuousLinearMap.id_apply,
          Submodule.starProjection_eq_self_iff.2 (hg τ), sub_self]
      simp only [this, intervalIntegral.integral_zero]
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at h0
    exact Submodule.starProjection_eq_self_iff.1 h0.symm
  · rw [intervalIntegral.integral_undef hgi]
    exact zero_mem _

/-- **Pointwise ⇒ strong**: a pointwise solution of the abstract problem (primitive identity in
`V' = (H^{s+1}_ℝ)'`) is a strong solution in `H^{s−1}`. -/
theorem isLinSolution_of_pointwise (hs : (n : ℝ) / 2 + 1 < s) {T : ℝ}
    {v : ℝ → 𝐇ᵣ[n, m] s} (hv : StronglyMeasurable v) {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K)
    {f : ℝ → 𝐇ᵣ[n, m] s} (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (u₀ : 𝐇ᵣ[n, m] s) {u : ℝ → 𝐇ᵣ[n, m] s}
    (hu : IsPointwiseSolutionHyperbolic (realTriple n m s) (linForm a hs v) f u₀ T u) :
    IsLinSolution a hs v f u₀ T u := by
  obtain ⟨hu, hz2, -, hprim⟩ := hu
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hui : Integrable u (volume.restrict (Ioc 0 T)) := hu.integrable one_le_two
  have hfi : Integrable f (volume.restrict (Ioc 0 T)) := hf.integrable one_le_two
  have hzi := hz2.integrable one_le_two
  obtain ⟨C₀, C₁, hC₀, hC₁, hD⟩ := exists_norm_drift_le a hs (m := m)
  -- the inclusion `Hˢ_ℝ → H^{s−1}`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : 𝐇ᵣ[n, m] s →L[ℝ] 𝐇[n, m] (s - 1),
      ∀ x, Φ x = inclusion _ (s' := s - 1) (by linarith) (x : 𝐇[n, m] s) :=
    ⟨((inclusion (St m) (E := Sp n) (s' := s - 1) (s := s) (by linarith)).restrictScalars ℝ).comp
      (realSubmodule (Sp n) s (Fin m)).subtypeL, fun _ => rfl⟩
  have hΦr : ∀ x, Φ x ∈ realSubmodule (Sp n) (s - 1) (Fin m) := fun x => by
    rw [hΦ]; exact (mem_realSubmodule.1 x.2).inclusion _
  -- (i) integrability of the right-hand side
  have hRm : AEStronglyMeasurable (linRhs a hs v f u) (volume.restrict (Ioc 0 T)) := by
    have hc : Continuous fun p : 𝐇ᵣ[n, m] s × 𝐇ᵣ[n, m] s × 𝐇ᵣ[n, m] s =>
        drift a hs p.1 p.2.1 - inclusion _ (s' := s - 1) (by linarith) (p.2.2 : 𝐇[n, m] s) := by
      simp only [drift_apply, quasiOp_apply]
      fun_prop
    have he : linRhs a hs v f u
        = (fun p : 𝐇ᵣ[n, m] s × 𝐇ᵣ[n, m] s × 𝐇ᵣ[n, m] s =>
          drift a hs p.1 p.2.1 - inclusion _ (s' := s - 1) (by linarith) (p.2.2 : 𝐇[n, m] s)) ∘
          fun t => (v t, u t, f t) := by
      funext t
      simp only [linRhs, Function.comp_apply]
    rw [he]
    exact hc.comp_aestronglyMeasurable (hv.aestronglyMeasurable.prodMk (hu.aestronglyMeasurable.prodMk hf.aestronglyMeasurable))
  have hRi : IntegrableOn (linRhs a hs v f u) (Ioc 0 T) := by
    refine Integrable.mono' ((hui.norm.const_mul (C₀ + C₁ * K)).add hfi.norm) hRm
      (.of_forall fun t => ?_)
    calc ‖linRhs a hs v f u t‖
        ≤ ‖drift a hs (v t) (u t)‖
          + ‖inclusion _ (s' := s - 1) (by linarith) (f t : 𝐇[n, m] s)‖ := norm_sub_le _ _
      _ ≤ (C₀ + C₁ * ‖v t‖) * ‖u t‖ + ‖f t‖ := add_le_add (hD _ _) (norm_inclusion_apply_le _ _)
      _ ≤ (C₀ + C₁ * K) * ‖u t‖ + ‖f t‖ := by
          gcongr
          exact hK t
  have hRr : ∀ τ, linRhs a hs v f u τ ∈ realSubmodule (Sp n) (s - 1) (Fin m) := fun τ =>
    sub_mem (isReal_drift a hs _ _) ((mem_realSubmodule.1 (f τ).2).inclusion _)
  -- (ii) evaluate the primitive identity at every `w ∈ H^{s+1}_ℝ`
  refine ⟨hu, hRi, ?_⟩
  filter_upwards [hprim, ae_restrict_mem measurableSet_Ioc] with t ht htI
  have hIoc : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htI.2
  have hRt : IntervalIntegrable (linRhs a hs v f u) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (hRi.mono_set hIoc)
  have hzt : IntervalIntegrable
      (fun τ => (realTriple n m s).j (f τ) - linForm a hs v τ (u τ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (IntegrableOn.mono_set hzi hIoc)
  obtain ⟨z, hz_def⟩ : ∃ z, z = Φ (u t) - Φ u₀ + ∫ τ in (0 : ℝ)..t, linRhs a hs v f u τ :=
    ⟨_, rfl⟩
  have hzr : z ∈ realSubmodule (Sp n) (s - 1) (Fin m) := hz_def ▸
    add_mem (sub_mem (hΦr _) (hΦr _)) (intervalIntegral_mem_realSubmodule hRr)
  have hz : z = 0 := eq_zero_of_re_pair_of_isRealVector hzr fun w hw => by
    obtain ⟨W, rfl⟩ : ∃ W : 𝐇ᵣ[n, m] (s + 1), (W : 𝐇[n, m] (s + 1)) = w := ⟨⟨w, hw⟩, rfl⟩
    obtain ⟨L, hLapp⟩ : ∃ L : 𝐇[n, m] (s - 1) →L[ℝ] ℝ,
        ∀ F, L F = rpair F (W : 𝐇[n, m] (s + 1)) := ⟨rpair.flip _, fun _ => rfl⟩
    have hgL : ∀ x : 𝐇ᵣ[n, m] s, (realTriple n m s).j x W = L (Φ x) :=
      fun x => by rw [GelfandTriple.j_apply, hLapp, hΦ]; exact inner_eq_rpair_lin x W
    have hpt : ∀ τ, ((realTriple n m s).j (f τ) - linForm a hs v τ (u τ)) W
        = -L (linRhs a hs v f u τ) := fun τ => by
      rw [sub_apply, hgL, linForm_apply, ← rpair_apply, hLapp, hLapp, linRhs,
        map_sub, sub_apply, hΦ]
      ring
    have h1 := congrArg (fun φ : StrongDual ℝ (𝐇ᵣ[n, m] (s + 1)) => φ W) ht
    simp only [add_apply] at h1
    have hev := (ContinuousLinearMap.apply ℝ ℝ W).intervalIntegral_comp_comm hzt
    simp only [ContinuousLinearMap.apply_apply] at hev
    rw [← hev] at h1
    simp only [hpt, hgL, intervalIntegral.integral_neg] at h1
    rw [L.intervalIntegral_comp_comm hRt] at h1
    rw [← rpair_apply, ← hLapp, hz_def, map_add, map_sub, h1]
    ring
  have : Φ (u t) = Φ u₀ - ∫ τ in (0 : ℝ)..t, linRhs a hs v f u τ := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← hz, hz_def]
    abel
  rwa [hΦ, hΦ] at this

/-- **Linearized problem, existence**, with the `L^∞(0,T; Hˢ)` energy bound. -/
theorem lin_existence (hn : 0 < n) (hm : 0 < m) (hs : (n : ℝ) / 2 + 1 < s) {T : ℝ} (hT : 0 < T)
    {v : ℝ → 𝐇ᵣ[n, m] s} (hv : StronglyMeasurable v) {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K)
    {f : ℝ → 𝐇ᵣ[n, m] s} (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (u₀ : 𝐇ᵣ[n, m] s) :
    ∃ u, IsLinSolution a hs v f u₀ T u ∧ ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖u t‖ ^ 2 ≤ Real.exp ((2 * (quasiEnergyConst a hs * K) + 1) * T)
        * (‖u₀‖ ^ 2 + ∫ τ in (0 : ℝ)..T, ‖f τ‖ ^ 2) := by
  obtain ⟨B⟩ := exists_realBasis (s := s) hn hm
  obtain ⟨M, hb⟩ := hyperbolicForm_lin a hs hv hK
  obtain ⟨u, hu, hbd⟩ := exists_pointwiseSolution_hyperbolic (realTriple n m s) B hb hT hf u₀
  have hγ : |quasiEnergyConst a hs * K| = quasiEnergyConst a hs * K :=
    abs_of_nonneg (mul_nonneg (quasiEnergyConst_nonneg a hs) ((norm_nonneg _).trans (hK 0)))
  rw [hγ] at hbd
  exact ⟨u, isLinSolution_of_pointwise a hs hv hK hf u₀ hu, hbd⟩

/-- **Linearized problem, uniqueness.** -/
theorem lin_uniqueness (hs : (n : ℝ) / 2 + 1 < s) {T : ℝ} {v f : ℝ → 𝐇ᵣ[n, m] s}
    {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) {u₀ : 𝐇ᵣ[n, m] s} {u₁ u₂ : ℝ → 𝐇ᵣ[n, m] s}
    (h₁ : IsLinSolution a hs v f u₀ T u₁) (h₂ : IsLinSolution a hs v f u₀ T u₂) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), u₁ t = u₂ t := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty_of_le hT, Measure.restrict_empty]
    simp
  have hs1 : 1 ≤ s := (one_lt_of_half_add_one_lt hs).le
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have h0 : (0 : ℝ) ≤ s := by linarith
  have hC0 := quasiL2Const_nonneg a hs
  have hμ : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  set w : ℝ → 𝐇[n, m] s := fun t => ((u₁ t - u₂ t : 𝐇ᵣ[n, m] s) : 𝐇[n, m] s)
    with hw_def
  set g : ℝ → 𝐇[n, m] (s - 1) := fun τ => linRhs a hs v f u₁ τ - linRhs a hs v f u₂ τ
    with hg_def
  have hg : IntegrableOn g (Ioc 0 T) := h₁.2.1.sub h₂.2.1
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) :=
    continuous_subtype_val.comp_aestronglyMeasurable (h₁.1.aestronglyMeasurable.sub h₂.1.aestronglyMeasurable)
  have hprim : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      inclusion _ (s' := s - 1) (by linarith) (w t)
        = inclusion _ (by linarith) (0 : 𝐇[n, m] s) - ∫ τ in (0 : ℝ)..t, g τ := by
    filter_upwards [h₁.2.2, h₂.2.2, ae_restrict_mem measurableSet_Ioc] with t ht₁ ht₂ ht
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hi₁ : IntervalIntegrable (linRhs a hs v f u₁) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₁.2.1.mono_set hsub)
    have hi₂ : IntervalIntegrable (linRhs a hs v f u₂) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₂.2.1.mono_set hsub)
    have hint : (∫ τ in (0 : ℝ)..t, g τ)
        = (∫ τ in (0 : ℝ)..t, linRhs a hs v f u₁ τ) - ∫ τ in (0 : ℝ)..t, linRhs a hs v f u₂ τ :=
      intervalIntegral.integral_sub hi₁ hi₂
    simp only [hw_def, Submodule.coe_sub, map_sub, map_zero, hint]
    rw [ht₁, ht₂]
    abel
  -- the `L²` bound on the drift term
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ,
      ∀ τ, y τ = ‖(inclusion _ (s' := 0) h0 (w τ) : 𝐇[n, m] 0)‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hy0 : ∀ τ, 0 ≤ y τ := fun τ => by rw [hy]; positivity
  have hlow : ∀ τ, -(quasiL2Const a hs * K * y τ)
      ≤ (⟪(inclusion _ (s' := 0) (by linarith) (g τ) : 𝐇[n, m] 0),
          inclusion _ (s' := 0) h0 (w τ)⟫_ℂ).re := by
    intro τ
    have hb := abs_re_inner_quasiOp_L2_le a hs (mem_realSubmodule.1 (v τ).2)
      (mem_realSubmodule.1 (u₁ τ - u₂ τ).2)
    have h3 : quasiL2Const a hs * ‖v τ‖ * y τ ≤ quasiL2Const a hs * K * y τ := by
      have := hy0 τ
      gcongr
      exact hK τ
    have hgw : g τ = drift a hs (v τ) (u₁ τ - u₂ τ) := by
      simp only [hg_def, linRhs]
      rw [sub_sub_sub_cancel_right, ← map_sub]
    rw [← hy] at hb
    rw [hgw, drift_apply]
    exact (neg_le_neg (hb.trans h3)).trans (neg_abs_le _)
  have hE := ae_norm_sq_eq_of_primitive hs1 hT hwm 0 hg hprim
  -- `y(t) ≤ 2 C K ∫₀ᵗ y`
  have hyI : IntervalIntegrable y volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 ?_
    have hm : MemLp (fun τ => (inclusion _ (s' := 0) h0 (w τ) : 𝐇[n, m] 0)) (2 : ℕ)
        (volume.restrict (Ioc 0 T)) := by
      have := (((inclusion (St m) (E := Sp n) (s' := 0) (s := s) h0).restrictScalars ℝ).comp
        (realSubmodule (Sp n) s (Fin m)).subtypeL).comp_memLp' (h₁.1.sub h₂.1)
      exact_mod_cast this
    have := hm.integrable_norm_pow two_ne_zero
    simp only [← hy] at this
    exact this
  set K' : ℝ := 2 * quasiL2Const a hs * K with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set η : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, y τ with hη
  have hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), y t ≤ K' * η t := by
    filter_upwards [hE, ae_restrict_mem measurableSet_Ioc] with t ht htI
    rw [map_zero, norm_zero, ← hy] at ht
    have hη0 : 0 ≤ η t := intervalIntegral.integral_nonneg htI.1.le fun τ _ => hy0 τ
    by_cases hi : IntervalIntegrable (fun τ => (⟪(inclusion _ (s' := 0) (by linarith) (g τ) :
        𝐇[n, m] 0), inclusion _ (s' := 0) h0 (w τ)⟫_ℂ).re) volume 0 t
    · have hyt : IntervalIntegrable y volume 0 t := hyI.mono_set
        (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT.le]; exact Ioc_subset_Icc_self htI))
      have hmono := intervalIntegral.integral_mono_on htI.1.le
        (hyt.const_mul (quasiL2Const a hs * K)).neg hi fun τ _ => hlow τ
      simp only [Pi.neg_apply, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul] at hmono
      rw [ht, hK']
      nlinarith
    · rw [intervalIntegral.integral_undef hi] at ht
      rw [ht]
      nlinarith
  -- Grönwall
  have hηac : AbsolutelyContinuousOnInterval η 0 T :=
    hyI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hineq : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), deriv η t ≤ K' * η t + 0 := by
    have hder := (ae_restrict_iff' measurableSet_Icc).2
      (hyI.ae_hasDerivAt_integral.mono fun t ht htI => ht (by rwa [uIcc_of_le hT.le]))
    rw [← hμ] at hder ⊢
    filter_upwards [hder, hle] with t ht1 ht2
    rw [(ht1 0 left_mem_uIcc).deriv, add_zero]
    exact ht2
  have hgr := AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral (φ := fun _ => (0 : ℝ))
      (δ := 0) hT.le hK'0 hηac
    intervalIntegrable_const hineq (fun _ _ => le_rfl) (by simp [hη]) le_rfl
  filter_upwards [hle, ae_restrict_mem measurableSet_Ioc] with t ht htI
  have h1 := hgr t (Ioc_subset_Icc_self htI)
  simp only [intervalIntegral.integral_zero, add_zero, mul_zero] at h1
  have h2 : y t = 0 := le_antisymm (ht.trans (mul_nonpos_of_nonneg_of_nonpos hK'0 h1)) (hy0 t)
  rw [hy] at h2
  have h3 : inclusion _ (s' := 0) h0 (w t) = inclusion _ (s' := 0) h0 0 := by
    rw [map_zero]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  have hw0 : w t = 0 := inclusion_injective h0 h3
  exact sub_eq_zero.1 (Subtype.ext hw0)

end HyperbolicEquations.Quasilinear
