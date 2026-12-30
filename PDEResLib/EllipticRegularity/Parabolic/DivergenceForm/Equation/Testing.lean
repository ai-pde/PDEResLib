import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.WeakInequality
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Translation

/-!
# Testing a parabolic equation with convex functions of the solution

A weak subsolution `u` of a parabolic equation has no time derivative, so `ψ H'(u)` is not an
admissible test function. For a convex `H` the inequality obtained by testing with it is still
true: the equation is averaged over a short time interval, tested with `ψ H'(u)`, and the
difference quotient in time is bounded by the convexity inequality
`H'(u(t)) (u(t − h) − u(t)) ≤ H(u(t − h)) − H(u(t))`. No regularity in time is used.

## Main results

* `integral_cutoff_convex_le`: the tested inequality
  `∫ (P ψ w + ⟪R, ∇(ψ w)⟫) ≤ ∫ ∂ₜψ H(u)` for `w = H'(u) ≥ 0`, when `∂ₜu + P − ∇·R ≤ 0`.

## Implementation notes

The function `w` enters only through the inequality `H(u) + w (y − u) ≤ H(y)` for all `y`, so `H`
need not be differentiable.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
* H. W. Alt, S. Luckhaus, *Quasilinear elliptic-parabolic differential equations*, Mathematische
  Zeitschrift 183 (1983), 311–341.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped Distributions ENNReal Topology ContDiff Convolution

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The unit vector in the direction of time. -/
local notation "𝐞" => ((1 : ℝ), (0 : E))

/-- The norm of a translation of a square integrable function. -/
private theorem eLpNorm_comp_add {G : Type*} [NormedAddCommGroup G] {W : ℝ × E → G}
    (hW : MemLp W 2 volume) (a : ℝ × E) :
    MemLp (fun z ↦ W (z + a)) 2 volume ∧
      eLpNorm (fun z ↦ W (z + a)) 2 volume = eLpNorm W 2 volume := by
  have hmp : MeasurePreserving (fun z : ℝ × E ↦ z + a) volume volume :=
    measurePreserving_add_right volume a
  exact ⟨hW.comp_measurePreserving hmp, eLpNorm_comp_measurePreserving hW.aestronglyMeasurable hmp⟩

/-- The mollification of a square integrable function is square integrable. -/
private theorem memLp_mollify {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ρ : ContDiffBump (0 : ℝ × E)) {W : ℝ × E → G} (hW : MemLp W 2 volume) :
    MemLp (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((eLpNorm_normed_convolution_le ρ one_le_two
    hW.aestronglyMeasurable).trans_lt hW.eLpNorm_lt_top)

/-- The distance of a translation of `k` to `k'`. -/
private theorem toReal_eLpNorm_comp_add_sub_le {G : Type*} [NormedAddCommGroup G]
    {k k' : ℝ × E → G} (hk : MemLp k 2 volume) (hk' : MemLp k' 2 volume) (a : ℝ × E) :
    (eLpNorm (fun z ↦ k (z + a) - k' z) 2 volume).toReal ≤
      (eLpNorm (fun z ↦ k z - k' z) 2 volume).toReal +
        (eLpNorm (fun z ↦ k' (z + a) - k' z) 2 volume).toReal := by
  have h0 : MemLp (fun z ↦ k z - k' z) 2 volume := hk.sub hk'
  have h1 := eLpNorm_comp_add h0 a
  have h2 : MemLp (fun z ↦ k' (z + a) - k' z) 2 volume := (eLpNorm_comp_add hk' a).1.sub hk'
  rw [← ENNReal.toReal_add h0.eLpNorm_ne_top h2.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h0.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩) ?_
  refine (le_of_eq ?_).trans ((eLpNorm_add_le (f := fun z ↦ k (z + a) - k' (z + a))
    (g := fun z ↦ k' (z + a) - k' z) one_le_two).trans_eq (by rw [h1.2]))
  congr 1
  funext z
  simp

/-- Translations in time are continuous in `L²` at `0`. -/
private theorem exists_forall_translation_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : ℝ × E → G} (hW : MemLp W 2 volume) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ s : ℝ, |s| < r →
      (eLpNorm (fun z ↦ W (z + s • 𝐞) - W z) 2 volume).toReal ≤ η := by
  have h1 : Tendsto (fun s : ℝ ↦ -(s • 𝐞)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ ↦ -(s • 𝐞) := by fun_prop
    simpa using this.tendsto 0
  have h2 := (tendsto_eLpNorm_comp_sub_sub (μ := volume) one_le_two (by simp) hW).comp h1
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1
    (h2.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hη)))
  refine ⟨r, hr, fun s hs ↦ ENNReal.toReal_le_of_le_ofReal hη.le ?_⟩
  simpa only [Function.comp_apply, sub_neg_eq_add] using h3 (by simpa using hs)

/-- The spatial differential of a mollification. -/
private theorem fderiv_mollify_apply (ρ : ContDiffBump (0 : ℝ × E)) {g : ℝ × E → ℝ}
    {Dg : ℝ × E → E →L[ℝ] ℝ} (hg : LocallyIntegrable g volume)
    (hDg : LocallyIntegrable Dg volume) {v : E}
    (hD : HasWeakLineDeriv volume ⊤ g (0, v) (fun z ↦ Dg z v)) (z : ℝ × E) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z (0, v) =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dg) z v := by
  have hsm : ContDiff ℝ ∞ (ρ.normed (volume : Measure (ℝ × E))) := ρ.contDiff_normed
  have hi : ConvolutionExistsAt (ρ.normed volume) Dg z (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left _ hsm.continuous hDg z
  rw [fderiv_convolution_lsmul_apply_of_hasCompactSupport (hsm.of_le (by simp))
    ρ.hasCompactSupport_normed hg, hD.convolution_fderiv_apply_eq hsm
      (support_normed_subset_closedBall ρ) (by simp)]
  exact (ContinuousLinearMap.integral_apply hi v).symm

/-- Mollification of a function with a weak spatial differential: the mollified functions are
smooth, nonnegative if the function is, and supported near its support. The spatial differential of
the mollification is the mollification of the spatial differential. -/
private theorem exists_mollification {g : ℝ × E → ℝ} {Dg : ℝ × E → E →L[ℝ] ℝ}
    (hg : MemLp g 2 volume) (hDg : MemLp Dg 2 volume) (hg0 : ∀ z, 0 ≤ g z)
    (hD : ∀ v, HasWeakLineDeriv volume ⊤ g (0, v) (fun z ↦ Dg z v)) {K : Set (ℝ × E)}
    (hK : ∀ z ∉ K, g z = 0) :
    ∃ (G : ℕ → ℝ × E → ℝ) (DG : ℕ → ℝ × E → E →L[ℝ] ℝ),
      (∀ n, ContDiff ℝ ∞ (G n)) ∧ (∀ n z, 0 ≤ G n z) ∧
      (∀ n z v, fderiv ℝ (G n) z (0, v) = DG n z v) ∧
      (∀ n z, G n z ≠ 0 → ∃ y ∈ K, dist z y ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, MemLp (G n) 2 volume) ∧ (∀ n, MemLp (DG n) 2 volume) ∧
      Tendsto (fun n ↦ eLpNorm (fun z ↦ G n z - g z) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun z ↦ DG n z - Dg z) 2 volume) atTop (𝓝 0) := by
  set ρ : ℕ → ContDiffBump (0 : ℝ × E) := fun n ↦ bumpOfRadius (ℝ × E) (1 / ((n : ℝ) + 1))
  have hρr (n : ℕ) : (ρ n).rOut = 1 / ((n : ℝ) + 1) := bumpOfRadius_rOut Nat.one_div_pos_of_nat
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := by
    simp only [hρr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hsupp (n : ℕ) : Function.support ((ρ n).normed volume) ⊆ closedBall 0 (ρ n).rOut :=
    support_normed_subset_closedBall (ρ n)
  have hsm (n : ℕ) : ContDiff ℝ ∞ ((ρ n).normed (volume : Measure (ℝ × E))) :=
    (ρ n).contDiff_normed
  have hloc : LocallyIntegrable g volume := hg.locallyIntegrable one_le_two
  have hDloc : LocallyIntegrable Dg volume := hDg.locallyIntegrable one_le_two
  refine ⟨fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g,
    fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dg, fun n ↦ ?_,
    fun n z ↦ ?_, fun n z v ↦ ?_, fun n z hz ↦ ?_, fun n ↦ memLp_mollify (ρ n) hg,
    fun n ↦ memLp_mollify (ρ n) hDg,
    tendsto_eLpNorm_normed_convolution_sub hρ one_le_two (by simp) hg,
    tendsto_eLpNorm_normed_convolution_sub hρ one_le_two (by simp) hDg⟩
  · exact (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (hsm n) hloc
  · exact integral_nonneg fun t ↦ mul_nonneg ((ρ n).nonneg_normed t) (hg0 _)
  · exact fderiv_mollify_apply (ρ n) hloc hDloc (hD v) z
  · obtain ⟨a, ha, y, hy, rfl⟩ := support_convolution_subset _ hz
    refine ⟨y, by_contra fun h ↦ hy (hK y h), ?_⟩
    have := hsupp n ha
    rw [mem_closedBall_zero_iff, hρr] at this
    simpa [dist_eq_norm] using this

variable {Q : Opens (ℝ × E)} {u P w ψ : ℝ × E → ℝ} {R : ℝ × E → E} {Dw : ℝ × E → E →L[ℝ] ℝ}

/-- The pairing of the lower-order term and the flux with a function and its spatial
differential. -/
private def pairing (P : ℝ × E → ℝ) (R : ℝ × E → E) (g : ℝ × E → ℝ) (Dg : ℝ × E → E →L[ℝ] ℝ) : ℝ :=
  (∫ z, ContinuousLinearMap.mul ℝ ℝ (P z) (g z)) +
    ∫ z, ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) (Dg z) (R z)

/-- The pairing is Lipschitz continuous in `L²`. -/
private theorem abs_pairing_sub_le (hP : MemLp P 2 volume) (hR : MemLp R 2 volume)
    {g g' : ℝ × E → ℝ} {Dg Dg' : ℝ × E → E →L[ℝ] ℝ} (hg : MemLp g 2 volume)
    (hg' : MemLp g' 2 volume) (hDg : MemLp Dg 2 volume) (hDg' : MemLp Dg' 2 volume) :
    |pairing P R g Dg - pairing P R g' Dg'| ≤
      (eLpNorm P 2 volume).toReal * (eLpNorm (fun z ↦ g z - g' z) 2 volume).toReal +
      (eLpNorm R 2 volume).toReal * (eLpNorm (fun z ↦ Dg z - Dg' z) 2 volume).toReal := by
  have hi {k : ℝ × E → ℝ} (hk : MemLp k 2 volume) :
      Integrable fun z ↦ ContinuousLinearMap.mul ℝ ℝ (P z) (k z) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hP hk)
  have hj {k : ℝ × E → E →L[ℝ] ℝ} (hk : MemLp k 2 volume) :
      Integrable fun z ↦ ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) (k z) (R z) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hk hR)
  have e1 : (∫ z, ContinuousLinearMap.mul ℝ ℝ (P z) (g z)) -
      ∫ z, ContinuousLinearMap.mul ℝ ℝ (P z) (g' z) =
        ∫ z, ContinuousLinearMap.mul ℝ ℝ (P z) (g z - g' z) := by
    rw [← integral_sub (hi hg) (hi hg')]
    simp only [map_sub]
  have e2 : (∫ z, ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) (Dg z) (R z)) -
      ∫ z, ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) (Dg' z) (R z) =
        ∫ z, ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) (Dg z - Dg' z) (R z) := by
    rw [← integral_sub (hj hDg) (hj hDg')]
    simp only [map_sub, sub_apply]
  rw [pairing, pairing, add_sub_add_comm, e1, e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_integral_bilin_le _ (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hP (hg.sub hg')
  · rw [mul_comm]
    exact abs_integral_bilin_le _ ContinuousLinearMap.norm_id_le (hDg.sub hDg') hR

/-- The equation tested with a smooth function whose translations in time stay in `Q`, integrated
over a short time interval, bounds the increment of `s ↦ ∫ U φ(· + s e)` from below. -/
private theorem mul_le_increment {U : ℝ × E → ℝ} (hU : MemLp U 2 volume)
    (hP : MemLp P 2 volume) (hR : MemLp R 2 volume)
    (heq : ∀ φ : 𝓓(Q, ℝ), (∀ z, 0 ≤ φ z) →
      pairing P R φ (fun z ↦ spatialPart (fderiv ℝ φ z)) ≤ ∫ z, U z * fderiv ℝ φ z 𝐞)
    {φ : ℝ × E → ℝ} {Dφ : ℝ × E → E →L[ℝ] ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hDφ : ∀ z v, fderiv ℝ φ z (0, v) = Dφ z v) (hφL : MemLp φ 2 volume)
    (hDφL : MemLp Dφ 2 volume) {h c : ℝ} (hh : 0 < h) {C : Set (ℝ × E)} (hC : IsCompact C)
    (hCQ : C ⊆ Q) (hsupp : ∀ s ∈ Icc 0 h, ∀ z, φ (z + s • 𝐞) ≠ 0 → z ∈ C)
    {g : ℝ × E → ℝ} {Dg : ℝ × E → E →L[ℝ] ℝ} (hg : MemLp g 2 volume) (hDg : MemLp Dg 2 volume)
    (hc : ∀ s ∈ Icc 0 h, (eLpNorm (fun z ↦ φ (z + s • 𝐞) - g z) 2 volume).toReal ≤ c ∧
      (eLpNorm (fun z ↦ Dφ (z + s • 𝐞) - Dg z) 2 volume).toReal ≤ c) :
    h * (pairing P R g Dg - ((eLpNorm P 2 volume).toReal + (eLpNorm R 2 volume).toReal) * c) ≤
      (∫ z, U z * φ (z + h • 𝐞)) - ∫ z, U z * φ z := by
  set m : ℝ → ℝ := fun s ↦ ∫ z, U z * φ (z + s • 𝐞)
  have hφc : HasCompactSupport φ := HasCompactSupport.intro hC fun z hz ↦ by
    by_contra h0
    exact hz (hsupp 0 ⟨le_rfl, hh.le⟩ z (by simpa using h0))
  have hm (s : ℝ) : HasDerivAt m (∫ z, U z * fderiv ℝ φ (z + s • 𝐞) 𝐞) s :=
    hasDerivAt_integral_mul_comp_add (hU.locallyIntegrable one_le_two) (hφ.of_le (by simp)) hφc _ s
  have hlow : ∀ s ∈ Icc 0 h, pairing P R g Dg -
      ((eLpNorm P 2 volume).toReal + (eLpNorm R 2 volume).toReal) * c ≤
        ∫ z, U z * fderiv ℝ φ (z + s • 𝐞) 𝐞 := by
    intro s hs
    have hcl : tsupport (fun z ↦ φ (z + s • 𝐞)) ⊆ C :=
      closure_minimal (fun z hz ↦ hsupp s hs z hz) hC.isClosed
    have h1 := heq ⟨fun z ↦ φ (z + s • 𝐞), hφ.comp (contDiff_id.add contDiff_const),
      hC.of_isClosed_subset (isClosed_tsupport _) hcl, hcl.trans hCQ⟩ fun z ↦ hφ0 _
    have hfd (z : ℝ × E) : fderiv ℝ (fun z ↦ φ (z + s • 𝐞)) z = fderiv ℝ φ (z + s • 𝐞) :=
      fderiv_comp_add_right _
    change pairing P R (fun z ↦ φ (z + s • 𝐞))
      (fun z ↦ spatialPart (fderiv ℝ (fun z ↦ φ (z + s • 𝐞)) z)) ≤
      ∫ z, U z * fderiv ℝ (fun z ↦ φ (z + s • 𝐞)) z 𝐞 at h1
    have hsp : (fun z ↦ spatialPart (fderiv ℝ (fun z ↦ φ (z + s • 𝐞)) z)) =
        fun z ↦ Dφ (z + s • 𝐞) := by
      funext z
      ext v
      rw [hfd, spatialPart_apply, hDφ]
    simp only [hsp] at h1
    simp only [hfd] at h1
    refine le_trans ?_ h1
    have h2 := abs_pairing_sub_le hP hR (eLpNorm_comp_add hφL (s • 𝐞)).1 hg
      (eLpNorm_comp_add hDφL (s • 𝐞)).1 hDg
    have h3 := mul_le_mul_of_nonneg_left (hc s hs).1
      (ENNReal.toReal_nonneg (a := eLpNorm P 2 volume))
    have h4 := mul_le_mul_of_nonneg_left (hc s hs).2
      (ENNReal.toReal_nonneg (a := eLpNorm R 2 volume))
    linarith [neg_abs_le (pairing P R (fun z ↦ φ (z + s • 𝐞)) (fun z ↦ Dφ (z + s • 𝐞)) -
      pairing P R g Dg)]
  have := (convex_Icc 0 h).mul_sub_le_image_sub_of_le_deriv (f := m)
    (fun s _ ↦ (hm s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hm s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hlow s (interior_subset hs)).trans_eq (hm s).deriv.symm)
    0 (left_mem_Icc.2 hh.le) h (right_mem_Icc.2 hh.le) hh.le
  have h0 : m 0 = ∫ z, U z * φ z := by simp only [m, zero_smul, add_zero]
  rw [sub_zero, h0, mul_comm] at this
  exact this

/-- **The averaged equation**: for a function `g ≥ 0` with compact support and a weak spatial
differential, tested over a time interval of length `h`. -/
private theorem mul_le_increment_of_weak {U : ℝ × E → ℝ} (hU : MemLp U 2 volume)
    (hP : MemLp P 2 volume) (hR : MemLp R 2 volume)
    (heq : ∀ φ : 𝓓(Q, ℝ), (∀ z, 0 ≤ φ z) →
      pairing P R φ (fun z ↦ spatialPart (fderiv ℝ φ z)) ≤ ∫ z, U z * fderiv ℝ φ z 𝐞)
    {g : ℝ × E → ℝ} {Dg : ℝ × E → E →L[ℝ] ℝ} (hg : MemLp g 2 volume) (hDg : MemLp Dg 2 volume)
    (hg0 : ∀ z, 0 ≤ g z) (hD : ∀ v, HasWeakLineDeriv volume ⊤ g (0, v) (fun z ↦ Dg z v))
    {K : Set (ℝ × E)} (hKc : IsCompact K) (hK : ∀ z ∉ K, g z = 0) {δ : ℝ} (hδ : 0 < δ)
    (hKQ : cthickening δ K ⊆ Q) {h c : ℝ} (hh : 0 < h) (hhδ : h ≤ δ / 2)
    (hc : ∀ s ∈ Icc 0 h, (eLpNorm (fun z ↦ g (z + s • 𝐞) - g z) 2 volume).toReal ≤ c ∧
      (eLpNorm (fun z ↦ Dg (z + s • 𝐞) - Dg z) 2 volume).toReal ≤ c) :
    h * (pairing P R g Dg - ((eLpNorm P 2 volume).toReal + (eLpNorm R 2 volume).toReal) * c) ≤
      (∫ z, U z * g (z + h • 𝐞)) - ∫ z, U z * g z := by
  obtain ⟨G, DG, hGs, hG0, hGD, hGK, hGL, hDGL, hGt, hDGt⟩ :=
    exists_mollification hg hDg hg0 hD hK
  set e : ℕ → ℝ := fun n ↦ (eLpNorm (fun z ↦ G n z - g z) 2 volume).toReal +
    (eLpNorm (fun z ↦ DG n z - Dg z) 2 volume).toReal
  have het : Tendsto e atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hGt).add
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hDGt)
  have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ δ / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iic_mem_nhds (half_pos hδ)))
  have hstep : ∀ᶠ n in atTop, h * (pairing P R g Dg -
      ((eLpNorm P 2 volume).toReal + (eLpNorm R 2 volume).toReal) * (c + e n)) ≤
        (∫ z, U z * G n (z + h • 𝐞)) - ∫ z, U z * G n z := by
    filter_upwards [hev] with n hn
    refine mul_le_increment hU hP hR heq (hGs n) (hG0 n) (hGD n) (hGL n) (hDGL n) hh
      hKc.cthickening hKQ (fun s hs z hz ↦ ?_) hg hDg fun s hs ↦ ⟨?_, ?_⟩
    · obtain ⟨y, hy, hyz⟩ := hGK n _ hz
      refine mem_cthickening_of_dist_le z y δ K hy ?_
      have h1 : dist z (z + s • 𝐞) ≤ δ / 2 := by
        rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hs.1]
        simpa [Prod.norm_def] using hs.2.trans hhδ
      linarith [dist_triangle z (z + s • 𝐞) y]
    · have h1 := toReal_eLpNorm_comp_add_sub_le (hGL n) hg (s • 𝐞)
      have h2 : 0 ≤ (eLpNorm (fun z ↦ DG n z - Dg z) 2 volume).toReal := ENNReal.toReal_nonneg
      linarith [(hc s hs).1]
    · have h1 := toReal_eLpNorm_comp_add_sub_le (hDGL n) hDg (s • 𝐞)
      have h2 : 0 ≤ (eLpNorm (fun z ↦ G n z - g z) 2 volume).toReal := ENNReal.toReal_nonneg
      linarith [(hc s hs).2]
  have hL : Tendsto (fun n ↦ h * (pairing P R g Dg -
      ((eLpNorm P 2 volume).toReal + (eLpNorm R 2 volume).toReal) * (c + e n))) atTop
        (𝓝 (h * (pairing P R g Dg -
          ((eLpNorm P 2 volume).toReal + (eLpNorm R 2 volume).toReal) * (c + 0)))) :=
    ((((het.const_add c).const_mul _).const_sub _).const_mul h)
  rw [add_zero] at hL
  have hT (a : ℝ × E) : Tendsto (fun n ↦ ∫ z, U z * G n (z + a)) atTop
      (𝓝 (∫ z, U z * g (z + a))) := by
    have h1 := tendsto_integral_bilin (ν := volume) (ContinuousLinearMap.mul ℝ ℝ) hU
      (fun n ↦ (eLpNorm_comp_add (hGL n) a).1) (eLpNorm_comp_add hg a).1
      (hGt.congr fun n ↦ ((eLpNorm_comp_add ((hGL n).sub hg) a).2).symm)
    simpa only [ContinuousLinearMap.mul_apply', mul_comm] using h1
  have hT0 := hT 0
  simp only [add_zero] at hT0
  exact le_of_tendsto_of_tendsto hL ((hT _).sub hT0) hstep

/-- **Testing with a convex function of the solution.** Let `∂ₜu + P − ∇·R ≤ 0` weakly on `Q`, with
`u`, `P`, `R` square integrable, and let `w ≥ 0` be a subgradient of `H` at `u`, that is
`H(u) + w (y − u) ≤ H(y)` for all `y`, with a square integrable weak spatial differential. Then
`∫ (P ψ w + ⟪R, ∇(ψ w)⟫) ≤ ∫ ∂ₜψ H(u)` for every cutoff `ψ ≥ 0`. -/
theorem integral_cutoff_convex_le (hu : MemLp u 2 (volume.restrict Q))
    (hP : MemLp P 2 (volume.restrict Q)) (hR : MemLp R 2 (volume.restrict Q))
    (heq : ∀ φ : 𝓓(Q, ℝ), (∀ z, 0 ≤ φ z) →
      ∫ z in Q, (-(u z * fderiv ℝ φ z 𝐞) + fderiv ℝ φ z (0, R z) + P z * φ z) ≤ 0)
    (hw : MemLp w 2 (volume.restrict Q)) (hDw : MemLp Dw 2 (volume.restrict Q))
    (hD : ∀ v, HasWeakLineDeriv volume Q w (0, v) (fun z ↦ Dw z v)) (hw0 : ∀ z, 0 ≤ w z)
    {H : ℝ → ℝ} (hH : ∀ z y, H (u z) + w z * (y - u z) ≤ H y)
    (hHi : IntegrableOn (fun z ↦ H (u z)) Q) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψQ : tsupport ψ ⊆ Q) (hψ0 : ∀ z, 0 ≤ ψ z) :
    ∫ z in Q, ((ψ z • Dw z + w z • spatialPart (fderiv ℝ ψ z)) (R z) + P z * (ψ z * w z)) ≤
      ∫ z in Q, fderiv ℝ ψ z 𝐞 * H (u z) := by
  have hQm : MeasurableSet (Q : Set (ℝ × E)) := Q.isOpen.measurableSet
  set U : ℝ × E → ℝ := (Q : Set (ℝ × E)).indicator u
  set P' : ℝ × E → ℝ := (Q : Set (ℝ × E)).indicator P
  set R' : ℝ × E → E := (Q : Set (ℝ × E)).indicator R
  set V : ℝ × E → ℝ := (Q : Set (ℝ × E)).indicator fun z ↦ H (u z)
  have hV : Integrable V := (integrable_indicator_iff hQm).2 hHi
  have hU2 : MemLp U 2 volume := (memLp_indicator_iff_restrict hQm.nullMeasurableSet).2 hu
  have hP2 : MemLp P' 2 volume := (memLp_indicator_iff_restrict hQm.nullMeasurableSet).2 hP
  have hR2 : MemLp R' 2 volume := (memLp_indicator_iff_restrict hQm.nullMeasurableSet).2 hR
  have hpair {g : ℝ × E → ℝ} {Dg : ℝ × E → E →L[ℝ] ℝ} (hg : MemLp g 2 volume)
      (hDg : MemLp Dg 2 volume) : Integrable (fun z ↦ P' z * g z) ∧
      Integrable (fun z ↦ Dg z (R' z)) ∧
      pairing P' R' g Dg = ∫ z in Q, (Dg z (R z) + P z * g z) := by
    have i1 : Integrable fun z ↦ P' z * g z :=
      memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hP2 hg)
    have i2 : Integrable fun z ↦ Dg z (R' z) := memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDg hR2)
    refine ⟨i1, i2, ?_⟩
    rw [pairing, add_comm, ← integral_indicator hQm]
    refine (integral_add i2 i1).symm.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
    by_cases hz : z ∈ (Q : Set (ℝ × E))
    · simp only [P', R', indicator_of_mem hz]
    · simp only [P', R', indicator_of_notMem hz, map_zero, zero_mul, add_zero]
  have heq' : ∀ φ : 𝓓(Q, ℝ), (∀ z, 0 ≤ φ z) →
      pairing P' R' φ (fun z ↦ spatialPart (fderiv ℝ φ z)) ≤ ∫ z, U z * fderiv ℝ φ z 𝐞 := by
    intro φ hφ
    have hφD : Continuous (fderiv ℝ φ) := φ.contDiff.continuous_fderiv (by simp)
    have h1 : MemLp φ 2 volume :=
      φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have h2 : MemLp (fun z ↦ spatialPart (fderiv ℝ φ z)) 2 volume :=
      (continuous_spatialPart.comp hφD).memLp_of_hasCompactSupport
        ((φ.hasCompactSupport.fderiv ℝ).comp_left (g := spatialPart) (by simp [spatialPart]))
    have h3 : MemLp (fun z ↦ fderiv ℝ φ z 𝐞) 2 volume :=
      (hφD.clm_apply continuous_const).memLp_of_hasCompactSupport
        (φ.hasCompactSupport.fderiv_apply ℝ 𝐞)
    have i3 : Integrable fun z ↦ U z * fderiv ℝ φ z 𝐞 :=
      memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hU2 h3)
    obtain ⟨i1, i2, e⟩ := hpair h1 h2
    have h4 := heq φ hφ
    rw [e, ← sub_nonpos, ← integral_indicator hQm]
    rw [← integral_indicator hQm] at h4
    have i4 : Integrable ((Q : Set (ℝ × E)).indicator fun z ↦
        spatialPart (fderiv ℝ φ z) (R z) + P z * φ z) := by
      refine (i2.add i1).congr (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ (Q : Set (ℝ × E))
      · simp only [P', R', Pi.add_apply, indicator_of_mem hz]
      · simp only [P', R', Pi.add_apply, indicator_of_notMem hz, map_zero, zero_mul, add_zero]
    rw [← integral_sub i4 i3]
    refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans_le h4
    by_cases hz : z ∈ (Q : Set (ℝ × E))
    · simp only [U, indicator_of_mem hz, spatialPart_apply]
      ring
    · simp only [U, indicator_of_notMem hz, zero_mul, sub_zero]
  set g : ℝ × E → ℝ := fun z ↦ ψ z * w z
  set Dg : ℝ × E → E →L[ℝ] ℝ := fun z ↦ ψ z • Dw z + w z • spatialPart (fderiv ℝ ψ z)
  have hg : MemLp g 2 volume := memLp_cutoff hw hψ.continuous hψc hψQ
  have hDg : MemLp Dg 2 volume := memLp_cutoff_deriv hw hDw hψ hψc hψQ
  rw [← (hpair hg hDg).2.2]
  obtain ⟨δ, hδ, hδQ⟩ := hψc.isCompact.exists_cthickening_subset_open Q.isOpen hψQ
  set N : ℝ → ℝ := fun s ↦ ∫ z, V z * ψ (z + s • 𝐞)
  have hN : HasDerivAt N (∫ z in Q, fderiv ℝ ψ z 𝐞 * H (u z)) 0 := by
    have := hasDerivAt_integral_mul_comp_add hV.locallyIntegrable (hψ.of_le (by simp)) hψc 𝐞 0
    convert this using 1
    rw [← integral_indicator hQm]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ (Q : Set (ℝ × E))
    · simp only [V, indicator_of_mem hz, zero_smul, add_zero, mul_comm]
    · simp only [V, indicator_of_notMem hz, zero_mul]
  -- the convexity inequality for the difference quotient
  have hconv : ∀ h ∈ Ioc 0 (δ / 2),
      (∫ z, U z * g (z + h • 𝐞)) - ∫ z, U z * g z ≤ N h - N 0 := by
    intro h hh
    obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ.continuous
    have t1 : ∫ z, U z * g (z + h • 𝐞) = ∫ z, U (z - h • 𝐞) * g z := by
      rw [← integral_sub_right_eq_self (μ := volume) _ (h • 𝐞)]
      simp only [sub_add_cancel]
    have t2 : N h = ∫ z, V (z - h • 𝐞) * ψ z := by
      change ∫ z, V z * ψ (z + h • 𝐞) = _
      rw [← integral_sub_right_eq_self (μ := volume) _ (h • 𝐞)]
      simp only [sub_add_cancel]
    have t3 : N 0 = ∫ z, V z * ψ z := by simp only [N, zero_smul, add_zero]
    have hUh : MemLp (fun z ↦ U (z - h • 𝐞)) 2 volume := by
      simpa only [sub_eq_add_neg] using (eLpNorm_comp_add hU2 (-(h • 𝐞))).1
    have j1 : Integrable fun z ↦ U (z - h • 𝐞) * g z :=
      memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hUh hg)
    have j2 : Integrable fun z ↦ U z * g z :=
      memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hU2 hg)
    have j3 : Integrable fun z ↦ V (z - h • 𝐞) * ψ z :=
      (hV.comp_sub_right (h • 𝐞)).mul_bdd hψ.continuous.aestronglyMeasurable (.of_forall hM)
    have j4 : Integrable fun z ↦ V z * ψ z :=
      hV.mul_bdd hψ.continuous.aestronglyMeasurable (.of_forall hM)
    rw [t1, t2, t3, ← integral_sub j1 j2, ← integral_sub j3 j4]
    refine integral_mono (j1.sub j2) (j3.sub j4) fun z ↦ ?_
    by_cases hz : z ∈ tsupport ψ
    · have hzQ := hψQ hz
      have hz' : z - h • 𝐞 ∈ (Q : Set (ℝ × E)) := by
        refine hδQ (mem_cthickening_of_dist_le _ _ _ _ hz ?_)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh.1.le]
        simpa [Prod.norm_def] using hh.2.trans (half_le_self hδ.le)
      have := mul_le_mul_of_nonneg_left (hH z (u (z - h • 𝐞))) (hψ0 z)
      simp only [U, V, indicator_of_mem hzQ, indicator_of_mem hz', g]
      nlinarith
    · simp only [g, image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero, sub_self, le_refl]
  -- passage to the limit
  set C : ℝ := (eLpNorm P' 2 volume).toReal + (eLpNorm R' 2 volume).toReal
  have hC : 0 ≤ C := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hη : 0 < ε / (C + 1) := by positivity
  obtain ⟨r₁, hr₁, h₁⟩ := exists_forall_translation_le hg hη
  obtain ⟨r₂, hr₂, h₂⟩ := exists_forall_translation_le hDg hη
  have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      pairing P' R' g Dg - C * (ε / (C + 1)) ≤ slope N 0 h := by
    have hpos : 0 < min (δ / 2) (min r₁ r₂) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
    have hhδ : h ≤ δ / 2 := hh.2.le.trans (min_le_left _ _)
    have hhr : ∀ s ∈ Icc 0 h, |s| < min r₁ r₂ := fun s hs ↦ by
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans_lt (hh.2.trans_le (min_le_right _ _))
    have h3 := mul_le_increment_of_weak hU2 hP2 hR2 heq' hg hDg
      (fun z ↦ mul_nonneg (hψ0 z) (hw0 z)) (hasWeakLineDeriv_cutoff hD hψ hψc hψQ) hψc.isCompact
      (fun z hz ↦ by simp only [g, image_eq_zero_of_notMem_tsupport hz, zero_mul]) hδ hδQ hh.1 hhδ
      (c := ε / (C + 1)) fun s hs ↦ ⟨h₁ s ((hhr s hs).trans_le (min_le_left _ _)),
        h₂ s ((hhr s hs).trans_le (min_le_right _ _))⟩
    rw [slope_def_field, sub_zero, le_div_iff₀ hh.1, mul_comm]
    exact h3.trans (hconv h ⟨hh.1, hhδ⟩)
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hN).mono_left
    (nhdsWithin_mono (s := Ioi 0) 0
    fun h hh ↦ mem_compl_singleton_iff.2 (ne_of_gt hh))
  have h4 := ge_of_tendsto hlim hslope
  have h5 : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end EllipticRegularity.Parabolic
