import PDEResLib.ConvexIntegration.Operators.BilinearAntidivergence
import PDEResLib.ConvexIntegration.Torus.LpTools

/-!
# `L^p` bounds for the bilinear antidivergence (estimate (24) of Modena–Székelyhidi)

With `h = g(n ·)` the bilinear antidivergence `bilinearAntidiv f g(n·)` gains a factor `n⁻¹`:

* `eLpNorm_bilinearAntidiv_nsmul_le` (`k = 0`):
  `‖(bilinearAntidiv f g(n·))ⱼ‖_{L^p} ≤ 4 ‖f‖_{C¹} n⁻¹ ‖g‖_{L^p}`;
* `eLpNorm_pd_bilinearAntidiv_nsmul_le` (`k = 1`):
  `‖∂ᵢ (bilinearAntidiv f g(n·))ⱼ‖_{L^p} ≤ 16 ‖f‖_{C²} (‖g‖_{L^p} + ‖∂ᵢ g‖_{L^p})`,

for `1 ≤ p < ∞`, where `‖f‖_{C¹} = c1Norm f = sup|f| + Σᵢ sup|∂ᵢ f|` and
`‖f‖_{C²} = c2Norm f = c1Norm f + Σᵢ Σₖ sup|∂ᵢ∂ₖ f|` (sup norms of the partial derivatives).

The ingredients are the scaling `antidiv (g(n·)) = n⁻¹ (antidiv g)(n·)`, the bounds
`‖(antidiv h)ⱼ‖_{L^p} ≤ 2‖h‖_{L^p}`, `‖∂ᵢ (antidiv h)ⱼ‖_{L^p} ≤ 2(‖h‖_{L^p} + ‖∂ᵢ h‖_{L^p})` and the
dilation invariance of `L^p(𝕋^d)`.
-/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

namespace Torus

variable {d : ℕ}

/-! ### `C^k` norms through partial derivatives -/

/-- `‖f‖_{C¹} = sup|f| + Σᵢ sup|∂ᵢ f|`. -/
noncomputable def c1Norm (f : (Fin d → ℝ) → ℝ) : ℝ :=
  supNorm f + ∑ i, supNorm (pd i f)

/-- `‖f‖_{C²} = ‖f‖_{C¹} + Σᵢ Σₖ sup|∂ᵢ ∂ₖ f|`. -/
noncomputable def c2Norm (f : (Fin d → ℝ) → ℝ) : ℝ :=
  c1Norm f + ∑ i, ∑ k, supNorm (pd i (pd k f))

/-- `c1Norm f` is nonnegative. -/
theorem c1Norm_nonneg (f : (Fin d → ℝ) → ℝ) : 0 ≤ c1Norm f :=
  add_nonneg (supNorm_nonneg _) (Finset.sum_nonneg fun _ _ => supNorm_nonneg _)

/-- `c2Norm f` is nonnegative. -/
theorem c2Norm_nonneg (f : (Fin d → ℝ) → ℝ) : 0 ≤ c2Norm f :=
  add_nonneg (c1Norm_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    supNorm_nonneg _)

/-- The supremum norm of `f` is bounded above by `c1Norm f`. -/
theorem supNorm_le_c1Norm (f : (Fin d → ℝ) → ℝ) : supNorm f ≤ c1Norm f :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => supNorm_nonneg _)

/-- `∑ i, supNorm (pd i f)` is bounded above by `c1Norm f`. -/
theorem sum_supNorm_pd_le_c1Norm (f : (Fin d → ℝ) → ℝ) : ∑ i, supNorm (pd i f) ≤ c1Norm f :=
  le_add_of_nonneg_left (supNorm_nonneg _)

/-- The supremum norm of `pd i f` is bounded above by `c1Norm f`. -/
theorem supNorm_pd_le_c1Norm (f : (Fin d → ℝ) → ℝ) (i : Fin d) : supNorm (pd i f) ≤ c1Norm f :=
  (Finset.single_le_sum (fun k _ => supNorm_nonneg (pd k f)) (Finset.mem_univ i)).trans
    (sum_supNorm_pd_le_c1Norm f)

/-- `c1Norm f` is bounded above by `c2Norm f`. -/
theorem c1Norm_le_c2Norm (f : (Fin d → ℝ) → ℝ) : c1Norm f ≤ c2Norm f :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    supNorm_nonneg _)

/-- `∑ k, supNorm (pd i (pd k f))` is bounded above by `c2Norm f`. -/
theorem sum_supNorm_pd_pd_le_c2Norm (f : (Fin d → ℝ) → ℝ) (i : Fin d) :
    ∑ k, supNorm (pd i (pd k f)) ≤ c2Norm f :=
  ((Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun k _ => supNorm_nonneg (pd i' (pd k f)))
    (Finset.mem_univ i))).trans (le_add_of_nonneg_left (c1Norm_nonneg _))

/-! ### Multiplying by a bounded function -/

/-- `‖φ F‖_{L^p} ≤ sup|φ| ‖F‖_{L^p}` for bounded `φ`. -/
theorem eLpNorm_mul_le_supNorm_mul {φ F : (Fin d → ℝ) → ℝ} (hb : BddAbove (range fun x => ‖φ x‖))
    (p : ℝ≥0∞) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => φ x * F x) p (vol (Fin d))
      ≤ ENNReal.ofReal (supNorm φ) * PDEResLib.eLpNormWithoutMeasurability F p (vol (Fin d)) := by
  refine PDEResLib.eLpNormWithoutMeasurability_le_mul_of_ae_le_mul
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_supNorm hb x) (norm_nonneg _)

/-- If `φ` is periodic and `φ` is continuous, then the $L^{p}$ seminorm of `fun x => φ x * F x`
for `vol (Fin d)` is bounded above by `ENNReal.ofReal (supNorm φ) * PDEResLib.eLpNormWithoutMeasurability F p (vol (Fin d))`. -/
theorem IsPeriodic.eLpNorm_mul_le_supNorm_mul {φ F : (Fin d → ℝ) → ℝ} (hφ : IsPeriodic φ)
    (hc : Continuous φ) (p : ℝ≥0∞) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => φ x * F x) p (vol (Fin d))
      ≤ ENNReal.ofReal (supNorm φ) * PDEResLib.eLpNormWithoutMeasurability F p (vol (Fin d)) :=
  Torus.eLpNorm_mul_le_supNorm_mul (hφ.bddAbove_norm hc) p

private theorem IsPeriodic.eLpNorm_mul_le_supNorm_mul_of_continuous
    {φ F : (Fin d → ℝ) → ℝ} (hφ : IsPeriodic φ) (hc : Continuous φ) (hF : Continuous F) (p : ℝ≥0∞) :
    eLpNorm (fun x => φ x * F x) p (vol (Fin d))
      ≤ ENNReal.ofReal (supNorm φ) * eLpNorm F p (vol (Fin d)) := by
  have hm : AEStronglyMeasurable (fun x => φ x * F x) (vol (Fin d)) :=
    (hc.mul hF).aestronglyMeasurable
  simpa only [PDEResLib.eLpNormWithoutMeasurability_eq hm,
    PDEResLib.eLpNormWithoutMeasurability_eq hF.aestronglyMeasurable] using
    hφ.eLpNorm_mul_le_supNorm_mul (F := F) hc p

/-- `‖∇f ⬝ F‖_{L^p} ≤ Σᵢ sup|∂ᵢ f| ‖Fᵢ‖_{L^p}`. -/
theorem eLpNorm_dotProduct_grad_le {f : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f) (hF : Continuous F) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => dotProduct (grad f x) (F x)) p (vol (Fin d))
      ≤ ∑ i, ENNReal.ofReal (supNorm (pd i f)) * eLpNorm (fun x => F x i) p (vol (Fin d)) := by
  have : (fun x => dotProduct (grad f x) (F x)) = ∑ i, fun x => pd i f x * F x i := by
    funext x; simp [dotProduct, grad_apply, Finset.sum_apply]
  rw [this]
  refine (eLpNorm_sum_le hp).trans ?_
  exact Finset.sum_le_sum fun i _ =>
    (hf.pd i).eLpNorm_mul_le_supNorm_mul_of_continuous (continuous_pd hfc le_rfl i) (continuous_coord hF i) p

/-! ### The dilated antidivergence -/

section dilated

variable {g : (Fin d → ℝ) → ℝ}

/-- `(antidiv (g(n·)))ⱼ = n⁻¹ (antidiv g)ⱼ(n·)`. -/
theorem antidiv_nsmul_apply (hg : IsPeriodic g) (hgc : Continuous g) {n : ℕ} (hn : n ≠ 0)
    (j : Fin d) :
    (fun x => antidiv (fun y => g ((n : ℝ) • y)) x j)
      = (n : ℝ)⁻¹ • fun x => antidiv g ((n : ℝ) • x) j := by
  funext x
  rw [antidiv_comp_nsmul hg hgc hn]
  simp

/-- `‖(antidiv (g(n·)))ⱼ‖_{L^p} ≤ 2 n⁻¹ ‖g‖_{L^p}`. -/
theorem eLpNorm_antidiv_nsmul_apply_le (hg : IsPeriodic g) (hgc : Continuous g) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {n : ℕ} (hn : n ≠ 0) (j : Fin d) :
    eLpNorm (fun x => antidiv (fun y => g ((n : ℝ) • y)) x j) p (vol (Fin d))
      ≤ (n : ℝ≥0∞)⁻¹ * (2 * eLpNorm g p (vol (Fin d))) := by
  have hc := continuous_coord (continuous_antidiv hgc) j
  have hd : Continuous (fun x => antidiv g ((n : ℝ) • x) j) :=
    hc.comp (continuous_const_smul (n : ℝ))
  rw [antidiv_nsmul_apply hg hgc hn j, eLpNorm_const_smul,
    ← PDEResLib.eLpNormWithoutMeasurability_eq hd.aestronglyMeasurable,
    eLpNorm_nsmul ((hg.antidiv hgc).apply j) hn hp',
    PDEResLib.eLpNormWithoutMeasurability_eq hc.aestronglyMeasurable, enorm_inv (by exact_mod_cast hn),
    Real.enorm_natCast]
  gcongr
  exact eLpNorm_antidiv_apply_le hg hgc hp hp' j

/-- `∂ᵢ (antidiv (g(n·)))ⱼ = (∂ᵢ (antidiv g)ⱼ)(n·)`. -/
theorem pd_antidiv_nsmul_apply (hg : IsPeriodic g) (hgc : ContDiff ℝ 1 g) {n : ℕ} (hn : n ≠ 0)
    (i j : Fin d) :
    pd i (fun x => antidiv (fun y => g ((n : ℝ) • y)) x j)
      = fun x => pd i (fun y => antidiv g y j) ((n : ℝ) • x) := by
  have hd : Differentiable ℝ fun x : Fin d → ℝ => antidiv g ((n : ℝ) • x) j :=
    ((contDiff_coord (contDiff_antidiv (n := 1) hgc) j).comp
      (contDiff_const_smul (n : ℝ))).differentiable one_ne_zero
  rw [antidiv_nsmul_apply hg hgc.continuous hn j, pd_const_smul hd,
    pd_comp_const_smul (f := fun y => antidiv g y j)]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]

/-- `‖∂ᵢ (antidiv (g(n·)))ⱼ‖_{L^p} ≤ 2 (‖g‖_{L^p} + ‖∂ᵢ g‖_{L^p})`. -/
theorem eLpNorm_pd_antidiv_nsmul_apply_le (hg : IsPeriodic g) (hgc : ContDiff ℝ 1 g) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {n : ℕ} (hn : n ≠ 0) (i j : Fin d) :
    eLpNorm (pd i fun x => antidiv (fun y => g ((n : ℝ) • y)) x j) p (vol (Fin d))
      ≤ 2 * (eLpNorm g p (vol (Fin d)) + eLpNorm (pd i g) p (vol (Fin d))) := by
  have hc := continuous_pd (contDiff_coord (contDiff_antidiv (n := 1) hgc) j) le_rfl i
  have hd : Continuous (fun x => pd i (fun y => antidiv g y j) ((n : ℝ) • x)) :=
    hc.comp (continuous_const_smul (n : ℝ))
  rw [pd_antidiv_nsmul_apply hg hgc hn i j,
    ← PDEResLib.eLpNormWithoutMeasurability_eq hd.aestronglyMeasurable,
    eLpNorm_nsmul (((hg.antidiv hgc.continuous).apply j).pd i) hn hp',
    PDEResLib.eLpNormWithoutMeasurability_eq hc.aestronglyMeasurable]
  exact eLpNorm_pd_antidiv_apply_le hg hgc hp hp' i j

end dilated

/-! ### The bounds (24) for `k = 0, 1` -/

section bounds

variable {f g : (Fin d → ℝ) → ℝ}

/-- **Estimate (24), `k = 0`**: `‖(bilinearAntidiv f g(n·))ⱼ‖_{L^p} ≤ 4 ‖f‖_{C¹} n⁻¹ ‖g‖_{L^p}`. -/
theorem eLpNorm_bilinearAntidiv_nsmul_le (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f)
    (hg : IsPeriodic g) (hgc : Continuous g) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {n : ℕ}
    (hn : n ≠ 0) (j : Fin d) :
    eLpNorm (fun x => bilinearAntidiv f (fun y => g ((n : ℝ) • y)) x j) p (vol (Fin d))
      ≤ ENNReal.ofReal (4 * c1Norm f) * ((n : ℝ≥0∞)⁻¹ * eLpNorm g p (vol (Fin d))) := by
  set h : (Fin d → ℝ) → ℝ := fun y => g ((n : ℝ) • y) with hhdef
  have hh : IsPeriodic h := hg.nsmul n
  have hhc : Continuous h := hgc.comp (continuous_const_smul _)
  set A := antidiv h with hAdef
  have hA : IsPeriodic A := hh.antidiv hhc
  have hAc : Continuous A := continuous_antidiv hhc
  set w : (Fin d → ℝ) → ℝ := fun y => dotProduct (grad f y) (A y) with hwdef
  have hw : IsPeriodic w := hf.dotProduct_grad hA
  have hwc : Continuous w := continuous_dotProduct_grad hfc hAc
  set G := eLpNorm g p (vol (Fin d)) with hGdef
  have hAj : ∀ i, eLpNorm (fun x => A x i) p (vol (Fin d)) ≤ (n : ℝ≥0∞)⁻¹ * (2 * G) := fun i =>
    eLpNorm_antidiv_nsmul_apply_le hg hgc hp hp' hn i
  -- the two pieces
  have hsplit : (fun x => bilinearAntidiv f h x j)
      = (fun x => f x * A x j) - fun x => antidiv w x j := by
    funext x; simp [bilinearAntidiv, hAdef, hwdef]
  have h1 : eLpNorm (fun x => f x * A x j) p (vol (Fin d))
      ≤ ENNReal.ofReal (supNorm f) * ((n : ℝ≥0∞)⁻¹ * (2 * G)) :=
    (hf.eLpNorm_mul_le_supNorm_mul_of_continuous hfc.continuous (continuous_coord hAc j) p).trans (by gcongr; exact hAj j)
  have hwbound : eLpNorm w p (vol (Fin d))
      ≤ ENNReal.ofReal (∑ i, supNorm (pd i f)) * ((n : ℝ≥0∞)⁻¹ * (2 * G)) := by
    refine (eLpNorm_dotProduct_grad_le hf hfc hAc hp).trans ?_
    calc ∑ i, ENNReal.ofReal (supNorm (pd i f)) * eLpNorm (fun x => A x i) p (vol (Fin d))
        ≤ ∑ i, ENNReal.ofReal (supNorm (pd i f)) * ((n : ℝ≥0∞)⁻¹ * (2 * G)) :=
          Finset.sum_le_sum fun i _ => by gcongr; exact hAj i
      _ = ENNReal.ofReal (∑ i, supNorm (pd i f)) * ((n : ℝ≥0∞)⁻¹ * (2 * G)) := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => supNorm_nonneg _]
  have h2 : eLpNorm (fun x => antidiv w x j) p (vol (Fin d))
      ≤ 2 * (ENNReal.ofReal (∑ i, supNorm (pd i f)) * ((n : ℝ≥0∞)⁻¹ * (2 * G))) :=
    (eLpNorm_antidiv_apply_le hw hwc hp hp' j).trans (by gcongr)
  rw [hsplit]
  refine (eLpNorm_sub_le hp).trans ?_
  refine (add_le_add h1 h2).trans ?_
  have hM0 : 0 ≤ supNorm f := supNorm_nonneg f
  have hD0 : 0 ≤ ∑ i, supNorm (pd i f) := Finset.sum_nonneg fun _ _ => supNorm_nonneg _
  have e : ENNReal.ofReal (4 * c1Norm f)
      = 4 * ENNReal.ofReal (supNorm f) + 4 * ENNReal.ofReal (∑ i, supNorm (pd i f)) := by
    rw [c1Norm, mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [e]
  have hM : ENNReal.ofReal (supNorm f) * ((n : ℝ≥0∞)⁻¹ * (2 * G))
      ≤ 4 * ENNReal.ofReal (supNorm f) * ((n : ℝ≥0∞)⁻¹ * G) := by
    calc ENNReal.ofReal (supNorm f) * ((n : ℝ≥0∞)⁻¹ * (2 * G))
        = 2 * ENNReal.ofReal (supNorm f) * ((n : ℝ≥0∞)⁻¹ * G) := by ring
      _ ≤ 4 * ENNReal.ofReal (supNorm f) * ((n : ℝ≥0∞)⁻¹ * G) := by
          gcongr; norm_num
  have hD : 2 * (ENNReal.ofReal (∑ i, supNorm (pd i f)) * ((n : ℝ≥0∞)⁻¹ * (2 * G)))
      = 4 * ENNReal.ofReal (∑ i, supNorm (pd i f)) * ((n : ℝ≥0∞)⁻¹ * G) := by ring
  rw [hD, add_mul]
  exact add_le_add hM le_rfl

/-- `∂ᵢ (∇f ⬝ F) = Σₖ (∂ᵢ∂ₖ f) Fₖ + (∂ₖ f) ∂ᵢ Fₖ`. -/
theorem pd_dotProduct_grad {f : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hfc : ContDiff ℝ 2 f) (hF : ContDiff ℝ 1 F) (i : Fin d) :
    pd i (fun x => dotProduct (grad f x) (F x))
      = fun x => ∑ k, (pd i (pd k f) x * F x k + pd k f x * pd i (fun y => F y k) x) := by
  simp only [dotProduct, grad_apply]
  have hd : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      Differentiable ℝ fun x => pd k f x * F x k := fun k _ =>
    ((contDiff_pd (k := 1) hfc (by norm_num) k).differentiable one_ne_zero).mul
      ((contDiff_coord hF k).differentiable one_ne_zero)
  rw [pd_sum Finset.univ hd]
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (fun y => pd k f y * F y k) = pd k f * fun y => F y k := rfl
  rw [this, pd_mul ((contDiff_pd (k := 1) hfc (by norm_num) k).differentiable one_ne_zero)
    ((contDiff_coord hF k).differentiable one_ne_zero)]
  rfl

/-- **Estimate (24), `k = 1`**:
`‖∂ᵢ (bilinearAntidiv f g(n·))ⱼ‖_{L^p} ≤ 16 ‖f‖_{C²} (‖g‖_{L^p} + ‖∂ᵢ g‖_{L^p})`. -/
theorem eLpNorm_pd_bilinearAntidiv_nsmul_le (hf : IsPeriodic f) (hfc : ContDiff ℝ 2 f)
    (hg : IsPeriodic g) (hgc : ContDiff ℝ 1 g) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {n : ℕ}
    (hn : n ≠ 0) (i j : Fin d) :
    eLpNorm (pd i fun x => bilinearAntidiv f (fun y => g ((n : ℝ) • y)) x j) p (vol (Fin d))
      ≤ ENNReal.ofReal (16 * c2Norm f)
        * (eLpNorm g p (vol (Fin d)) + eLpNorm (pd i g) p (vol (Fin d))) := by
  have hfc1 : ContDiff ℝ 1 f := hfc.of_le (by norm_num)
  set h : (Fin d → ℝ) → ℝ := fun y => g ((n : ℝ) • y) with hhdef
  have hh : IsPeriodic h := hg.nsmul n
  have hhc : ContDiff ℝ 1 h := hgc.comp (contDiff_const_smul _)
  set A := antidiv h with hAdef
  have hA : IsPeriodic A := hh.antidiv hhc.continuous
  have hAc : ContDiff ℝ 1 A := contDiff_antidiv hhc
  set w : (Fin d → ℝ) → ℝ := fun y => dotProduct (grad f y) (A y) with hwdef
  have hw : IsPeriodic w := hf.dotProduct_grad hA
  have hwc : ContDiff ℝ 1 w := contDiff_dotProduct_grad hfc (by norm_num) hAc
  set B := antidiv w with hBdef
  have hBc : ContDiff ℝ 1 B := contDiff_antidiv hwc
  set G := eLpNorm g p (vol (Fin d)) with hGdef
  set S := eLpNorm g p (vol (Fin d)) + eLpNorm (pd i g) p (vol (Fin d)) with hSdef
  set K := ENNReal.ofReal (c2Norm f) with hKdef
  have hGS : G ≤ S := le_self_add
  have hn1 : (n : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
  -- bounds on the pieces of `A`
  have hAk : ∀ k, eLpNorm (fun x => A x k) p (vol (Fin d)) ≤ 2 * S := fun k =>
    (eLpNorm_antidiv_nsmul_apply_le hg hgc.continuous hp hp' hn k).trans
      (by calc (n : ℝ≥0∞)⁻¹ * (2 * G) ≤ 1 * (2 * S) := by gcongr
            _ = 2 * S := one_mul _)
  have hpAk : ∀ k, eLpNorm (pd i fun x => A x k) p (vol (Fin d)) ≤ 2 * S := fun k =>
    eLpNorm_pd_antidiv_nsmul_apply_le hg hgc hp hp' hn i k
  -- sup-norm bounds through `K`
  have hK : ∀ a, a ≤ c2Norm f → ENNReal.ofReal a ≤ K := fun a ha => ENNReal.ofReal_le_ofReal ha
  have hM : ENNReal.ofReal (supNorm f) ≤ K :=
    hK _ ((supNorm_le_c1Norm f).trans (c1Norm_le_c2Norm f))
  have hDi : ∀ k, ENNReal.ofReal (supNorm (pd k f)) ≤ K := fun k =>
    hK _ ((supNorm_pd_le_c1Norm f k).trans (c1Norm_le_c2Norm f))
  have hSumD : ENNReal.ofReal (∑ k, supNorm (pd k f)) ≤ K :=
    hK _ ((sum_supNorm_pd_le_c1Norm f).trans (c1Norm_le_c2Norm f))
  have hSumDi : ENNReal.ofReal (∑ k, supNorm (pd i (pd k f))) ≤ K :=
    hK _ (sum_supNorm_pd_pd_le_c2Norm f i)
  -- the three terms
  have hsplit : (fun x => bilinearAntidiv f h x j) = (fun x => f x * A x j) - fun x => B x j := by
    funext x; simp [bilinearAntidiv, hAdef, hwdef, hBdef]
  have hfA : Differentiable ℝ fun x => f x * A x j :=
    (hfc1.differentiable one_ne_zero).mul ((contDiff_coord hAc j).differentiable one_ne_zero)
  have hBj : Differentiable ℝ fun x => B x j := (contDiff_coord hBc j).differentiable one_ne_zero
  have hprod : pd i (fun x => f x * A x j)
      = (fun x => pd i f x * A x j) + fun x => f x * pd i (fun y => A y j) x := by
    have : (fun x => f x * A x j) = f * fun y => A y j := rfl
    rw [this, pd_mul (hfc1.differentiable one_ne_zero)
      ((contDiff_coord hAc j).differentiable one_ne_zero)]
    rfl
  have T1 : eLpNorm (fun x => pd i f x * A x j) p (vol (Fin d)) ≤ K * (2 * S) :=
    ((hf.pd i).eLpNorm_mul_le_supNorm_mul_of_continuous (continuous_pd hfc1 le_rfl i)
      (continuous_coord hAc.continuous j) p).trans
      (by gcongr; exact hDi i; exact hAk j)
  have T2 : eLpNorm (fun x => f x * pd i (fun y => A y j) x) p (vol (Fin d)) ≤ K * (2 * S) :=
    (hf.eLpNorm_mul_le_supNorm_mul_of_continuous hfc1.continuous
      (continuous_pd (contDiff_coord hAc j) le_rfl i) p).trans (by gcongr; exact hpAk j)
  have hwbound : eLpNorm w p (vol (Fin d)) ≤ K * (2 * S) := by
    refine (eLpNorm_dotProduct_grad_le hf hfc1 hAc.continuous hp).trans ?_
    calc ∑ k, ENNReal.ofReal (supNorm (pd k f)) * eLpNorm (fun x => A x k) p (vol (Fin d))
        ≤ ∑ k, ENNReal.ofReal (supNorm (pd k f)) * (2 * S) :=
          Finset.sum_le_sum fun k _ => by gcongr; exact hAk k
      _ = ENNReal.ofReal (∑ k, supNorm (pd k f)) * (2 * S) := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ => supNorm_nonneg _]
      _ ≤ K * (2 * S) := by gcongr
  have hpw : eLpNorm (pd i w) p (vol (Fin d)) ≤ K * (4 * S) := by
    rw [hwdef, pd_dotProduct_grad hfc hAc i]
    have hsum : (fun x => ∑ k, (pd i (pd k f) x * A x k + pd k f x * pd i (fun y => A y k) x))
        = ∑ k, ((fun x => pd i (pd k f) x * A x k) + fun x => pd k f x * pd i (fun y => A y k) x) := by
      funext x; simp [Finset.sum_apply]
    rw [hsum]
    refine (eLpNorm_sum_le hp).trans ?_
    calc ∑ k, eLpNorm ((fun x => pd i (pd k f) x * A x k)
            + fun x => pd k f x * pd i (fun y => A y k) x) p (vol (Fin d))
        ≤ ∑ k, (ENNReal.ofReal (supNorm (pd i (pd k f))) * (2 * S)
            + ENNReal.ofReal (supNorm (pd k f)) * (2 * S)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (eLpNorm_add_le hp).trans ?_
          refine add_le_add ?_ ?_
          · exact (((hf.pd k).pd i).eLpNorm_mul_le_supNorm_mul_of_continuous
              (continuous_pd (contDiff_pd (k := 1) hfc (by norm_num) k) le_rfl i)
              (continuous_coord hAc.continuous k) p).trans
              (by gcongr; exact hAk k)
          · exact ((hf.pd k).eLpNorm_mul_le_supNorm_mul_of_continuous (continuous_pd hfc1 le_rfl k)
              (continuous_pd (contDiff_coord hAc k) le_rfl i) p).trans
              (by gcongr; exact hpAk k)
      _ = ENNReal.ofReal (∑ k, supNorm (pd i (pd k f))) * (2 * S)
            + ENNReal.ofReal (∑ k, supNorm (pd k f)) * (2 * S) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            ENNReal.ofReal_sum_of_nonneg fun k _ => supNorm_nonneg _,
            ENNReal.ofReal_sum_of_nonneg fun k _ => supNorm_nonneg _]
      _ ≤ K * (2 * S) + K * (2 * S) := by gcongr
      _ = K * (4 * S) := by ring
  have T3 : eLpNorm (pd i fun x => B x j) p (vol (Fin d)) ≤ K * (12 * S) := by
    refine (eLpNorm_pd_antidiv_apply_le hw hwc hp hp' i j).trans ?_
    calc 2 * (eLpNorm w p (vol (Fin d)) + eLpNorm (pd i w) p (vol (Fin d)))
        ≤ 2 * (K * (2 * S) + K * (4 * S)) := by gcongr
      _ = K * (12 * S) := by ring
  -- assemble
  rw [hsplit, pd_sub hfA hBj, hprod]
  calc eLpNorm (((fun x => pd i f x * A x j) + fun x => f x * pd i (fun y => A y j) x)
          - pd i fun x => B x j) p (vol (Fin d))
      ≤ eLpNorm ((fun x => pd i f x * A x j) + fun x => f x * pd i (fun y => A y j) x) p
          (vol (Fin d)) + eLpNorm (pd i fun x => B x j) p (vol (Fin d)) :=
        eLpNorm_sub_le hp
    _ ≤ (eLpNorm (fun x => pd i f x * A x j) p (vol (Fin d))
          + eLpNorm (fun x => f x * pd i (fun y => A y j) x) p (vol (Fin d)))
          + eLpNorm (pd i fun x => B x j) p (vol (Fin d)) := by
        gcongr
        exact eLpNorm_add_le hp
    _ ≤ (K * (2 * S) + K * (2 * S)) + K * (12 * S) := by gcongr
    _ = ENNReal.ofReal (16 * c2Norm f) * S := by
        rw [ENNReal.ofReal_mul (by norm_num), hKdef]
        norm_num
        ring

end bounds

section vec

/-- `‖φ F‖_{L^p} ≤ K ‖F‖_{L^p}` when `|φ| ≤ K` for periodic continuous `φ`. -/
theorem eLpNorm_mul_le_of_abs_le {d : ℕ} {φ F : (Fin d → ℝ) → ℝ} (hφ : IsPeriodic φ)
    (hc : Continuous φ) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |φ x| ≤ K) (p : ℝ≥0∞) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => φ x * F x) p (vol (Fin d))
      ≤ ENNReal.ofReal K * PDEResLib.eLpNormWithoutMeasurability F p (vol (Fin d)) := by
  refine (hφ.eLpNorm_mul_le_supNorm_mul hc p).trans ?_
  gcongr
  exact supNorm_le hK0 fun x => by simpa [Real.norm_eq_abs] using hK x

/-- The bounded multiplication estimate for continuous inputs. -/
theorem eLpNorm_mul_le_of_abs_le_of_continuous {d : ℕ} {φ F : (Fin d → ℝ) → ℝ} (hφ : IsPeriodic φ)
    (hc : Continuous φ) (hF : Continuous F) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |φ x| ≤ K) (p : ℝ≥0∞) :
    eLpNorm (fun x => φ x * F x) p (vol (Fin d))
      ≤ ENNReal.ofReal K * eLpNorm F p (vol (Fin d)) := by
  have hm : AEStronglyMeasurable (fun x => φ x * F x) (vol (Fin d)) :=
    (hc.mul hF).aestronglyMeasurable
  simpa only [PDEResLib.eLpNormWithoutMeasurability_eq hm,
    PDEResLib.eLpNormWithoutMeasurability_eq hF.aestronglyMeasurable] using
    eLpNorm_mul_le_of_abs_le (F := F) hφ hc hK0 hK p

end vec

end Torus
