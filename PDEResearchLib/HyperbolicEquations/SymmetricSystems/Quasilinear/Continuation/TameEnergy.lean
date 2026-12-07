import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.Continuation.BlockEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.Besov
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.Paraproduct.Commutator

/-!
# The tame energy inequality

For a solution `w` on `[0, T]` (`IsSolutionOn`):

  `‖w(t)‖_{Hˢ} ≤ C ‖w(0)‖_{Hˢ} exp(C ∫₀ᵗ ‖∇U(τ)‖_∞ dτ)`   (`exists_tame_energy`),

with `C` depending only on the coefficients, `n`, `m`, `s`. Unlike `IsSolutionOn.norm_sq_le`, the
rate involves only the Lipschitz norm of the solution.

Proof: sum the block inequalities (`exists_blockEnergy_le`) with weights `2^{2js}`; the
commutator estimate (`Besov.Cutoff.exists_commutator_le` with `p = q = 2`) and Cauchy–Schwarz give
`Σ_j 2^{2js} c_j √E_j ≤ C ‖∇U‖_∞ B` for `B = Σ_j 2^{2js} E_j = ‖U‖²_{B^s_{2,2}}`, so
`B(t) ≤ B(0) + C ∫₀ᵗ ‖∇U‖_∞ B`, and Grönwall; finally `B ≍ ‖w‖²_{Hˢ}`
(`exists_besovNorm_toL2_equiv`).

The block inequalities are summed in `ℝ≥0∞` (`exists_besovEnergy_le`): the lower integral is
superadditive for arbitrary integrands (`tsum_lintegral_le`), so no measurability in time of the
commutator terms is needed. `B` itself is continuous in time (`continuousOn_besovEnergy`), and the
integral Grönwall inequality is `le_mul_exp_of_le_integral`.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace
open SchwartzMap
open scoped ENNReal

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} {s : ℝ}

namespace TameEnergy

/-- If `(n : ℝ) / 2 + 1 < s`, then `s` is nonnegative. -/
theorem nonneg_of_lt (hs : (n : ℝ) / 2 + 1 < s) : 0 ≤ s := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- If `(n : ℝ) / 2 + 1 < s`, then `s` is positive. -/
theorem pos_of_lt (hs : (n : ℝ) / 2 + 1 < s) : 0 < s := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- If `(n : ℝ) / 2 + 1 < s`, then `(Module.finrank ℝ (Sp n) : ℝ)` is strictly less than `2 * (s -
1)`. -/
theorem finrank_lt' (hs : (n : ℝ) / 2 + 1 < s) :
    (Module.finrank ℝ (Sp n) : ℝ) < 2 * (s - 1) :=
  finrank_lt (r := s - 1) (by linarith)

/-! ### The components `compFn` -/

/-- If `(n : ℝ) / 2 + 1 < s`, then `compFn hs v i x` equals `(((toZeroAtInfty (E := Sp n) ℂ
(finrank_lt (n := n) (half_lt_of_half_add_one_lt hs)) (component i v)) x).re : ℂ)`. -/
theorem compFn_apply (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) (x : Sp n) :
    compFn hs v i x =
      (((toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) (half_lt_of_half_add_one_lt hs)) (component i v)) x).re :
        ℂ) := rfl

/-- If `(n : ℝ) / 2 + 1 < s` and `v` is real, then `compFn hs v i` equals `toZeroAtInfty (E := Sp
n) ℂ (finrank_lt (n := n) (half_lt_of_half_add_one_lt hs)) (component i v)`. -/
theorem compFn_eq_toZeroAtInfty (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s}
    (hv : IsRealVector v) (i : Fin m) :
    compFn hs v i =
      toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) (half_lt_of_half_add_one_lt hs)) (component i v) := by
  funext x
  rw [compFn_apply]
  exact Complex.ext rfl (by rw [(hv i).im_toZeroAtInfty_eq_zero _ x, Complex.ofReal_im])

/-- If `(n : ℝ) / 2 + 1 < s` and `v` is real, then `compFn hs v i` agrees with `(toL2 ℂ
(nonneg_of_lt hs) (component i v) : Sp n → ℂ)` almost everywhere with respect to `volume`. -/
theorem compFn_ae_eq (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s} (hv : IsRealVector v)
    (i : Fin m) :
    compFn hs v i =ᵐ[volume] (toL2 ℂ (nonneg_of_lt hs) (component i v) : Sp n → ℂ) := by
  rw [compFn_eq_toZeroAtInfty hs hv]
  exact (coeFn_toL2_ae_eq_toZeroAtInfty _ (component i v)).symm

/-- If `(n : ℝ) / 2 + 1 < s` and `v` is real, then `compFn hs v i` belongs to $L^2$ with respect
to `volume`. -/
theorem memLp_compFn (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s} (hv : IsRealVector v)
    (i : Fin m) : MemLp (compFn hs v i) 2 volume :=
  (Lp.memLp _).ae_eq (compFn_ae_eq hs hv i).symm

/-- Assume `(n : ℝ) / 2 + 1 < s`, `v` is real, and `compFn hs v i` belongs to $L^2$ with respect
to `volume`. Then `Besov.ofFun 2 h` equals `((toL2 ℂ (nonneg_of_lt hs) (component i v) : Lp ℂ 2
(volume : Measure (Sp n))) : 𝓢'(Sp n, ℂ))`. -/
theorem ofFun_compFn (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s} (hv : IsRealVector v)
    (i : Fin m) (h : MemLp (compFn hs v i) 2 volume) :
    Besov.ofFun 2 h =
      ((toL2 ℂ (nonneg_of_lt hs) (component i v) : Lp ℂ 2 (volume : Measure (Sp n))) :
        𝓢'(Sp n, ℂ)) := by
  rw [Besov.ofFun, MemLp.toLp_congr h (Lp.memLp _) (compFn_ae_eq hs hv i), Lp.toLp_coeFn]

/-- If `(n : ℝ) / 2 + 1 < s`, then `compFn hs v i` is continuously differentiable. -/
theorem contDiff_compFn (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) :
    ContDiff ℝ 1 (compFn hs v i) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_pi.1 (contDiff_pointwise hs v)) i)

/-- If `(n : ℝ) / 2 + 1 < s`, then `compFn hs v i` belongs to $L^\infty$ with respect to `volume`.
-/
theorem memLp_top_compFn (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) :
    MemLp (compFn hs v i) ⊤ volume := by
  refine memLp_top_of_bound (contDiff_compFn hs v i).continuous.aestronglyMeasurable
    ((sobolevEmbeddingConst (Sp n) s).toReal * ‖component i v‖) (ae_of_all _ fun x => ?_)
  rw [compFn_apply, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    (norm_fourierInv_fourierRep_le (finrank_lt (n := n) (half_lt_of_half_add_one_lt hs)) _ x)

/-- If `(n : ℝ) / 2 + 1 < s`, then the Fréchet derivative of `compFn hs v i` at `x` equals
`Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp (fderiv ℝ (pointwise n m
(half_lt_of_half_add_one_lt hs) v) x))`. -/
theorem fderiv_compFn (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) (x : Sp n) :
    fderiv ℝ (compFn hs v i) x = Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj i).comp
        (fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x)) := by
  have hd : DifferentiableAt ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x :=
    (contDiff_pointwise hs v).differentiable one_ne_zero x
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt.comp x
      hd.hasFDerivAt))
  exact h.fderiv

/-- The norm of `L` is bounded above by `∑ k, ‖L (ek k)‖`. -/
theorem norm_le_sum_norm_apply_ek (L : Sp n →L[ℝ] ℂ) : ‖L‖ ≤ ∑ k, ‖L (ek k)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun h => ?_
  have e : L h = ∑ k, h k • L (ek k) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h]
    simp
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, mul_comm]
  gcongr
  exact PiLp.norm_apply_le h k

/-- If `(n : ℝ) / 2 + 1 < s`, then the norm of `fderiv ℝ (compFn hs v i) x` is bounded above by
the norm of `fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x`. -/
theorem norm_fderiv_compFn_le (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m)
    (x : Sp n) :
    ‖fderiv ℝ (compFn hs v i) x‖ ≤
      ‖fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x‖ := by
  rw [fderiv_compFn]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, Complex.norm_real]
  exact (norm_le_pi_norm _ i).trans (ContinuousLinearMap.le_opNorm _ h)

/-- If `(n : ℝ) / 2 + 1 < s`, then the $L^\infty$ seminorm of `fun x => fderiv ℝ (compFn hs v i)
x` for `volume` is bounded above by `lipNorm hs v`. -/
theorem eLpNorm_fderiv_compFn_le (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) :
    eLpNorm (fun x => fderiv ℝ (compFn hs v i) x) ⊤ volume ≤ lipNorm hs v :=
  eLpNorm_mono fun x => norm_fderiv_compFn_le hs v i x

/-- If `(n : ℝ) / 2 + 1 < s`, then `lipNorm hs v` is finite. -/
theorem lipNorm_ne_top (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) : lipNorm hs v ≠ ⊤ := by
  obtain ⟨C, -, hC⟩ := exists_lipNorm_le (m := m) hs
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC v)

/-- If `(n : ℝ) / 2 + 1 < s`, then the map `fun x => fderiv ℝ (compFn hs v i) x` belongs to
$L^\infty$ with respect to `volume`. -/
theorem memLp_top_fderiv_compFn (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) :
    MemLp (fun x => fderiv ℝ (compFn hs v i) x) ⊤ volume :=
  ⟨((contDiff_compFn hs v i).continuous_fderiv one_ne_zero).aestronglyMeasurable,
    (eLpNorm_fderiv_compFn_le hs v i).trans_lt (lipNorm_ne_top hs v).lt_top⟩

/-- If `(n : ℝ) / 2 + 1 < s`, then `fderiv ℝ (compFn hs v i) x h` equals `((toZeroAtInfty (E := Sp
n) ℂ (finrank_lt' (n := n) hs) (lineDerivCLM ℂ h (component i v)) x).re : ℂ)`. -/
theorem fderiv_compFn_apply (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m)
    (x h : Sp n) :
    fderiv ℝ (compFn hs v i) x h =
      ((toZeroAtInfty (E := Sp n) ℂ (finrank_lt' (n := n) hs) (lineDerivCLM ℂ h (component i v)) x).re : ℂ) := by
  have hd : DifferentiableAt ℝ (toZeroAtInfty (E := Sp n) ℂ (finrank_lt_of_sub_one (finrank_lt' (n := n) hs))
      (component i v)) x :=
    (contDiff_toZeroAtInfty_one hs (component i v)).differentiable one_ne_zero x
  have e : compFn hs v i = (Complex.ofRealCLM.comp Complex.reCLM) ∘
      (toZeroAtInfty (E := Sp n) ℂ (finrank_lt_of_sub_one (finrank_lt' (n := n) hs)) (component i v)) := rfl
  rw [e, ((ContinuousLinearMap.hasFDerivAt _).comp x hd.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.reCLM_apply,
    Complex.ofRealCLM_apply]
  exact congrArg (fun z : ℂ => (z.re : ℂ))
    (fderiv_toZeroAtInfty (finrank_lt' (n := n) hs) (component i v) x h)

/-- If `(n : ℝ) / 2 + 1 < s`, then the map `fun x => fderiv ℝ (compFn hs v i) x` belongs to $L^2$
with respect to `volume`. -/
theorem memLp_fderiv_compFn (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) :
    MemLp (fun x => fderiv ℝ (compFn hs v i) x) 2 volume := by
  have hg : MemLp (fun x => ∑ k, ‖toZeroAtInfty (E := Sp n) ℂ (finrank_lt' (n := n) hs)
      (lineDerivCLM ℂ (ek k) (component i v)) x‖) 2 volume := by
    refine memLp_finsetSum _ fun k _ => ?_
    exact (Lp.memLp _).norm.ae_eq
      ((coeFn_toL2_ae_eq_toZeroAtInfty (finrank_lt' (n := n) hs) _).fun_comp norm)
  refine hg.of_le ((contDiff_compFn hs v i).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  refine (norm_le_sum_norm_apply_ek _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [fderiv_compFn_apply, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

/-! ### The Besov energy `B = Σ_i ‖v_i‖²_{B^s_{2,2}} = Σ_j 2^{2js} E_j` -/

/-- `eLpNorm a 2 Measure.count ^ 2` expands as the sum `∑' j, a j ^ 2`. -/
theorem eLpNorm_count_two_sq (a : ℕ → ℝ≥0∞) :
    eLpNorm a 2 Measure.count ^ 2 = ∑' j, a j ^ 2 := by
  rw [Besov.eLpNorm_count_eq _ two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `β_i(v) = ‖v_i‖_{B^s_{2,2}}`. -/
def besovComp (χ : Besov.Cutoff (Sp n)) (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s)
    (i : Fin m) : ℝ≥0∞ :=
  χ.besovNorm s 2 2 ((toL2 ℂ (nonneg_of_lt hs) (component i v) :
    Lp ℂ 2 (volume : Measure (Sp n))) : 𝓢'(Sp n, ℂ))

/-- `B(v) = Σ_i ‖v_i‖²_{B^s_{2,2}}`. -/
def besovEnergy (χ : Besov.Cutoff (Sp n)) (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) :
    ℝ≥0∞ :=
  ∑ i, besovComp χ hs v i ^ 2

variable (χ : Besov.Cutoff (Sp n))

/-- Assume `(n : ℝ) / 2 + 1 < s`, `v` is real, and `compFn hs v i` belongs to $L^2$ with respect
to `volume`. Then `besovComp χ hs v i` equals `χ.besovNorm s 2 2 (Besov.ofFun 2 h)`. -/
theorem besovComp_eq (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s} (hv : IsRealVector v)
    (i : Fin m) (h : MemLp (compFn hs v i) 2 volume) :
    besovComp χ hs v i = χ.besovNorm s 2 2 (Besov.ofFun 2 h) := by
  rw [ofFun_compFn hs hv i h, besovComp]

/-- If `(n : ℝ) / 2 + 1 < s` and `v` is real, then `besovComp χ hs v i ^ 2` expands as the sum `∑'
j, Besov.Cutoff.weight s j ^ 2 * eLpNorm (χ.blockFn j (compFn hs v i)) 2 volume ^ 2`. -/
theorem besovComp_sq (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s} (hv : IsRealVector v)
    (i : Fin m) :
    besovComp χ hs v i ^ 2 = ∑' j, Besov.Cutoff.weight s j ^ 2 *
      eLpNorm (χ.blockFn j (compFn hs v i)) 2 volume ^ 2 := by
  rw [besovComp_eq χ hs hv i (memLp_compFn hs hv i), Besov.Cutoff.besovNorm,
    eLpNorm_count_two_sq]
  congr 1
  funext j
  rw [Besov.Cutoff.besovSeq, mul_pow, χ.distLpNorm_blockOp_ofFun]

/-- If `(n : ℝ) / 2 + 1 < s` and `v` is real, then the nonnegative extended-real value of
`blockEnergy χ hs j v` expands as the sum `∑ i, eLpNorm (χ.blockFn j (compFn hs v i)) 2 volume ^
2`. -/
theorem ofReal_blockEnergy (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s} (hv : IsRealVector v)
    (j : ℕ) :
    ENNReal.ofReal (blockEnergy χ hs j v) =
      ∑ i, eLpNorm (χ.blockFn j (compFn hs v i)) 2 volume ^ 2 := by
  rw [blockEnergy, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (χ.memLp_blockFn j (memLp_compFn hs hv i)).eLpNorm_ne_top]

/-- If `(n : ℝ) / 2 + 1 < s` and `v` is real, then `besovEnergy χ hs v` expands as the sum `∑' j,
Besov.Cutoff.weight s j ^ 2 * ENNReal.ofReal (blockEnergy χ hs j v)`. -/
theorem besovEnergy_eq (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s} (hv : IsRealVector v) :
    besovEnergy χ hs v =
      ∑' j, Besov.Cutoff.weight s j ^ 2 * ENNReal.ofReal (blockEnergy χ hs j v) := by
  simp_rw [besovEnergy, besovComp_sq χ hs hv, ofReal_blockEnergy χ hs hv, Finset.mul_sum]
  exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm

/-- If `(n : ℝ) / 2 + 1 < s`, then `blockEnergy χ hs j v` is nonnegative. -/
theorem blockEnergy_nonneg (hs : (n : ℝ) / 2 + 1 < s) (j : ℕ) (v : 𝐇[n, m] s) :
    0 ≤ blockEnergy χ hs j v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- If `(n : ℝ) / 2 + 1 < s`, then `besovComp χ hs u i` is bounded above by `besovComp χ hs (u -
u') i + besovComp χ hs u' i`. -/
theorem besovComp_le_add (hs : (n : ℝ) / 2 + 1 < s) (u u' : 𝐇[n, m] s) (i : Fin m) :
    besovComp χ hs u i ≤ besovComp χ hs (u - u') i + besovComp χ hs u' i := by
  have e : component i u = component i (u - u') + component i u' := by simp
  simp only [besovComp]
  rw [e, map_add, Besov.coe_Lp_add]
  exact χ.besovNorm_add_le (by norm_num) _ _

/-- The dyadic Besov component norm is equivalent to the Sobolev norm of the corresponding
component, uniformly over component indices. -/
theorem exists_besovComp_equiv (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (v : 𝐇[n, m] s) (i : Fin m),
      ENNReal.ofReal (c * ‖component i v‖) ≤ besovComp χ hs v i ∧
        besovComp χ hs v i ≤ ENNReal.ofReal (C * ‖component i v‖) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_besovNorm_toL2_equiv χ (nonneg_of_lt hs)
  exact ⟨c, C, hc, hC, fun v i => h (component i v)⟩

/-- If `(n : ℝ) / 2 + 1 < s`, then `besovComp χ hs v i` is finite. -/
theorem besovComp_ne_top (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) :
    besovComp χ hs v i ≠ ⊤ := by
  obtain ⟨c, C, -, -, h⟩ := exists_besovComp_equiv χ (m := m) hs
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h v i).2

/-- If `(n : ℝ) / 2 + 1 < s`, then `(besovEnergy χ hs v).toReal` expands as the sum `∑ i,
(besovComp χ hs v i).toReal ^ 2`. -/
theorem besovEnergy_toReal (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) :
    (besovEnergy χ hs v).toReal = ∑ i, (besovComp χ hs v i).toReal ^ 2 := by
  rw [besovEnergy, ENNReal.toReal_sum fun i _ =>
    ENNReal.pow_ne_top (besovComp_ne_top χ hs v i)]
  simp only [ENNReal.toReal_pow]

/-- If `(n : ℝ) / 2 + 1 < s`, then `besovEnergy χ hs v` is finite. -/
theorem besovEnergy_ne_top (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) :
    besovEnergy χ hs v ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun i _ => ENNReal.pow_ne_top (besovComp_ne_top χ hs v i)

/-- If `(n : ℝ) / 2 + 1 < s`, then there exists `c C : ℝ` such that `c` is positive and `C` is
positive and for every `v : 𝐇[n, m] s`, `c ^ 2 * ‖v‖ ^ 2` is bounded above by `(besovEnergy χ hs
v).toReal` and `(besovEnergy χ hs v).toReal` is bounded above by `C ^ 2 * ‖v‖ ^ 2`. -/
theorem exists_besovEnergy_equiv (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : 𝐇[n, m] s,
      c ^ 2 * ‖v‖ ^ 2 ≤ (besovEnergy χ hs v).toReal ∧
        (besovEnergy χ hs v).toReal ≤ C ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_besovComp_equiv χ (m := m) hs
  refine ⟨c, C, hc, hC, fun v => ?_⟩
  rw [besovEnergy_toReal, norm_sq_eq_sum, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact (ENNReal.ofReal_le_iff_le_toReal (besovComp_ne_top χ hs v i)).1 (h v i).1
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (h v i).2) 2

/-- If `(n : ℝ) / 2 + 1 < s`, then there exists `C : ℝ` such that `C` is positive and for every
`(u u' : 𝐇[n, m] s) (i : Fin m)`, the absolute value of `(besovComp χ hs u i).toReal - (besovComp
χ hs u' i).toReal` is bounded above by `C * ‖u - u'‖`. -/
theorem exists_lipschitz_besovComp (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u u' : 𝐇[n, m] s) (i : Fin m),
      |(besovComp χ hs u i).toReal - (besovComp χ hs u' i).toReal| ≤ C * ‖u - u'‖ := by
  obtain ⟨c, C, -, hC, h⟩ := exists_besovComp_equiv χ (m := m) hs
  have key : ∀ u u' : 𝐇[n, m] s, ∀ i, (besovComp χ hs u i).toReal ≤
      C * ‖u - u'‖ + (besovComp χ hs u' i).toReal := fun u u' i => by
    have h1 := besovComp_le_add χ hs u u' i
    rw [← ENNReal.toReal_le_toReal (besovComp_ne_top χ hs u i)
      (ENNReal.add_ne_top.2 ⟨besovComp_ne_top χ hs _ i, besovComp_ne_top χ hs u' i⟩),
      ENNReal.toReal_add (besovComp_ne_top χ hs _ i) (besovComp_ne_top χ hs u' i)] at h1
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (h (u - u') i).2
    have h3 : ‖component i (u - u')‖ ≤ ‖u - u'‖ := norm_component_le _ i
    nlinarith
  refine ⟨C, hC, fun u u' i => abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
  · linarith [key u u' i]
  · have := key u' u i
    rw [norm_sub_rev] at this
    linarith

/-- If `(n : ℝ) / 2 + 1 < s` and `IsSolutionOn a hs T w`, then `fun t => (besovEnergy χ hs (w t :
𝐇[n, m] s)).toReal` is continuous on `Icc 0 T`. -/
theorem continuousOn_besovEnergy {a : AffineCoeff n m} (hs : (n : ℝ) / 2 + 1 < s) {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) :
    ContinuousOn (fun t => (besovEnergy χ hs (w t : 𝐇[n, m] s)).toReal) (Icc 0 T) := by
  obtain ⟨C, hC, hL⟩ := exists_lipschitz_besovComp χ (m := m) hs
  simp_rw [besovEnergy_toReal]
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hl : LipschitzWith (Real.toNNReal C) fun u : 𝐇[n, m] s =>
      (besovComp χ hs u i).toReal := by
    refine LipschitzWith.of_dist_le_mul fun u u' => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC.le]
    exact hL u u' i
  exact ((hl.continuous.comp continuous_subtype_val).comp_continuousOn h.continuousOn).pow 2

/-! ### The commutator sum -/

omit χ in
/-- Cauchy–Schwarz for series. -/
theorem tsum_mul_le (f g : ℕ → ℝ≥0∞) :
    ∑' j, f j * g j ≤ eLpNorm f 2 Measure.count * eLpNorm g 2 Measure.count := by
  calc ∑' j, f j * g j = ∫⁻ j, (f * g) j ∂Measure.count := (lintegral_count _).symm
    _ ≤ (∫⁻ j, f j ^ (2 : ℝ) ∂Measure.count) ^ (1 / (2 : ℝ)) *
          (∫⁻ j, g j ^ (2 : ℝ) ∂Measure.count) ^ (1 / (2 : ℝ)) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
          measurable_from_nat.aemeasurable measurable_from_nat.aemeasurable
    _ = _ := by
        rw [lintegral_count, lintegral_count,
          Besov.eLpNorm_count_eq _ two_ne_zero ENNReal.ofNat_ne_top,
          Besov.eLpNorm_count_eq _ two_ne_zero ENNReal.ofNat_ne_top]
        norm_num

omit χ in
/-- `∑' j, ∑ p` belongs to `t, f p j = ∑ p ∈ t, ∑' j, f p j`. -/
theorem tsum_finsetSum' {ι : Type*} (t : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑' j, ∑ p ∈ t, f p j = ∑ p ∈ t, ∑' j, f p j :=
  Summable.tsum_finsetSum fun _ _ => ENNReal.summable

omit χ in
/-- The nonnegative extended-real value of `(∑ p ∈ t, f p)` is bounded above by `∑ p ∈ t,
ENNReal.ofReal (f p)`. -/
theorem ofReal_sum_le {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ p ∈ t, f p) ≤ ∑ p ∈ t, ENNReal.ofReal (f p) :=
  Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
    (fun _ _ => ENNReal.ofReal_add_le) t f

omit χ in
/-- `(x ^ 2) ^ (1 / (2 : ℝ))` equals `x`. -/
theorem eq_rpow_half_sq (x : ℝ≥0∞) : (x ^ 2) ^ (1 / (2 : ℝ)) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit χ in
/-- `x ^ (1 / (2 : ℝ)) * x ^ (1 / (2 : ℝ))` equals `x`. -/
theorem rpow_half_mul_self (x : ℝ≥0∞) : x ^ (1 / (2 : ℝ)) * x ^ (1 / (2 : ℝ)) = x := by
  rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- If `(n : ℝ) / 2 + 1 < s`, then `besovComp χ hs v i` is bounded above by `besovEnergy χ hs v ^
(1 / (2 : ℝ))`. -/
theorem besovComp_le (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) :
    besovComp χ hs v i ≤ besovEnergy χ hs v ^ (1 / (2 : ℝ)) := by
  rw [← eq_rpow_half_sq (besovComp χ hs v i)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  exact Finset.single_le_sum (f := fun i => besovComp χ hs v i ^ 2) (fun _ _ => bot_le)
    (Finset.mem_univ i)

/-- If `(n : ℝ) / 2 + 1 < s` and `v` is real, then the $L^2$ seminorm of `fun j =>
Besov.Cutoff.weight s j * ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v))` for `Measure.count`
equals `besovEnergy χ hs v ^ (1 / (2 : ℝ))`. -/
theorem eLpNorm_weight_sqrt_blockEnergy (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s}
    (hv : IsRealVector v) :
    eLpNorm (fun j => Besov.Cutoff.weight s j *
      ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v))) 2 Measure.count =
        besovEnergy χ hs v ^ (1 / (2 : ℝ)) := by
  rw [← eq_rpow_half_sq (eLpNorm _ 2 Measure.count), eLpNorm_count_two_sq,
    besovEnergy_eq χ hs hv]
  congr 2
  funext j
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (blockEnergy_nonneg χ hs j v)]

/-- `Σ_j 2^{2js} c_j √E_j ≤ K ‖∇U‖_∞ B`. -/
theorem exists_tsum_blockComm_le (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : 𝐇[n, m] s, IsRealVector v →
      ∑' j, Besov.Cutoff.weight s j ^ 2 * (ENNReal.ofReal (blockComm a χ hs j v) *
          ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v))) ≤
        ENNReal.ofReal K * lipNorm hs v * besovEnergy χ hs v := by
  obtain ⟨Cc, hCc, hcomm⟩ := χ.exists_commutator_le (p := 2) (q := 2) (pos_of_lt hs)
    (by norm_num) (by norm_num)
  set Kₑ : ℝ≥0∞ := ∑ k, ∑ j' : Fin m, ∑ i : Fin m, ∑ l : Fin m,
    ENNReal.ofReal |a.A1 k j' i l| * (Cc * ‖ek k‖ₑ * 2) with hKₑ
  have hKfin : Kₑ ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun k _ => ENNReal.sum_ne_top.2 fun j' _ =>
      ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun l _ => ?_
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCc enorm_ne_top) (by norm_num))
  refine ⟨Kₑ.toReal, ENNReal.toReal_nonneg, fun v hv => ?_⟩
  rw [ENNReal.ofReal_toReal hKfin]
  set L := lipNorm hs v
  set B := besovEnergy χ hs v
  set D : Fin n → Fin m → Fin m → ℕ → ℝ≥0∞ := fun k j' l j => eLpNorm (fun x =>
      χ.blockFn j (fun y => compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k)) x -
        compFn hs v j' x * χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k)) x)
      2 volume with hD
  set y : ℕ → ℝ≥0∞ := fun j => Besov.Cutoff.weight s j *
    ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v)) with hy
  -- the commutator estimate
  have hDle : ∀ k j' l, eLpNorm (fun j => Besov.Cutoff.weight s j * D k j' l j) 2
      Measure.count ≤ Cc * ‖ek k‖ₑ * 2 * L * B ^ (1 / (2 : ℝ)) := by
    intro k j' l
    have h := hcomm (ek k) (contDiff_compFn hs v j') (contDiff_compFn hs v l)
      (memLp_compFn hs hv j') (memLp_top_compFn hs v j') (memLp_top_fderiv_compFn hs v j')
      (memLp_compFn hs hv l) (memLp_top_compFn hs v l) (memLp_fderiv_compFn hs v l)
      (memLp_top_fderiv_compFn hs v l)
    rw [← besovComp_eq χ hs hv, ← besovComp_eq χ hs hv] at h
    refine h.trans ?_
    calc Cc * ‖ek k‖ₑ * (eLpNorm (fun x => fderiv ℝ (compFn hs v j') x) ⊤ volume *
            besovComp χ hs v l + besovComp χ hs v j' *
              eLpNorm (fun x => fderiv ℝ (compFn hs v l) x) ⊤ volume)
        ≤ Cc * ‖ek k‖ₑ * (L * B ^ (1 / (2 : ℝ)) + B ^ (1 / (2 : ℝ)) * L) := by
          gcongr
          · exact eLpNorm_fderiv_compFn_le hs v j'
          · exact besovComp_le χ hs v l
          · exact besovComp_le χ hs v j'
          · exact eLpNorm_fderiv_compFn_le hs v l
      _ = Cc * ‖ek k‖ₑ * 2 * L * B ^ (1 / (2 : ℝ)) := by ring
  -- the pointwise bound on `c_j`
  have hc : ∀ j, ENNReal.ofReal (blockComm a χ hs j v) ≤
      ∑ k, ∑ j', ∑ i, ∑ l, ENNReal.ofReal |a.A1 k j' i l| * D k j' l j := by
    intro j
    refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (ofReal_sum_le _ _).trans
      (Finset.sum_le_sum fun j' _ => (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))))
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr
    exact ENNReal.ofReal_toReal_le
  calc ∑' j, Besov.Cutoff.weight s j ^ 2 * (ENNReal.ofReal (blockComm a χ hs j v) *
          ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v)))
      ≤ ∑' j, ∑ k, ∑ j', ∑ i, ∑ l, ENNReal.ofReal |a.A1 k j' i l| *
          ((Besov.Cutoff.weight s j * D k j' l j) * y j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        calc Besov.Cutoff.weight s j ^ 2 * (ENNReal.ofReal (blockComm a χ hs j v) *
              ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v)))
            ≤ Besov.Cutoff.weight s j ^ 2 * ((∑ k, ∑ j', ∑ i, ∑ l,
                ENNReal.ofReal |a.A1 k j' i l| * D k j' l j) *
                  ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v))) := by
              gcongr
              exact hc j
          _ = _ := by
              simp only [Finset.mul_sum, Finset.sum_mul, hy]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j' _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
              ring
    _ = ∑ k, ∑ j', ∑ i, ∑ l, ENNReal.ofReal |a.A1 k j' i l| *
          ∑' j, (Besov.Cutoff.weight s j * D k j' l j) * y j := by
        simp only [tsum_finsetSum', ENNReal.tsum_mul_left]
    _ ≤ ∑ k, ∑ j' : Fin m, ∑ i : Fin m, ∑ l : Fin m, ENNReal.ofReal |a.A1 k j' i l| *
          (Cc * ‖ek k‖ₑ * 2 * (L * B)) := by
        gcongr with k _ j' _ i _ l _
        refine (tsum_mul_le _ _).trans ?_
        rw [hy, eLpNorm_weight_sqrt_blockEnergy χ hs hv]
        calc _ ≤ Cc * ‖ek k‖ₑ * 2 * L * B ^ (1 / (2 : ℝ)) * B ^ (1 / (2 : ℝ)) := by
              gcongr
              exact hDle k j' l
          _ = _ := by rw [mul_assoc, rpow_half_mul_self]; ring
    _ = Kₑ * L * B := by
        rw [hKₑ]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j' _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        ring

/-! ### Summing the block inequalities -/

omit χ in
/-- If `∀ x, 0 ≤ f x`, then the nonnegative extended-real value of `(∫ x, f x ∂μ)` is bounded
above by `∫⁻ x, ENNReal.ofReal (f x) ∂μ`. -/
theorem ofReal_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

omit χ in
/-- `∑' j, ∫⁻ x, f j x ∂μ` is bounded above by `∫⁻ x, ∑' j, f j x ∂μ`. -/
theorem tsum_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ≥0∞) : ∑' j, ∫⁻ x, f j x ∂μ ≤ ∫⁻ x, ∑' j, f j x ∂μ := by
  have h : ∀ N, ∑ j ∈ Finset.range N, ∫⁻ x, f j x ∂μ ≤
      ∫⁻ x, ∑ j ∈ Finset.range N, f j x ∂μ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact (add_le_add ih le_rfl).trans (le_lintegral_add _ _)
  exact ENNReal.tsum_le_of_sum_range_le fun N =>
    (h N).trans (lintegral_mono fun x => ENNReal.sum_le_tsum _)

/-- `B(t) ≤ B(0) + K ∫₀ᵗ ‖∇U‖_∞ B`. -/
theorem exists_besovEnergy_le (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : ℝ} {w : ℝ → 𝐇ᵣ[n, m] s}, IsSolutionOn a hs T w →
      ∀ t ∈ Icc 0 T,
        besovEnergy χ hs (w t : 𝐇[n, m] s) ≤ besovEnergy χ hs (w 0 : 𝐇[n, m] s) +
          ∫⁻ τ in Ioc 0 t, ENNReal.ofReal K *
            ENNReal.ofReal (lipNorm hs (w τ : 𝐇[n, m] s)).toReal *
              besovEnergy χ hs (w τ : 𝐇[n, m] s) := by
  obtain ⟨Cb, hCb, hblock⟩ := exists_blockEnergy_le a χ hs
  obtain ⟨K, hK, hcomm⟩ := exists_tsum_blockComm_le χ a hs
  refine ⟨Cb + 2 * K, by positivity, fun {T w} h t ht => ?_⟩
  have hreal : ∀ τ, IsRealVector (w τ : 𝐇[n, m] s) := fun τ => (w τ).2
  set W : ℕ → ℝ≥0∞ := fun j => Besov.Cutoff.weight s j ^ 2 with hW
  have hWne : ∀ j, W j ≠ ⊤ := fun j =>
    ENNReal.pow_ne_top (by simp [Besov.Cutoff.weight])
  set f : ℕ → ℝ → ℝ := fun j τ => Cb * (lipNorm hs (w τ : 𝐇[n, m] s)).toReal *
      blockEnergy χ hs j (w τ : 𝐇[n, m] s) +
    2 * blockComm a χ hs j (w τ : 𝐇[n, m] s) *
      Real.sqrt (blockEnergy χ hs j (w τ : 𝐇[n, m] s)) with hf
  have hc0 : ∀ j (v : 𝐇[n, m] s), 0 ≤ blockComm a χ hs j v := fun j v =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hf0 : ∀ j τ, 0 ≤ f j τ := fun j τ => by
    have := blockEnergy_nonneg χ hs j (w τ : 𝐇[n, m] s)
    have := hc0 j (w τ : 𝐇[n, m] s)
    have : 0 ≤ (lipNorm hs (w τ : 𝐇[n, m] s)).toReal := ENNReal.toReal_nonneg
    positivity
  -- each block
  have hj : ∀ j, ENNReal.ofReal (blockEnergy χ hs j (w t : 𝐇[n, m] s)) ≤
      ENNReal.ofReal (blockEnergy χ hs j (w 0 : 𝐇[n, m] s)) +
        ∫⁻ τ in Ioc 0 t, ENNReal.ofReal (f j τ) := by
    intro j
    have hB := hblock h j t ht
    rw [intervalIntegral.integral_of_le ht.1] at hB
    exact (ENNReal.ofReal_le_ofReal hB).trans ((ENNReal.ofReal_add_le).trans
      (add_le_add le_rfl (ofReal_integral_le _ (hf0 j))))
  -- the pointwise bound for the summed integrand
  have hpt : ∀ τ, ∑' j, W j * ENNReal.ofReal (f j τ) ≤ ENNReal.ofReal (Cb + 2 * K) *
      ENNReal.ofReal (lipNorm hs (w τ : 𝐇[n, m] s)).toReal *
        besovEnergy χ hs (w τ : 𝐇[n, m] s) := by
    intro τ
    set v : 𝐇[n, m] s := (w τ : 𝐇[n, m] s)
    have hL : ENNReal.ofReal (lipNorm hs v).toReal = lipNorm hs v :=
      ENNReal.ofReal_toReal (lipNorm_ne_top hs v)
    have e : ∀ j, ENNReal.ofReal (f j τ) = ENNReal.ofReal Cb * lipNorm hs v *
        ENNReal.ofReal (blockEnergy χ hs j v) + 2 * (ENNReal.ofReal (blockComm a χ hs j v) *
          ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v))) := by
      intro j
      have h1 := blockEnergy_nonneg χ hs j v
      have h2 := hc0 j v
      rw [hf, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCb, hL,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_ofNat]
      ring
    simp_rw [e, mul_add, ENNReal.tsum_add]
    calc ∑' j, W j * (ENNReal.ofReal Cb * lipNorm hs v * ENNReal.ofReal (blockEnergy χ hs j v)) +
          ∑' j, W j * (2 * (ENNReal.ofReal (blockComm a χ hs j v) *
            ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v))))
        = ENNReal.ofReal Cb * lipNorm hs v * besovEnergy χ hs v +
            2 * ∑' j, W j * (ENNReal.ofReal (blockComm a χ hs j v) *
              ENNReal.ofReal (Real.sqrt (blockEnergy χ hs j v))) := by
          rw [besovEnergy_eq χ hs (hreal τ), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          congr 1 <;> refine tsum_congr fun j => ?_ <;> ring
      _ ≤ ENNReal.ofReal Cb * lipNorm hs v * besovEnergy χ hs v +
            2 * (ENNReal.ofReal K * lipNorm hs v * besovEnergy χ hs v) := by
          gcongr
          exact hcomm v (hreal τ)
      _ = _ := by
          rw [hL, ENNReal.ofReal_add hCb (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
          ring
  calc besovEnergy χ hs (w t : 𝐇[n, m] s)
      = ∑' j, W j * ENNReal.ofReal (blockEnergy χ hs j (w t : 𝐇[n, m] s)) :=
        besovEnergy_eq χ hs (hreal t)
    _ ≤ ∑' j, (W j * ENNReal.ofReal (blockEnergy χ hs j (w 0 : 𝐇[n, m] s)) +
          ∫⁻ τ in Ioc 0 t, W j * ENNReal.ofReal (f j τ)) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [lintegral_const_mul' _ _ (hWne j), ← mul_add]
        gcongr
        exact hj j
    _ ≤ besovEnergy χ hs (w 0 : 𝐇[n, m] s) +
          ∫⁻ τ in Ioc 0 t, ∑' j, W j * ENNReal.ofReal (f j τ) := by
        rw [ENNReal.tsum_add, ← besovEnergy_eq χ hs (hreal 0)]
        gcongr
        exact tsum_lintegral_le _ _
    _ ≤ _ := by
        gcongr with τ
        exact hpt τ

/-! ### Grönwall -/

omit χ in
/-- **Integral Grönwall**: `b ≤ b₀ + ∫₀ᵗ g b` with `g ≥ 0` gives `b ≤ b₀ exp(∫₀ᵗ g)`. -/
theorem le_mul_exp_of_le_integral {T b₀ : ℝ} {g b : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (hg0 : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (h : ∀ t ∈ Icc 0 T, b t ≤ b₀ + ∫ τ in (0 : ℝ)..t, g τ * b τ) :
    ∀ t ∈ Icc 0 T, b t ≤ b₀ * Real.exp (∫ τ in (0 : ℝ)..t, g τ) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hgb : ContinuousOn (fun τ => g τ * b τ) (Icc 0 T) := hg.mul hb
  set P : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, g τ * b τ with hP
  set Λ : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, g τ with hΛ
  set Φ : ℝ → ℝ := fun t => (b₀ + P t) * Real.exp (-Λ t) with hΦ
  have hprim : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) →
      ContinuousOn (fun t => ∫ τ in (0 : ℝ)..t, f τ) (Icc 0 T) := fun {f} hf => by
    have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (μ := volume)
      (f := f) (by rw [uIcc_of_le hT]; exact hf.integrableOn_Icc)
    rwa [uIcc_of_le hT] at this
  have hderiv : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → ∀ x ∈ Ioo 0 T,
      HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, f τ) (f x) x := fun {f} hf x hx =>
    intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hΦd : ∀ x ∈ Ioo 0 T, HasDerivAt Φ
      (g x * b x * Real.exp (-Λ x) + (b₀ + P x) * (Real.exp (-Λ x) * -g x)) x :=
    fun x hx => ((hderiv hgb x hx).const_add b₀).mul (hderiv hg x hx).neg.exp
  have hanti : AntitoneOn Φ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact ((hprim hgb).const_add b₀).mul (hprim hg).neg.rexp
    · rw [interior_Icc]
      exact fun x hx => (hΦd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hΦd x hx).deriv]
      have h1 := h x (Ioo_subset_Icc_self hx)
      have h2 := hg0 x (Ioo_subset_Icc_self hx)
      have h3 := Real.exp_pos (-Λ x)
      have : g x * b x * Real.exp (-Λ x) + (b₀ + P x) * (Real.exp (-Λ x) * -g x) =
          g x * Real.exp (-Λ x) * (b x - (b₀ + P x)) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp only [hP]; linarith)
  have h0 : Φ 0 = b₀ := by simp [hΦ, hP, hΛ]
  have hle : Φ t ≤ b₀ := h0 ▸ hanti ⟨le_rfl, hT⟩ ht ht.1
  have e : b₀ + P t = Φ t * Real.exp (Λ t) := by
    rw [hΦ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  calc b t ≤ b₀ + P t := h t ht
    _ = Φ t * Real.exp (Λ t) := e
    _ ≤ b₀ * Real.exp (Λ t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

end TameEnergy

open TameEnergy in
/-- **Tame energy inequality.** -/
theorem exists_tame_energy (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {w : ℝ → 𝐇ᵣ[n, m] s}, IsSolutionOn a hs T w →
      ∀ t ∈ Icc 0 T,
        ‖w t‖ ≤ C * ‖w 0‖ *
          Real.exp (C * ∫ τ in (0 : ℝ)..t, (lipNorm hs (w τ : 𝐇[n, m] s)).toReal) := by
  set χ : Besov.Cutoff (Sp n) := Classical.arbitrary _
  obtain ⟨K, hK, hB⟩ := exists_besovEnergy_le χ a hs
  obtain ⟨c, C, hc, hC, hequiv⟩ := exists_besovEnergy_equiv χ (m := m) hs
  refine ⟨max (C / c) (K / 2), lt_max_of_lt_left (div_pos hC hc), fun {T w} h t ht => ?_⟩
  set lip : ℝ → ℝ := fun τ => (lipNorm hs (w τ : 𝐇[n, m] s)).toReal with hlip
  set b : ℝ → ℝ := fun τ => (besovEnergy χ hs (w τ : 𝐇[n, m] s)).toReal with hb
  have hlip0 : ∀ τ, 0 ≤ lip τ := fun τ => ENNReal.toReal_nonneg
  have hlipc : ContinuousOn lip (Icc 0 T) := h.continuousOn_lipNorm
  have hbc : ContinuousOn b (Icc 0 T) := continuousOn_besovEnergy χ hs h
  have hgc : ContinuousOn (fun τ => K * lip τ) (Icc 0 T) := hlipc.const_smul K
  -- the integral inequality for `b`
  have hint : ∀ t ∈ Icc 0 T, b t ≤ b 0 + ∫ τ in (0 : ℝ)..t, K * lip τ * b τ := by
    intro t ht
    have h1 := hB h t ht
    have hne : ∀ τ, besovEnergy χ hs (w τ : 𝐇[n, m] s) ≠ ⊤ := fun τ =>
      besovEnergy_ne_top χ hs _
    have e : ∀ τ, ENNReal.ofReal K * ENNReal.ofReal (lip τ) *
        besovEnergy χ hs (w τ : 𝐇[n, m] s) = ENNReal.ofReal (K * lip τ * b τ) := by
      intro τ
      rw [ENNReal.ofReal_mul (mul_nonneg hK (hlip0 τ)), ENNReal.ofReal_mul hK, hb,
        ENNReal.ofReal_toReal (hne τ)]
    replace h1 : besovEnergy χ hs (w t : 𝐇[n, m] s) ≤
        besovEnergy χ hs (w 0 : 𝐇[n, m] s) +
          ∫⁻ τ in Ioc 0 t, ENNReal.ofReal (K * lip τ * b τ) := by
      refine h1.trans_eq ?_
      congr 1
      exact lintegral_congr fun τ => e τ
    have hI : IntegrableOn (fun τ => K * lip τ * b τ) (Ioc 0 t) :=
      ((hgc.mul hbc).mono (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun τ =>
      mul_nonneg (mul_nonneg hK (hlip0 τ)) ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_toReal (hne t), ← ENNReal.ofReal_toReal (hne 0),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (setIntegral_nonneg measurableSet_Ioc
        fun τ _ => mul_nonneg (mul_nonneg hK (hlip0 τ)) ENNReal.toReal_nonneg)] at h1
    rw [intervalIntegral.integral_of_le ht.1]
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg
      (setIntegral_nonneg measurableSet_Ioc fun τ _ =>
        mul_nonneg (mul_nonneg hK (hlip0 τ)) ENNReal.toReal_nonneg))).1 h1
  have hgr := le_mul_exp_of_le_integral hgc hbc (fun τ _ => mul_nonneg hK (hlip0 τ))
    hint t ht
  rw [intervalIntegral.integral_const_mul] at hgr
  set Λ := ∫ τ in (0 : ℝ)..t, lip τ with hΛ
  have hΛ0 : 0 ≤ Λ := intervalIntegral.integral_nonneg ht.1 fun τ _ => hlip0 τ
  have h1 := (hequiv (w t : 𝐇[n, m] s)).1
  have h2 := (hequiv (w 0 : 𝐇[n, m] s)).2
  have hsq : c ^ 2 * ‖w t‖ ^ 2 ≤ c ^ 2 * (C / c * ‖w 0‖ * Real.exp (K / 2 * Λ)) ^ 2 := by
    have e : c ^ 2 * (C / c * ‖w 0‖ * Real.exp (K / 2 * Λ)) ^ 2 =
        C ^ 2 * ‖w 0‖ ^ 2 * Real.exp (K * Λ) := by
      rw [mul_pow, mul_pow, div_pow, ← Real.exp_nat_mul]
      field_simp
      ring_nf
    rw [e]
    calc c ^ 2 * ‖w t‖ ^ 2 ≤ b t := h1
      _ ≤ b 0 * Real.exp (K * Λ) := hgr
      _ ≤ C ^ 2 * ‖w 0‖ ^ 2 * Real.exp (K * Λ) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hle := le_of_mul_le_mul_left hsq (by positivity)
  rw [pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero] at hle
  refine hle.trans ?_
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _


end HyperbolicEquations.Quasilinear
