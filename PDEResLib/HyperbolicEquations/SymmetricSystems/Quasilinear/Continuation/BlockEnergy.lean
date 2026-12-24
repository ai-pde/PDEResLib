import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.Continuation.LipNorm
import PDEResLib.Toolkit.FunctionSpaces.Besov.Paraproduct.Moments

/-!
# Energy of one dyadic block

For a solution `w` (`IsSolutionOn`) with pointwise values `U`, apply the Littlewood–Paley block
`Δ_j` (`Besov.Cutoff.blockFn`) to `∂_t U + Σ_k A_k(U) ∂_k U = 0`:

  `∂_t Δ_j U + Σ_k A_k(U) ∂_k Δ_j U = Σ_{k,j'} A^{j'}_k [U_{j'}, Δ_j] ∂_k U`

(the constant part `A⁰` commutes with `Δ_j`). Pairing with `Δ_j U` in `L²`: the symmetric term is
`−½ ⟨(Σ_k ∂_k A_k(U)) Δ_j U, Δ_j U⟩` after integration by parts, bounded by `C ‖∇U‖_∞ E_j`, and the
commutators give `2 c_j √E_j`. Hence, with `E_j = Σ_i ‖Δ_j U_i‖²_{L²}` (`blockEnergy`) and
`c_j = Σ |A^{j'}_k{}_{il}| ‖Δ_j(U_{j'} ∂_k U_l) − U_{j'} Δ_j ∂_k U_l‖_{L²}` (`blockComm`):

  `E_j(t) ≤ E_j(0) + ∫₀ᵗ (C ‖∇U‖_∞ E_j + 2 c_j √E_j)`   (`exists_blockEnergy_le`).

The time derivative is rigorous because `Δ_j : H^{s−1} → L²` is bounded and
`w ∈ C¹([0, T]; H^{s−1})` (`IsSolutionOn.hasDerivWithinAt`).

## Main definitions

* `compFn hs v i` — the `i`-th pointwise component of `v` as a complex function;
* `blockEnergy χ hs j v`, `blockComm a χ hs j v`.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace
open scoped ENNReal ComplexConjugate

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} {s : ℝ}

/-- The `i`-th component of the pointwise values, as a complex-valued function. -/
def compFn (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) : Sp n → ℂ :=
  fun x => (pointwise n m (half_lt_of_half_add_one_lt hs) v x i : ℂ)

/-- `E_j(v) = Σ_i ‖Δ_j v_i‖²_{L²}`. -/
def blockEnergy (χ : Besov.Cutoff (Sp n)) (hs : (n : ℝ) / 2 + 1 < s) (j : ℕ)
    (v : 𝐇[n, m] s) : ℝ :=
  ∑ i, ((eLpNorm (χ.blockFn j (compFn hs v i)) 2 volume).toReal) ^ 2

/-- `c_j(v) = Σ_{k,j',i,l} |A^{j'}_k{}_{il}| ‖Δ_j(v_{j'} ∂_k v_l) − v_{j'} Δ_j ∂_k v_l‖_{L²}`. -/
def blockComm (a : AffineCoeff n m) (χ : Besov.Cutoff (Sp n)) (hs : (n : ℝ) / 2 + 1 < s)
    (j : ℕ) (v : 𝐇[n, m] s) : ℝ :=
  ∑ k, ∑ j', ∑ i, ∑ l, |a.A1 k j' i l| *
    (eLpNorm (fun x =>
      χ.blockFn j (fun y => compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k)) x -
        compFn hs v j' x * χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k)) x)
      2 volume).toReal

/-! ### Auxiliary lemmas -/

namespace BlockEnergyAux

/-! #### Blocks of `L²` functions: linearity, `Δ_j` on `L²`, pairings, integration by parts -/

section Blocks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Besov.Cutoff V)

/-- `K_j ⋆ f` converges everywhere for `f ∈ L²` (Hölder). -/
theorem convExists (j : ℕ) {f : V → ℂ} (hf : MemLp f 2 volume) (x : V) :
    ConvolutionExistsAt (χ.kernel j) f x (ContinuousLinearMap.mul ℂ ℂ) volume :=
  (YoungConvolution.convolutionExistsAt_mulC_iff volume _ _ x).mpr
    (YoungConvolution.convolutionExistsAt_bilin_of_conjugate volume _
      (p := 2) (r := 2) (by rw [ENNReal.inv_two_add_inv_two])
      ((FourierTransformInv.fourierInv (χ.blockSchwartz j)).memLp 2 volume) hf x)

/-- If `f` belongs to $L^2$ with respect to `volume` and `g` belongs to $L^2$ with respect to
`volume`, then `χ.blockFn j (fun y => f y + g y)` is given pointwise by `fun x => χ.blockFn j f x
+ χ.blockFn j g x`. -/
theorem blockFn_add (j : ℕ) {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    χ.blockFn j (fun y => f y + g y) = fun x => χ.blockFn j f x + χ.blockFn j g x := by
  funext x
  exact (convExists χ j hf x).distrib_add (convExists χ j hg x)

/-- `χ.blockFn j (fun y => c * f y)` is given pointwise by `fun x => c * χ.blockFn j f x`. -/
theorem blockFn_const_mul (j : ℕ) (c : ℂ) (f : V → ℂ) :
    χ.blockFn j (fun y => c * f y) = fun x => c * χ.blockFn j f x := by
  funext x
  simp only [Besov.Cutoff.blockFn, convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

/-- If `f` belongs to $L^2$ with respect to `volume` and `g` belongs to $L^2$ with respect to
`volume`, then `χ.blockFn j (fun y => f y - g y)` is given pointwise by `fun x => χ.blockFn j f x
- χ.blockFn j g x`. -/
theorem blockFn_sub (j : ℕ) {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    χ.blockFn j (fun y => f y - g y) = fun x => χ.blockFn j f x - χ.blockFn j g x := by
  have hg' : MemLp (fun y => (-1 : ℂ) * g y) 2 volume := hg.const_mul _
  have e := blockFn_add χ j hf hg'
  simp only [blockFn_const_mul] at e
  simpa only [neg_one_mul, ← sub_eq_add_neg] using e

/-- If `∀ p, MemLp (f p) 2 volume`, then `χ.blockFn j (fun y => ∑ p ∈ s, f p y)` is given
pointwise by `fun x => ∑ p ∈ s, χ.blockFn j (f p) x`. -/
theorem blockFn_sum (j : ℕ) {ι : Type*} (s : Finset ι) {f : ι → V → ℂ}
    (hf : ∀ p, MemLp (f p) 2 volume) :
    χ.blockFn j (fun y => ∑ p ∈ s, f p y) = fun x => ∑ p ∈ s, χ.blockFn j (f p) x := by
  funext x
  simp only [Besov.Cutoff.blockFn, convolution_def, ContinuousLinearMap.mul_apply',
    Finset.mul_sum]
  exact integral_finsetSum s fun p _ => convExists χ j (hf p) x

/-- `χ.blockFn j f` equals `χ.blockFn j g`. -/
theorem blockFn_congr (j : ℕ) {f g : V → ℂ} (h : f =ᵐ[volume] g) :
    χ.blockFn j f = χ.blockFn j g :=
  convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl h

/-- `Δ_j` as a bounded operator on `L²`. -/
def blockLp (j : ℕ) : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  LinearMap.mkContinuous
    { toFun := fun f => (χ.memLp_blockFn j (Lp.memLp f)).toLp (χ.blockFn j f)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        rw [blockFn_congr χ j (Lp.coeFn_add f g)]
        exact congrFun (blockFn_add χ j (Lp.memLp f) (Lp.memLp g)) x
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        rw [blockFn_congr χ j (Lp.coeFn_smul c f)]
        exact congrFun (blockFn_const_mul χ j c _) x }
    χ.blockConst.toReal fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      rw [Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top χ.blockConst_ne_top (Lp.eLpNorm_ne_top f))
        (χ.eLpNorm_blockFn_le j (Lp.memLp f))

/-- `(blockLp χ j f : V → ℂ)` agrees with `χ.blockFn j f` almost everywhere with respect to
`volume`. -/
theorem coeFn_blockLp (j : ℕ) (f : Lp ℂ 2 (volume : Measure V)) :
    (blockLp χ j f : V → ℂ) =ᵐ[volume] χ.blockFn j f :=
  MemLp.coeFn_toLp (χ.memLp_blockFn j (Lp.memLp f))

/-- If `f` belongs to $L^2$ with respect to `volume` and `g` belongs to $L^2$ with respect to
`volume`, then `fun x => conj (f x) * g x` is integrable with respect to `volume`. -/
theorem integrable_conj_mul {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => conj (f x) * g x) volume := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [RCLike.inner_apply', h1, h2]

/-- If `f` belongs to $L^2$ with respect to `volume` and `g` belongs to $L^2$ with respect to
`volume`, then `∫ x, ‖f x‖ * ‖g x‖` is bounded above by `(eLpNorm f 2 volume).toReal * (eLpNorm g
2 volume).toReal`. -/
theorem integral_norm_mul_le {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, ‖f x‖ * ‖g x‖ ≤
      (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hf' : MemLp (fun x => (‖f x‖ : ℂ)) 2 volume :=
    hf.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm)
      (ae_of_all _ fun x => by simp)
  have hg' : MemLp (fun x => (‖g x‖ : ℂ)) 2 volume :=
    hg.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable.norm)
      (ae_of_all _ fun x => by simp)
  have hi : inner ℂ (hf'.toLp _) (hg'.toLp _) = ((∫ x, ‖f x‖ * ‖g x‖ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply', h1, h2]
    simp
  have hn := norm_inner_le_norm (𝕜 := ℂ) (hf'.toLp _) (hg'.toLp _)
  rw [hi, Lp.norm_toLp, Lp.norm_toLp, Complex.norm_real, Real.norm_eq_abs] at hn
  have e1 : eLpNorm (fun x => (‖f x‖ : ℂ)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae hf'.aestronglyMeasurable hf.aestronglyMeasurable
      (ae_of_all _ fun x => by simp)
  have e2 : eLpNorm (fun x => (‖g x‖ : ℂ)) 2 volume = eLpNorm g 2 volume :=
    eLpNorm_congr_norm_ae hg'.aestronglyMeasurable hg.aestronglyMeasurable
      (ae_of_all _ fun x => by simp)
  rw [e1, e2] at hn
  exact (le_abs_self _).trans hn

/-- Cauchy–Schwarz: `|∫ f̄ g| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem norm_integral_conj_mul_le {f g : V → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    ‖∫ x, conj (f x) * g x‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq_of_le ?_ (integral_norm_mul_le hf hg))
  congr 1
  funext x
  rw [norm_mul, Complex.norm_conj]

/-- If `f` belongs to $L^2$ with respect to `volume` and `g` belongs to $L^2$ with respect to
`volume`, then `fun x => ‖f x‖ * ‖g x‖` is integrable with respect to `volume`. -/
theorem integrable_norm_mul {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) volume :=
  (integrable_conj_mul hf hg).norm.congr (ae_of_all _ fun x => by
    simp only [norm_mul, Complex.norm_conj])

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The real Fréchet derivative of the real part of a conjugate product is the real part of its
Leibniz derivative. -/
theorem fderiv_re_conj_mul {f g : V → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x e : V) :
    HasFDerivAt (fun y => (conj (f y) * g y).re)
      (Complex.reCLM.comp ((conj (f x)) • fderiv ℝ g x +
        g x • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x)))) x ∧
    fderiv ℝ (fun y => (conj (f y) * g y).re) x e =
      (conj (f x) * fderiv ℝ g x e).re + (conj (fderiv ℝ f x e) * g x).re := by
  have hc : HasFDerivAt (fun y => conj (f y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hf x).hasFDerivAt
  have hp : HasFDerivAt (fun y => (conj (f y) * g y).re)
      (Complex.reCLM.comp ((conj (f x)) • fderiv ℝ g x +
        g x • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x)))) x :=
    Complex.reCLM.hasFDerivAt.comp x (hc.mul (hg x).hasFDerivAt)
  refine ⟨hp, ?_⟩
  rw [hp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Complex.reCLM_apply,
    smul_eq_mul, Complex.add_re, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  rw [mul_comm (g x)]

/-- **The symmetric term.** For a symmetric matrix field `M` and `h ∈ H¹`, integration by parts
gives `−2 Σ ∫ Mᵢₗ Re(h̄ᵢ ∂ₑhₗ) = Σ ∫ ∂ₑMᵢₗ Re(h̄ᵢ hₗ) ≤ Σ Kᵢₗ ‖hᵢ‖ ‖hₗ‖`. -/
theorem sym_ibp_le {ι : Type*} [Fintype ι] (M : ι → ι → V → ℝ) (h : ι → V → ℂ) (e : V)
    (B K : ι → ι → ℝ) (hMs : ∀ i l, M i l = M l i) (hMd : ∀ i l, Differentiable ℝ (M i l))
    (hMB : ∀ i l x, |M i l x| ≤ B i l)
    (hM'm : ∀ i l, AEStronglyMeasurable (fun x => fderiv ℝ (M i l) x e) volume)
    (hK : ∀ i l, 0 ≤ K i l) (hM'K : ∀ i l, ∀ᵐ x, |fderiv ℝ (M i l) x e| ≤ K i l)
    (hd : ∀ i, Differentiable ℝ (h i)) (hh : ∀ i, MemLp (h i) 2 volume)
    (hdh : ∀ i, MemLp (fun x => fderiv ℝ (h i) x e) 2 volume) :
    -2 * ∑ i, ∑ l, ∫ x, M i l x * (conj (h i x) * fderiv ℝ (h l) x e).re ≤
      ∑ i, ∑ l, K i l * (eLpNorm (h i) 2 volume).toReal * (eLpNorm (h l) 2 volume).toReal := by
  set a : ι → ι → ℝ := fun i l => ∫ x, M i l x * (conj (h i x) * fderiv ℝ (h l) x e).re
    with ha
  set q : ι → ι → V → ℝ := fun i l x => (conj (h i x) * h l x).re with hq
  have hMc : ∀ i l, AEStronglyMeasurable (M i l) volume := fun i l =>
    (hMd i l).continuous.aestronglyMeasurable
  have hMB' : ∀ i l, ∀ᵐ x ∂volume, ‖M i l x‖ ≤ B i l := fun i l =>
    ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hMB i l x)
  have hint1 : ∀ i l, Integrable (fun x => (conj (h i x) * fderiv ℝ (h l) x e).re) volume :=
    fun i l => (integrable_conj_mul (hh i) (hdh l)).re
  have hint2 : ∀ i l, Integrable (fun x => (conj (fderiv ℝ (h i) x e) * h l x).re) volume :=
    fun i l => (integrable_conj_mul (hdh i) (hh l)).re
  have hq_int : ∀ i l, Integrable (q i l) volume := fun i l =>
    (integrable_conj_mul (hh i) (hh l)).re
  -- integration by parts for each l2Pair
  have hibp : ∀ i l, a i l + a l i = -∫ x, fderiv ℝ (M i l) x e * q i l x := by
    intro i l
    have hfq : ∀ x, fderiv ℝ (q i l) x e =
        (conj (h i x) * fderiv ℝ (h l) x e).re + (conj (fderiv ℝ (h i) x e) * h l x).re :=
      fun x => (fderiv_re_conj_mul (hd i) (hd l) x e).2
    have hdq : Integrable (fun x => fderiv ℝ (q i l) x e) volume := by
      simp only [hfq]
      exact (hint1 i l).add (hint2 i l)
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := M i l) (g := q i l)
      (v := e) ((hq_int i l).bdd_mul (hM'm i l) (by
        filter_upwards [hM'K i l] with x hx
        exact (Real.norm_eq_abs _).trans_le hx))
      (hdq.bdd_mul (hMc i l) (hMB' i l)) ((hq_int i l).bdd_mul (hMc i l) (hMB' i l))
      (fun x _ => (hMd i l x))
      (fun x _ => (fderiv_re_conj_mul (hd i) (hd l) x e).1.differentiableAt)
    rw [← key]
    simp only [hfq, mul_add]
    rw [integral_add ((hint1 i l).bdd_mul (hMc i l) (hMB' i l))
      ((hint2 i l).bdd_mul (hMc i l) (hMB' i l))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hMs l i]
    congr 1
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  have hsum : 2 * ∑ i, ∑ l, a i l = -∑ i, ∑ l, ∫ x, fderiv ℝ (M i l) x e * q i l x := by
    have h1 : ∑ i, ∑ l, (a i l + a l i) = 2 * ∑ i, ∑ l, a i l := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i l => a l i)]
      ring
    rw [← h1]
    simp only [hibp, Finset.sum_neg_distrib]
  have hle : ∀ i l, ∫ x, fderiv ℝ (M i l) x e * q i l x ≤
      K i l * (eLpNorm (h i) 2 volume).toReal * (eLpNorm (h l) 2 volume).toReal := by
    intro i l
    have hn := integrable_norm_mul (hh i) (hh l)
    calc ∫ x, fderiv ℝ (M i l) x e * q i l x ≤ ∫ x, K i l * (‖h i x‖ * ‖h l x‖) := by
          refine integral_mono_ae ((hq_int i l).bdd_mul (hM'm i l) (by
            filter_upwards [hM'K i l] with x hx
            exact (Real.norm_eq_abs _).trans_le hx)) (hn.const_mul _) ?_
          filter_upwards [hM'K i l] with x hx
          calc fderiv ℝ (M i l) x e * q i l x ≤ |fderiv ℝ (M i l) x e * q i l x| := le_abs_self _
            _ = |fderiv ℝ (M i l) x e| * |q i l x| := abs_mul _ _
            _ ≤ K i l * (‖h i x‖ * ‖h l x‖) := by
                refine mul_le_mul hx ?_ (abs_nonneg _) (hK i l)
                calc |q i l x| ≤ ‖conj (h i x) * h l x‖ := Complex.abs_re_le_norm _
                  _ = ‖h i x‖ * ‖h l x‖ := by rw [norm_mul, Complex.norm_conj]
      _ = K i l * ∫ x, ‖h i x‖ * ‖h l x‖ := integral_const_mul _ _
      _ ≤ K i l * ((eLpNorm (h i) 2 volume).toReal * (eLpNorm (h l) 2 volume).toReal) :=
          mul_le_mul_of_nonneg_left (integral_norm_mul_le (hh i) (hh l)) (hK i l)
      _ = _ := by ring
  rw [show -2 * ∑ i, ∑ l, a i l = -(2 * ∑ i, ∑ l, a i l) by ring, hsum, neg_neg]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hle i l

/-- The real `L²` pairing `Re ∫ f̄ g`. -/
def l2Pair (f g : V → ℂ) : ℝ := (∫ x, conj (f x) * g x).re

/-- Assume `f₁` belongs to $L^2$ with respect to `volume`, `f₂` belongs to $L^2$ with respect to
`volume`, and `g` belongs to $L^2$ with respect to `volume`. Then `l2Pair (fun x => f₁ x + f₂ x)
g` equals `l2Pair f₁ g + l2Pair f₂ g`. -/
theorem l2Pair_add {f₁ f₂ g : V → ℂ} (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    (hg : MemLp g 2 volume) : l2Pair (fun x => f₁ x + f₂ x) g = l2Pair f₁ g + l2Pair f₂ g := by
  simp only [l2Pair, map_add, add_mul]
  rw [integral_add (integrable_conj_mul hf₁ hg) (integrable_conj_mul hf₂ hg), Complex.add_re]

/-- If `∀ p, MemLp (f p) 2 volume` and `g` belongs to $L^2$ with respect to `volume`, then `l2Pair
(fun x => ∑ p ∈ s, f p x) g` expands as the sum `∑ p ∈ s, l2Pair (f p) g`. -/
theorem l2Pair_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℂ} {g : V → ℂ}
    (hf : ∀ p, MemLp (f p) 2 volume) (hg : MemLp g 2 volume) :
    l2Pair (fun x => ∑ p ∈ s, f p x) g = ∑ p ∈ s, l2Pair (f p) g := by
  simp only [l2Pair, map_sum, Finset.sum_mul]
  rw [integral_finsetSum s fun p _ => integrable_conj_mul (hf p) hg, Complex.re_sum]

/-- `l2Pair (fun x => (c : ℂ) * f x) g` equals `c * l2Pair f g`. -/
theorem l2Pair_ofReal_mul (c : ℝ) (f g : V → ℂ) :
    l2Pair (fun x => (c : ℂ) * f x) g = c * l2Pair f g := by
  simp only [l2Pair, map_mul, Complex.conj_ofReal, mul_assoc]
  rw [integral_const_mul, Complex.re_ofReal_mul]

/-- If `fun x => conj ((M x : ℂ) * f x) * g x` is integrable with respect to `volume`, then
`l2Pair (fun x => (M x : ℂ) * f x) g` is the integral `∫ x, M x * (conj (g x) * f x).re`. -/
theorem l2Pair_real_mul {M : V → ℝ} {f g : V → ℂ}
    (hint : Integrable (fun x => conj ((M x : ℂ) * f x) * g x) volume) :
    l2Pair (fun x => (M x : ℂ) * f x) g = ∫ x, M x * (conj (g x) * f x).re := by
  rw [l2Pair, ← RCLike.re_eq_complex_re, ← integral_re hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.re_eq_complex_re, map_mul, Complex.conj_ofReal]
  rw [mul_assoc, Complex.re_ofReal_mul, ← Complex.conj_re, map_mul, Complex.conj_conj,
    mul_comm (f x)]

/-- If `f` belongs to $L^2$ with respect to `volume` and `g` belongs to $L^2$ with respect to
`volume`, then the absolute value of `l2Pair f g` is bounded above by `(eLpNorm f 2 volume).toReal
* (eLpNorm g 2 volume).toReal`. -/
theorem abs_l2Pair_le {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |l2Pair f g| ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal :=
  (Complex.abs_re_le_norm _).trans (norm_integral_conj_mul_le hf hg)

/-! #### Continuity of the commutator norms -/

/-- If `f` belongs to $L^2$ with respect to `volume` and `g` belongs to $L^2$ with respect to
`volume`, then `(eLpNorm (fun x => f x - g x) 2 volume).toReal` is bounded above by `(eLpNorm f 2
volume).toReal + (eLpNorm g 2 volume).toReal`. -/
theorem toReal_eLpNorm_sub_le {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (eLpNorm (fun x => f x - g x) 2 volume).toReal ≤
      (eLpNorm f 2 volume).toReal + (eLpNorm g 2 volume).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (by norm_num))

/-- If `f` belongs to $L^2$ with respect to `volume` and `g` belongs to $L^2$ with respect to
`volume`, then `(eLpNorm (fun x => f x + g x) 2 volume).toReal` is bounded above by `(eLpNorm f 2
volume).toReal + (eLpNorm g 2 volume).toReal`. -/
theorem toReal_eLpNorm_add_le {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (eLpNorm (fun x => f x + g x) 2 volume).toReal ≤
      (eLpNorm f 2 volume).toReal + (eLpNorm g 2 volume).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

/-- If `f` belongs to $L^2$ with respect to `volume` and `g` belongs to $L^2$ with respect to
`volume`, then the absolute value of `(eLpNorm f 2 volume).toReal - (eLpNorm g 2 volume).toReal`
is bounded above by `(eLpNorm (fun x => f x - g x) 2 volume).toReal`. -/
theorem abs_toReal_eLpNorm_sub_le {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |(eLpNorm f 2 volume).toReal - (eLpNorm g 2 volume).toReal| ≤
      (eLpNorm (fun x => f x - g x) 2 volume).toReal := by
  have h := abs_norm_sub_norm_le (hf.toLp f) (hg.toLp g)
  rwa [← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at h

/-- Assume `b` is almost everywhere strongly measurable with respect to `volume`, `0 ≤ β`, `∀ x,
‖b x‖ ≤ β`, and `g` belongs to $L^2$ with respect to `volume`. Then the map `fun x => b x * g x`
belongs to $L^2$ with respect to `volume` and `(eLpNorm (fun x => b x * g x) 2 volume).toReal` is
bounded above by `β * (eLpNorm g 2 volume).toReal`. -/
theorem toReal_eLpNorm_mul_le {b g : V → ℂ} (hb : AEStronglyMeasurable b volume) {β : ℝ}
    (hβ : 0 ≤ β) (hbβ : ∀ x, ‖b x‖ ≤ β) (hg : MemLp g 2 volume) :
    MemLp (fun x => b x * g x) 2 volume ∧
      (eLpNorm (fun x => b x * g x) 2 volume).toReal ≤ β * (eLpNorm g 2 volume).toReal := by
  have hle : ∀ᵐ x ∂volume, ‖b x * g x‖ ≤ β * ‖g x‖ := ae_of_all _ fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbβ x) (norm_nonneg _)
  have hm := hb.mul hg.aestronglyMeasurable
  refine ⟨hg.of_le_mul hm hle, ?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hle 2
  rw [← ENNReal.toReal_ofReal hβ, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) h

/-- If `g` belongs to $L^2$ with respect to `volume`, then `(eLpNorm (χ.blockFn j g) 2
volume).toReal` is bounded above by `χ.blockConst.toReal * (eLpNorm g 2 volume).toReal`. -/
theorem toReal_eLpNorm_blockFn_le (j : ℕ) {g : V → ℂ} (hg : MemLp g 2 volume) :
    (eLpNorm (χ.blockFn j g) 2 volume).toReal ≤
      χ.blockConst.toReal * (eLpNorm g 2 volume).toReal := by
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top χ.blockConst_ne_top hg.eLpNorm_ne_top)
    (χ.eLpNorm_blockFn_le j hg)

/-- The commutator `[Δ_j, b] g = Δ_j(b g) − b Δ_j g`. -/
def commFn (j : ℕ) (b g : V → ℂ) : V → ℂ :=
  fun x => χ.blockFn j (fun y => b y * g y) x - b x * χ.blockFn j g x

/-- The $L^2$ norm of the frequency-block commutator is bounded by twice the block constant times
the coefficient bound and the input norm. -/
theorem commFn_le (j : ℕ) {b g : V → ℂ} (hb : AEStronglyMeasurable b volume) {β : ℝ}
    (hβ : 0 ≤ β) (hbβ : ∀ x, ‖b x‖ ≤ β) (hg : MemLp g 2 volume) :
    MemLp (commFn χ j b g) 2 volume ∧ (eLpNorm (commFn χ j b g) 2 volume).toReal ≤
      2 * χ.blockConst.toReal * β * (eLpNorm g 2 volume).toReal := by
  obtain ⟨h1, h2⟩ := toReal_eLpNorm_mul_le hb hβ hbβ hg
  have hB := χ.memLp_blockFn j hg
  obtain ⟨h3, h4⟩ := toReal_eLpNorm_mul_le hb hβ hbβ hB
  have h5 := χ.memLp_blockFn j h1
  refine ⟨h5.sub h3, (toReal_eLpNorm_sub_le h5 h3).trans ?_⟩
  have h6 := toReal_eLpNorm_blockFn_le χ j h1
  have h7 := toReal_eLpNorm_blockFn_le χ j hg
  have hB0 : 0 ≤ χ.blockConst.toReal := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_left h2 hB0, mul_le_mul_of_nonneg_left h7 hβ]

/-- `[Δ_j, a] f − [Δ_j, a'] f' = [Δ_j, a] (f − f') + [Δ_j, a − a'] f'`. -/
theorem commFn_sub (j : ℕ) {a a' f f' : V → ℂ} (ha : AEStronglyMeasurable a volume)
    (ha' : AEStronglyMeasurable a' volume) {α α' : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α')
    (haα : ∀ x, ‖a x‖ ≤ α) (haα' : ∀ x, ‖a' x‖ ≤ α') (hf : MemLp f 2 volume)
    (hf' : MemLp f' 2 volume) :
    (fun x => commFn χ j a f x - commFn χ j a' f' x) =
      fun x => commFn χ j a (fun y => f y - f' y) x + commFn χ j (fun y => a y - a' y) f' x := by
  have h1 := (toReal_eLpNorm_mul_le ha hα haα hf).1
  have h2 := (toReal_eLpNorm_mul_le ha hα haα hf').1
  have h3 := (toReal_eLpNorm_mul_le ha' hα' haα' hf').1
  have e1 : (fun y => a y * (f y - f' y)) = fun y => a y * f y - a y * f' y := by
    funext y; ring
  have e2 : (fun y => (a y - a' y) * f' y) = fun y => a y * f' y - a' y * f' y := by
    funext y; ring
  funext x
  simp only [commFn]
  rw [e1, e2, blockFn_sub χ j h1 h2, blockFn_sub χ j h2 h3, blockFn_sub χ j hf hf']
  ring

/-- `|‖[Δ_j, a] f‖ − ‖[Δ_j, a'] f'‖| ≤ 2B (‖a‖_∞ ‖f − f'‖ + ‖a − a'‖_∞ ‖f'‖)`. -/
theorem abs_commFn_sub_le (j : ℕ) {a a' f f' : V → ℂ} (ha : AEStronglyMeasurable a volume)
    (ha' : AEStronglyMeasurable a' volume) {α α' δ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α')
    (hδ : 0 ≤ δ) (haα : ∀ x, ‖a x‖ ≤ α) (haα' : ∀ x, ‖a' x‖ ≤ α')
    (hδa : ∀ x, ‖a x - a' x‖ ≤ δ) (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume) :
    |(eLpNorm (commFn χ j a f) 2 volume).toReal - (eLpNorm (commFn χ j a' f') 2 volume).toReal|
      ≤ 2 * χ.blockConst.toReal * α * (eLpNorm (fun y => f y - f' y) 2 volume).toReal +
        2 * χ.blockConst.toReal * δ * (eLpNorm f' 2 volume).toReal := by
  obtain ⟨m1, -⟩ := commFn_le χ j ha hα haα hf
  obtain ⟨m2, -⟩ := commFn_le χ j ha' hα' haα' hf'
  obtain ⟨m3, b3⟩ := commFn_le χ j ha hα haα (hf.sub hf')
  obtain ⟨m4, b4⟩ := commFn_le χ j (ha.sub ha') hδ hδa hf'
  refine (abs_toReal_eLpNorm_sub_le m1 m2).trans ?_
  rw [commFn_sub χ j ha ha' hα hα' haα haα' hf hf']
  exact (toReal_eLpNorm_add_le m3 m4).trans (add_le_add b3 b4)

end Blocks

/-! #### Pointwise values of fields as `L²` functions -/

section Fields

/-- The real part of the continuous representative, as a complex function. -/
def reFn {r : ℝ} (hF : (Module.finrank ℝ (Sp n) : ℝ) < 2 * r)
    (F : PDEResLib.BesselPotentialSpace (Sp n) ℂ r 2) : Sp n → ℂ :=
  fun x => ((toZeroAtInfty ℂ hF F x).re : ℂ)

/-- If `(Module.finrank ℝ (Sp n) : ℝ) < 2 * r`, then `reFn hF F` is continuous. -/
theorem continuous_reFn {r : ℝ} (hF : (Module.finrank ℝ (Sp n) : ℝ) < 2 * r)
    (F : PDEResLib.BesselPotentialSpace (Sp n) ℂ r 2) : Continuous (reFn hF F) :=
  Complex.continuous_ofReal.comp (Complex.continuous_re.comp (toZeroAtInfty ℂ hF F).continuous)

/-- If `(Module.finrank ℝ (Sp n) : ℝ) < 2 * r`, then `reFn hF F` belongs to $L^2$ with respect to
`volume` and the $L^2$ seminorm of `reFn hF F` for `volume` is bounded above by the nonnegative
extended-real value of `‖F‖`. -/
theorem memLp_reFn {r : ℝ} (hF : (Module.finrank ℝ (Sp n) : ℝ) < 2 * r)
    (F : PDEResLib.BesselPotentialSpace (Sp n) ℂ r 2) :
    MemLp (reFn hF F) 2 volume ∧ eLpNorm (reFn hF F) 2 volume ≤ ENNReal.ofReal ‖F‖ := by
  have h := coeFn_toL2_ae_eq_toZeroAtInfty hF F
  have h1 : MemLp (toZeroAtInfty ℂ hF F : Sp n → ℂ) 2 volume := (Lp.memLp _).ae_eq h
  have hle : ∀ x, ‖reFn hF F x‖ ≤ ‖(toZeroAtInfty ℂ hF F : Sp n → ℂ) x‖ := fun x => by
    simp only [reFn, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  refine ⟨h1.of_le (continuous_reFn hF F).aestronglyMeasurable (ae_of_all _ hle), ?_⟩
  calc eLpNorm (reFn hF F) 2 volume ≤ eLpNorm (toZeroAtInfty ℂ hF F : Sp n → ℂ) 2 volume :=
        eLpNorm_mono (continuous_reFn hF F).aestronglyMeasurable hle
    _ = ‖toL2 ℂ (nonneg_of_finrank_lt hF) F‖ₑ := by
        rw [← eLpNorm_congr_ae h, Lp.enorm_def]
    _ ≤ ENNReal.ofReal ‖F‖ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_toL2_le _ F)

/-- If `(Module.finrank ℝ (Sp n) : ℝ) < 2 * r`, then the norm of `reFn hF F x` is bounded above by
`(sobolevEmbeddingConst (Sp n) r).toReal * ‖F‖`. -/
theorem norm_reFn_le {r : ℝ} (hF : (Module.finrank ℝ (Sp n) : ℝ) < 2 * r)
    (F : PDEResLib.BesselPotentialSpace (Sp n) ℂ r 2) (x : Sp n) :
    ‖reFn hF F x‖ ≤ (sobolevEmbeddingConst (Sp n) r).toReal * ‖F‖ := by
  simp only [reFn, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_fourierInv_fourierRep_le hF F x)

/-- If `(Module.finrank ℝ (Sp n) : ℝ) < 2 * r`, then `reFn hF` preserves subtraction. -/
theorem reFn_sub {r : ℝ} (hF : (Module.finrank ℝ (Sp n) : ℝ) < 2 * r)
    (F G : PDEResLib.BesselPotentialSpace (Sp n) ℂ r 2) :
    reFn hF (F - G) = fun x => reFn hF F x - reFn hF G x := by
  funext x
  simp [reFn]

/-- If `(n : ℝ) / 2 + 1 < s`, then `compFn hs v i` equals `reFn (finrank_lt (n := n)
(half_lt_of_half_add_one_lt hs)) (component i v)`. -/
theorem compFn_eq (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) :
    compFn hs v i = reFn (finrank_lt (n := n) (half_lt_of_half_add_one_lt hs)) (component i v) := rfl

/-- If `(n : ℝ) / 2 + 1 < s`, then `(Module.finrank ℝ (Sp n) : ℝ)` is strictly less than `2 * (s -
1)`. -/
theorem finrank_lt_sub (hs : (n : ℝ) / 2 + 1 < s) :
    (Module.finrank ℝ (Sp n) : ℝ) < 2 * (s - 1) :=
  finrank_lt (n := n) (r := s - 1) (by linarith)

/-- If `(n : ℝ) / 2 + 1 < s`, then the Fréchet derivative of `compFn hs v i` at `x` is
`(Complex.ofRealCLM.comp Complex.reCLM).comp (fderiv ℝ (toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n
:= n) (half_lt_of_half_add_one_lt hs)) (component i v)) x)`. -/
theorem hasFDerivAt_compFn (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m)
    (x : Sp n) :
    HasFDerivAt (compFn hs v i) ((Complex.ofRealCLM.comp Complex.reCLM).comp
      (fderiv ℝ (toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) (half_lt_of_half_add_one_lt hs)) (component i v))
        x)) x := by
  have hf := ((contDiff_toZeroAtInfty_one hs (component i v)).differentiable one_ne_zero
    x).hasFDerivAt
  exact (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp x hf

/-- If `(n : ℝ) / 2 + 1 < s`, then `fderiv ℝ (compFn hs v i) x e` equals `reFn (finrank_lt_sub hs)
(lineDerivCLM ℂ e (component i v)) x`. -/
theorem fderiv_compFn (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m)
    (x e : Sp n) :
    fderiv ℝ (compFn hs v i) x e =
      reFn (finrank_lt_sub hs) (lineDerivCLM ℂ e (component i v)) x := by
  rw [(hasFDerivAt_compFn hs v i x).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply, reFn]
  rw [fderiv_toZeroAtInfty (E := Sp n) (finrank_lt_sub (n := n) hs)]

/-- If `(n : ℝ) / 2 + 1 < s`, then `compFn hs v i` is continuously differentiable. -/
theorem contDiff_compFn (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (i : Fin m) :
    ContDiff ℝ 1 (compFn hs v i) :=
  (Complex.ofRealCLM.comp Complex.reCLM).contDiff.comp (contDiff_toZeroAtInfty_one hs _)

end Fields

/-! #### The time derivative: `G ↦ Δ_j (Re 𝓕⁻ Gᵢ)` is bounded `H^{s−1} → L²` -/

section Time

variable {n m : ℕ} {s : ℝ}

/-- `L²(ℝⁿ; ℂ) → L²`, `f ↦ Re f`. -/
def reLp : Lp ℂ 2 (volume : Measure (Sp n)) →L[ℝ] Lp ℂ 2 (volume : Measure (Sp n)) :=
  (Complex.ofRealCLM.comp Complex.reCLM).compLpL 2 volume

/-- `G ↦ Δ_j (Re 𝓕⁻ Gᵢ)`, a bounded real-linear map `Hʳ → L²` (`r > n/2`). -/
def blockPw (χ : Besov.Cutoff (Sp n)) (j : ℕ) {r : ℝ} (hr : (n : ℝ) / 2 < r) (i : Fin m) :
    𝐇[n, m] r →L[ℝ] Lp ℂ 2 (volume : Measure (Sp n)) :=
  ((blockLp χ j).restrictScalars ℝ).comp (reLp.comp
    (((toL2 ℂ (nonneg_of_finrank_lt (finrank_lt (n := n) hr))).comp (component i)).restrictScalars ℝ))

/-- If `(n : ℝ) / 2 < r`, then `(blockPw χ j hr i G : Sp n → ℂ)` agrees with `χ.blockFn j (reFn
(finrank_lt (n := n) hr) (component i G))` almost everywhere with respect to `volume`. -/
theorem coeFn_blockPw (χ : Besov.Cutoff (Sp n)) (j : ℕ) {r : ℝ} (hr : (n : ℝ) / 2 < r)
    (i : Fin m) (G : 𝐇[n, m] r) :
    (blockPw χ j hr i G : Sp n → ℂ) =ᵐ[volume]
      χ.blockFn j (reFn (finrank_lt (n := n) hr) (component i G)) := by
  refine (coeFn_blockLp χ j _).trans (EventuallyEq.of_eq (blockFn_congr χ j ?_))
  refine (ContinuousLinearMap.coeFn_compLpL _ _).trans ?_
  filter_upwards [coeFn_toL2_ae_eq_toZeroAtInfty (finrank_lt (n := n) hr) (component i G)] with x hx
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply, reFn]
  rw [← hx]
  rfl

/-- If `(n : ℝ) / 2 < r`, then the norm of `blockPw χ j hr i G` equals `(eLpNorm (χ.blockFn j
(reFn (finrank_lt (n := n) hr) (component i G))) 2 volume).toReal`. -/
theorem norm_blockPw (χ : Besov.Cutoff (Sp n)) (j : ℕ) {r : ℝ} (hr : (n : ℝ) / 2 < r)
    (i : Fin m) (G : 𝐇[n, m] r) :
    ‖blockPw χ j hr i G‖ =
      (eLpNorm (χ.blockFn j (reFn (finrank_lt (n := n) hr) (component i G))) 2 volume).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_blockPw χ j hr i G)]

/-- If `(n : ℝ) / 2 < r` and `(n : ℝ) / 2 < r'`, then `inner ℂ (blockPw χ j hr i G) (blockPw χ j
hr' i G')` is the integral `∫ x, conj (χ.blockFn j (reFn (finrank_lt (n := n) hr) (component i G))
x) * χ.blockFn j (reFn (finrank_lt (n := n) hr') (component i G')) x`. -/
theorem inner_blockPw (χ : Besov.Cutoff (Sp n)) (j : ℕ) {r r' : ℝ} (hr : (n : ℝ) / 2 < r)
    (hr' : (n : ℝ) / 2 < r') (i : Fin m) (G : 𝐇[n, m] r) (G' : 𝐇[n, m] r') :
    inner ℂ (blockPw χ j hr i G) (blockPw χ j hr' i G') =
      ∫ x, conj (χ.blockFn j (reFn (finrank_lt (n := n) hr) (component i G)) x) *
        χ.blockFn j (reFn (finrank_lt (n := n) hr') (component i G')) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_blockPw χ j hr i G, coeFn_blockPw χ j hr' i G'] with x h1 h2
  rw [RCLike.inner_apply', h1, h2]

/-- Assume `(n : ℝ) / 2 + 1 < s`, `(n : ℝ) / 2 < t`, and `t ≤ s`. Then `reFn (finrank_lt (n := n)
ht) (component i (inclusion _ h v))` equals `compFn hs v i`. -/
theorem reFn_incl (hs : (n : ℝ) / 2 + 1 < s) {t : ℝ} (ht : (n : ℝ) / 2 < t) (h : t ≤ s)
    (v : 𝐇[n, m] s) (i : Fin m) :
    reFn (finrank_lt (n := n) ht) (component i (inclusion _ h v)) = compFn hs v i := by
  change (fun x => (pointwise n m ht (inclusion _ h v) x i : ℂ)) = _
  rw [pointwise_incl ht (half_lt_of_half_add_one_lt hs) h]
  rfl

/-- If `(n : ℝ) / 2 + 1 < s` and `(n : ℝ) / 2 < s - 1`, then `reFn (finrank_lt (n := n) hr)
(component i (drift a hs v v))` is given pointwise by `fun x => (classicalOp a (pointwise n m
(half_lt_of_half_add_one_lt hs) (v : 𝐇[n, m] s)) x i : ℂ)`. -/
theorem reFn_drift (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) (hr : (n : ℝ) / 2 < s - 1)
    (v : 𝐇ᵣ[n, m] s) (i : Fin m) :
    reFn (finrank_lt (n := n) hr) (component i (drift a hs v v)) =
      fun x => (classicalOp a (pointwise n m (half_lt_of_half_add_one_lt hs)
        (v : 𝐇[n, m] s)) x i : ℂ) := by
  change (fun x => (pointwise n m hr (drift a hs v v) x i : ℂ)) = _
  rw [pointwise_drift a hs hr v]

/-- `d/dt ‖f‖² = 2 Re ⟨f', f⟩` in `L²`. -/
theorem hasDerivWithinAt_norm_sq {f : ℝ → Lp ℂ 2 (volume : Measure (Sp n))}
    {f' : Lp ℂ 2 (volume : Measure (Sp n))} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' S t) :
    HasDerivWithinAt (fun τ => ‖f τ‖ ^ 2) (2 * RCLike.re (inner ℂ f' (f t))) S t := by
  have h := (Complex.reCLM.hasFDerivAt (x := inner ℂ (f t) (f t))).comp_hasDerivWithinAt t
    (hf.inner ℂ hf)
  have e : (fun τ => ‖f τ‖ ^ 2) = Complex.reCLM ∘ fun τ => inner ℂ (f τ) (f τ) := by
    funext τ
    simp only [Function.comp_apply, Complex.reCLM_apply]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (f τ)).symm
  rw [e]
  refine h.congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.add_re]
  have e2 := inner_re_symm (𝕜 := ℂ) (f t) f'
  simp only [RCLike.re_to_complex] at e2 ⊢
  rw [e2]
  ring

end Time

/-! #### The energy estimate at a fixed time, and continuity of `c_j` -/

section Core

variable {n m : ℕ} {s : ℝ} (a : AffineCoeff n m) (χ : Besov.Cutoff (Sp n))
  (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s)

/-- `compFn hs v i` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_compFn (i : Fin m) : MemLp (compFn hs v i) 2 volume := (memLp_reFn _ _).1

/-- The norm of `compFn hs v i x` is bounded above by `(sobolevEmbeddingConst (Sp n) s).toReal *
‖v‖`. -/
theorem norm_compFn_le (i : Fin m) (x : Sp n) :
    ‖compFn hs v i x‖ ≤ (sobolevEmbeddingConst (Sp n) s).toReal * ‖v‖ :=
  (norm_reFn_le _ _ x).trans
    (mul_le_mul_of_nonneg_left (norm_component_le v i) ENNReal.toReal_nonneg)

/-- The map `fun y => fderiv ℝ (compFn hs v l) y (ek k)` belongs to $L^2$ with respect to
`volume`. -/
theorem memLp_dcompFn (k : Fin n) (l : Fin m) :
    MemLp (fun y => fderiv ℝ (compFn hs v l) y (ek k)) 2 volume := by
  simp only [fderiv_compFn]
  exact (memLp_reFn _ _).1

/-- `χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k))` is given pointwise by `fun x =>
fderiv ℝ (χ.blockFn j (compFn hs v l)) x (ek k)`. -/
theorem blockFn_dcompFn (j : ℕ) (k : Fin n) (l : Fin m) :
    χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k)) =
      fun x => fderiv ℝ (χ.blockFn j (compFn hs v l)) x (ek k) :=
  χ.blockFn_fderiv j _ (contDiff_compFn hs v l) (memLp_compFn hs v l) (memLp_dcompFn hs v k l)

/-- If `g` belongs to $L^2$ with respect to `volume`, then the map `fun y => compFn hs v i y * g
y` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_compFn_mul {g : Sp n → ℂ} (hg : MemLp g 2 volume) (i : Fin m) :
    MemLp (fun y => compFn hs v i y * g y) 2 volume :=
  hg.of_le_mul (c := (sobolevEmbeddingConst (Sp n) s).toReal * ‖v‖)
    ((contDiff_compFn hs v i).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_compFn_le hs v i x) (norm_nonneg _))

/-- `fderiv ℝ (compFn hs v l) y e` equals `((fderiv ℝ (fun y => pointwise n m
(half_lt_of_half_add_one_lt hs) v y l) y e : ℝ) : ℂ)`. -/
theorem fderiv_compFn_ofReal (l : Fin m) (y e : Sp n) :
    fderiv ℝ (compFn hs v l) y e =
      ((fderiv ℝ (fun y => pointwise n m (half_lt_of_half_add_one_lt hs) v y l) y e : ℝ) : ℂ) := by
  set U := pointwise n m (half_lt_of_half_add_one_lt hs) v
  have hU := ((contDiff_pointwise hs v).differentiable one_ne_zero y).hasFDerivAt
  have hl : HasFDerivAt (fun y => U y l)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l).comp (fderiv ℝ U y)) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l).hasFDerivAt.comp y hU
  have hc : HasFDerivAt (compFn hs v l) (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l).comp (fderiv ℝ U y))) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hl
  rw [hc.fderiv, hl.fderiv]
  rfl

/-- The pointwise expansion `F_i = Σₖₗ A⁰ₖᵢₗ ∂ₖUₗ + Σₖₗⱼ' Aʲ'ₖᵢₗ Uⱼ' ∂ₖUₗ`. -/
theorem classicalOp_eq (i : Fin m) :
    (fun y => (classicalOp a (pointwise n m (half_lt_of_half_add_one_lt hs) v) y i : ℂ)) =
      fun y => ∑ k, ∑ l, ((a.A0 k i l : ℂ) * fderiv ℝ (compFn hs v l) y (ek k) +
        ∑ j', (a.A1 k j' i l : ℂ) * (compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k))) := by
  funext y
  simp only [fderiv_compFn_ofReal, compFn, classicalOp, AffineCoeff.eval, Finset.sum_apply,
    Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j' _ => ?_
  ring

/-- Linearity of `Δ_j` applied to the expansion `classicalOp_eq`. -/
theorem blockFn_classicalOp (j : ℕ) (i : Fin m) :
    χ.blockFn j (fun y => (classicalOp a (pointwise n m (half_lt_of_half_add_one_lt hs) v) y i : ℂ))
      = fun x => ∑ k, ∑ l, ((a.A0 k i l : ℂ) *
          χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k)) x +
        ∑ j', (a.A1 k j' i l : ℂ) *
          χ.blockFn j (fun y => compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k)) x) := by
  have hg := memLp_dcompFn hs v
  have hcg : ∀ k j' l, MemLp (fun y => compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k))
      2 volume := fun k j' l => memLp_compFn_mul hs v (hg k l) j'
  have hkl : ∀ k l, MemLp (fun y => (a.A0 k i l : ℂ) * fderiv ℝ (compFn hs v l) y (ek k) +
      ∑ j', (a.A1 k j' i l : ℂ) * (compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k)))
      2 volume := fun k l =>
    ((hg k l).const_mul _).add (memLp_finsetSum _ fun j' _ => (hcg k j' l).const_mul _)
  rw [classicalOp_eq]
  refine (blockFn_sum χ j Finset.univ (fun k => memLp_finsetSum _ fun l _ => hkl k l)).trans ?_
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [blockFn_sum χ j Finset.univ (fun l => hkl k l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [blockFn_add χ j ((hg k l).const_mul _)
    (memLp_finsetSum _ fun j' _ => (hcg k j' l).const_mul _), blockFn_const_mul,
    blockFn_sum χ j Finset.univ (fun j' => (hcg k j' l).const_mul _)]
  simp only [blockFn_const_mul]

/-- `Δ_j F_i = Σₖₗ Aₖ(U)ᵢₗ ∂ₖΔ_jUₗ + Σₖⱼ'ₗ Aʲ'ₖᵢₗ [Δ_j, Uⱼ'] ∂ₖUₗ`. -/
theorem blockFn_classicalOp_split (j : ℕ) (i : Fin m) (x : Sp n) :
    χ.blockFn j (fun y => (classicalOp a (pointwise n m (half_lt_of_half_add_one_lt hs) v) y i : ℂ))
      x = ∑ k, ∑ l, ((a.eval k (pointwise n m (half_lt_of_half_add_one_lt hs) v x) i l : ℝ) : ℂ) *
          fderiv ℝ (χ.blockFn j (compFn hs v l)) x (ek k) +
        ∑ k, ∑ j', ∑ l, (a.A1 k j' i l : ℂ) *
          (χ.blockFn j (fun y => compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k)) x -
            compFn hs v j' x * χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k)) x) := by
  rw [blockFn_classicalOp a χ hs v]
  simp only [blockFn_dcompFn χ hs v]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin m)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [AffineCoeff.eval, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  push_cast
  rw [add_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [compFn]
  ring

/-- `a.eval k u i l` equals `a.A0 k i l + ∑ j', u j' * a.A1 k j' i l`. -/
theorem eval_apply (k : Fin n) (u : Fin m → ℝ) (i l : Fin m) :
    a.eval k u i l = a.A0 k i l + ∑ j', u j' * a.A1 k j' i l := by
  simp [AffineCoeff.eval, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]

/-- `a.eval k u` is symmetric in its last two arguments. -/
theorem eval_symm (k : Fin n) (u : Fin m → ℝ) (i l : Fin m) : a.eval k u i l = a.eval k u l i := by
  simp only [eval_apply, (a.symm0 k).apply, fun j' => (a.symm1 k j').apply l i]

/-- The Fréchet derivative of `fun y => a.eval k (pointwise n m (half_lt_of_half_add_one_lt hs) v
y) i l` at `x` is `(∑ j', a.A1 k j' i l • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m
=> ℝ) j').comp (fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x)))`. -/
theorem hasFDerivAt_eval (k : Fin n) (i l : Fin m) (x : Sp n) :
    HasFDerivAt (fun y => a.eval k (pointwise n m (half_lt_of_half_add_one_lt hs) v y) i l)
      (∑ j', a.A1 k j' i l • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ)
        j').comp (fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x))) x := by
  have hU := ((contDiff_pointwise hs v).differentiable one_ne_zero x).hasFDerivAt
  simp only [eval_apply]
  refine HasFDerivAt.const_add _ (HasFDerivAt.fun_sum fun j' _ => ?_)
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j').hasFDerivAt.comp x
    hU).mul_const _

/-- The absolute value of `fderiv ℝ (fun y => a.eval k (pointwise n m (half_lt_of_half_add_one_lt
hs) v y) i l) x (ek k)` is bounded above by `(∑ j', |a.A1 k j' i l|) * ‖fderiv ℝ (pointwise n m
(half_lt_of_half_add_one_lt hs) v) x‖`. -/
theorem abs_fderiv_eval_le (k : Fin n) (i l : Fin m) (x : Sp n) :
    |fderiv ℝ (fun y => a.eval k (pointwise n m (half_lt_of_half_add_one_lt hs) v y) i l) x (ek k)|
      ≤ (∑ j', |a.A1 k j' i l|) *
        ‖fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x‖ := by
  rw [(hasFDerivAt_eval a hs v k i l x).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x (ek k) j'|
      ≤ ‖fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x (ek k)‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ j')
    _ ≤ ‖fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x‖ * ‖ek k‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = _ := by simp [ek]

/-- The absolute value of `a.eval k (pointwise n m (half_lt_of_half_add_one_lt hs) v x) i l` is
bounded above by `|a.A0 k i l| + ∑ j', (sobolevEmbeddingConst (Sp n) s).toReal * ‖v‖ * |a.A1 k j'
i l|`. -/
theorem abs_eval_le (k : Fin n) (i l : Fin m) (x : Sp n) :
    |a.eval k (pointwise n m (half_lt_of_half_add_one_lt hs) v x) i l| ≤
      |a.A0 k i l| + ∑ j', (sobolevEmbeddingConst (Sp n) s).toReal * ‖v‖ * |a.A1 k j' i l| := by
  rw [eval_apply]
  refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j' _ => ?_)) _)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := norm_compFn_le hs v j' x
  simpa only [compFn, Complex.norm_real, Real.norm_eq_abs] using this

/-- The constant `Σ_{k,i,l,j'} |Aʲ'ₖᵢₗ|`. -/
def coefC : ℝ := ∑ k, ∑ i, ∑ l, ∑ j', |a.A1 k j' i l|

/-- `coefC a` is nonnegative. -/
theorem coefC_nonneg : 0 ≤ coefC a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `(eLpNorm (χ.blockFn j (compFn hs v i)) 2 volume).toReal` is bounded above by the square root
of `blockEnergy χ hs j v`. -/
theorem toReal_eLpNorm_le_sqrt (j : ℕ) (i : Fin m) :
    (eLpNorm (χ.blockFn j (compFn hs v i)) 2 volume).toReal ≤
      Real.sqrt (blockEnergy χ hs j v) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i => (eLpNorm (χ.blockFn j (compFn hs v i)) 2
    volume).toReal ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

/-- **Pointwise-in-time energy estimate**:
`−2 Σᵢ Re⟨Δ_j Fᵢ, Δ_j Uᵢ⟩ ≤ C ‖∇U‖_∞ E_j + 2 c_j √E_j`. -/
theorem core_le (j : ℕ) (hlip : lipNorm hs v ≠ ⊤) :
    -2 * ∑ i, l2Pair (χ.blockFn j (fun y =>
        (classicalOp a (pointwise n m (half_lt_of_half_add_one_lt hs) v) y i : ℂ)))
        (χ.blockFn j (compFn hs v i)) ≤
      coefC a * (lipNorm hs v).toReal * blockEnergy χ hs j v +
        2 * blockComm a χ hs j v * Real.sqrt (blockEnergy χ hs j v) := by
  set U := pointwise n m (half_lt_of_half_add_one_lt hs) v with hU
  set E := blockEnergy χ hs j v with hE
  set lip := (lipNorm hs v).toReal with hlipdef
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnh := toReal_eLpNorm_le_sqrt χ hs v j
  have hnh2 : ∀ i l, (eLpNorm (χ.blockFn j (compFn hs v i)) 2 volume).toReal *
      (eLpNorm (χ.blockFn j (compFn hs v l)) 2 volume).toReal ≤ E := fun i l => by
    calc _ ≤ Real.sqrt E * Real.sqrt E :=
          mul_le_mul (hnh i) (hnh l) ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
      _ = E := Real.mul_self_sqrt hE0
  have hh2 : ∀ i, MemLp (χ.blockFn j (compFn hs v i)) 2 volume := fun i =>
    χ.memLp_blockFn j (memLp_compFn hs v i)
  have hdh2 : ∀ k i, MemLp (fun x => fderiv ℝ (χ.blockFn j (compFn hs v i)) x (ek k)) 2 volume :=
    fun k i => by
      rw [← blockFn_dcompFn χ hs v j k i]
      exact χ.memLp_blockFn j (memLp_dcompFn hs v k i)
  obtain ⟨_, _, hD⟩ := χ.exists_fderiv_blockFn_le (r := 2)
  have hd : ∀ i, Differentiable ℝ (χ.blockFn j (compFn hs v i)) := fun i =>
    (hD j 0 (memLp_compFn hs v i)).1
  have hcomm2 : ∀ k j' l, MemLp (fun x =>
      χ.blockFn j (fun y => compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k)) x -
        compFn hs v j' x * χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k)) x)
      2 volume := fun k j' l =>
    (χ.memLp_blockFn j (memLp_compFn_mul hs v (memLp_dcompFn hs v k l) j')).sub
      (memLp_compFn_mul hs v (χ.memLp_blockFn j (memLp_dcompFn hs v k l)) j')
  have hcont : ∀ k i l, Continuous fun x => a.eval k (U x) i l := fun k i l =>
    continuous_iff_continuousAt.2 fun x => (hasFDerivAt_eval a hs v k i l x).continuousAt
  have hM2 : ∀ k i l, MemLp (fun x => ((a.eval k (U x) i l : ℝ) : ℂ) *
      fderiv ℝ (χ.blockFn j (compFn hs v l)) x (ek k)) 2 volume := fun k i l =>
    (hdh2 k l).of_le_mul
      ((Complex.continuous_ofReal.comp (hcont k i l)).aestronglyMeasurable.mul
        (hdh2 k l).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_eval_le a hs v k i l x) (norm_nonneg _))
  -- the splitting of each pairing
  have hsplit : ∀ i, l2Pair (χ.blockFn j (fun y => (classicalOp a U y i : ℂ)))
      (χ.blockFn j (compFn hs v i)) =
      (∑ k, ∑ l, ∫ x, a.eval k (U x) i l * (conj (χ.blockFn j (compFn hs v i) x) *
        fderiv ℝ (χ.blockFn j (compFn hs v l)) x (ek k)).re) +
      ∑ k, ∑ j', ∑ l, a.A1 k j' i l * l2Pair (fun x =>
        χ.blockFn j (fun y => compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k)) x -
          compFn hs v j' x * χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k)) x)
        (χ.blockFn j (compFn hs v i)) := by
    intro i
    rw [funext (blockFn_classicalOp_split a χ hs v j i)]
    rw [l2Pair_add (memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ => hM2 k i l)
      (memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun j' _ => memLp_finsetSum _ fun l _ =>
        (hcomm2 k j' l).const_mul _) (hh2 i)]
    rw [l2Pair_sum _ (fun k => memLp_finsetSum _ fun l _ => hM2 k i l) (hh2 i),
      l2Pair_sum _ (fun k => memLp_finsetSum _ fun j' _ => memLp_finsetSum _ fun l _ =>
        (hcomm2 k j' l).const_mul _) (hh2 i)]
    refine congrArg₂ (fun A B : ℝ => A + B) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [l2Pair_sum _ (fun l => hM2 k i l) (hh2 i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact l2Pair_real_mul (integrable_conj_mul (hM2 k i l) (hh2 i))
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [l2Pair_sum _ (fun j' => memLp_finsetSum _ fun l _ => (hcomm2 k j' l).const_mul _) (hh2 i)]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [l2Pair_sum _ (fun l => (hcomm2 k j' l).const_mul _) (hh2 i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact l2Pair_ofReal_mul _ _ _
  -- `‖∇U‖ ≤ ‖∇U‖_∞` a.e.
  have hlipae : ∀ᵐ x ∂volume, ‖fderiv ℝ U x‖ ≤ lip := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x => fderiv ℝ U x) volume] with x hx
    have hDm : AEStronglyMeasurable (fderiv ℝ U) volume :=
      ((contDiff_pointwise hs v).continuous_fderiv one_ne_zero).aestronglyMeasurable
    rw [← eLpNorm_exponent_top hDm] at hx
    exact (toReal_enorm _).symm.trans_le (ENNReal.toReal_mono hlip hx)
  -- the symmetric part
  have hsym : ∀ k, -2 * ∑ i, ∑ l, ∫ x, a.eval k (U x) i l *
      (conj (χ.blockFn j (compFn hs v i) x) * fderiv ℝ (χ.blockFn j (compFn hs v l)) x (ek k)).re
      ≤ ∑ i, ∑ l, (∑ j', |a.A1 k j' i l|) * lip *
        (eLpNorm (χ.blockFn j (compFn hs v i)) 2 volume).toReal *
        (eLpNorm (χ.blockFn j (compFn hs v l)) 2 volume).toReal := fun k =>
    sym_ibp_le (fun i l x => a.eval k (U x) i l) (fun i => χ.blockFn j (compFn hs v i)) (ek k)
      (fun i l => |a.A0 k i l| +
        ∑ j', (sobolevEmbeddingConst (Sp n) s).toReal * ‖v‖ * |a.A1 k j' i l|)
      (fun i l => (∑ j', |a.A1 k j' i l|) * lip)
      (fun i l => funext fun x => eval_symm a k _ i l)
      (fun i l x => (hasFDerivAt_eval a hs v k i l x).differentiableAt)
      (fun i l x => abs_eval_le a hs v k i l x)
      (fun i l => (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable)
      (fun i l => mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) ENNReal.toReal_nonneg)
      (fun i l => by
        filter_upwards [hlipae] with x hx
        exact (abs_fderiv_eval_le a hs v k i l x).trans
          (mul_le_mul_of_nonneg_left hx (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
      hd hh2 (fun i => hdh2 k i)
  have h1 : -2 * ∑ i, ∑ k, ∑ l, ∫ x, a.eval k (U x) i l *
      (conj (χ.blockFn j (compFn hs v i) x) * fderiv ℝ (χ.blockFn j (compFn hs v l)) x (ek k)).re
      ≤ coefC a * lip * E := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ => hsym k).trans ?_
    simp only [coefC, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum
      fun l _ => ?_
    refine Finset.sum_le_sum fun j' _ => ?_
    rw [mul_assoc _ (eLpNorm _ 2 volume).toReal]
    exact mul_le_mul_of_nonneg_left (hnh2 i l) (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
  -- the commutator part
  have h2 : -(blockComm a χ hs j v * Real.sqrt E) ≤ ∑ i, ∑ k, ∑ j', ∑ l, a.A1 k j' i l *
      l2Pair (fun x =>
        χ.blockFn j (fun y => compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k)) x -
          compFn hs v j' x * χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k)) x)
        (χ.blockFn j (compFn hs v i)) := by
    have e : blockComm a χ hs j v * Real.sqrt E = ∑ i, ∑ k, ∑ j', ∑ l, |a.A1 k j' i l| *
        (eLpNorm (fun x =>
          χ.blockFn j (fun y => compFn hs v j' y * fderiv ℝ (compFn hs v l) y (ek k)) x -
            compFn hs v j' x * χ.blockFn j (fun y => fderiv ℝ (compFn hs v l) y (ek k)) x)
          2 volume).toReal * Real.sqrt E := by
      rw [Finset.sum_comm]
      simp only [blockComm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [e]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum
      fun j' _ => Finset.sum_le_sum fun l _ => ?_
    refine neg_le_of_abs_le ?_
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_l2Pair_le (hcomm2 k j' l) (hh2 i)).trans
      (mul_le_mul_of_nonneg_left (hnh i) ENNReal.toReal_nonneg)
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
  linarith

/-- `compFn hs v i x - compFn hs v' i x` equals `compFn hs (v - v') i x`. -/
theorem compFn_sub (v' : 𝐇[n, m] s) (i : Fin m) (x : Sp n) :
    compFn hs v i x - compFn hs v' i x = compFn hs (v - v') i x := by
  simp only [compFn_eq, map_sub, reFn_sub]

/-- `fderiv ℝ (compFn hs v l) y (ek k) - fderiv ℝ (compFn hs v' l) y (ek k)` equals `fderiv ℝ
(compFn hs (v - v') l) y (ek k)`. -/
theorem dcompFn_sub (v' : 𝐇[n, m] s) (k : Fin n) (l : Fin m) (y : Sp n) :
    fderiv ℝ (compFn hs v l) y (ek k) - fderiv ℝ (compFn hs v' l) y (ek k) =
      fderiv ℝ (compFn hs (v - v') l) y (ek k) := by
  simp only [fderiv_compFn, map_sub, reFn_sub]

/-- `(eLpNorm (fun y => fderiv ℝ (compFn hs v l) y (ek k)) 2 volume).toReal` is bounded above by
`2 * Real.pi * ‖v‖`. -/
theorem toReal_eLpNorm_dcompFn_le (k : Fin n) (l : Fin m) :
    (eLpNorm (fun y => fderiv ℝ (compFn hs v l) y (ek k)) 2 volume).toReal ≤
      2 * Real.pi * ‖v‖ := by
  simp only [fderiv_compFn]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (memLp_reFn _ _).2).trans ?_
  rw [ENNReal.toReal_ofReal (norm_nonneg _)]
  refine (norm_lineDerivCLM_le _ _).trans ?_
  have hk : ‖ek k‖ = 1 := by simp [ek]
  rw [hk, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_component_le v l) (by positivity)

/-- Each commutator norm in `c_j` is continuous in the field. -/
theorem continuous_commNorm (j : ℕ) (k : Fin n) (j' l : Fin m) :
    Continuous fun v : 𝐇[n, m] s => (eLpNorm (commFn χ j (compFn hs v j')
      (fun y => fderiv ℝ (compFn hs v l) y (ek k))) 2 volume).toReal := by
  obtain ⟨Cs, hCsd⟩ : ∃ c, c = (sobolevEmbeddingConst (Sp n) s).toReal := ⟨_, rfl⟩
  have hCs : 0 ≤ Cs := hCsd ▸ ENNReal.toReal_nonneg
  have hcf : ∀ (w : 𝐇[n, m] s) (i : Fin m) (x : Sp n), ‖compFn hs w i x‖ ≤ Cs * ‖w‖ :=
    fun w i x => hCsd ▸ norm_compFn_le hs w i x
  obtain ⟨L, hLd⟩ : ∃ L, L = 2 * χ.blockConst.toReal * Cs * (2 * Real.pi) := ⟨_, rfl⟩
  have hL : 0 ≤ L := by
    rw [hLd]
    have := χ.blockConst.toReal_nonneg
    positivity
  refine continuous_iff_continuousAt.2 fun v₀ => ?_
  have hb : ∀ v : 𝐇[n, m] s, |(eLpNorm (commFn χ j (compFn hs v j')
      (fun y => fderiv ℝ (compFn hs v l) y (ek k))) 2 volume).toReal -
      (eLpNorm (commFn χ j (compFn hs v₀ j')
      (fun y => fderiv ℝ (compFn hs v₀ l) y (ek k))) 2 volume).toReal| ≤
      L * (‖v‖ + ‖v₀‖) * ‖v - v₀‖ := by
    intro v
    have hc : ∀ w : 𝐇[n, m] s, AEStronglyMeasurable (compFn hs w j') volume := fun w =>
      (contDiff_compFn hs w j').continuous.aestronglyMeasurable
    refine (abs_commFn_sub_le χ j (hc v) (hc v₀) (mul_nonneg hCs (norm_nonneg v))
      (mul_nonneg hCs (norm_nonneg v₀)) (mul_nonneg hCs (norm_nonneg (v - v₀)))
      (hcf v j') (hcf v₀ j') (fun x => by rw [compFn_sub]; exact hcf (v - v₀) j' x)
      (memLp_dcompFn hs v k l) (memLp_dcompFn hs v₀ k l)).trans ?_
    simp only [dcompFn_sub hs v v₀ k l]
    have h1 := toReal_eLpNorm_dcompFn_le hs (v - v₀) k l
    have h2 := toReal_eLpNorm_dcompFn_le hs v₀ k l
    have hB : 0 ≤ χ.blockConst.toReal := ENNReal.toReal_nonneg
    have e1 : 0 ≤ 2 * χ.blockConst.toReal * (Cs * ‖v‖) :=
      mul_nonneg (mul_nonneg zero_le_two hB) (mul_nonneg hCs (norm_nonneg _))
    have e2 : 0 ≤ 2 * χ.blockConst.toReal * (Cs * ‖v - v₀‖) :=
      mul_nonneg (mul_nonneg zero_le_two hB) (mul_nonneg hCs (norm_nonneg _))
    calc _ ≤ 2 * χ.blockConst.toReal * (Cs * ‖v‖) * (2 * Real.pi * ‖v - v₀‖) +
          2 * χ.blockConst.toReal * (Cs * ‖v - v₀‖) * (2 * Real.pi * ‖v₀‖) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 e1) (mul_le_mul_of_nonneg_left h2 e2)
      _ = L * (‖v‖ + ‖v₀‖) * ‖v - v₀‖ := by rw [hLd]; ring
  have ht : Tendsto (fun v : 𝐇[n, m] s => L * (‖v‖ + ‖v₀‖) * ‖v - v₀‖) (𝓝 v₀) (𝓝 0) := by
    have hc : Continuous fun v : 𝐇[n, m] s => L * (‖v‖ + ‖v₀‖) * ‖v - v₀‖ := by fun_prop
    simpa using hc.tendsto v₀
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun v => dist_nonneg) (fun v => ?_) ht)
  rw [Real.dist_eq]
  exact hb v

/-- `fun v : 𝐇[n, m] s => blockComm a χ hs j v` is continuous. -/
theorem continuous_blockComm (j : ℕ) :
    Continuous fun v : 𝐇[n, m] s => blockComm a χ hs j v :=
  continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j' _ =>
    continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun l _ =>
      continuous_const.mul (continuous_commNorm χ hs j k j' l)

end Core

end BlockEnergyAux

open BlockEnergyAux in
/-- **Energy inequality for one block.** -/
theorem exists_blockEnergy_le (a : AffineCoeff n m) (χ : Besov.Cutoff (Sp n))
    (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {w : ℝ → 𝐇ᵣ[n, m] s}, IsSolutionOn a hs T w →
      ∀ (j : ℕ), ∀ t ∈ Icc 0 T,
        blockEnergy χ hs j (w t : 𝐇[n, m] s) ≤ blockEnergy χ hs j (w 0 : 𝐇[n, m] s) +
          ∫ τ in (0 : ℝ)..t,
            (C * (lipNorm hs (w τ : 𝐇[n, m] s)).toReal *
                blockEnergy χ hs j (w τ : 𝐇[n, m] s) +
              2 * blockComm a χ hs j (w τ : 𝐇[n, m] s) *
                Real.sqrt (blockEnergy χ hs j (w τ : 𝐇[n, m] s))) := by
  obtain ⟨Cl, -, hCl⟩ := exists_lipNorm_le hs (m := m)
  refine ⟨coefC a, coefC_nonneg a, fun {T w} hw j t ht => ?_⟩
  have hr : (n : ℝ) / 2 < s - 1 := by linarith
  have hts : s - 1 ≤ s := by linarith
  -- `H_i(τ) = Δ_j U_i(τ) ∈ L²`, `E(τ) = Σ ‖H_i(τ)‖²`, and the derivative `E'`
  set H : Fin m → ℝ → Lp ℂ 2 (volume : Measure (Sp n)) := fun i τ =>
    blockPw χ j hr i (inclusion _ hts (w τ : 𝐇[n, m] s)) with hHdef
  set D : ℝ → 𝐇[n, m] (s - 1) := fun τ => drift a hs (w τ) (w τ) with hDdef
  set E : ℝ → ℝ := fun τ => ∑ i, ‖H i τ‖ ^ 2 with hEdef
  set E' : ℝ → ℝ := fun τ => ∑ i, 2 * RCLike.re (inner ℂ (-(blockPw χ j hr i (D τ))) (H i τ))
    with hE'def
  set G : ℝ → ℝ := fun τ => coefC a * (lipNorm hs (w τ : 𝐇[n, m] s)).toReal *
      blockEnergy χ hs j (w τ : 𝐇[n, m] s) +
    2 * blockComm a χ hs j (w τ : 𝐇[n, m] s) *
      Real.sqrt (blockEnergy χ hs j (w τ : 𝐇[n, m] s)) with hGdef
  have hEq : ∀ τ, E τ = blockEnergy χ hs j (w τ : 𝐇[n, m] s) := fun τ =>
    Finset.sum_congr rfl fun i _ => by rw [norm_blockPw, reFn_incl hs hr hts]
  have hH : ∀ i, ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (H i) (-(blockPw χ j hr i (D τ))) (Icc 0 T) τ := fun i τ hτ => by
    have := (blockPw χ j hr i).hasFDerivAt.comp_hasDerivWithinAt τ (hw.hasDerivWithinAt hτ)
    rw [map_neg] at this
    exact this
  have hE : ∀ τ ∈ Icc 0 T, HasDerivWithinAt E (E' τ) (Icc 0 T) τ := fun τ hτ =>
    HasDerivWithinAt.fun_sum fun i _ => hasDerivWithinAt_norm_sq (hH i τ hτ)
  -- the pointwise bound on `E'`
  have hbound : ∀ τ ∈ Icc 0 T, E' τ ≤ G τ := by
    intro τ _
    have hlip : lipNorm hs (w τ : 𝐇[n, m] s) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCl _)
    refine le_of_eq_of_le ?_ (core_le a χ hs (w τ : 𝐇[n, m] s) j hlip)
    simp only [hE'def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_neg_left, map_neg, hHdef, inner_blockPw, reFn_drift a hs hr, reFn_incl hs hr hts]
    simp only [l2Pair, RCLike.re_to_complex]
    ring
  -- continuity
  have hcE : ContinuousOn E (Icc 0 T) := fun τ hτ => (hE τ hτ).continuousWithinAt
  have hcD : ContinuousOn D (Icc 0 T) :=
    (continuous_drift_self a hs).comp_continuousOn hw.continuousOn
  have hcE' : ContinuousOn E' (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    have hleft : ContinuousOn (fun τ => -(blockPw χ j hr i (D τ))) (Icc 0 T) :=
      ((blockPw χ j hr i).continuous.comp_continuousOn hcD).neg
    have hright : ContinuousOn (H i) (Icc 0 T) :=
      fun τ hτ => (hH i τ hτ).continuousWithinAt
    exact (RCLike.continuous_re (K := ℂ)).comp_continuousOn (hleft.inner (𝕜 := ℂ) hright)
  have hcw : ContinuousOn (fun τ => (w τ : 𝐇[n, m] s)) (Icc 0 T) :=
    continuous_subtype_val.comp_continuousOn hw.continuousOn
  have hcB : ContinuousOn (fun τ => blockEnergy χ hs j (w τ : 𝐇[n, m] s)) (Icc 0 T) :=
    hcE.congr fun τ _ => (hEq τ).symm
  have hcG : ContinuousOn G (Icc 0 T) :=
    ((continuousOn_const.mul hw.continuousOn_lipNorm).mul hcB).add
      ((continuousOn_const.mul ((continuous_blockComm a χ hs j).comp_continuousOn hcw)).mul
        (Real.continuous_sqrt.comp_continuousOn hcB))
  -- fundamental theorem of calculus on `[0, t]`
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hcE.mono hsub)
    (fun x hx => ((hE x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt)
    ((hcE'.mono hsub).intervalIntegrable_of_Icc ht.1)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
    ((hcE'.mono hsub).intervalIntegrable_of_Icc ht.1)
    ((hcG.mono hsub).intervalIntegrable_of_Icc ht.1) fun x hx => hbound x (hsub hx)
  rw [← hEq t, ← hEq 0]
  linarith

end HyperbolicEquations.Quasilinear

end
