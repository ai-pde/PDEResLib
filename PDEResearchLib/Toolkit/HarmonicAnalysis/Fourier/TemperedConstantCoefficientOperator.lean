import Mathlib.Analysis.Distribution.TemperedDistribution
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.EllipticSymbol
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable

/-!
# Constant-coefficient differential operators on tempered distributions

For a tempered distribution `u ∈ 𝓢'(ℝᵈ, ℂ)` and a multi-index `α : Fin d → ℕ` we define the
distributional partial derivative `∂^α u = ∂₁^{α₁} ⋯ ∂_d^{α_d} u`, where `∂ᵢ = ∂_{eᵢ}` is Mathlib's
directional derivative `lineDerivOp` of tempered distributions along the standard basis vector
`eᵢ = EuclideanSpace.single i 1` (so `(∂ᵢ u)(φ) = -u(∂ᵢ φ)`), and the constant-coefficient operator

`P(∂) u = Σ_{|α| ≤ m} c_α ∂^α u`   (`TemperedConstCoeff.constCoeffOp c m u`).

The main result is the **Fourier multiplier identity** (Mathlib's normalisation
`𝓕φ(ξ) = ∫ e^{-2πi⟪x,ξ⟫} φ(x) dx`, under which `∂^α ↦ (2πiξ)^α`):

* `TemperedConstCoeff.fourier_partialDeriv`: `𝓕(∂^α u) = (2πi)^{|α|} ξ^α · 𝓕u`;
* `TemperedConstCoeff.fourier_constCoeffOp`: `𝓕(P(∂)u) = P(2πiξ) · 𝓕u`, where
  `P(2πiξ) = Σ c_α (2πi)^{|α|} ξ^α = EllipticSymbol.symbol (fourierCoeff c) m ((2π) • ξ)` is the
  Fourier symbol `P(iξ)` evaluated at `2πξ`.

The multiplication is `TemperedDistribution.smulLeftCLM`, multiplication of a tempered
distribution by a function of temperate growth (polynomials have temperate growth:
`TemperedConstCoeff.hasTemperateGrowth_monomial`, `hasTemperateGrowth_symbol`).

Finally, the identity is transferred to Fourier representatives: if `𝓕u` is the locally integrable
function `g` (`𝓕u(φ) = ∫ φ g`) and `𝓕w = Q · 𝓕u` with `Q` of temperate growth, then any locally
integrable representative `h` of `𝓕w` equals `Q g` almost everywhere
(`TemperedConstCoeff.ae_eq_mul_of_fourier_eq_smulLeftCLM`), by uniqueness of distributions induced
by locally integrable functions (`FourierL2.ae_eq_of_integral_schwartz_mul_eq`).
-/

open MeasureTheory SchwartzMap Real Finset EllipticSymbol
open scoped FourierTransform SchwartzMap LineDeriv

noncomputable section

namespace TemperedConstCoeff

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Temperate growth of polynomial symbols -/

/-- The coordinate function `ξ ↦ ξᵢ` (as a complex number) has temperate growth. -/
theorem hasTemperateGrowth_coord (i : Fin d) :
    Function.HasTemperateGrowth (fun ξ : E => (ξ i : ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).hasTemperateGrowth

/-- The monomial `ξ ↦ ξ^α = ∏ ξᵢ^{αᵢ}` has temperate growth. -/
theorem hasTemperateGrowth_monomial (α : Fin d → ℕ) :
    Function.HasTemperateGrowth (fun ξ : E => (monomial α ξ : ℂ)) := by
  have h : (fun ξ : E => (monomial α ξ : ℂ)) = ∏ i, (fun ξ : E => (ξ i : ℂ) ^ α i) := by
    funext ξ
    simp [monomial, Finset.prod_apply]
  rw [h]
  refine Finset.prod_induction _ Function.HasTemperateGrowth (fun f g hf hg => hf.mul hg)
    (Function.HasTemperateGrowth.const 1) fun i _ => ?_
  exact (hasTemperateGrowth_coord i).pow (α i)

/-- A polynomial symbol `ξ ↦ Σ_{|α| ≤ m} c_α ξ^α` with complex coefficients has temperate
growth. -/
theorem hasTemperateGrowth_symbol (c : (Fin d → ℕ) → ℂ) (m : ℕ) :
    Function.HasTemperateGrowth (fun ξ : E => symbol c m ξ) := by
  unfold symbol
  exact Function.HasTemperateGrowth.sum fun α _ =>
    (Function.HasTemperateGrowth.const (c α)).mul (hasTemperateGrowth_monomial α)

/-- The rescaled symbol `ξ ↦ P(a • ξ)` has temperate growth. -/
theorem hasTemperateGrowth_symbol_smul (c : (Fin d → ℕ) → ℂ) (m : ℕ) (a : ℝ) :
    Function.HasTemperateGrowth (fun ξ : E => symbol c m (a • ξ)) :=
  (hasTemperateGrowth_symbol c m).comp (a • ContinuousLinearMap.id ℝ E).hasTemperateGrowth

/-! ### Distributional partial derivatives -/

/-- The distributional partial derivative `∂^α u = ∂₁^{α₁} ⋯ ∂_d^{α_d} u` of `u ∈ 𝓢'(ℝᵈ, ℂ)`,
where `∂ᵢ = ∂_{eᵢ}` is the directional derivative along the standard basis vector
`eᵢ = EuclideanSpace.single i 1`. -/
def partialDeriv (α : Fin d → ℕ) (u : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  (List.finRange d).foldr (fun i v => (∂_{EuclideanSpace.single i (1 : ℝ)})^[α i] v) u

/-- The constant-coefficient operator `P(∂) u = Σ_{|α| ≤ m} c_α ∂^α u` on `𝓢'(ℝᵈ, ℂ)`. -/
def constCoeffOp (c : (Fin d → ℕ) → ℝ) (m : ℕ) (u : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  ∑ α ∈ indicesLE d m, (c α : ℂ) • partialDeriv α u

/-! ### Fourier multiplier identities -/

/-- `𝓕(∂_v^k u) = (2πi ⟪ξ, v⟫)^k 𝓕u`. -/
theorem fourier_lineDerivOp_iterate (u : 𝓢'(E, ℂ)) (v : E) (k : ℕ) :
    𝓕 ((∂_{v})^[k] u) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E => (2 * π * Complex.I * ((inner ℝ ξ v : ℝ) : ℂ)) ^ k) (𝓕 u) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    rw [TemperedDistribution.smulLeftCLM_const, one_smul]
  | succ k ih =>
    have hin : Function.HasTemperateGrowth (fun ξ : E => ((inner ℝ ξ v : ℝ) : ℂ)) := by
      fun_prop
    have hk : Function.HasTemperateGrowth
        (fun ξ : E => (2 * π * Complex.I * ((inner ℝ ξ v : ℝ) : ℂ)) ^ k) :=
      ((Function.HasTemperateGrowth.const _).mul hin).pow k
    rw [Function.iterate_succ_apply', TemperedDistribution.fourier_lineDerivOp_eq, ih,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hk hin,
      ← smul_apply, ← TemperedDistribution.smulLeftCLM_smul (hk.mul hin)]
    refine congrArg (fun f : E → ℂ => TemperedDistribution.smulLeftCLM ℂ f (𝓕 u))
      (funext fun ξ => ?_)
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring

/-- The product `∏_{i ∈ l} (2πi ξᵢ)^{αᵢ}` over a list of coordinates has temperate growth. -/
theorem hasTemperateGrowth_listProd (α : Fin d → ℕ) (l : List (Fin d)) :
    Function.HasTemperateGrowth
      (fun ξ : E => (l.map fun i => (2 * π * Complex.I * (ξ i : ℂ)) ^ α i).prod) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact Function.HasTemperateGrowth.const (1 : ℂ)
  | cons j l ihl =>
    simp only [List.map_cons, List.prod_cons]
    exact (((Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_coord j)).pow _).mul ihl

/-- `𝓕(∂_{i₁}^{α_{i₁}} ⋯ ∂_{iₙ}^{α_{iₙ}} u) = ∏ (2πi ξ_{iⱼ})^{α_{iⱼ}} 𝓕u` for a list of coordinate
directions `i₁, …, iₙ`. -/
theorem fourier_foldr_lineDerivOp (α : Fin d → ℕ) (u : 𝓢'(E, ℂ)) (l : List (Fin d)) :
    𝓕 (l.foldr (fun i v => (∂_{EuclideanSpace.single i (1 : ℝ)})^[α i] v) u) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E => (l.map fun i => (2 * π * Complex.I * (ξ i : ℂ)) ^ α i).prod) (𝓕 u) := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.prod_nil]
    rw [TemperedDistribution.smulLeftCLM_const, one_smul]
  | cons i l ih =>
    have hi : Function.HasTemperateGrowth
        (fun ξ : E => (2 * π * Complex.I * ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
          ^ α i) :=
      ((Function.HasTemperateGrowth.const _).mul (by fun_prop)).pow _
    rw [List.foldr_cons, fourier_lineDerivOp_iterate, ih,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_listProd α l) hi]
    refine congrArg (fun f : E → ℂ => TemperedDistribution.smulLeftCLM ℂ f (𝓕 u))
      (funext fun ξ => ?_)
    simp only [Pi.mul_apply, List.map_cons, List.prod_cons, EuclideanSpace.inner_single_right,
      one_mul, conj_trivial]
    ring

/-- **Fourier transform of a distributional partial derivative**:
`𝓕(∂^α u) = (2πi)^{|α|} ξ^α · 𝓕u`. -/
theorem fourier_partialDeriv (α : Fin d → ℕ) (u : 𝓢'(E, ℂ)) :
    𝓕 (partialDeriv α u) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E => (2 * π * Complex.I) ^ degree α * (monomial α ξ : ℂ)) (𝓕 u) := by
  unfold partialDeriv
  rw [fourier_foldr_lineDerivOp]
  refine congrArg (fun f : E → ℂ => TemperedDistribution.smulLeftCLM ℂ f (𝓕 u))
    (funext fun ξ => ?_)
  rw [← Fin.prod_univ_def]
  unfold degree monomial
  push_cast
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  ring

/-- The Fourier symbol of `P(∂)` in Mathlib's normalisation: `P(2πiξ) = Σ c_α (2πi)^{|α|} ξ^α`
equals the Fourier symbol `P(iξ) = symbol (fourierCoeff c) m ξ` evaluated at `2πξ`. -/
theorem symbol_fourierCoeff_two_pi_smul (c : (Fin d → ℕ) → ℝ) (m : ℕ) (ξ : E) :
    symbol (EllipticSymbol.fourierCoeff c) m ((2 * π) • ξ) =
      ∑ α ∈ indicesLE d m, (c α : ℂ) * ((2 * π * Complex.I) ^ degree α * (monomial α ξ : ℂ)) := by
  unfold symbol
  refine sum_congr rfl fun α _ => ?_
  unfold EllipticSymbol.fourierCoeff
  rw [monomial_smul]
  push_cast
  ring_nf
  rfl

/-- **Fourier multiplier identity for constant-coefficient operators**:
`𝓕(P(∂)u) = P(2πiξ) · 𝓕u`, with `P(2πiξ) = symbol (fourierCoeff c) m ((2π) • ξ)`. -/
theorem fourier_constCoeffOp (c : (Fin d → ℕ) → ℝ) (m : ℕ) (u : 𝓢'(E, ℂ)) :
    𝓕 (constCoeffOp c m u) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E => symbol (EllipticSymbol.fourierCoeff c) m ((2 * π) • ξ)) (𝓕 u) := by
  unfold constCoeffOp
  have hα : ∀ α ∈ indicesLE d m, Function.HasTemperateGrowth
      (fun ξ : E => (c α : ℂ) * ((2 * π * Complex.I) ^ degree α * (monomial α ξ : ℂ))) :=
    fun α _ => (Function.HasTemperateGrowth.const _).mul
      ((Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_monomial α))
  have h : (fun ξ : E => symbol (EllipticSymbol.fourierCoeff c) m ((2 * π) • ξ)) =
      fun ξ => ∑ α ∈ indicesLE d m,
        (c α : ℂ) * ((2 * π * Complex.I) ^ degree α * (monomial α ξ : ℂ)) := by
    funext ξ; exact symbol_fourierCoeff_two_pi_smul c m ξ
  rw [h, TemperedDistribution.smulLeftCLM_sum hα, FourierTransform.fourier_sum, _root_.sum_apply]
  refine sum_congr rfl fun α _ => ?_
  rw [FourierTransform.fourier_smul, fourier_partialDeriv]
  have hg : Function.HasTemperateGrowth
      (fun ξ : E => (2 * π * Complex.I) ^ degree α * (monomial α ξ : ℂ)) :=
    (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_monomial α)
  have : (fun ξ : E => (c α : ℂ) * ((2 * π * Complex.I) ^ degree α * (monomial α ξ : ℂ))) =
      (c α : ℂ) • fun ξ : E => (2 * π * Complex.I) ^ degree α * (monomial α ξ : ℂ) := by
    funext ξ; simp
  rw [this, TemperedDistribution.smulLeftCLM_smul hg, smul_apply]

/-! ### Transfer to Fourier representatives -/

/-- If `𝓕u` is the function `g` (`𝓕u(φ) = ∫ φ g`) and `Q` has temperate growth, then
`(Q · 𝓕u)(φ) = ∫ φ (Q g)`. -/
theorem smulLeftCLM_fourier_apply {u : 𝓢'(E, ℂ)} {g : E → ℂ}
    (hg : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ * g ξ) {Q : E → ℂ} (hQ : Q.HasTemperateGrowth)
    (φ : 𝓢(E, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ Q (𝓕 u) φ = ∫ ξ, φ ξ * (Q ξ * g ξ) := by
  rw [TemperedDistribution.smulLeftCLM_apply_apply, hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply hQ, smul_eq_mul]
  ring

/-- A locally integrable function times a function of temperate growth is locally integrable. -/
theorem locallyIntegrable_mul_of_hasTemperateGrowth {Q g : E → ℂ} (hQ : Q.HasTemperateGrowth)
    (hg : LocallyIntegrable g volume) : LocallyIntegrable (fun ξ => Q ξ * g ξ) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (hg.integrableOn_isCompact hK).continuousOn_mul hQ.1.continuous.continuousOn hK

/-- **Uniqueness of Fourier representatives under multiplication**: if `𝓕u` is the locally
integrable function `g`, `𝓕w = Q · 𝓕u` with `Q` of temperate growth, and `𝓕w` is the locally
integrable function `h`, then `h = Q g` almost everywhere. -/
theorem ae_eq_mul_of_fourier_eq_smulLeftCLM {u w : 𝓢'(E, ℂ)} {g h : E → ℂ}
    (hgl : LocallyIntegrable g volume) (hg : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ * g ξ)
    (hhl : LocallyIntegrable h volume) (hh : ∀ φ : 𝓢(E, ℂ), 𝓕 w φ = ∫ ξ, φ ξ * h ξ)
    {Q : E → ℂ} (hQ : Q.HasTemperateGrowth)
    (hw : 𝓕 w = TemperedDistribution.smulLeftCLM ℂ Q (𝓕 u)) :
    h =ᵐ[volume] fun ξ => Q ξ * g ξ := by
  refine FourierL2.ae_eq_of_integral_schwartz_mul_eq hhl
    (locallyIntegrable_mul_of_hasTemperateGrowth hQ hgl) fun φ => ?_
  rw [← hh, hw, smulLeftCLM_fourier_apply hg hQ]

end TemperedConstCoeff

end
