import PDEResearchLib.KineticTheory.Implosion.Spaces.MacroPointwise
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.FMBounds

/-!
# Limits of macro fields: Fatou for `Xⁿ_η`, regularity of limits

Convergence of a sequence of smooth fields `fₙ → f` **with all derivatives, pointwise**
(`DirConv`: every iterated derivative `Dᵏfₙ(X)(v₁, …, vₖ)` converges at every point and in all
directions; equivalent to the pointwise convergence of all `iteratedFDeriv`,
`tendsto_iteratedFDeriv_of_dirConv`):

* closure: `DirConv.clm` (continuous linear maps), `DirConv.fderiv_apply` (directional derivatives),
  `DirConv.lap_iter` (`Δᵏ`), `DirConv.sub`;
* `tendsto_topPair_ml`, `tendsto_macroPair_ml`: the integrands of `Xⁿ_η` converge pointwise;
* **Fatou** `XnNorm_le_of_dirConv`: if `fₙ` are macro-regular with `‖fₙ‖_{Xⁿ_η} ≤ c`, then the
  integrand of `‖f‖_{Xⁿ_η}` is integrable and `‖f‖_{Xⁿ_η} ≤ c` (any `n`, any `ϖ ≥ 0`);
* `isMacroRegular_of_dirConv`: if moreover `‖fₙ‖_{X^{2K}_η} ≤ c_K` for every `K` (with weights
  `ϖ_K > 0`), then `f` is macro-regular (`lintegral_bracket_iteratedFDeriv_le_mp` and Fatou);
* `integrand_facts_ml`: nonnegativity and integrability of the integrand at every order.

Used for the fixed point of BCGJVY Theorem 9.2 (`KineticTheory/Implosion/Bootstrap`): the limit
of the iteration inherits the input bounds, the ball and the regularity.
-/

open MeasureTheory Real Set Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow)
open Toolkit.Calculus

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-! ### Iterated derivatives: linear maps, the Laplacian -/

/-- `Dᵏ(L ∘ g) = L ∘ Dᵏg` (smooth `g`). -/
theorem iteratedFDeriv_clm_ml (L : F →L[ℝ] G) {g : Vel 3 → F} (hg : ContDiff ℝ ∞ g) (k : ℕ)
    (X : Vel 3) (v : Fin k → Vel 3) :
    iteratedFDeriv ℝ k (fun X => L (g X)) X v = L (iteratedFDeriv ℝ k g X v) := by
  have e : (fun X => L (g X)) = ⇑L ∘ g := rfl
  rw [e, L.iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast le_top)]
  rfl

/-- `Dᵐ(Δg)(X)(v) = Σᵢ Dᵐ⁺²g(X)(v, eᵢ, eᵢ)` (smooth `g`). -/
theorem iteratedFDeriv_lap_ml {g : Vel 3 → F} (hg : ContDiff ℝ ∞ g) (m : ℕ) (X : Vel 3)
    (v : Fin m → Vel 3) :
    iteratedFDeriv ℝ m (Δ g) X v = ∑ i : Fin 3, iteratedFDeriv ℝ (m + 2) g X
      (Fin.append v ![EuclideanSpace.basisFun (Fin 3) ℝ i,
        EuclideanSpace.basisFun (Fin 3) ℝ i]) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin 3) ℝ), iteratedFDeriv_sum fun i _ =>
      (PDEResLib.contDiff_iteratedFDeriv_apply hg 2 _).of_le (by exact_mod_cast le_top)]
  simp only [Finset.sum_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    PDEResLib.iteratedFDeriv_iteratedFDeriv_apply
      (hg.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) _ v

/-! ### Convergence with all derivatives -/

/-- **Pointwise convergence with all derivatives**: every iterated derivative, in all
directions, converges at every point. -/
def DirConv (fN : ℕ → Vel 3 → F) (f : Vel 3 → F) : Prop :=
  ∀ (k : ℕ) (v : Fin k → Vel 3) (X : Vel 3),
    Tendsto (fun N => iteratedFDeriv ℝ k (fN N) X v) atTop (𝓝 (iteratedFDeriv ℝ k f X v))

/-- `DirConv` gives the pointwise convergence of the values. -/
theorem DirConv.tendsto {fN : ℕ → Vel 3 → F} {f : Vel 3 → F} (h : DirConv fN f) (X : Vel 3) :
    Tendsto (fun N => fN N X) atTop (𝓝 (f X)) := by
  simpa only [iteratedFDeriv_zero_apply] using h 0 Fin.elim0 X

/-- `DirConv` gives the pointwise convergence of all `iteratedFDeriv` (finite dimension). -/
theorem tendsto_iteratedFDeriv_of_dirConv {fN : ℕ → Vel 3 → F} {f : Vel 3 → F}
    (h : DirConv fN f) (j : ℕ) (X : Vel 3) :
    Tendsto (fun N => iteratedFDeriv ℝ j (fN N) X) atTop (𝓝 (iteratedFDeriv ℝ j f X)) := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hw : ∀ w : Fin j → Fin 3, Tendsto (fun N => ‖(iteratedFDeriv ℝ j (fN N) X -
      iteratedFDeriv ℝ j f X) fun r => b (w r)‖) atTop (𝓝 0) := fun w => by
    simpa [sub_apply] using tendsto_iff_norm_sub_tendsto_zero.1 (h j (fun r => b (w r)) X)
  have hs : Tendsto (fun N => basisConst b ^ j * ∑ w : Fin j → Fin 3,
      ‖(iteratedFDeriv ℝ j (fN N) X - iteratedFDeriv ℝ j f X) fun r => b (w r)‖) atTop
      (𝓝 (basisConst b ^ j * ∑ _w : Fin j → Fin 3, (0 : ℝ))) :=
    (tendsto_finsetSum _ fun w _ => hw w).const_mul _
  simp only [Finset.sum_const_zero, mul_zero] at hs
  exact squeeze_zero (fun N => norm_nonneg _) (fun N => norm_le_sum_basis_jg b _) hs

/-- Assume `∀ N, ContDiff ℝ ∞ (fN N)`, `f` is smooth, and `fN` converges pointwise to `f` together
with all iterated directional derivatives. Then `fun N X => L (fN N X)` converges pointwise to the
map `fun X => L (f X)` together with all iterated directional derivatives. -/
theorem DirConv.clm {fN : ℕ → Vel 3 → F} {f : Vel 3 → F} (hN : ∀ N, ContDiff ℝ ∞ (fN N))
    (hf : ContDiff ℝ ∞ f) (h : DirConv fN f) (L : F →L[ℝ] G) :
    DirConv (fun N X => L (fN N X)) (fun X => L (f X)) := by
  intro k v X
  simp_rw [iteratedFDeriv_clm_ml L (hN _), iteratedFDeriv_clm_ml L hf]
  exact (L.continuous.tendsto _).comp (h k v X)

/-- Directional derivatives: `∂ᵥfₙ → ∂ᵥf` with all derivatives (smooth `fₙ`, `f`). -/
theorem DirConv.fderiv_apply {fN : ℕ → Vel 3 → F} {f : Vel 3 → F} (hN : ∀ N, ContDiff ℝ ∞ (fN N))
    (hf : ContDiff ℝ ∞ f) (h : DirConv fN f) (v : Vel 3) :
    DirConv (fun N X => fderiv ℝ (fN N) X v) (fun X => fderiv ℝ f X v) := by
  intro k w X
  simp_rw [PDEResLib.iteratedFDeriv_fderiv_apply_comm ((hN _).contDiffAt.of_le (mod_cast le_top)),
    PDEResLib.iteratedFDeriv_fderiv_apply_comm (hf.contDiffAt.of_le (mod_cast le_top)),
    ← PDEResLib.iteratedFDeriv_succ_apply_cons
      ((hN _).differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) _),
    ← PDEResLib.iteratedFDeriv_succ_apply_cons
      (hf.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) _)]
  exact h _ _ X

/-- Pointwise convergence with all directional derivatives is preserved under subtraction. -/
theorem DirConv.sub {fN gN : ℕ → Vel 3 → F} {f g : Vel 3 → F} (hfN : ∀ N, ContDiff ℝ ∞ (fN N))
    (hgN : ∀ N, ContDiff ℝ ∞ (gN N)) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h1 : DirConv fN f) (h2 : DirConv gN g) :
    DirConv (fun N X => fN N X - gN N X) (fun X => f X - g X) := by
  have e : ∀ (a b : Vel 3 → F), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ∀ k (v : Fin k → Vel 3) X,
      iteratedFDeriv ℝ k (fun X => a X - b X) X v =
        iteratedFDeriv ℝ k a X v - iteratedFDeriv ℝ k b X v := fun a b ha hb k v X => by
    rw [show (fun X => a X - b X) = a - b from rfl, iteratedFDeriv_sub_apply
      (ha.contDiffAt.of_le (by exact_mod_cast le_top))
      (hb.contDiffAt.of_le (by exact_mod_cast le_top))]
    rfl
  intro k v X
  simp_rw [e _ _ (hfN _) (hgN _), e _ _ hf hg]
  exact (h1 k v X).sub (h2 k v X)

/-- Assume `∀ N, ContDiff ℝ ∞ (fN N)`, `f` is smooth, and `fN` converges pointwise to `f` together
with all iterated directional derivatives. Then the map `fun N => lapIter k (fN N)` converges
pointwise to the iterated Laplacian of `f` at order `k` together with all iterated directional
derivatives. -/
theorem DirConv.lap_iter {fN : ℕ → Vel 3 → F} {f : Vel 3 → F} (hN : ∀ N, ContDiff ℝ ∞ (fN N))
    (hf : ContDiff ℝ ∞ f) (h : DirConv fN f) (k : ℕ) :
    DirConv (fun N => lapIter k (fN N)) (lapIter k f) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro m v X
    simp_rw [Background.LapAux.lapIter_succ,
      iteratedFDeriv_lap_ml (Background.LapAux.contDiff_lapIter (hN _) k),
      iteratedFDeriv_lap_ml (Background.LapAux.contDiff_lapIter hf k)]
    exact tendsto_finsetSum _ fun i _ => ih _ _ X

/-! ### The integrands of `Xⁿ_η` -/

/-- `Σᵢ cᵢ(W)` coordinates converge. -/
theorem DirConv.wc {WN : ℕ → MacroField} {W : MacroField} (hN : ∀ N, ContDiff ℝ ∞ (WN N))
    (hW : ContDiff ℝ ∞ W) (h : DirConv WN W) (i : Fin 5) :
    DirConv (fun N => Background.FMAux.wc (WN N) i) (Background.FMAux.wc W i) :=
  h.clm hN hW (Background.FMAux.fmL i)

/-- Assume `∀ N, ContDiff ℝ ∞ (WN N)`, `W` is smooth, and `WN` converges pointwise to `W` together
with all iterated directional derivatives. Then the map `fun N => macroPair id id (WN N) (WN N) X`
converges to `macroPair id id W W X` at infinity. -/
theorem tendsto_macroPair_ml {WN : ℕ → MacroField} {W : MacroField}
    (hN : ∀ N, ContDiff ℝ ∞ (WN N)) (hW : ContDiff ℝ ∞ W) (h : DirConv WN W) (X : Vel 3) :
    Tendsto (fun N => macroPair id id (WN N) (WN N) X) atTop (𝓝 (macroPair id id W W X)) := by
  simp_rw [Background.FMAux.macroPair_eq]
  refine ((tendsto_finsetSum _ fun i _ => ?_).const_mul _)
  exact ((h.wc hN hW i).tendsto X).pow 2

/-- Assume `∀ N, ContDiff ℝ ∞ (WN N)`, `W` is smooth, and `WN` converges pointwise to `W` together
with all iterated directional derivatives. Then the map `fun N => topPair n (WN N) (WN N) X`
converges to `topPair n W W X` at infinity. -/
theorem tendsto_topPair_ml {WN : ℕ → MacroField} {W : MacroField}
    (hN : ∀ N, ContDiff ℝ ∞ (WN N)) (hW : ContDiff ℝ ∞ W) (h : DirConv WN W) (n : ℕ)
    (X : Vel 3) :
    Tendsto (fun N => topPair n (WN N) (WN N) X) atTop (𝓝 (topPair n W W X)) := by
  have hcN : ∀ k i N, ContDiff ℝ ∞ (lapIter k (Background.FMAux.wc (WN N) i)) := fun k i N =>
    Background.LapAux.contDiff_lapIter (Background.FMAux.contDiff_wc (hN N) i) k
  have hc : ∀ k i, ContDiff ℝ ∞ (lapIter k (Background.FMAux.wc W i)) := fun k i =>
    Background.LapAux.contDiff_lapIter (Background.FMAux.contDiff_wc hW i) k
  have hL : ∀ k i, DirConv (fun N => lapIter k (Background.FMAux.wc (WN N) i))
      (lapIter k (Background.FMAux.wc W i)) := fun k i =>
    (h.wc hN hW i).lap_iter (fun N => Background.FMAux.contDiff_wc (hN N) i)
      (Background.FMAux.contDiff_wc hW i) k
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp_rw [Background.FMAux.topPair_eq (hN _), Background.FMAux.topPair_eq hW]
    exact ((tendsto_finsetSum _ fun i _ => ((hL k i).tendsto X).pow 2).const_mul _)
  · simp_rw [Background.CrossAux.topPair_odd_eq (hN _), Background.CrossAux.topPair_odd_eq hW]
    refine ((tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun i _ => ?_).const_mul _)
    exact (((hL k i).fderiv_apply (hcN k i) (hc k i) (EuclideanSpace.single c 1)).tendsto X).pow 2

/-- The integrand of `Xⁿ_η`. -/
def xIntegrand (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) (W : MacroField) (X : Vel 3) : ℝ :=
  bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n W W X + ϖ * macroPair id id W W X)

/-- The integrand is nonnegative for smooth fields. -/
theorem xIntegrand_nonneg_ml (Wt : SpatialWeight) (n : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {W : MacroField} (hW : ContDiff ℝ ∞ W) (X : Vel 3) : 0 ≤ xIntegrand Wt n η ϖ W X := by
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := Background.SpAux.phi_bounds Wt
  have hJ := bracket_pos X
  have hφ0 : 0 ≤ Wt.φ X := le_trans (mul_nonneg hcφ.le hJ.le) (hφ X).1
  have hT : 0 ≤ topPair n W W X := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [Background.FMAux.topPair_eq hW]; positivity
    · rw [Background.CrossAux.topPair_odd_eq hW]; positivity
  have hM : 0 ≤ macroPair id id W W X := by rw [Background.FMAux.macroPair_eq]; positivity
  unfold xIntegrand
  have := Real.rpow_nonneg hJ.le η
  positivity

/-- Integrability of the integrand of macro-regular fields, at every order. -/
theorem integrand_facts_ml (Wt : SpatialWeight) (n : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {W : MacroField} (hW : IsMacroRegular η W) : Integrable (xIntegrand Wt n η ϖ W) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact (Background.FMAux.integrand_facts Wt k η ϖ hϖ hW).2
  · exact (Background.CrossAux.integrand_facts_odd Wt k η ϖ hϖ hW).2

/-- `‖W‖²_{Xⁿ_η} = ∫` integrand (smooth `W`, `ϖ ≥ 0`). -/
theorem XnNorm_sq_ml (Wt : SpatialWeight) (n : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    XnNorm Wt n η ϖ W ^ 2 = ∫ X, xIntegrand Wt n η ϖ W X := by
  show √(XnInner Wt n η ϖ W W) ^ 2 = _
  rw [Real.sq_sqrt]
  · rfl
  · exact integral_nonneg (xIntegrand_nonneg_ml Wt n η hϖ hW)

/-! ### Fatou -/

/-- **Fatou for `Xⁿ_η`**: if macro-regular `fₙ → f` with all derivatives pointwise (`f` smooth)
and `‖fₙ‖_{Xⁿ_η} ≤ c`, then the integrand of `f` is integrable and `‖f‖_{Xⁿ_η} ≤ c`. -/
theorem XnNorm_le_of_dirConv (Wt : SpatialWeight) (n : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {WN : ℕ → MacroField} {W : MacroField} (hN : ∀ N, IsMacroRegular η (WN N))
    (hW : ContDiff ℝ ∞ W) (h : DirConv WN W) {c : ℝ}
    (hb : ∀ N, XnNorm Wt n η ϖ (WN N) ≤ c) :
    Integrable (xIntegrand Wt n η ϖ W) ∧ XnNorm Wt n η ϖ W ≤ c := by
  have hc0 : 0 ≤ c := (Real.sqrt_nonneg _).trans (hb 0)
  have hNs : ∀ N, ContDiff ℝ ∞ (WN N) := fun N => (hN N).1
  have hlim : ∀ X, Tendsto (fun N => xIntegrand Wt n η ϖ (WN N) X) atTop
      (𝓝 (xIntegrand Wt n η ϖ W X)) := fun X =>
    tendsto_const_nhds.mul (((tendsto_topPair_ml hNs hW h n X).const_mul _).add
      ((tendsto_macroPair_ml hNs hW h X).const_mul _))
  have hInt : ∀ N, Integrable (xIntegrand Wt n η ϖ (WN N)) := fun N =>
    integrand_facts_ml Wt n η hϖ (hN N)
  have hlN : ∀ N, ∫⁻ X, ENNReal.ofReal (xIntegrand Wt n η ϖ (WN N) X) ≤
      ENNReal.ofReal (c ^ 2) := by
    intro N
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt N)
      (Eventually.of_forall (xIntegrand_nonneg_ml Wt n η hϖ (hNs N))),
      ← XnNorm_sq_ml Wt n η hϖ (hNs N)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb N) 2)
  have hF : ∫⁻ X, ENNReal.ofReal (xIntegrand Wt n η ϖ W X) ≤ ENNReal.ofReal (c ^ 2) := by
    calc ∫⁻ X, ENNReal.ofReal (xIntegrand Wt n η ϖ W X)
        = ∫⁻ X, liminf (fun N => ENNReal.ofReal (xIntegrand Wt n η ϖ (WN N) X)) atTop := by
          refine lintegral_congr fun X => ?_
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hlim X)).liminf_eq.symm
      _ ≤ liminf (fun N => ∫⁻ X, ENNReal.ofReal (xIntegrand Wt n η ϖ (WN N) X)) atTop :=
          lintegral_liminf_le' fun N => (hInt N).aemeasurable.ennreal_ofReal
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hlN)
  have hm : AEStronglyMeasurable (xIntegrand Wt n η ϖ W) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hInt N).aestronglyMeasurable)
      (Eventually.of_forall hlim)
  have h0 := xIntegrand_nonneg_ml Wt n η hϖ hW
  have hI : Integrable (xIntegrand Wt n η ϖ W) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
    exact hF.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  have hsq : XnNorm Wt n η ϖ W ^ 2 ≤ c ^ 2 := by
    rw [XnNorm_sq_ml Wt n η hϖ hW, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall h0) hm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hF
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hc0 two_ne_zero).1 hsq

/-- **Regularity of limits**: if macro-regular `fₙ → f` with all derivatives pointwise (`f`
smooth) and `‖fₙ‖_{X^{2K}_η} ≤ c_K` (weights `ϖ_K > 0`) for every `K`, then `f` is
macro-regular. -/
theorem isMacroRegular_of_dirConv (Wt : SpatialWeight) (η : ℝ) (ϖ : ℕ → ℝ)
    (hϖ : ∀ K, 0 < ϖ K) {WN : ℕ → MacroField} {W : MacroField}
    (hN : ∀ N, IsMacroRegular η (WN N)) (hW : ContDiff ℝ ∞ W) (h : DirConv WN W)
    (hb : ∀ K, ∃ c, ∀ N, XnNorm Wt (2 * K) η (ϖ K) (WN N) ≤ c) : IsMacroRegular η W := by
  refine ⟨hW, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := lintegral_bracket_iteratedFDeriv_le_mp Wt n η (ϖ n) (hϖ n)
  obtain ⟨c, hc⟩ := hb n
  have hNs : ∀ N, ContDiff ℝ ∞ (WN N) := fun N => (hN N).1
  have hD := tendsto_iteratedFDeriv_of_dirConv h n
  have hlN : ∀ N, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n (WN N) X‖ ^ 2) ≤ ENNReal.ofReal (C * c ^ 2) := by
    intro N
    refine (hC (WN N) (hN N) n (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hc N) 2) hC0
  have hmeas : ∀ N, Measurable fun X => ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n (WN N) X‖ ^ 2) := fun N =>
    (((contDiff_bracket_rpow _).continuous.mul
      (((hNs N).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2)).measurable)
      |>.ennreal_ofReal
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * n) * ‖iteratedFDeriv ℝ n W X‖ ^ 2)
      = ∫⁻ X, liminf (fun N => ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
          ‖iteratedFDeriv ℝ n (WN N) X‖ ^ 2)) atTop := by
        refine lintegral_congr fun X => ?_
        refine (((ENNReal.continuous_ofReal.tendsto _).comp ?_)).liminf_eq.symm
        exact tendsto_const_nhds.mul (((hD X).norm).pow 2)
    _ ≤ liminf (fun N => ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
          ‖iteratedFDeriv ℝ n (WN N) X‖ ^ 2)) atTop :=
        lintegral_liminf_le' fun N => (hmeas N).aemeasurable
    _ ≤ ENNReal.ofReal (C * c ^ 2) := liminf_le_of_frequently_le' (Frequently.of_forall hlN)
    _ < ⊤ := ENNReal.ofReal_lt_top

end KineticTheory.Implosion
