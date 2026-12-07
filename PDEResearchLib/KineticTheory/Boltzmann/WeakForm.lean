import PDEResearchLib.KineticTheory.Boltzmann.Cutoff.Basic
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.Cancellation
import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.FirstOrderTerms

/-!
# The weak form of the Boltzmann operator in cancellation form

For kernels without angular cutoff the naive weak form
`∫∫∫ B(v − v⋆, σ) f(v⋆) g(v) (φ(v′) − φ(v))` (`Cutoff.weakCollision`) does not converge absolutely:
`φ(v′) − φ(v) = O(θ)` while `∫ b θ dσ = ∞` for inverse-power kernels of order `s ≥ 1/2`. The papers
define `Q` formally and justify it "as a limit process of cutoff cross-sections" (AMUXY 2010 ARMA,
after (2.1.3); AMUXY 2008 JFA p. 2031; ADVW 2000 p. 336). Following decision D2 of
`Design-Note/BOLTZMANN-PROGRAMME-2026-11-29.md`, the operator is defined in **cancellation form**,

  `⟨Q(f, g), φ⟩ = ∫∫ f(v⋆) g(v) [∫_σ B (φ(v′) − φ(v) − Dφ(v)(v′ − v) 1_{|v′−v| ≤ 1}) dσ
      + Dφ(v)(M(v − v⋆))] dv⋆ dv`,

`M(z) = −½ (∫_σ B(z, σ) 1_{|v′−v| ≤ 1} (1 − ⟪ẑ, σ⟫) dσ) z`. By azimuthal symmetry around `z`,
`∫ B 1_{|v′−v| ≤ 1} (v′ − v) dσ = M(z)` whenever the left side converges; `M` keeps only the
component along `z`, which is `O(θ²)`, and the remainder is `O(θ²)` by Taylor's formula. All
pieces converge absolutely under finite momentum transfer (ADVW (10)) for `φ ∈ W^{2,∞}`.

## Main definitions

* `HasFiniteMomentumTransfer K`: ADVW (10), `∫ b(⟪e, σ⟫)(1 − ⟪e, σ⟫) dσ < ∞`, `b` measurable;
* `CollisionKernel.angularTruncation K ε`: `b 1_{θ > ε}`, built from `angularTruncation` of the
  cancellation lemma (`CollisionKernel.angularTruncation_B`);
* `momentumTransfer K z` (`M(z)`), `angularRemainder K φ v v⋆ σ`, `remainderWeight K z`
  (`w(z) = ∫ B(z, σ) min(|v′ − v|², 1) dσ`);
* `weakCollision K f g φ`: the weak form in cancellation form, for `φ : ℝᵈ → E`.

## Main statements

* Absolute convergence (the definition is junk-free): `integrable_angularRemainder`,
  `integrable_momentumTransfer_integrand`, `integrable_remainderWeight_integrand` (all in the
  namespace `HasFiniteMomentumTransfer`), with the bounds `norm_integral_angularRemainder_le`
  (`≤ max(L, 2|φ|_∞) w(z)`) and `norm_momentumTransfer_le` (`|M(z)| ≤ |z|⁻¹ w(z)`).
* (b) **Cutoff consistency**: `weakCollision_eq_cutoff_weakCollision`, under Grad's cutoff, for
  every continuous `φ` and every `f, g`; the pointwise identity behind it is
  `integral_B_smul_sub_eq` (azimuthal symmetry: `integral_indicator_B_smul_postVel_sub_eq`). The
  link with the strong form `Q⁺ − g L f` is `Cutoff.weakCollision_eq_integral_collision`
  (`Boltzmann/Cutoff/StrongForm`).
* (a) **Truncation theorem**: `tendsto_weakCollision_angularTruncation`,
  `Cutoff.weakCollision (K.angularTruncation ε) f g φ → weakCollision K f g φ` as `ε → 0⁺`;
  `tendsto_weakCollision_angularTruncation_of_integrable_kin_mul`: the same with the
  kernel-independent moment `Φ(|z|)(|z| + |z|²)`.

## Hypotheses compared with the sources

* Kernel: `HasFiniteMomentumTransfer` (ADVW (10); includes measurability of `b`) and, for the
  truncation theorem, measurability of `Φ`. No forward support (`b = 0` for `θ > π/2`) and no
  two-sided bound are used, so every result applies to ADVW's and AMUXY's kernels.
* Test functions: `φ` differentiable, `φ`, `Dφ` bounded, `Dφ` Lipschitz, i.e. `φ ∈ W^{2,∞}(ℝᵈ)`
  exactly (AMUXY 2008 JFA p. 2031), valued in a real Banach space `E` (decision 4; completeness is
  needed for the Bochner integrals to be meaningful).
* Moments (truncation theorem): integrability of `f(v⋆) g(v) (1 + |v − v⋆|⁻¹) w(v − v⋆)` with the
  kernel's own weight `w`. This is the weight the proof uses (the bound on `|∫ R| + |M|`). For the
  kernels of AMUXY 2010 (`Φ = ⟨z⟩^γ`, `sin^{d−2}θ b(cos θ) ≲ θ^{−1−2s}`), splitting the
  `θ`-integral at `θ = 2/|z|` gives `w(z) ≲ ⟨z⟩^γ min(|z|², |z|^{2s})`, so
  `(1 + |z|⁻¹) w(z) ≲ ⟨z⟩^{γ+2s}` and the hypothesis follows from `f, g ∈ L¹_{(γ+2s)⁺}`
  (`⟨v − v⋆⟩ ≤ √2 ⟨v⟩⟨v⋆⟩`): the **same moment order** as AMUXY 2010 Thm 2.1 for `f`
  (`L¹_{(γ+2s)⁺}`), and for `g` the same weight in `L¹` (Thm 2.1 is an operator bound with `g` in
  the weighted Sobolev space `H^{m+2s}_{(γ+2s)⁺}`; the pairing with `W^{2,∞}` test functions
  needs `g ∈ L¹_{(γ+2s)⁺}`). Being a joint condition on `f ⊗ g`, it is weaker than the product of
  the two one-variable conditions. The estimate of `w` for that kernel class (under the weaker
  angular tail bound) is `NonCutoff.HasAngularTailBound.remainderWeight_le`, and the truncation
  theorem with the moment `Φ(|z|)(|z| + |z|^{2s})` is
  `NonCutoff.HasAngularTailBound.tendsto_weakCollision_angularTruncation`
  (`NonCutoff/AngularMoments`). Using only ADVW (10), `w(z) ≤ ½ c_b Φ(|z|)|z|²`, which
  gives the corollary with weight `Φ(|z|)(|z| + |z|²)` (stronger than AMUXY when `γ + 2s < 2`).

## Implementation notes

For each `σ` the truncated integrands are eventually equal to the untruncated ones as `ε → 0⁺`:
for `σ ≠ ẑ` because `θ > 0`, and at `σ = ẑ` both vanish (`v′ = v`, `1 − cos θ = 0`). No null set
argument is needed and the results hold in every dimension `d`. The truncated kernels satisfy
Grad's cutoff (`isGradCutoff_angularTruncation`), so their naive weak forms are their cancellation
forms by (b), and the limit is dominated convergence on `S^{d−1}` and then on `ℝᵈ × ℝᵈ`.
-/

open MeasureTheory Real Set Filter Topology Metric Function
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-! ### Kernel classes and the angular truncation -/

/-- **Finite cross-section for momentum transfer** (ADVW (10)): the angular part is measurable and
`∫_{S^{d−1}} b(⟪e, σ⟫)(1 − ⟪e, σ⟫) dσ < ∞` for unit `e`, i.e.
`∫_0^π b(cos θ)(1 − cos θ) sin^{d−2}θ dθ < ∞`. -/
structure HasFiniteMomentumTransfer (K : CollisionKernel d) : Prop where
  /-- `K.ang` is measurable. -/
  measurable_ang : Measurable K.ang
  /-- For every `e : Vel d`, if the norm of `e` equals one, then `(fun σ : sphere (0 : Vel d) 1 =>
  K.ang ⟪e, σ⟫ * (1 - ⟪e, σ⟫))` is integrable with respect to `sphereMeasure d`. -/
  integrable : ∀ e : Vel d, ‖e‖ = 1 →
    Integrable (fun σ : sphere (0 : Vel d) 1 => K.ang ⟪e, σ⟫ * (1 - ⟪e, σ⟫)) (sphereMeasure d)

/-- The **angular truncation** `B_ε = B 1_{θ > ε}` of a collision kernel (AMUXY 2008 JFA §4,
`b_δ = χ(|θ| > δ) b`): the angular part `b` is replaced by
`angularTruncation (fun _ t => b t) ε 0`, i.e. `b(t) 1_{arccos t > ε}`. -/
def CollisionKernel.angularTruncation (K : CollisionKernel d) (ε : ℝ) : CollisionKernel d where
  kin := K.kin
  ang := Boltzmann.angularTruncation (fun _ t => K.ang t) ε 0
  kin_nonneg := K.kin_nonneg
  ang_nonneg t := by
    unfold Boltzmann.angularTruncation
    split_ifs
    exacts [K.ang_nonneg t, le_rfl]

/-- The truncated collision kernel is the angular truncation (`angularTruncation`, used in the
cancellation lemma) of the kernel `B(r, t) = Φ(r) b(t)`. -/
theorem CollisionKernel.angularTruncation_B (K : CollisionKernel d) (ε : ℝ) (z σ : Vel d) :
    (K.angularTruncation ε).B z σ =
      Boltzmann.angularTruncation (fun r t => K.kin r * K.ang t) ε ‖z‖ (⟪z, σ⟫ / ‖z‖) := by
  simp only [CollisionKernel.B, CollisionKernel.angularTruncation, Boltzmann.angularTruncation]
  split_ifs <;> simp

/-- If `K.ang` is measurable, then `fun σ : sphere (0 : Vel d) 1 => K.B z σ` is measurable. -/
theorem measurable_B_sphere (K : CollisionKernel d) (hb : Measurable K.ang) (z : Vel d) :
    Measurable fun σ : sphere (0 : Vel d) 1 => K.B z σ :=
  measurable_const.mul
    (hb.comp ((continuous_const.inner continuous_subtype_val).measurable.div_const _))

/-! ### Definitions -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **localized momentum transfer**
`M(z) = −½ (∫_{S^{d−1}} B(z, σ) 1_{|z⁻| ≤ 1} (1 − ⟪ẑ, σ⟫) dσ) z`, `|z⁻| = |v′ − v|` for
`z = v − v⋆`. By azimuthal symmetry it is `∫ B 1_{|v′−v| ≤ 1} (v′ − v) dσ` whenever this vector
integral converges absolutely (`integral_indicator_B_smul_postVel_sub_eq`), which for non-cutoff
kernels of order `s ≥ 1/2` it does not; only the scalar component along `z` is integrated. -/
def momentumTransfer (K : CollisionKernel d) (z : Vel d) : Vel d :=
  (-(1 / 2 : ℝ) * ∫ σ : sphere (0 : Vel d) 1,
    (if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0)
      ∂(sphereMeasure d)) • z

/-- The **angular remainder** `B(v − v⋆, σ)(φ(v′) − φ(v) − Dφ(v)(v′ − v) 1_{|v′−v| ≤ 1})`, of
second order in `|v′ − v|`. -/
def angularRemainder (K : CollisionKernel d) (φ : Vel d → E) (v vs : Vel d)
    (σ : sphere (0 : Vel d) 1) : E :=
  K.B (v - vs) σ • (φ (postVel v vs σ) - φ v -
    if ‖postVel v vs σ - v‖ ≤ 1 then fderiv ℝ φ v (postVel v vs σ - v) else 0)

/-- The weight `w(z) = ∫ B(z, σ) min(|v′ − v|², 1) dσ` controlling the angular remainder and the
localized momentum transfer (`|v′ − v| = |z⁻|`, `z = v − v⋆`). Under finite momentum transfer
`w(z) ≤ ½ c_b Φ(|z|) |z|²` (`HasFiniteMomentumTransfer.remainderWeight_le`); under the angular
tail bound of order `s`, `w(z) ≲ Φ(|z|) min(|z|², |z|^{2s})`
(`NonCutoff.HasAngularTailBound.remainderWeight_le`). -/
def remainderWeight (K : CollisionKernel d) (z : Vel d) : ℝ :=
  ∫ σ : sphere (0 : Vel d) 1, K.B z σ * min (‖postVelStar z 0 σ‖ ^ 2) 1 ∂(sphereMeasure d)

/-- The **weak form of the Boltzmann operator** in cancellation form (decision D2): for a test
function `φ : ℝᵈ → E` with bounded first and second derivatives,
`⟨Q(f, g), φ⟩ = ∫∫ f(v⋆) g(v) [∫_σ B (φ(v′) − φ(v) − Dφ(v)(v′ − v) 1_{|v′−v| ≤ 1}) dσ
  + Dφ(v)(M(v − v⋆))] dv⋆ dv`.
The inner integrals converge absolutely under finite momentum transfer
(`integrable_angularRemainder`, `integrable_momentumTransfer_integrand`); the whole is the limit of
the naive weak forms of the angular truncations (`tendsto_weakCollision_angularTruncation`) and
equals the naive weak form under Grad's cutoff (`weakCollision_eq_cutoff_weakCollision`). -/
def weakCollision (K : CollisionKernel d) (f g : Vel d → ℝ) (φ : Vel d → E) : E :=
  ∫ v, ∫ vs, (f vs * g v) • ((∫ σ, angularRemainder K φ v vs σ ∂(sphereMeasure d)) +
    fderiv ℝ φ v (momentumTransfer K (v - vs)))

/-! ### Absolute convergence under finite momentum transfer -/

namespace HasFiniteMomentumTransfer

variable {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
include hK

/-- `(fun σ : sphere (0 : Vel d) 1 => K.ang (⟪z, σ⟫ / ‖z‖) * (1 - ⟪z, σ⟫ / ‖z‖))` is integrable
with respect to `sphereMeasure d`. -/
theorem integrable_ang_mul (z : Vel d) :
    Integrable (fun σ : sphere (0 : Vel d) 1 =>
      K.ang (⟪z, σ⟫ / ‖z‖) * (1 - ⟪z, σ⟫ / ‖z‖)) (sphereMeasure d) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [inner_zero_left, zero_div, sub_zero, mul_one]
    exact integrable_const _
  · simp only [inner_div_norm_eq_inner_inv_smul z]
    exact hK.integrable _ (norm_smul_inv_norm (𝕜 := ℝ) hz)

/-- `σ ↦ B(z, σ) G(σ)` is integrable when `|G| ≤ C (1 − cos θ)`. -/
theorem integrable_B_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (z : Vel d)
    {G : sphere (0 : Vel d) 1 → F} (hG : AEStronglyMeasurable G (sphereMeasure d)) (C : ℝ)
    (hle : ∀ σ : sphere (0 : Vel d) 1, ‖G σ‖ ≤ C * (1 - ⟪z, σ⟫ / ‖z‖)) :
    Integrable (fun σ : sphere (0 : Vel d) 1 => K.B z σ • G σ) (sphereMeasure d) := by
  refine Integrable.mono' ((hK.integrable_ang_mul z).const_mul (K.kin ‖z‖ * C))
    ((measurable_B_sphere K hK.measurable_ang z).aestronglyMeasurable.smul hG)
    (ae_of_all _ fun σ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (K.B_nonneg _ _)]
  calc K.B z σ * ‖G σ‖ ≤ K.B z σ * (C * (1 - ⟪z, σ⟫ / ‖z‖)) :=
        mul_le_mul_of_nonneg_left (hle σ) (K.B_nonneg _ _)
    _ = K.kin ‖z‖ * C * (K.ang (⟪z, σ⟫ / ‖z‖) * (1 - ⟪z, σ⟫ / ‖z‖)) := by
        simp only [CollisionKernel.B]; ring

/-- The integrand of the localized momentum transfer is integrable. -/
theorem integrable_momentumTransfer_integrand (z : Vel d) :
    Integrable (fun σ : sphere (0 : Vel d) 1 =>
      if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0)
      (sphereMeasure d) := by
  have h := hK.integrable_B_smul z (G := fun σ : sphere (0 : Vel d) 1 =>
    if ‖postVelStar z 0 σ‖ ≤ 1 then 1 - ⟪z, σ⟫ / ‖z‖ else 0)
    (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const).aestronglyMeasurable 1 (fun σ => by
        have h0 := one_sub_inner_div_norm_nonneg z (norm_eq_of_mem_sphere σ)
        split_ifs <;> simp [abs_of_nonneg h0, h0])
  refine h.congr (ae_of_all _ fun σ => ?_)
  simp only [smul_eq_mul]
  split_ifs <;> simp

/-- The integrand of `remainderWeight` is integrable. -/
theorem integrable_remainderWeight_integrand (z : Vel d) :
    Integrable (fun σ : sphere (0 : Vel d) 1 => K.B z σ * min (‖postVelStar z 0 σ‖ ^ 2) 1)
      (sphereMeasure d) :=
  hK.integrable_B_smul z (G := fun σ : sphere (0 : Vel d) 1 => min (‖postVelStar z 0 σ‖ ^ 2) 1)
    (by fun_prop) (‖z‖ ^ 2 / 2) fun σ => by
      rw [Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]
      refine (min_le_left _ _).trans_eq ?_
      rw [norm_postVelStar_zero_sq_eq z (norm_eq_of_mem_sphere σ)]
      ring

end HasFiniteMomentumTransfer

/-- `remainderWeight K z` is nonnegative. -/
theorem remainderWeight_nonneg (K : CollisionKernel d) (z : Vel d) : 0 ≤ remainderWeight K z :=
  integral_nonneg fun _ => mul_nonneg (K.B_nonneg _ _) (le_min (by positivity) zero_le_one)

/-! ### The second-order Taylor bound -/

/-- **Taylor bound** for `φ` bounded with Lipschitz derivative (`φ ∈ W^{2,∞}`):
`|φ(y) − φ(x) − Dφ(x)(y − x) 1_{|y−x| ≤ 1}| ≤ max(L, 2C₀) min(|y − x|², 1)`. -/
theorem norm_sub_sub_ite_fderiv_le {φ : Vel d → E} (hφ : Differentiable ℝ φ) {C₀ : ℝ}
    (hC₀ : ∀ v, ‖φ v‖ ≤ C₀) {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ φ)) (x y : Vel d) :
    ‖φ y - φ x - (if ‖y - x‖ ≤ 1 then fderiv ℝ φ x (y - x) else 0)‖ ≤
      max (L : ℝ) (2 * C₀) * min (‖y - x‖ ^ 2) 1 := by
  split_ifs with h
  · have hmin : min (‖y - x‖ ^ 2) 1 = ‖y - x‖ * ‖y - x‖ := by
      rw [min_eq_left (pow_le_one₀ (norm_nonneg _) h), sq]
    have hψ : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt (fun z => φ z - fderiv ℝ φ x z)
        (fderiv ℝ φ z - fderiv ℝ φ x) (segment ℝ x y) z :=
      fun z _ => ((hφ z).hasFDerivAt.sub (fderiv ℝ φ x).hasFDerivAt).hasFDerivWithinAt
    have hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ L * ‖y - x‖ := by
      intro z hz
      calc ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ L * ‖z - x‖ := by
            simpa [dist_eq_norm] using hL.dist_le_mul z x
        _ ≤ L * ‖y - x‖ := mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) L.2
    have key := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hψ hb
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    rw [hmin]
    calc ‖φ y - φ x - fderiv ℝ φ x (y - x)‖ = ‖φ y - fderiv ℝ φ x y - (φ x - fderiv ℝ φ x x)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ L * ‖y - x‖ * ‖y - x‖ := key
      _ ≤ max (L : ℝ) (2 * C₀) * (‖y - x‖ * ‖y - x‖) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hmin : min (‖y - x‖ ^ 2) 1 = 1 := min_eq_right (one_le_pow₀ (not_le.1 h).le)
    rw [hmin, mul_one, sub_zero]
    calc ‖φ y - φ x‖ ≤ ‖φ y‖ + ‖φ x‖ := norm_sub_le _ _
      _ ≤ 2 * C₀ := by linarith [hC₀ x, hC₀ y]
      _ ≤ _ := le_max_right _ _

/-! ### Azimuthal symmetry: the momentum transfer as a vector integral -/

/-- **Azimuthal symmetry**: for a condition `p` on `|v′ − v| = |z⁻|` such that
`σ ↦ B(z, σ) 1_{p(|z⁻|)}` is integrable,
`∫ B(z, σ) 1_{p(|v′−v|)} (v′ − v) dσ = −½ (∫ B(z, σ) 1_{p(|v′−v|)} (1 − ⟪ẑ, σ⟫) dσ) z`,
with `v′ − v = −z⁻` (the case `ψ = 1_p` of `integral_mul_smul_postVelStar_zero_eq`). -/
theorem integral_ite_B_smul_neg_postVelStar_eq (K : CollisionKernel d) (z : Vel d)
    (p : ℝ → Prop) [DecidablePred p] (hint : Integrable (fun σ : sphere (0 : Vel d) 1 =>
      if p ‖postVelStar z 0 σ‖ then K.B z σ else 0) (sphereMeasure d)) :
    ∫ σ : sphere (0 : Vel d) 1, (if p ‖postVelStar z 0 σ‖ then K.B z σ else 0) •
      (-postVelStar z 0 σ) ∂(sphereMeasure d) =
      (-(1 / 2 : ℝ) * ∫ σ : sphere (0 : Vel d) 1,
        (if p ‖postVelStar z 0 σ‖ then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0)
          ∂(sphereMeasure d)) • z := by
  set ψ : ℝ → ℝ := fun x => if p x then 1 else 0
  have hB : ∀ σ : sphere (0 : Vel d) 1, (if p ‖postVelStar z 0 σ‖ then K.B z σ else 0) =
      K.kin ‖z‖ * K.ang (⟪z, σ⟫ / ‖z‖) * ψ ‖postVelStar z 0 σ‖ := fun σ => by
    simp only [ψ, CollisionKernel.B]
    split_ifs <;> ring
  have hint' : Integrable (fun σ : sphere (0 : Vel d) 1 =>
      (K.kin ‖z‖ * K.ang (⟪z, σ⟫ / ‖z‖) * ψ ‖postVelStar z 0 σ‖) • postVelStar z 0 σ)
      (sphereMeasure d) :=
    (hint.congr (ae_of_all _ hB)).smul_bdd ‖z‖ (by fun_prop)
      (ae_of_all _ fun σ => norm_postVelStar_zero_le z (norm_eq_of_mem_sphere σ))
  have h := integral_mul_smul_postVelStar_zero_eq z (fun t => K.kin ‖z‖ * K.ang t) ψ hint'
  rw [integral_congr_ae (ae_of_all _ fun σ => by rw [hB σ, smul_neg]), integral_neg, h,
    ← neg_smul, ← integral_const_mul, ← integral_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [ψ, CollisionKernel.B]
  split_ifs <;> ring

/-- **Azimuthal symmetry**: when `σ ↦ B(z, σ) 1_{|z⁻| ≤ 1}` is integrable (e.g. under Grad's
cutoff), `∫ B(z, σ) 1_{|v′−v| ≤ 1} (v′ − v) dσ = M(z)`, with `v′ − v = −z⁻`. -/
theorem integral_indicator_B_smul_postVel_sub_eq (K : CollisionKernel d)
    (z : Vel d) (hint : Integrable (fun σ : sphere (0 : Vel d) 1 =>
      if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ else 0) (sphereMeasure d)) :
    ∫ σ : sphere (0 : Vel d) 1, (if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ else 0) •
      (-postVelStar z 0 σ) ∂(sphereMeasure d) = momentumTransfer K z :=
  integral_ite_B_smul_neg_postVelStar_eq K z (· ≤ 1) hint

/-! ### Cutoff consistency -/

/-- The **cancellation identity** at fixed `v, v⋆`: when `σ ↦ B(v − v⋆, σ)` is integrable, for any
continuous `φ` and any linear map `L`,
`∫ B (φ(v′) − φ(v)) dσ = ∫ B (φ(v′) − φ(v) − L(v′ − v) 1_{|v′−v| ≤ 1}) dσ + L(M(v − v⋆))`. -/
theorem integral_B_smul_sub_eq [CompleteSpace E] (K : CollisionKernel d) {φ : Vel d → E}
    (hφ : Continuous φ) (L : Vel d →L[ℝ] E) (v vs : Vel d)
    (hint : Integrable (fun σ : sphere (0 : Vel d) 1 => K.B (v - vs) σ) (sphereMeasure d)) :
    ∫ σ : sphere (0 : Vel d) 1, K.B (v - vs) σ • (φ (postVel v vs σ) - φ v) ∂(sphereMeasure d) =
      (∫ σ : sphere (0 : Vel d) 1, K.B (v - vs) σ • (φ (postVel v vs σ) - φ v -
        if ‖postVel v vs σ - v‖ ≤ 1 then L (postVel v vs σ - v) else 0) ∂(sphereMeasure d)) +
      L (momentumTransfer K (v - vs)) := by
  set z := v - vs
  have hX : Continuous fun σ : sphere (0 : Vel d) 1 => φ (postVel v vs σ) - φ v := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_univ.image hX).isBounded.exists_norm_le
  have h1 : Integrable (fun σ : sphere (0 : Vel d) 1 =>
      K.B z σ • (φ (postVel v vs σ) - φ v)) (sphereMeasure d) :=
    hint.smul_bdd C hX.aestronglyMeasurable (ae_of_all _ fun σ => hC _ (mem_image_of_mem _ trivial))
  have hS : MeasurableSet {σ : sphere (0 : Vel d) 1 | ‖postVelStar z 0 σ‖ ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  have hind : Integrable (fun σ : sphere (0 : Vel d) 1 =>
      if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ else 0) (sphereMeasure d) :=
    (hint.indicator hS).congr (ae_of_all _ fun σ => by simp [Set.indicator_apply])
  have h2 : Integrable (fun σ : sphere (0 : Vel d) 1 =>
      (if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ else 0) • (-postVelStar z 0 σ))
      (sphereMeasure d) :=
    hind.smul_bdd ‖z‖ (by fun_prop) (ae_of_all _ fun σ => by
      rw [norm_neg]; exact norm_postVelStar_zero_le z (norm_eq_of_mem_sphere σ))
  have hw : ∀ σ : Vel d, postVel v vs σ - v = -postVelStar z 0 σ := fun σ =>
    postVel_sub_self_eq_neg v vs σ
  have hsplit : ∀ σ : sphere (0 : Vel d) 1, K.B z σ • (φ (postVel v vs σ) - φ v -
      if ‖postVel v vs σ - v‖ ≤ 1 then L (postVel v vs σ - v) else 0) =
      K.B z σ • (φ (postVel v vs σ) - φ v) -
        L ((if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ else 0) • (-postVelStar z 0 σ)) := by
    intro σ
    rw [hw, norm_neg, smul_sub]
    split_ifs <;> simp
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_sub h1 (L.integrable_comp h2),
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) L h2,
    integral_indicator_B_smul_postVel_sub_eq K z hind]
  abel

/-- `σ ↦ B(z, σ)` is integrable under Grad's cutoff. -/
theorem Cutoff.IsGradCutoff.integrable_B {K : CollisionKernel d} (hK : Cutoff.IsGradCutoff K)
    (z : Vel d) : Integrable (fun σ : sphere (0 : Vel d) 1 => K.B z σ) (sphereMeasure d) := by
  refine Integrable.const_mul ?_ (K.kin ‖z‖)
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [inner_zero_left, zero_div]
    exact integrable_const _
  · simp only [inner_div_norm_eq_inner_inv_smul z]
    exact hK _ (norm_smul_inv_norm (𝕜 := ℝ) hz)

/-- **Cutoff consistency**: under Grad's angular cutoff the cancellation form of the weak form is
the naive weak form, for every continuous test function and every `f, g` (the inner integrals agree
for every `v, v⋆`). -/
theorem weakCollision_eq_cutoff_weakCollision [CompleteSpace E] {K : CollisionKernel d}
    (hK : Cutoff.IsGradCutoff K) {φ : Vel d → E} (hφ : Continuous φ) (f g : Vel d → ℝ) :
    weakCollision K f g φ = Cutoff.weakCollision K f g φ := by
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs => ?_))
  have h : ∀ σ : sphere (0 : Vel d) 1, (K.B (v - vs) σ * f vs * g v) •
      (φ (postVel v vs σ) - φ v) = (f vs * g v) • (K.B (v - vs) σ • (φ (postVel v vs σ) - φ v)) :=
    fun σ => by rw [smul_smul]; ring_nf
  simp only
  rw [integral_congr_ae (ae_of_all _ h), integral_smul,
    integral_B_smul_sub_eq K hφ (fderiv ℝ φ v) v vs (hK.integrable_B _)]
  rfl

/-! ### The angular truncations -/

namespace CollisionKernel

variable (K : CollisionKernel d)

/-- `(K.angularTruncation ε).ang t` is bounded above by `K.ang t`. -/
theorem angularTruncation_ang_le (ε t : ℝ) : (K.angularTruncation ε).ang t ≤ K.ang t := by
  simp only [angularTruncation, Boltzmann.angularTruncation]
  split_ifs
  exacts [le_rfl, K.ang_nonneg t]

/-- `(K.angularTruncation ε).B z σ` is bounded above by `K.B z σ`. -/
theorem angularTruncation_B_le (ε : ℝ) (z σ : Vel d) : (K.angularTruncation ε).B z σ ≤ K.B z σ :=
  mul_le_mul_of_nonneg_left (K.angularTruncation_ang_le ε _) (K.kin_nonneg _)

/-- If `K.ang` is measurable, then `(K.angularTruncation ε).ang` is measurable. -/
theorem measurable_angularTruncation_ang (hb : Measurable K.ang) (ε : ℝ) :
    Measurable (K.angularTruncation ε).ang :=
  Measurable.ite (measurableSet_lt measurable_const continuous_arccos.measurable) hb
    measurable_const

/-- Away from `θ = 0`, the truncation is eventually exact as `ε → 0⁺`. -/
theorem eventually_angularTruncation_ang_eq {t : ℝ} (ht : t < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (K.angularTruncation ε).ang t = K.ang t := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (arccos_pos.2 ht))] with ε hε
  simp only [angularTruncation, Boltzmann.angularTruncation, if_pos hε]

/-- The angular truncation `b 1_{θ > ε}` of a kernel with finite momentum transfer satisfies Grad's
cutoff for `ε > 0`: `b 1_{θ > ε} ≤ b(cos θ)(1 − cos θ)/(1 − cos ε)`. -/
theorem isGradCutoff_angularTruncation (hK : HasFiniteMomentumTransfer K) {ε : ℝ} (hε : 0 < ε) :
    Cutoff.IsGradCutoff (K.angularTruncation ε) := by
  intro e he
  rcases lt_or_ge ε π with hεπ | hεπ
  · have hc : 0 < 1 - cos ε := by
      linarith [cos_lt_cos_of_nonneg_of_le_pi le_rfl hεπ.le hε, cos_zero]
    refine Integrable.mono' ((hK.integrable e he).const_mul (1 - cos ε)⁻¹)
      ((K.measurable_angularTruncation_ang hK.measurable_ang ε).comp
        (continuous_const.inner continuous_subtype_val).measurable).aestronglyMeasurable
      (ae_of_all _ fun σ => ?_)
    have hσ := norm_eq_of_mem_sphere σ
    have h1 : |⟪e, (σ : Vel d)⟫| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [he, hσ, one_mul])
    simp only [angularTruncation, Boltzmann.angularTruncation]
    split_ifs with h
    · rw [Real.norm_of_nonneg (K.ang_nonneg _)]
      have hlt : ⟪e, (σ : Vel d)⟫ < cos ε := by
        have := cos_lt_cos_of_nonneg_of_le_pi hε.le (arccos_le_pi _) h
        rwa [cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2] at this
      rw [le_inv_mul_iff₀ hc, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (K.ang_nonneg _)
    · simp only [norm_zero]
      exact mul_nonneg (inv_nonneg.2 hc.le)
        (mul_nonneg (K.ang_nonneg _) (by linarith [(abs_le.1 h1).2]))
  · refine (integrable_zero _ _ (sphereMeasure d)).congr (ae_of_all _ fun σ => ?_)
    simp only [angularTruncation, Boltzmann.angularTruncation]
    rw [if_neg (not_lt.2 ((arccos_le_pi _).trans hεπ))]
    rfl

end CollisionKernel

/-- Angular truncation preserves finite momentum transfer. -/
theorem HasFiniteMomentumTransfer.angularTruncation {K : CollisionKernel d}
    (hK : HasFiniteMomentumTransfer K) (ε : ℝ) :
    HasFiniteMomentumTransfer (K.angularTruncation ε) where
  measurable_ang := K.measurable_angularTruncation_ang hK.measurable_ang ε
  integrable e he := (hK.integrable e he).mono'
    (((K.measurable_angularTruncation_ang hK.measurable_ang ε).comp
      (continuous_const.inner continuous_subtype_val).measurable).mul
        (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun σ => by
      have h1 : |⟪e, (σ : Vel d)⟫| ≤ 1 :=
        (abs_real_inner_le_norm _ _).trans (by rw [he, norm_eq_of_mem_sphere σ, one_mul])
      have h0 : 0 ≤ 1 - ⟪e, (σ : Vel d)⟫ := by linarith [(abs_le.1 h1).2]
      rw [Real.norm_of_nonneg (mul_nonneg ((K.angularTruncation ε).ang_nonneg _) h0)]
      exact mul_le_mul_of_nonneg_right (K.angularTruncation_ang_le ε _) h0)

/-! ### Measurability -/

/-- If `K.kin` is measurable and `K.ang` is measurable, then `fun q : (Vel d × Vel d) × sphere (0
: Vel d) 1 => K.B (q.1.1 - q.1.2) q.2` is measurable. -/
private theorem measurable_B_triple (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) :
    Measurable fun q : (Vel d × Vel d) × sphere (0 : Vel d) 1 => K.B (q.1.1 - q.1.2) q.2 :=
  K.measurable_B_comp hk hb ((measurable_fst.comp measurable_fst).sub
    (measurable_snd.comp measurable_fst)) (measurable_subtype_coe.comp measurable_snd)


/-- Assume `K.kin` is measurable, `K.ang` is measurable, `φ` is continuous, and the Fréchet
derivative of `φ` is continuous. Then `fun q : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
angularRemainder K φ q.1.1 q.1.2 q.2` is strongly measurable. -/
theorem stronglyMeasurable_angularRemainder (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) {φ : Vel d → E} (hφ : Continuous φ)
    (hφ' : Continuous (fderiv ℝ φ)) :
    StronglyMeasurable fun q : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      angularRemainder K φ q.1.1 q.1.2 q.2 := by
  unfold angularRemainder
  refine (measurable_B_triple K hk hb).stronglyMeasurable.smul
    (((by fun_prop : Continuous fun q : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      φ (postVel q.1.1 q.1.2 q.2) - φ q.1.1).stronglyMeasurable).sub ?_)
  exact StronglyMeasurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by fun_prop : Continuous fun q : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      fderiv ℝ φ q.1.1 (postVel q.1.1 q.1.2 q.2 - q.1.1)).stronglyMeasurable
    stronglyMeasurable_const

/-- The scalar coefficient of `M(z)`. -/
private theorem measurable_momentumTransfer_coeff (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) :
    Measurable fun z : Vel d => ∫ σ : sphere (0 : Vel d) 1,
      (if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0)
        ∂(sphereMeasure d) := by
  refine (StronglyMeasurable.integral_prod_right' (f := fun q : Vel d × sphere (0 : Vel d) 1 =>
    if ‖postVelStar q.1 0 q.2‖ ≤ 1 then K.B q.1 q.2 * (1 - ⟪q.1, q.2⟫ / ‖q.1‖) else 0)
    ?_).measurable
  exact (Measurable.ite (measurableSet_le (by fun_prop : Continuous fun q : Vel d ×
      sphere (0 : Vel d) 1 => ‖postVelStar q.1 0 q.2‖).measurable measurable_const)
    ((K.measurable_B_comp hk hb measurable_fst
      (measurable_subtype_coe.comp measurable_snd)).mul (measurable_const.sub
      ((by fun_prop : Continuous fun q : Vel d × sphere (0 : Vel d) 1 =>
        ⟪q.1, (q.2 : Vel d)⟫).measurable.div measurable_fst.norm)))
    measurable_const).stronglyMeasurable

/-- If `K.kin` is measurable and `K.ang` is measurable, then `momentumTransfer K` is measurable.
-/
theorem measurable_momentumTransfer (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) : Measurable (momentumTransfer K) :=
  (measurable_const.mul (measurable_momentumTransfer_coeff K hk hb)).smul measurable_id

/-- If `K.kin` is measurable and `K.ang` is measurable, then `remainderWeight K` is measurable. -/
theorem measurable_remainderWeight (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) : Measurable (remainderWeight K) :=
  (StronglyMeasurable.integral_prod_right' (f := fun q : Vel d × sphere (0 : Vel d) 1 =>
    K.B q.1 q.2 * min (‖postVelStar q.1 0 q.2‖ ^ 2) 1)
    (((K.measurable_B_comp hk hb measurable_fst
      (measurable_subtype_coe.comp measurable_snd)).mul
      (by fun_prop : Continuous fun q : Vel d × sphere (0 : Vel d) 1 =>
        min (‖postVelStar q.1 0 q.2‖ ^ 2) 1).measurable).stronglyMeasurable)).measurable

/-! ### Bounds on the angular remainder and the momentum transfer -/

section Bounds

variable {K K' : CollisionKernel d} {φ : Vel d → E} {C₀ C₁ : ℝ} {L : ℝ≥0}

/-- `max (L : ℝ) (2 * C₀)` is nonnegative. -/
private theorem max_nonneg_of_lipschitz : 0 ≤ max (L : ℝ) (2 * C₀) :=
  le_max_of_le_left L.2

/-- Assume `φ` is differentiable, `∀ v, ‖φ v‖ ≤ C₀`, and `fderiv ℝ φ` is Lipschitz with constant
`L`. Then the norm of `angularRemainder K φ v vs σ` is bounded above by `max (L : ℝ) (2 * C₀) *
(K.B (v - vs) σ * min (‖postVelStar (v - vs) 0 σ‖ ^ 2) 1)`. -/
theorem norm_angularRemainder_le (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀)
    (hφ₂ : LipschitzWith L (fderiv ℝ φ)) (v vs : Vel d) (σ : sphere (0 : Vel d) 1) :
    ‖angularRemainder K φ v vs σ‖ ≤
      max (L : ℝ) (2 * C₀) * (K.B (v - vs) σ * min (‖postVelStar (v - vs) 0 σ‖ ^ 2) 1) := by
  unfold angularRemainder
  rw [norm_smul, Real.norm_of_nonneg (K.B_nonneg _ _), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (K.B_nonneg _ _)
  have h := norm_sub_sub_ite_fderiv_le hφ hφ₀ hφ₂ v (postVel v vs σ)
  rwa [postVel_sub_self_eq_neg, norm_neg] at h ⊢

/-- **Absolute convergence of the angular remainder** under finite momentum transfer, for `φ`
bounded with Lipschitz derivative. -/
theorem HasFiniteMomentumTransfer.integrable_angularRemainder (hK : HasFiniteMomentumTransfer K)
    (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (v vs : Vel d) :
    Integrable (fun σ => angularRemainder K φ v vs σ) (sphereMeasure d) := by
  have hc : Continuous φ := hφ.continuous
  refine hK.integrable_B_smul (v - vs) (G := fun σ : sphere (0 : Vel d) 1 =>
    φ (postVel v vs σ) - φ v -
      if ‖postVel v vs σ - v‖ ≤ 1 then fderiv ℝ φ v (postVel v vs σ - v) else 0) ?_
    (max (L : ℝ) (2 * C₀) * (‖v - vs‖ ^ 2 / 2)) fun σ => ?_
  · exact ((by fun_prop : Continuous fun σ : sphere (0 : Vel d) 1 =>
      φ (postVel v vs σ) - φ v).stronglyMeasurable.sub (StronglyMeasurable.ite
        (measurableSet_le (by fun_prop : Continuous fun σ : sphere (0 : Vel d) 1 =>
          ‖postVel v vs σ - v‖).measurable measurable_const)
        (by fun_prop : Continuous fun σ : sphere (0 : Vel d) 1 =>
          fderiv ℝ φ v (postVel v vs σ - v)).stronglyMeasurable
        stronglyMeasurable_const)).aestronglyMeasurable
  · refine (norm_sub_sub_ite_fderiv_le hφ hφ₀ hφ₂ v (postVel v vs σ)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((min_le_left _ _).trans_eq ?_) max_nonneg_of_lipschitz
    rw [postVel_sub_self_eq_neg, norm_neg,
      norm_postVelStar_zero_sq_eq _ (norm_eq_of_mem_sphere σ)]
    ring

/-- Assume `HasFiniteMomentumTransfer K`, `∀ z σ, K'.B z σ ≤ K.B z σ`, `φ` is differentiable, `∀
v, ‖φ v‖ ≤ C₀`, and `fderiv ℝ φ` is Lipschitz with constant `L`. Then the norm of `∫ σ,
angularRemainder K' φ v vs σ ∂(sphereMeasure d)` is bounded above by `max (L : ℝ) (2 * C₀) *
remainderWeight K (v - vs)`. -/
theorem norm_integral_angularRemainder_le (hK : HasFiniteMomentumTransfer K)
    (hle : ∀ z σ, K'.B z σ ≤ K.B z σ) (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀)
    (hφ₂ : LipschitzWith L (fderiv ℝ φ)) (v vs : Vel d) :
    ‖∫ σ, angularRemainder K' φ v vs σ ∂(sphereMeasure d)‖ ≤
      max (L : ℝ) (2 * C₀) * remainderWeight K (v - vs) := by
  rw [remainderWeight, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hK.integrable_remainderWeight_integrand _).const_mul _)
    (ae_of_all _ fun σ => (norm_angularRemainder_le hφ hφ₀ hφ₂ v vs σ).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hle _ _)
        (le_min (by positivity) zero_le_one)) max_nonneg_of_lipschitz))

/-- `if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0` is nonnegative. -/
private theorem momentumTransfer_integrand_nonneg (K : CollisionKernel d) (z : Vel d)
    (σ : sphere (0 : Vel d) 1) :
    0 ≤ if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0 := by
  split_ifs
  exacts [mul_nonneg (K.B_nonneg _ _) (one_sub_inner_div_norm_nonneg z (norm_eq_of_mem_sphere σ)),
    le_rfl]

/-- `|M(z)| ≤ |z|⁻¹ w(z)`: on `{|v′ − v| ≤ 1}`, `(|z|/2)(1 − cos θ) = |v′ − v|²/|z|`. -/
theorem norm_momentumTransfer_le (hK : HasFiniteMomentumTransfer K)
    (hK' : HasFiniteMomentumTransfer K') (hle : ∀ z σ, K'.B z σ ≤ K.B z σ) (z : Vel d) :
    ‖momentumTransfer K' z‖ ≤ ‖z‖⁻¹ * remainderWeight K z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [momentumTransfer]
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : |∫ σ : sphere (0 : Vel d) 1,
      (if ‖postVelStar z 0 σ‖ ≤ 1 then K'.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0) ∂(sphereMeasure d)|
      ≤ ∫ σ : sphere (0 : Vel d) 1,
      (if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0) ∂(sphereMeasure d) := by
    rw [abs_of_nonneg (integral_nonneg (momentumTransfer_integrand_nonneg K' z))]
    refine integral_mono (hK'.integrable_momentumTransfer_integrand z)
      (hK.integrable_momentumTransfer_integrand z) fun σ => ?_
    split_ifs
    exacts [mul_le_mul_of_nonneg_right (hle _ _)
      (one_sub_inner_div_norm_nonneg z (norm_eq_of_mem_sphere σ)), le_rfl]
  have h2 : (1 / 2 * ‖z‖) * ∫ σ : sphere (0 : Vel d) 1,
      (if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0) ∂(sphereMeasure d)
      ≤ ‖z‖⁻¹ * remainderWeight K z := by
    rw [remainderWeight, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((hK.integrable_momentumTransfer_integrand z).const_mul _)
      ((hK.integrable_remainderWeight_integrand z).const_mul _) fun σ => ?_
    have hσ := norm_eq_of_mem_sphere σ
    simp only
    split_ifs with hc
    · rw [min_eq_left ((sq_le_one_iff₀ (norm_nonneg _)).2 hc), norm_postVelStar_zero_sq_eq z hσ]
      apply le_of_eq
      field_simp
    · rw [mul_zero]
      exact mul_nonneg (inv_nonneg.2 hr.le)
        (mul_nonneg (K.B_nonneg _ _) (le_min (by positivity) zero_le_one))
  rw [momentumTransfer, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * |∫ σ : sphere (0 : Vel d) 1,
        (if ‖postVelStar z 0 σ‖ ≤ 1 then K'.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0)
          ∂(sphereMeasure d)| * ‖z‖
      ≤ (1 / 2 * ‖z‖) * ∫ σ : sphere (0 : Vel d) 1,
        (if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0)
          ∂(sphereMeasure d) := by nlinarith
    _ ≤ _ := h2

end Bounds

/-! ### Pointwise convergence of the truncations -/

/-- `σ = ẑ` (`cos θ = 1`) is the only direction not eventually reached by the truncations; there
`v′ = v`. -/
private theorem postVel_eq_self_of_inner_div_norm_eq_one {v vs : Vel d} {σ : Vel d}
    (hσ : ‖σ‖ = 1) (h : ⟪v - vs, σ⟫ / ‖v - vs‖ = 1) : postVel v vs σ = v := by
  have h0 : ‖postVelStar (v - vs) 0 σ‖ ^ 2 = 0 := by
    rw [norm_postVelStar_zero_sq_eq _ hσ, h]
    ring
  have h1 : postVelStar (v - vs) 0 σ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  have h2 := postVel_sub_self_eq_neg v vs σ
  rwa [h1, neg_zero, sub_eq_zero] at h2

/-- Eventually along `𝓝[>] (0 : ℝ)` in the variable `ε`, `angularRemainder (K.angularTruncation ε)
φ v vs σ` equals `angularRemainder K φ v vs σ`. -/
theorem eventually_angularRemainder_angularTruncation_eq (K : CollisionKernel d)
    (φ : Vel d → E) (v vs : Vel d) (σ : sphere (0 : Vel d) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      angularRemainder (K.angularTruncation ε) φ v vs σ = angularRemainder K φ v vs σ := by
  have hσ := norm_eq_of_mem_sphere σ
  rcases (abs_le.1 (PDEResLib.abs_inner_div_norm_le_one (v - vs) hσ)).2.lt_or_eq with hlt | heq
  · filter_upwards [K.eventually_angularTruncation_ang_eq hlt] with ε hε
    simp only [angularRemainder, CollisionKernel.B]
    rw [hε]
    rfl
  · refine Eventually.of_forall fun ε => ?_
    simp [angularRemainder, postVel_eq_self_of_inner_div_norm_eq_one hσ heq]

/-- Eventually along `𝓝[>] (0 : ℝ)` in the variable `ε`, `if ‖postVelStar z 0 σ‖ ≤ 1 then
(K.angularTruncation ε).B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0` equals `if ‖postVelStar z 0 σ‖ ≤ 1 then
K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0`. -/
theorem eventually_momentumTransfer_integrand_angularTruncation_eq (K : CollisionKernel d)
    (z : Vel d) (σ : sphere (0 : Vel d) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (if ‖postVelStar z 0 σ‖ ≤ 1 then (K.angularTruncation ε).B z σ * (1 - ⟪z, σ⟫ / ‖z‖)
        else 0) =
      if ‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0 := by
  rcases (abs_le.1 (PDEResLib.abs_inner_div_norm_le_one z (norm_eq_of_mem_sphere σ))).2.lt_or_eq
    with hlt | heq
  · filter_upwards [K.eventually_angularTruncation_ang_eq hlt] with ε hε
    simp only [CollisionKernel.B]
    rw [hε]
    rfl
  · refine Eventually.of_forall fun ε => ?_
    simp [heq]

/-- If `HasFiniteMomentumTransfer K`, then the map `fun ε => momentumTransfer (K.angularTruncation
ε) z` converges to `momentumTransfer K z` along `𝓝[>] 0`. -/
theorem tendsto_momentumTransfer_angularTruncation {K : CollisionKernel d}
    (hK : HasFiniteMomentumTransfer K) (z : Vel d) :
    Tendsto (fun ε => momentumTransfer (K.angularTruncation ε) z) (𝓝[>] 0)
      (𝓝 (momentumTransfer K z)) := by
  refine (tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ε =>
      ((hK.angularTruncation ε).integrable_momentumTransfer_integrand z).aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ fun σ => ?_)
    (hK.integrable_momentumTransfer_integrand z) (ae_of_all _ fun σ =>
      tendsto_const_nhds.congr' ((eventually_momentumTransfer_integrand_angularTruncation_eq K
        z σ).mono fun ε h => h.symm)))).smul_const z
  rw [Real.norm_of_nonneg (momentumTransfer_integrand_nonneg _ z σ)]
  split_ifs
  exacts [mul_le_mul_of_nonneg_right (K.angularTruncation_B_le ε _ _)
    (one_sub_inner_div_norm_nonneg z (norm_eq_of_mem_sphere σ)), le_rfl]

/-- Assume `HasFiniteMomentumTransfer K`, `φ` is differentiable, `∀ v, ‖φ v‖ ≤ C₀`, and `fderiv ℝ
φ` is Lipschitz with constant `L`. Then `(fun ε => ∫ σ, angularRemainder (K.angularTruncation ε) φ
v vs σ ∂(sphereMeasure d))` converges to `(∫ σ, angularRemainder K φ v vs σ ∂(sphereMeasure d))`
along `𝓝[>] 0`. -/
theorem tendsto_integral_angularRemainder_angularTruncation [CompleteSpace E]
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K) {φ : Vel d → E}
    (hφ : Differentiable ℝ φ) {C₀ : ℝ} (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) {L : ℝ≥0}
    (hφ₂ : LipschitzWith L (fderiv ℝ φ)) (v vs : Vel d) :
    Tendsto (fun ε => ∫ σ, angularRemainder (K.angularTruncation ε) φ v vs σ ∂(sphereMeasure d))
      (𝓝[>] 0) (𝓝 (∫ σ, angularRemainder K φ v vs σ ∂(sphereMeasure d))) :=
  tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ε =>
      ((hK.angularTruncation ε).integrable_angularRemainder hφ hφ₀ hφ₂ v vs).aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ fun σ =>
      (norm_angularRemainder_le hφ hφ₀ hφ₂ v vs σ).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (K.angularTruncation_B_le ε _ _)
          (le_min (by positivity) zero_le_one)) max_nonneg_of_lipschitz))
    ((hK.integrable_remainderWeight_integrand (v - vs)).const_mul _)
    (ae_of_all _ fun σ => tendsto_const_nhds.congr'
      ((eventually_angularRemainder_angularTruncation_eq K φ v vs σ).mono fun ε h => h.symm))

/-! ### The truncation theorem -/

section Truncation

variable [CompleteSpace E] {K K' : CollisionKernel d} {f g : Vel d → ℝ} {φ : Vel d → E}
  {C₀ C₁ : ℝ} {L : ℝ≥0}

/-- The integrand `(v, v⋆) ↦ f(v⋆) g(v) [∫ R dσ + Dφ(v) M(v − v⋆)]` of `weakCollision`. -/
private def weakIntegrand (K : CollisionKernel d) (f g : Vel d → ℝ) (φ : Vel d → E)
    (p : Vel d × Vel d) : E :=
  (f p.2 * g p.1) • ((∫ σ, angularRemainder K φ p.1 p.2 σ ∂(sphereMeasure d)) +
    fderiv ℝ φ p.1 (momentumTransfer K (p.1 - p.2)))

omit [CompleteSpace E] in
/-- Assume `K.kin` is measurable, `K.ang` is measurable, `f` is almost everywhere measurable, `g`
is almost everywhere measurable, `φ` is continuous, and the Fréchet derivative of `φ` is
continuous. Then `weakIntegrand K f g φ` is almost everywhere strongly measurable with respect to
`(volume : Measure (Vel d)).prod volume`. -/
private theorem aestronglyMeasurable_weakIntegrand (hk : Measurable K.kin)
    (hb : Measurable K.ang) (hf : AEMeasurable f) (hg : AEMeasurable g) (hφ : Continuous φ)
    (hφ' : Continuous (fderiv ℝ φ)) :
    AEStronglyMeasurable (weakIntegrand K f g φ) ((volume : Measure (Vel d)).prod volume) :=
  (hf.comp_snd.mul hg.comp_fst).aestronglyMeasurable.smul
    (((stronglyMeasurable_angularRemainder K hk hb hφ hφ').integral_prod_right').add
      ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        ((hφ'.comp continuous_fst).stronglyMeasurable.prodMk
          ((measurable_momentumTransfer K hk hb).comp
            (measurable_fst.sub measurable_snd)).stronglyMeasurable))).aestronglyMeasurable

omit [CompleteSpace E] in
/-- The weak integrand satisfies a pointwise bound by the weighted product of the two velocity
inputs and the angular remainder factor. -/
private theorem norm_weakIntegrand_le (hK : HasFiniteMomentumTransfer K)
    (hK' : HasFiniteMomentumTransfer K') (hle : ∀ z σ, K'.B z σ ≤ K.B z σ)
    (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁)
    (hφ₂ : LipschitzWith L (fderiv ℝ φ)) (p : Vel d × Vel d) :
    ‖weakIntegrand K' f g φ p‖ ≤ max (max (L : ℝ) (2 * C₀)) C₁ *
      ‖f p.2 * g p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2))‖ := by
  set w := remainderWeight K (p.1 - p.2)
  set ρ := ‖p.1 - p.2‖⁻¹
  have hw : 0 ≤ w := remainderWeight_nonneg K _
  have hρ : 0 ≤ ρ := inv_nonneg.2 (norm_nonneg _)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hφ₁ 0)
  have hA := norm_integral_angularRemainder_le hK hle hφ hφ₀ hφ₂ p.1 p.2
  have hB : ‖fderiv ℝ φ p.1 (momentumTransfer K' (p.1 - p.2))‖ ≤ C₁ * (ρ * w) :=
    ((fderiv ℝ φ p.1).le_opNorm _).trans
      (mul_le_mul (hφ₁ _) (norm_momentumTransfer_le hK hK' hle _) (norm_nonneg _) hC₁)
  have hsum : max (L : ℝ) (2 * C₀) * w + C₁ * (ρ * w) ≤
      max (max (L : ℝ) (2 * C₀)) C₁ * ((1 + ρ) * w) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (max (L : ℝ) (2 * C₀)) C₁) hw
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (max (L : ℝ) (2 * C₀)) C₁)
      (mul_nonneg hρ hw)
    nlinarith
  rw [weakIntegrand, norm_smul, norm_mul (f p.2 * g p.1),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hw)]
  calc ‖f p.2 * g p.1‖ * ‖(∫ σ, angularRemainder K' φ p.1 p.2 σ ∂(sphereMeasure d)) +
        fderiv ℝ φ p.1 (momentumTransfer K' (p.1 - p.2))‖
      ≤ ‖f p.2 * g p.1‖ * (max (L : ℝ) (2 * C₀) * w + C₁ * (ρ * w)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hB)) (norm_nonneg _)
    _ ≤ ‖f p.2 * g p.1‖ * (max (max (L : ℝ) (2 * C₀)) C₁ * ((1 + ρ) * w)) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace E] in
/-- The weak collision integrand is integrable against product velocity measure under the angular
remainder and input hypotheses. -/
private theorem integrable_weakIntegrand (hK : HasFiniteMomentumTransfer K)
    (hK' : HasFiniteMomentumTransfer K') (hle : ∀ z σ, K'.B z σ ≤ K.B z σ)
    (hk' : Measurable K'.kin) (hf : AEMeasurable f) (hg : AEMeasurable g)
    (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁)
    (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d =>
      f p.2 * g p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2)))) :
    Integrable (weakIntegrand K' f g φ) ((volume : Measure (Vel d)).prod volume) :=
  (hfg.norm.const_mul _).mono' (aestronglyMeasurable_weakIntegrand hk' hK'.measurable_ang hf hg
    hφ.continuous hφ₂.continuous)
    (ae_of_all _ (norm_weakIntegrand_le hK hK' hle hφ hφ₀ hφ₁ hφ₂))

omit [CompleteSpace E] in
/-- If `weakIntegrand K f g φ` is integrable with respect to `(volume : Measure (Vel d)).prod
volume`, then `weakCollision K f g φ` is the integral `∫ p, weakIntegrand K f g φ p ∂(volume :
Measure (Vel d)).prod volume`. -/
private theorem weakCollision_eq_integral_weakIntegrand
    (hint : Integrable (weakIntegrand K f g φ) ((volume : Measure (Vel d)).prod volume)) :
    weakCollision K f g φ =
      ∫ p, weakIntegrand K f g φ p ∂(volume : Measure (Vel d)).prod volume := by
  rw [integral_prod _ hint]
  rfl

/-- **The non-cutoff operator as the limit of angular truncations** (AMUXY 2010 ARMA, after
(2.1.3): "justified as a limit process of cutoff cross-sections"; AMUXY 2008 JFA p. 2031, the
cutoff approximations `b_δ = χ(|θ| > δ) b` and the weak form for `ϕ ∈ W^{2,∞}`). -/
theorem tendsto_weakCollision_angularTruncation (hK : HasFiniteMomentumTransfer K)
    (hk : Measurable K.kin) (hf : AEMeasurable f) (hg : AEMeasurable g)
    (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀) (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁)
    (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d =>
      f p.2 * g p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2)))) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) f g φ) (𝓝[>] 0)
      (𝓝 (weakCollision K f g φ)) := by
  have hint : ∀ ε, Integrable (weakIntegrand (K.angularTruncation ε) f g φ)
      ((volume : Measure (Vel d)).prod volume) := fun ε =>
    integrable_weakIntegrand hK (hK.angularTruncation ε) (K.angularTruncation_B_le ε) hk hf hg
      hφ hφ₀ hφ₁ hφ₂ hfg
  rw [weakCollision_eq_integral_weakIntegrand
    (integrable_weakIntegrand hK hK (fun _ _ => le_rfl) hk hf hg hφ hφ₀ hφ₁ hφ₂ hfg)]
  have heq : (fun ε => ∫ p, weakIntegrand (K.angularTruncation ε) f g φ p
      ∂(volume : Measure (Vel d)).prod volume) =ᶠ[𝓝[>] 0]
      fun ε => Cutoff.weakCollision (K.angularTruncation ε) f g φ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← weakCollision_eq_cutoff_weakCollision (K.isGradCutoff_angularTruncation hK hε)
      hφ.continuous, weakCollision_eq_integral_weakIntegrand (hint ε)]
  refine Tendsto.congr' heq (tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ε => (hint ε).aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ (norm_weakIntegrand_le hK
      (hK.angularTruncation ε) (K.angularTruncation_B_le ε) hφ hφ₀ hφ₁ hφ₂))
    (hfg.norm.const_mul _) (ae_of_all _ fun p => ?_))
  exact ((tendsto_integral_angularRemainder_angularTruncation hK hφ hφ₀ hφ₂ p.1 p.2).add
    (((fderiv ℝ φ p.1).continuous.tendsto _).comp
      (tendsto_momentumTransfer_angularTruncation hK _))).const_smul _

/-- The momentum-transfer cross-section `c_b = ∫ b(⟪ẑ, σ⟫)(1 − ⟪ẑ, σ⟫) dσ ≥ 0` does not depend on
the direction `ẑ` (rotation invariance of the sphere measure). -/
theorem CollisionKernel.exists_integral_ang_mul_one_sub_eq (K : CollisionKernel d) :
    ∃ c, 0 ≤ c ∧ ∀ z : Vel d, z ≠ 0 → ∫ σ : sphere (0 : Vel d) 1,
      K.ang (⟪z, σ⟫ / ‖z‖) * (1 - ⟪z, σ⟫ / ‖z‖) ∂(sphereMeasure d) = c := by
  by_cases h : ∃ z₀ : Vel d, z₀ ≠ 0
  · obtain ⟨z₀, hz₀⟩ := h
    refine ⟨∫ σ : sphere (0 : Vel d) 1, K.ang (⟪z₀, σ⟫ / ‖z₀‖) * (1 - ⟪z₀, σ⟫ / ‖z₀‖)
      ∂(sphereMeasure d), integral_nonneg fun σ => mul_nonneg (K.ang_nonneg _)
      (one_sub_inner_div_norm_nonneg z₀ (norm_eq_of_mem_sphere σ)), fun z hz => ?_⟩
    simp only [inner_div_norm_eq_inner_inv_smul]
    exact PDEResLib.integral_toSphere_comp_inner_of_norm_eq
      ((norm_smul_inv_norm (𝕜 := ℝ) hz).trans (norm_smul_inv_norm (𝕜 := ℝ) hz₀).symm)
      fun t => K.ang t * (1 - t)
  · simp only [not_exists, not_not] at h
    exact ⟨0, le_rfl, fun z hz => absurd (h z) hz⟩

omit [CompleteSpace E] in
/-- Under finite momentum transfer, `w(z) ≤ c Φ(|z|) |z|²` with `c = c_b/2`. -/
theorem HasFiniteMomentumTransfer.remainderWeight_le (hK : HasFiniteMomentumTransfer K) :
    ∃ c, 0 ≤ c ∧ ∀ z, remainderWeight K z ≤ c * (K.kin ‖z‖ * ‖z‖ ^ 2) := by
  obtain ⟨c, hc, hcz⟩ := K.exists_integral_ang_mul_one_sub_eq
  refine ⟨c / 2, by positivity, fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp [remainderWeight, postVelStar]
  calc remainderWeight K z ≤ ∫ σ : sphere (0 : Vel d) 1, K.kin ‖z‖ * ‖z‖ ^ 2 / 2 *
        (K.ang (⟪z, σ⟫ / ‖z‖) * (1 - ⟪z, σ⟫ / ‖z‖)) ∂(sphereMeasure d) := by
        refine integral_mono (hK.integrable_remainderWeight_integrand z)
          ((hK.integrable_ang_mul z).const_mul _) fun σ => ?_
        refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (K.B_nonneg _ _)).trans_eq ?_
        rw [norm_postVelStar_zero_sq_eq z (norm_eq_of_mem_sphere σ), CollisionKernel.B]
        ring
    _ = c / 2 * (K.kin ‖z‖ * ‖z‖ ^ 2) := by
        rw [integral_const_mul, hcz z hz]
        ring

/-- **Truncation theorem with an explicit moment**: under finite momentum transfer alone, the
hypothesis of `tendsto_weakCollision_angularTruncation` follows from integrability of
`f(v⋆) g(v) Φ(|v − v⋆|)(|v − v⋆| + |v − v⋆|²)` (the weight `|z| + |z|²` cannot be improved using
only ADVW (10); for kernels of order `s` it improves to `⟨z⟩^{2s}`, see the module docstring). -/
theorem tendsto_weakCollision_angularTruncation_of_integrable_kin_mul
    (hK : HasFiniteMomentumTransfer K) (hk : Measurable K.kin) (hf : AEMeasurable f)
    (hg : AEMeasurable g) (hφ : Differentiable ℝ φ) (hφ₀ : ∀ v, ‖φ v‖ ≤ C₀)
    (hφ₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ C₁) (hφ₂ : LipschitzWith L (fderiv ℝ φ))
    (hfg : Integrable (fun p : Vel d × Vel d =>
      f p.2 * g p.1 * (K.kin ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ 2)))) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) f g φ) (𝓝[>] 0)
      (𝓝 (weakCollision K f g φ)) := by
  obtain ⟨c, hc, hw⟩ := hK.remainderWeight_le
  refine tendsto_weakCollision_angularTruncation hK hk hf hg hφ hφ₀ hφ₁ hφ₂ ?_
  have hm : Measurable fun p : Vel d × Vel d => p.1 - p.2 := measurable_fst.sub measurable_snd
  have hmeas : AEStronglyMeasurable (fun p : Vel d × Vel d =>
      f p.2 * g p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2)))
      ((volume : Measure (Vel d)).prod volume) :=
    ((hf.comp_snd.mul hg.comp_fst).mul ((measurable_const.add hm.norm.inv).mul
      ((measurable_remainderWeight K hk hK.measurable_ang).comp hm)).aemeasurable)
      |>.aestronglyMeasurable
  refine (hfg.norm.const_mul c).mono' hmeas (ae_of_all _ fun p => ?_)
  set z := p.1 - p.2
  have hw0 := remainderWeight_nonneg K z
  have key : (1 + ‖z‖⁻¹) * remainderWeight K z ≤ c * (K.kin ‖z‖ * (‖z‖ + ‖z‖ ^ 2)) := by
    rcases eq_or_ne z 0 with hz | hz
    · have : remainderWeight K z = 0 := le_antisymm ((hw z).trans_eq (by simp [hz])) hw0
      rw [this, mul_zero]
      exact mul_nonneg hc (mul_nonneg (K.kin_nonneg _) (by positivity))
    · have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
      calc (1 + ‖z‖⁻¹) * remainderWeight K z ≤ (1 + ‖z‖⁻¹) * (c * (K.kin ‖z‖ * ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hw z) (by positivity)
        _ = c * (K.kin ‖z‖ * (‖z‖ + ‖z‖ ^ 2)) := by field_simp; ring
  rw [norm_mul (f p.2 * g p.1), norm_mul (f p.2 * g p.1),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hw0),
    Real.norm_of_nonneg (mul_nonneg (K.kin_nonneg _) (by positivity))]
  calc ‖f p.2 * g p.1‖ * ((1 + ‖z‖⁻¹) * remainderWeight K z)
      ≤ ‖f p.2 * g p.1‖ * (c * (K.kin ‖z‖ * (‖z‖ + ‖z‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = _ := by ring

end Truncation

end KineticTheory.Boltzmann
