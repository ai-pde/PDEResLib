import PDEResLib.KineticTheory.Landau.Implosion.LocalExistence.ComparisonCoeff
import PDEResLib.KineticTheory.Landau.Implosion.LocalExistence.ComparisonCont
import PDEResLib.Toolkit.Calculus.Differentiation.MinimumPrinciple

/-!
# Local well-posedness: Proposition 10.2, barrier and comparison

Part of `KineticTheory/Landau/Implosion/LocalExistence/All.lean`. The Gaussian barrier
`gaussBarrier` (10.10), Landau subsolutions, the first-touching-point lemma, the comparison
principle (`landau_comparison_barrier`, `landau_comparison`) and `gaussBarrier_props`.
-/

open PDEResLib (bracket bracket_pos contDiff_bracket contDiff_bracket_rpow one_le_bracket)
open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (div3 velField)

/-! ### Second-order terms at a minimum (for the comparison principle) -/

/-- `∂_k ∂_e` of `f − g + c h` for `C²` functions. -/
theorem cmp_fderiv_fderiv_comb {f g h : Vel 3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) (c : ℝ) (v e k : Vel 3) :
    fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ f y - g y + c * h y) x e) v k =
      fderiv ℝ (fun x ↦ fderiv ℝ f x e) v k - fderiv ℝ (fun x ↦ fderiv ℝ g x e) v k +
        c * fderiv ℝ (fun x ↦ fderiv ℝ h x e) v k := by
  have d1 : ∀ {u : Vel 3 → ℝ}, ContDiff ℝ 2 u → Differentiable ℝ u := fun hu ↦
    hu.differentiable (by norm_num)
  have d2 : ∀ {u : Vel 3 → ℝ}, ContDiff ℝ 2 u → Differentiable ℝ (fun x ↦ fderiv ℝ u x e) :=
    fun hu ↦ ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const e)
  have e1 : (fun x ↦ fderiv ℝ (fun y ↦ f y - g y + c * h y) x e) =
      fun x ↦ fderiv ℝ f x e - fderiv ℝ g x e + c * fderiv ℝ h x e := by
    funext x
    have hd : HasFDerivAt (fun y ↦ f y - g y + c * h y)
        (fderiv ℝ f x - fderiv ℝ g x + c • fderiv ℝ h x) x :=
      ((d1 hf x).hasFDerivAt.sub (d1 hg x).hasFDerivAt).add
        ((d1 hh x).hasFDerivAt.const_mul c)
    rw [hd.fderiv]
    simp
  have hd : HasFDerivAt (fun x ↦ fderiv ℝ f x e - fderiv ℝ g x e + c * fderiv ℝ h x e)
      (fderiv ℝ (fun x ↦ fderiv ℝ f x e) v - fderiv ℝ (fun x ↦ fderiv ℝ g x e) v +
        c • fderiv ℝ (fun x ↦ fderiv ℝ h x e) v) v :=
    ((d2 hf v).hasFDerivAt.sub (d2 hg v).hasFDerivAt).add ((d2 hh v).hasFDerivAt.const_mul c)
  rw [e1, hd.fderiv]
  simp

/-- Slices of a jointly smooth function of `(X, V)` are smooth. -/
theorem cmp_slice_contDiff {g : Vel 3 → Vel 3 → ℝ}
    (h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ g p.1 p.2)) :
    (∀ V, ContDiff ℝ ∞ (fun Y ↦ g Y V)) ∧ ∀ X, ContDiff ℝ ∞ (g X) :=
  ⟨fun _ ↦ h.comp (contDiff_id.prodMk contDiff_const),
    fun _ ↦ h.comp (contDiff_const.prodMk contDiff_id)⟩

/-- **The non-divergence form with the Hessian against `A[F]`**: for Schwartz `F` and `g ∈ C²`,
`Q(F, g)(V) = Σⱼ ∂_{A[F]eⱼ}∂_{eⱼ} g(V) − g(V) ∇·b[F](V)` (`collision_eq_nondiv` and the symmetry
of `A[F]`). -/
theorem cmp_collision_D2 {γ : ℝ} (hγ : 0 ≤ γ) {F : Vel 3 → ℝ} (hF : IsSchwartzFn F)
    {g : Vel 3 → ℝ} (hg : ContDiff ℝ 2 g) (V : Vel 3) :
    collision γ F g V = ∑ j, fderiv ℝ (fun x ↦ fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ j))
        V (diffMatrix γ F V (EuclideanSpace.basisFun (Fin 3) ℝ j)) -
      g V * divergence (drift γ F) V := by
  obtain ⟨φ, hφ⟩ := hF
  have hFd : Differentiable ℝ F := hφ ▸ φ.differentiable
  have hfi : Integrable fun w ↦ (1 + ‖w‖) ^ (γ + 2) * F w := by
    rw [← hφ]; exact integrable_weight_mul_schwartz φ (by linarith)
  have hgi : Integrable fun w ↦ (1 + ‖w‖) ^ (γ + 2) * ‖gradient F w‖ := by
    rw [← hφ]; exact integrable_weight_mul_norm_gradient_schwartz φ (by linarith)
  have hfm : AEStronglyMeasurable F := hFd.continuous.aestronglyMeasurable
  have hfi' : Integrable fun w ↦ (1 + ‖w - 0‖) ^ (γ + 2) * F w := by simpa using hfi
  rw [collision_eq_nondiv (d := 3) hγ hFd hfi hgi hg V]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_diffMatrix_comm (by linarith) hfm hfi', inner_gradient_left]

/-- **`tr(A ∇²w) ≥ 0` at a minimum**: for a symmetric positive semidefinite `A` and `w ∈ C²` with
a local minimum at `V`, `Σⱼ ∂_{Aeⱼ}∂_{eⱼ} w(V) ≥ 0` (second-derivative test and
`Toolkit.Calculus.sum_bilin_apply_symm_nonneg`). -/
theorem cmp_trace_hess_nonneg {A : Vel 3 →L[ℝ] Vel 3} (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hApos : ∀ x, 0 ≤ ⟪A x, x⟫) {w : Vel 3 → ℝ} (hw : ContDiff ℝ 2 w) {V : Vel 3}
    (hmin : IsLocalMin w V) :
    0 ≤ ∑ j, fderiv ℝ (fun x ↦ fderiv ℝ w x (EuclideanSpace.basisFun (Fin 3) ℝ j)) V
      (A (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  set H := fderiv ℝ (fderiv ℝ w) V with hH
  have hdw : DifferentiableAt ℝ (fderiv ℝ w) V :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) V
  have hHk : ∀ e k, fderiv ℝ (fun x ↦ fderiv ℝ w x e) V k = H k e := by
    intro e k
    rw [fderiv_clm_apply hdw (differentiableAt_const e)]
    simp [hH]
  have hpos : ∀ x, 0 ≤ H x x := fun x ↦ by
    rw [← hHk]
    exact Toolkit.Calculus.IsLocalMin.fderiv_fderiv_nonneg hw.contDiffAt hmin x
  have h := Toolkit.Calculus.sum_bilin_apply_symm_nonneg (EuclideanSpace.basisFun (Fin 3) ℝ)
    (A : Vel 3 →ₗ[ℝ] Vel 3) hA hApos H hpos
  simp_rw [hHk]
  exact h

section Augmented

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {P : Parameters B (landau γ hγ hc ht)}
variable (H : MacroStability B (landau γ hγ hc ht) Wt P) {B' : Background} {ε₀ gflag : ℝ}
  {W1 : ℝ → MacroField}
open SliceEmb (seE seE_update seInd seInd_insert seInd_empty seInd_abs se_sq_sum_le
  se_lintegral_affine)

/-! ### Proposition 10.2: positivity -/

/-- The Gaussian barrier `ψ = c e^{b(ε₀⁻¹ − ε_s⁻¹)} ⟨X⟩^{−l} M^a` of (10.10). -/
def gaussBarrier (Q : CollisionOperator) (B' : Background) (ε₀ c b l a : ℝ) : ℝ → PhaseFn :=
  fun s X V ↦ c * Real.exp (b * (ε₀⁻¹ - (B'.eps Q ε₀ s)⁻¹)) * bracket X ^ (-l) * B'.M s X V ^ a

/-- `ψ` is a classical subsolution on `(0, T)` of the self-similar Landau equation linearized in
its second slot at `F`: `∂_s ψ + (c̄_x X + V)·∇_X ψ + c̄_v V·∇_V ψ ≤ ε_s⁻¹ Q(F, ψ)`. (For
`ψ = F` with equality this is the self-similar Landau equation (2.2b) with `c_f = 0`.) -/
def IsLandauSubsolution (Q : CollisionOperator) (B' : Background) (ε₀ T : ℝ)
    (F ψ : ℝ → PhaseFn) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ X V,
    deriv (fun τ ↦ ψ τ X V) s + fderiv ℝ (fun Y ↦ ψ s Y V) X (B'.cx • X + V) +
        fderiv ℝ (ψ s X) V (B'.cv • V) ≤ (B'.eps Q ε₀ s)⁻¹ * Q.Q (F s X) (ψ s X) V

/-- **The first touching time** (the compactness part of the parabolic minimum principle): if `w`
is continuous on `[0, s₁] × E`, positive at `s = 0` and outside a ball, and has no "first zero"
(a zero `(s, z)`, `0 < s ≤ s₁`, with `w > 0` before `s` and `w(s) ≥ 0`), then `w > 0` on
`[0, s₁] × E`. -/
theorem lwp_first_touch {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {w : ℝ → E → ℝ} {s₁ R : ℝ}
    (hc : ContinuousOn (fun p : ℝ × E ↦ w p.1 p.2) (Icc 0 s₁ ×ˢ univ))
    (h0 : ∀ z, 0 < w 0 z) (hR : ∀ s ∈ Icc 0 s₁, ∀ z, R ≤ ‖z‖ → 0 < w s z)
    (htouch : ∀ s ∈ Ioc 0 s₁, ∀ z, w s z = 0 → (∀ s' ∈ Ico 0 s, ∀ z', 0 < w s' z') →
      (∀ z', 0 ≤ w s z') → False) :
    ∀ s ∈ Icc 0 s₁, ∀ z, 0 < w s z := by
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀, z₀, hz₀⟩ := hne
  set K : Set (ℝ × E) := Icc 0 s₁ ×ˢ Metric.closedBall 0 R with hK
  set S : Set (ℝ × E) := K ∩ (fun p : ℝ × E ↦ w p.1 p.2) ⁻¹' Iic 0 with hS
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hKsub : K ⊆ Icc 0 s₁ ×ˢ univ := prod_mono le_rfl (subset_univ _)
  have hSc : IsCompact S :=
    hKc.of_isClosed_subset ((hc.mono hKsub).preimage_isClosed_of_isClosed hKc.isClosed
      isClosed_Iic) inter_subset_left
  have hmemS : ∀ s ∈ Icc 0 s₁, ∀ z, w s z ≤ 0 → (s, z) ∈ S := by
    intro s hs z hz
    refine ⟨⟨hs, ?_⟩, hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact absurd hz (not_le.2 (hR s hs z (not_le.1 h).le))
  obtain ⟨p, hpS, hpmin⟩ := hSc.exists_isMinOn ⟨_, hmemS s₀ hs₀ z₀ hz₀⟩
    continuous_fst.continuousOn
  obtain ⟨⟨⟨hp0, hp1⟩, -⟩, hpw⟩ := hpS
  have hpw' : w p.1 p.2 ≤ 0 := hpw
  have hppos : 0 < p.1 := by
    rcases hp0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hpw'; exact absurd hpw' (not_le.2 (h0 _))
  -- before `p.1`, `w > 0`
  have hbefore : ∀ s' ∈ Ico 0 p.1, ∀ z', 0 < w s' z' := by
    intro s' hs' z'
    by_contra h
    have hm := hpmin (hmemS s' ⟨hs'.1, hs'.2.le.trans hp1⟩ z' (not_lt.1 h))
    exact absurd hm (not_le.2 hs'.2)
  -- at `p.1`, `w ≥ 0`
  have hat : ∀ z', 0 ≤ w p.1 z' := by
    intro z'
    by_contra h
    have hcw : ContinuousWithinAt (fun q : ℝ × E ↦ w q.1 q.2) (Icc 0 s₁ ×ˢ univ) (p.1, z') :=
      hc _ ⟨⟨hp0, hp1⟩, mem_univ _⟩
    have hev := hcw.eventually (Iio_mem_nhds (not_le.1 h))
    have hlim : Tendsto (fun t : ℝ ↦ ((t, z') : ℝ × E)) (𝓝[<] p.1)
        (𝓝[Icc 0 s₁ ×ˢ univ] (p.1, z')) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_id.prodMk continuous_const).tendsto p.1).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hppos] with t ht
        exact ⟨⟨ht.1.le, ht.2.le.trans hp1⟩, mem_univ _⟩
    obtain ⟨t, ht1, ht2⟩ := ((hlim.eventually hev).and (Ioo_mem_nhdsLT hppos)).exists
    exact absurd ht1 (not_lt.2 (hbefore t ⟨ht2.1.le, ht2.2⟩ z').le)
  exact htouch p.1 ⟨hppos, hp1⟩ p.2 (le_antisymm hpw' (hat _)) hbefore hat

/-- **The self-similar Landau equation at a point** for `F = M + M₁^{1/2}F̃`, `F̃` a solution of
(10.1) with `g = 0` on `[0, T)`, `0 < s < T` (pointwise form of `isPerturbationSolution_iff`,
using only the time derivative of `F̃` at `s` and the smoothness of `F̃(s)` in `(X, V)`):
`∂_s F + ∇_X F·(c̄_x X + V) + ∇_V F·(c̄_v V) = ε_s⁻¹ Q(F, F)`. -/
theorem cmp_selfSimilar_pointwise {T : ℝ} {Ft : ℝ → PhaseFn}
    (hsol : IsAugmentedSolutionOn H B' ε₀ 0 W1 T Ft) {s : ℝ} (hs : s ∈ Ioo 0 T) (X V : Vel 3) :
    ∃ d, HasDerivAt (fun τ ↦ B'.M τ X V + √(B'.M1 τ X V) * Ft τ X V) d s ∧
      d + fderiv ℝ (fun Y ↦ B'.M s Y V + √(B'.M1 s Y V) * Ft s Y V) X (B'.cx • X + V) +
        fderiv ℝ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W) V (B'.cv • V) =
      (B'.eps (landau γ hγ hc ht) ε₀ s)⁻¹ *
        collision γ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W)
          (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W) V := by
  set p : ℝ × Vel 3 × Vel 3 := (s, X, V) with hp
  have hm1 := B'.M1_pos s X V
  have hq0 : 0 < √(B'.M1 s X V) := Real.sqrt_pos.2 hm1
  have hq2 : √(B'.M1 s X V) ^ 2 = B'.M1 s X V := Real.sq_sqrt hm1.le
  have hM1 : HasFDerivAt (unc3 B'.M1) (fderiv ℝ (unc3 B'.M1) p) p :=
    (B'.contDiff_M1.differentiable (by simp) p).hasFDerivAt
  have hsq : HasFDerivAt (unc3 fun τ Y W ↦ √(B'.M1 τ Y W)) _ p := hM1.sqrt hm1.ne'
  have hlog : HasFDerivAt (unc3 fun τ Y W ↦ Real.log (B'.M1 τ Y W)) _ p := hM1.log hm1.ne'
  have hreg := (hsol.1 s ⟨hs.1.le, hs.2⟩).1
  have dτ : ∀ {f : ℝ × Vel 3 × Vel 3 → ℝ}, ContDiff ℝ ∞ f →
      DifferentiableAt ℝ (fun τ ↦ f (τ, X, V)) s := fun hf ↦
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) s
  have dY : ∀ {f : ℝ × Vel 3 × Vel 3 → ℝ}, ContDiff ℝ ∞ f →
      DifferentiableAt ℝ (fun Y ↦ f (s, Y, V)) X := fun hf ↦
    ((hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      (by simp)) X
  have dW : ∀ {f : ℝ × Vel 3 × Vel 3 → ℝ}, ContDiff ℝ ∞ f →
      DifferentiableAt ℝ (fun W ↦ f (s, X, W)) V := fun hf ↦
    ((hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      (by simp)) V
  have dFY : DifferentiableAt ℝ (fun Y ↦ Ft s Y V) X :=
    ((hreg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) X
  have dFW : DifferentiableAt ℝ (fun W ↦ Ft s X W) V :=
    ((hreg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) V
  have dMY : DifferentiableAt ℝ (fun Y ↦ B'.M s Y V) X := dY B'.contDiff_M
  have dMW : DifferentiableAt ℝ (fun W ↦ B'.M s X W) V := dW B'.contDiff_M
  have dqY : DifferentiableAt ℝ (fun Y ↦ √(B'.M1 s Y V)) X := dY B'.contDiff_sqrtM1
  have dqW : DifferentiableAt ℝ (fun W ↦ √(B'.M1 s X W)) V := dW B'.contDiff_sqrtM1
  have hMτ : HasDerivAt (fun τ ↦ B'.M τ X V) (deriv (fun τ ↦ B'.M τ X V) s) s :=
    (dτ B'.contDiff_M).hasDerivAt
  have hqτ : HasDerivAt (fun τ ↦ √(B'.M1 τ X V)) (deriv (fun τ ↦ √(B'.M1 τ X V)) s) s :=
    (dτ B'.contDiff_sqrtM1).hasDerivAt
  have hFτ := hsol.2.2 s hs X V
  refine ⟨_, hMτ.add (hqτ.mul hFτ), ?_⟩
  have hFY : HasFDerivAt (fun Y ↦ B'.M s Y V + √(B'.M1 s Y V) * Ft s Y V)
      (fderiv ℝ (fun Y ↦ B'.M s Y V) X + (√(B'.M1 s X V) • fderiv ℝ (fun Y ↦ Ft s Y V) X +
        Ft s X V • fderiv ℝ (fun Y ↦ √(B'.M1 s Y V)) X)) X :=
    dMY.hasFDerivAt.add (dqY.hasFDerivAt.mul dFY.hasFDerivAt)
  have hFW : HasFDerivAt (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W)
      (fderiv ℝ (fun W ↦ B'.M s X W) V + (√(B'.M1 s X V) • fderiv ℝ (fun W ↦ Ft s X W) V +
        Ft s X V • fderiv ℝ (fun W ↦ √(B'.M1 s X W)) V)) V :=
    dMW.hasFDerivAt.add (dqW.hasFDerivAt.mul dFW.hasFDerivAt)
  rw [hFY.fderiv, hFW.fderiv]
  -- the self-similar derivatives of `√M₁` and `log M₁`
  have eq := ssDeriv_eq (cx := B'.cx) (cv := B'.cv) hsq
  have eL := ssDeriv_eq (cx := B'.cx) (cv := B'.cv) hlog
  simp only [ssDeriv] at eq eL
  have eD : B'.dM s X V - 3 / 2 * B'.cv = 1 / 2 * (deriv (fun τ ↦ Real.log (B'.M1 τ X V)) s +
      fderiv ℝ (fun Y ↦ Real.log (B'.M1 s Y V)) X (B'.cx • X + V) +
      fderiv ℝ (fun W ↦ Real.log (B'.M1 s X W)) V (B'.cv • V)) := by
    simp only [Background.dM, Background.transport, add_comm V]; ring
  set m := fderiv ℝ (unc3 B'.M1) p (1, B'.cx • X + V, B'.cv • V) with hm
  have eq' : deriv (fun τ ↦ √(B'.M1 τ X V)) s +
      fderiv ℝ (fun Y ↦ √(B'.M1 s Y V)) X (B'.cx • X + V) +
      fderiv ℝ (fun W ↦ √(B'.M1 s X W)) V (B'.cv • V) = 1 / (2 * √(B'.M1 s X V)) * m :=
    eq
  have eL' : B'.dM s X V - 3 / 2 * B'.cv = 1 / 2 * ((B'.M1 s X V)⁻¹ * m) := by
    rw [eD, eL]; rfl
  -- the collision term
  set u : Vel 3 → ℝ := fun W ↦ √(B'.M1 s X W) * Ft s X W with hu
  have hMS := B'.isSchwartzFn_M s X
  have huS : IsSchwartzFn u := B'.isSchwartzFn_sqrtM1_mul s X
    ((hsol.1 s ⟨hs.1.le, hs.2⟩).schwartzFn X)
  have hMuS : IsSchwartzFn (B'.M s X + u) := by
    obtain ⟨φ, hφ⟩ := hMS; obtain ⟨ψ, hψ⟩ := huS
    exact ⟨φ + ψ, by funext W; exact congrArg₂ (· + ·) (congrFun hφ W) (congrFun hψ W)⟩
  have hFsX : (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W) = B'.M s X + u := rfl
  set Q := landau γ hγ hc ht with hQ
  have hMM : Q.Q (B'.M s X) (B'.M s X) = 0 :=
    Q.maxwellian_self (B'.rhoS s X) (B'.Ubar X) (B'.thetaS s X) (B'.thetaS_pos s X)
  have eQ : Q.Q (B'.M s X + u) (B'.M s X + u) V =
      Q.Q (B'.M s X) u V + Q.Q u (B'.M s X) V + Q.Q u u V := by
    rw [Q.add_left hMS huS hMuS, Q.add_right hMS hMS huS, Q.add_right huS hMS huS, hMM]
    simp only [Pi.add_apply, Pi.zero_apply]
    ring
  have hcoll : collision γ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W)
      (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W) V =
      Q.Q (B'.M s X + u) (B'.M s X + u) V := by rw [hFsX]; rfl
  rw [hcoll, eQ]
  have hR : augRHS H B' ε₀ 0 W1 s (Ft s) X V = -(fderiv ℝ (fun Y ↦ Ft s Y V) X (B'.cx • X + V) +
      fderiv ℝ (fun W ↦ Ft s X W) V (B'.cv • V)) - (B'.dM s X V - 3 / 2 * B'.cv) * Ft s X V +
      (B'.eps Q ε₀ s)⁻¹ * ((√(B'.M1 s X V))⁻¹ * (Q.Q (B'.M s X) u V + Q.Q u (B'.M s X) V) +
        (√(B'.M1 s X V))⁻¹ * Q.Q u u V) - (√(B'.M1 s X V))⁻¹ * B'.errorM s X V := by
    simp only [augRHS, Background.transport, Background.linColl, Background.nonlinColl, add_comm V,
      zero_mul, add_zero, hQ]
    rfl
  have hE : B'.errorM s X V = deriv (fun τ ↦ B'.M τ X V) s +
      fderiv ℝ (fun Y ↦ B'.M s Y V) X (B'.cx • X + V) +
      fderiv ℝ (fun W ↦ B'.M s X W) V (B'.cv • V) := rfl
  rw [hR, eL', hE]
  simp only [add_apply, smul_apply, smul_eq_mul]
  set q := √(B'.M1 s X V) with hqdef
  have hqne : q ≠ 0 := hq0.ne'
  have hdq : deriv (fun τ ↦ √(B'.M1 τ X V)) s = 1 / (2 * q) * m -
      fderiv ℝ (fun Y ↦ √(B'.M1 s Y V)) X (B'.cx • X + V) -
      fderiv ℝ (fun W ↦ √(B'.M1 s X W)) V (B'.cv • V) := by linarith [eq']
  rw [hdq, ← hq2]
  field_simp
  ring

/-- The perturbed barrier function is continuous on `[0, s₁] × ℝ⁶` (step in the proof of
`landau_comparison_barrier`). -/
private theorem landau_comparison_barrier_step (p : ℝ) {ε₀ : ℝ} {B' : Background}
    (hB : B.Sibling B') {W1 : ℝ → MacroField} {T : ℝ} {Ft : ℝ → PhaseFn}
    (hsol : IsAugmentedSolutionOn H B' ε₀ (0 : ℝ) W1 T Ft) {ψ : ℝ → PhaseFn}
    (hψ : Continuous fun (p : ℝ × Vel (3 : ℕ) × Vel (3 : ℕ)) ↦ ψ p.1 p.2.1 p.2.2) {s₁ : ℝ}
    (hs₁ : s₁ ∈ Ico (0 : ℝ) T) (hs1 : ∀ s ∈ Ico (0 : ℝ) T, ykL Wt B' P s (Ft s) ≤ (1 : ℝ))
    (lam : ℝ) {Φ : Vel (3 : ℕ) × Vel (3 : ℕ) → ℝ}
    (hΦ_def : Φ = fun (z : Vel (3 : ℕ) × Vel (3 : ℕ)) ↦ cmpWeight p z.1 z.2) (κ : ℝ) : ContinuousOn
    (fun (p : ℝ × Vel (3 : ℕ) × Vel (3 : ℕ)) ↦ B'.M p.1 p.2.1 p.2.2 + √(B'.M1 p.1 p.2.1 p.2.2) * Ft
    p.1 p.2.1 p.2.2 - ψ p.1 p.2.1 p.2.2 + κ * rexp (lam * p.1) * Φ p.2)
        (Icc (0 : ℝ) s₁ ×ˢ univ) := by
  subst hΦ_def
  set Φ : Vel (3 : ℕ) × Vel (3 : ℕ) → ℝ := fun (z : Vel (3 : ℕ) × Vel (3 : ℕ)) ↦ cmpWeight p z.1 z.2
      with hΦ_def
  -- continuity
  have hFc := cmp_continuousOn H hB hsol hs1 hs₁
  have hΦc : Continuous Φ := by
    have hj := (contDiff_bracket (E := Vel 3)).continuous
    have hjp := (contDiff_bracket_rpow (E := Vel 3) (-p)).continuous
    exact (hj.comp continuous_fst).mul (hjp.comp continuous_snd)
  have hM := B'.contDiff_M.continuous
  have hq := B'.contDiff_sqrtM1.continuous
  exact ((hM.continuousOn.add (hq.continuousOn.mul hFc)).sub hψ.continuousOn).add
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
      (hΦc.comp continuous_snd)).continuousOn

/-- The perturbed barrier function is positive outside a ball, uniformly for `s ∈ [0, s₁]` (step in
the proof of `landau_comparison_barrier`). -/
private theorem landau_comparison_barrier_step2 {p ζ₀ : ℝ} (hζ₀ : 0 < ζ₀) (hζ₀1 : ζ₀ < 1) {Cd : ℝ}
    (hCd : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (G : PhaseFn), IsPhaseRegular
    (etaBar B.r) G → B'.YkNorm Wt s P.ν kL (etaBar B.r) G ≤ 1 → ∀ (X V : Vel 3), B'.M s X V +
    √(B'.M1 s X V) * |G X V| ≤ Cd * bracket V ^ (-(p + 1))) {ε₀ : ℝ} {B' : Background}
    (hB : B.Sibling B') {W1 : ℝ → MacroField} {T : ℝ} {Ft : ℝ → PhaseFn}
    (hsol : IsAugmentedSolutionOn H B' ε₀ 0 W1 T Ft) {ψ : ℝ → PhaseFn}
    (hψb : ∃ K, ∀ (s : ℝ), 0 ≤ s → ∀ (X V : Vel 3), 0 ≤ ψ s X V ∧ ψ s X V ≤ K * B'.M s X V) {s₁ : ℝ}
    (hs1 : ∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ 1) (lam : ℝ) {Φ : Vel 3 × Vel 3 → ℝ}
    (hΦ_def : Φ = fun z ↦ cmpWeight p z.1 z.2) (hsT : ∀ s ∈ Icc 0 s₁, s ∈ Ico 0 T) {κ : ℝ}
    (hκ : 0 < κ) : ∃ R, ∀ s ∈ Icc 0 s₁, ∀ (z : Vel 3 × Vel 3), R ≤ ‖z‖ → 0 < B'.M s z.1 z.2 +
    √(B'.M1 s z.1 z.2) * Ft s z.1 z.2 - ψ s z.1 z.2 + κ * rexp (lam * s) * Φ z := by
  subst hΦ_def
  set Φ : Vel 3 × Vel 3 → ℝ := fun z ↦ cmpWeight p z.1 z.2 with hΦ_def
  -- positivity outside a ball
  obtain ⟨K, hK⟩ := hψb
  set m := κ * Real.exp (-(|lam| * s₁)) with hm
  have hm0 : 0 < m := mul_pos hκ (Real.exp_pos _)
  refine ⟨(|K| + 1) * Cd / m + 1, fun s hs z hz ↦ ?_⟩
  have hd := hCd B' hB s hs.1 (Ft s) (hsol.1 s (hsT s hs)) (hs1 s (hsT s hs)) z.1 z.2
  obtain ⟨hψ0, hψK⟩ := hK s hs.1 z.1 z.2
  have hM0 : 0 < B'.M s z.1 z.2 := by
    rw [B'.M_eq_mu]; exact maxwellian_pos one_pos (by norm_num) _
  have hq0 := Real.sqrt_nonneg (B'.M1 s z.1 z.2)
  set j := bracket z.2 with hj
  set J := bracket z.1 with hJ
  have hj0 : 0 < j := bracket_pos _
  have hJ0 : 0 < J := bracket_pos _
  have hjp : 0 < j ^ (-p) := Real.rpow_pos_of_pos hj0 _
  have hsplit : j ^ (-(p + 1)) = j ^ (-p) / j := by
    rw [show -(p + 1) = -p - 1 by ring, Real.rpow_sub hj0, Real.rpow_one]
  have hexp : m ≤ κ * Real.exp (lam * s) := by
    rw [hm]; gcongr
    have : |lam * s| ≤ |lam| * s₁ := by
      rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
    linarith [neg_abs_le (lam * s)]
  have hJj : ‖z‖ ≤ J * j := by
    have h1 : ‖z.1‖ ≤ J := PDEResLib.norm_le_bracket _
    have h2 : ‖z.2‖ ≤ j := PDEResLib.norm_le_bracket _
    have hJ1 : 1 ≤ J := one_le_bracket _
    have hj1 : 1 ≤ j := one_le_bracket _
    rw [Prod.norm_def]
    exact max_le (h1.trans (le_mul_of_one_le_right hJ0.le hj1))
      (h2.trans (le_mul_of_one_le_left hj0.le hJ1))
  have hbig : (|K| + 1) * Cd < m * (J * j) := by
    have h1 : (|K| + 1) * Cd / m < J * j := by linarith
    rw [div_lt_iff₀ hm0] at h1
    linarith
  have hlow : -((|K| + 1) * (B'.M s z.1 z.2 + √(B'.M1 s z.1 z.2) * |Ft s z.1 z.2|)) ≤
      B'.M s z.1 z.2 + √(B'.M1 s z.1 z.2) * Ft s z.1 z.2 - ψ s z.1 z.2 := by
    have h1 : -(√(B'.M1 s z.1 z.2) * |Ft s z.1 z.2|) ≤ √(B'.M1 s z.1 z.2) * Ft s z.1 z.2 := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hq0
    have h2 : ψ s z.1 z.2 ≤ |K| * B'.M s z.1 z.2 :=
      hψK.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hM0.le)
    have h3 : 0 ≤ √(B'.M1 s z.1 z.2) * |Ft s z.1 z.2| := mul_nonneg hq0 (abs_nonneg _)
    have h4 : 0 ≤ |K| * (√(B'.M1 s z.1 z.2) * |Ft s z.1 z.2|) := mul_nonneg (abs_nonneg K) h3
    linarith only [h1, h2, h3, h4, hM0]
  have hΦz : Φ z = J * j ^ (-p) := rfl
  rw [hΦz]
  have hA : (|K| + 1) * (B'.M s z.1 z.2 + √(B'.M1 s z.1 z.2) * |Ft s z.1 z.2|) ≤
      (|K| + 1) * Cd * (j ^ (-p) / j) := by
    rw [mul_assoc, ← hsplit]; exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hB2 : m * (J * j ^ (-p)) ≤ κ * Real.exp (lam * s) * (J * j ^ (-p)) :=
    mul_le_mul_of_nonneg_right hexp (by positivity)
  have hC : (|K| + 1) * Cd * (j ^ (-p) / j) < m * (J * j ^ (-p)) := by
    rw [show (|K| + 1) * Cd * (j ^ (-p) / j) = (|K| + 1) * Cd * j ^ (-p) / j by ring,
      div_lt_iff₀ hj0]
    have := mul_lt_mul_of_pos_right hbig hjp
    exact this.trans_eq (by ring)
  linarith

/-- The contradiction at the first point where the perturbed barrier function vanishes (step in the
proof of `landau_comparison_barrier`). -/
private theorem landau_comparison_barrier_final8 (hadm : Admissible γ B.r) {ζA p ζ₀ : ℝ}
    (hζ₀ : (0 : ℝ) < ζ₀) (hζ₀1 : ζ₀ < (1 : ℝ))
    (hpar : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), (0 : ℝ) ≤ s → ∀ (G : PhaseFn),
    IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s P.ν kL (etaBar B.r) G ≤ ζ₀ → ∀ (X V ξ : Vel (3 :
    ℕ)), (1 / 2 : ℝ) * ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ ≤ ⟪diffMatrix γ (fun (W : Vel (3 : ℕ)) ↦
    B'.M s X W + √(B'.M1 s X W) * G X W) V ξ, ξ⟫ ∧ ⟪diffMatrix γ (fun (W : Vel (3 : ℕ)) ↦ B'.M s X W
    + √(B'.M1 s X W) * G X W) V ξ, ξ⟫ ≤ (3 / 2 : ℝ) * ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫) {ε₀ : ℝ}
    (hε₀ : (0 : ℝ) < ε₀) (hε₁ : ε₀ ≤ (1 : ℝ)) {B' : Background} (hB : B.Sibling B')
    {W1 : ℝ → MacroField} {T : ℝ} {Ft : ℝ → PhaseFn}
    (hsol : IsAugmentedSolutionOn H B' ε₀ (0 : ℝ) W1 T Ft) {ψ : ℝ → PhaseFn}
    (hψ : ContDiff ℝ ∞ fun (p : ℝ × Vel (3 : ℕ) × Vel (3 : ℕ)) ↦ ψ p.1 p.2.1 p.2.2)
    (hsub : IsLandauSubsolution (landau γ hγ hc ht) B' ε₀ T (fun (s : ℝ) (X V : Vel (3 : ℕ)) ↦ B'.M
    s X V + √(B'.M1 s X V) * Ft s X V) ψ) {s₁ : ℝ} (hs₁ : s₁ ∈ Ico (0 : ℝ) T)
    (hsA : ∀ s ∈ Ico (0 : ℝ) T, ykL Wt B' P s (Ft s) ≤ ζA)
    (hs0 : ∀ s ∈ Ico (0 : ℝ) T, ykL Wt B' P s (Ft s) ≤ ζ₀) (hr : B'.r = B.r)
    (hω : (0 : ℝ) ≤ omega γ B.r) {E : ℝ} (hE : E = ε₀⁻¹ * rexp (omega γ B.r * s₁)) {lam : ℝ}
    (hlam : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), (0 : ℝ) ≤ s → ∀ (G : PhaseFn),
    IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s P.ν kL (etaBar B.r) G ≤ ζA → ∀ e ∈ Icc (1 : ℝ) E,
    ∀ (X V : Vel (3 : ℕ)), e * collision γ (fun (W : Vel (3 : ℕ)) ↦ B'.M s X W + √(B'.M1 s X W) * G
    X W) (cmpWeight p X) V < lam * cmpWeight p X V + (fderiv ℝ (fun (Y : Vel (3 : ℕ)) ↦ cmpWeight p
    Y V) X : Vel (3 : ℕ) → ℝ) (B'.cx • X + V) + (fderiv ℝ (cmpWeight p X) V : Vel (3 : ℕ) → ℝ)
    (B'.cv • V)) {Φ : Vel (3 : ℕ) × Vel (3 : ℕ) → ℝ}
    (hΦ : Φ = fun (z : Vel (3 : ℕ) × Vel (3 : ℕ)) ↦ cmpWeight p z.1 z.2) {κ : ℝ} (hκ : (0 : ℝ) < κ)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) s₁) {z : Vel (3 : ℕ) × Vel (3 : ℕ)}
    (hz0 : B'.M s z.1 z.2 + √(B'.M1 s z.1 z.2) * Ft s z.1 z.2 - ψ s z.1 z.2 + κ * rexp (lam * s) * Φ
    z = (0 : ℝ))
    (hbefore : ∀ s' ∈ Ico (0 : ℝ) s, ∀ (z' : Vel (3 : ℕ) × Vel (3 : ℕ)), (0 : ℝ) < B'.M s' z'.1 z'.2
    + √(B'.M1 s' z'.1 z'.2) * Ft s' z'.1 z'.2 - ψ s' z'.1 z'.2 + κ * rexp (lam * s') * Φ z')
    (hat : ∀ (z' : Vel (3 : ℕ) × Vel (3 : ℕ)), (0 : ℝ) ≤ B'.M s z'.1 z'.2 + √(B'.M1 s z'.1 z'.2) *
    Ft s z'.1 z'.2 - ψ s z'.1 z'.2 + κ * rexp (lam * s) * Φ z') : False := by
  subst hΦ hE
  set E : ℝ := ε₀⁻¹ * rexp (omega γ B.r * s₁) with hE
  set Φ : Vel (3 : ℕ) × Vel (3 : ℕ) → ℝ := fun (z : Vel (3 : ℕ) × Vel (3 : ℕ)) ↦ cmpWeight p z.1 z.2
      with hΦ
  set X := z.1
  set V := z.2
  have hsI : s ∈ Ioo 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 hs₁.2⟩
  have hsC : s ∈ Ico 0 T := ⟨hs.1.le, hsI.2⟩
  have hreg := hsol.1 s hsC
  set κ' := κ * Real.exp (lam * s) with hκ'
  have hκ'0 : 0 < κ' := mul_pos hκ (Real.exp_pos _)
  -- `e = ε_s⁻¹ ∈ [1, E]`
  set e := (B'.eps (landau γ hγ hc ht) ε₀ s)⁻¹ with he
  have heps : B'.eps (landau γ hγ hc ht) ε₀ s = ε₀ * Real.exp (-(omega γ B.r * s)) := by
    simp [Background.eps, hr]
  have he' : e = ε₀⁻¹ * Real.exp (omega γ B.r * s) := by
    rw [he, heps, mul_inv, ← Real.exp_neg, neg_neg]
  have heI : e ∈ Icc (1 : ℝ) E := by
    rw [he']
    constructor
    · have h1 : 1 ≤ ε₀⁻¹ := one_le_inv_iff₀.2 ⟨hε₀, hε₁⟩
      have h2 : 1 ≤ Real.exp (omega γ B.r * s) := Real.one_le_exp (mul_nonneg hω hs.1.le)
      exact one_le_mul_of_one_le_of_one_le h1 h2
    · rw [hE]; gcongr; exact hs.2
  have he0 : 0 < e := lt_of_lt_of_le one_pos heI.1
  -- the barrier, the equation and the subsolution at `(s, X, V)`
  have hbar' := hlam B' hB s hs.1.le (Ft s) hreg (hsA s hsC) e heI X V
  obtain ⟨d, hd, hdeq⟩ := cmp_selfSimilar_pointwise H hsol hsI X V
  have hsub' := hsub s hsI X V
  simp only [landau_Q] at hsub'
  -- smoothness of the slices
  have cY : ∀ {f : ℝ × Vel 3 × Vel 3 → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun Y ↦ f (s, Y, V)) := fun hf ↦
    hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have cW : ∀ {f : ℝ × Vel 3 × Vel 3 → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun W ↦ f (s, X, W)) := fun hf ↦
    hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have cMY : ContDiff ℝ ∞ (fun Y ↦ B'.M s Y V) :=
    cY (f := fun p : ℝ × Vel 3 × Vel 3 ↦ B'.M p.1 p.2.1 p.2.2) B'.contDiff_M
  have cqY : ContDiff ℝ ∞ (fun Y ↦ √(B'.M1 s Y V)) :=
    cY (f := fun p : ℝ × Vel 3 × Vel 3 ↦ √(B'.M1 p.1 p.2.1 p.2.2)) B'.contDiff_sqrtM1
  have cMW : ContDiff ℝ ∞ (fun W ↦ B'.M s X W) :=
    cW (f := fun p : ℝ × Vel 3 × Vel 3 ↦ B'.M p.1 p.2.1 p.2.2) B'.contDiff_M
  have cqW : ContDiff ℝ ∞ (fun W ↦ √(B'.M1 s X W)) :=
    cW (f := fun p : ℝ × Vel 3 × Vel 3 ↦ √(B'.M1 p.1 p.2.1 p.2.2)) B'.contDiff_sqrtM1
  have cTY : ContDiff ℝ ∞ (fun Y ↦ Ft s Y V) := (cmp_slice_contDiff hreg.1).1 V
  have cTW : ContDiff ℝ ∞ (fun W ↦ Ft s X W) := (cmp_slice_contDiff hreg.1).2 X
  have cFY : ContDiff ℝ ∞ (fun Y ↦ B'.M s Y V + √(B'.M1 s Y V) * Ft s Y V) :=
    ContDiff.add (f := fun Y ↦ B'.M s Y V) (g := fun Y ↦ √(B'.M1 s Y V) * Ft s Y V) cMY
      (ContDiff.mul (f := fun Y ↦ √(B'.M1 s Y V)) (g := fun Y ↦ Ft s Y V) cqY cTY)
  have cFW : ContDiff ℝ ∞ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W) :=
    ContDiff.add (f := fun W ↦ B'.M s X W) (g := fun W ↦ √(B'.M1 s X W) * Ft s X W) cMW
      (ContDiff.mul (f := fun W ↦ √(B'.M1 s X W)) (g := fun W ↦ Ft s X W) cqW cTW)
  have cψY : ContDiff ℝ ∞ (fun Y ↦ ψ s Y V) :=
    cY (f := fun p : ℝ × Vel 3 × Vel 3 ↦ ψ p.1 p.2.1 p.2.2) hψ
  have cψW : ContDiff ℝ ∞ (fun W ↦ ψ s X W) :=
    cW (f := fun p : ℝ × Vel 3 × Vel 3 ↦ ψ p.1 p.2.1 p.2.2) hψ
  have cΦY : ContDiff ℝ ∞ (fun Y ↦ cmpWeight p Y V) := contDiff_bracket.mul contDiff_const
  have cΦW : ContDiff ℝ ∞ (cmpWeight p X) :=
    contDiff_const.mul (contDiff_bracket_rpow (-p))
  have h2 : ∀ {f : Vel 3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun hf ↦
    hf.of_le (WithTop.coe_le_coe.2 le_top)
  -- `w(s, ·)` is minimal at `z`: the gradients vanish
  have hmin : ∀ z', B'.M s z.1 z.2 + √(B'.M1 s z.1 z.2) * Ft s z.1 z.2 - ψ s z.1 z.2 +
      κ' * Φ z ≤ B'.M s z'.1 z'.2 + √(B'.M1 s z'.1 z'.2) * Ft s z'.1 z'.2 - ψ s z'.1 z'.2 +
        κ' * Φ z' := fun z' ↦ by
    have := hat z'; rw [hκ']; linarith
  have hminY : IsLocalMin (fun Y ↦ (B'.M s Y V + √(B'.M1 s Y V) * Ft s Y V) - ψ s Y V +
      κ' * cmpWeight p Y V) X := Filter.Eventually.of_forall fun Y ↦ hmin (Y, V)
  have hminW : IsLocalMin (fun W ↦ (B'.M s X W + √(B'.M1 s X W) * Ft s X W) - ψ s X W +
      κ' * cmpWeight p X W) V := Filter.Eventually.of_forall fun W ↦ hmin (X, W)
  have dfY : HasFDerivAt (fun Y ↦ (B'.M s Y V + √(B'.M1 s Y V) * Ft s Y V) - ψ s Y V +
      κ' * cmpWeight p Y V) (fderiv ℝ (fun Y ↦ B'.M s Y V + √(B'.M1 s Y V) * Ft s Y V) X -
        fderiv ℝ (fun Y ↦ ψ s Y V) X + κ' • fderiv ℝ (fun Y ↦ cmpWeight p Y V) X) X :=
    ((cFY.differentiable (by simp) X).hasFDerivAt.sub
      (cψY.differentiable (by simp) X).hasFDerivAt).add
      ((cΦY.differentiable (by simp) X).hasFDerivAt.const_mul κ')
  have dfW : HasFDerivAt (fun W ↦ (B'.M s X W + √(B'.M1 s X W) * Ft s X W) - ψ s X W +
      κ' * cmpWeight p X W) (fderiv ℝ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W) V -
        fderiv ℝ (fun W ↦ ψ s X W) V + κ' • fderiv ℝ (cmpWeight p X) V) V :=
    ((cFW.differentiable (by simp) V).hasFDerivAt.sub
      (cψW.differentiable (by simp) V).hasFDerivAt).add
      ((cΦW.differentiable (by simp) V).hasFDerivAt.const_mul κ')
  have hY0 := congrArg (fun L ↦ L (B'.cx • X + V)) (dfY.fderiv.symm.trans hminY.fderiv_eq_zero)
  have hW0 := congrArg (fun L ↦ L (B'.cv • V)) (dfW.fderiv.symm.trans hminW.fderiv_eq_zero)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, zero_apply] at hY0 hW0
  -- the time derivative at the first touching time is `≤ 0`
  have hψτ : HasDerivAt (fun τ ↦ ψ τ X V) (deriv (fun τ ↦ ψ τ X V) s) s :=
    ((hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt
  have hΦτ : HasDerivAt (fun τ ↦ κ * Real.exp (lam * τ) * Φ z)
      (κ * (Real.exp (lam * s) * (lam * 1)) * Φ z) s :=
    (((((hasDerivAt_id s).const_mul lam).exp).const_mul κ).mul_const (Φ z))
  have hw := (hd.sub hψτ).add hΦτ
  have htime := Toolkit.Calculus.HasDerivAt.nonpos_of_pos_left hw hz0 (by
    filter_upwards [Ioo_mem_nhdsLT hs.1] with τ hτ
    exact hbefore τ ⟨hτ.1.le, hτ.2⟩ z)
  -- the second-order term: `Q(F, F) − Q(F, ψ) + κ'Q(F, Φ) ≥ 0`
  set Fs : Vel 3 → ℝ := fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W with hFs
  have hFS : IsSchwartzFn Fs := by
    obtain ⟨φ₁, h₁⟩ := B'.isSchwartzFn_M s X
    obtain ⟨φ₂, h₂⟩ := B'.isSchwartzFn_sqrtM1_mul s X (hreg.schwartzFn X)
    exact ⟨φ₁ + φ₂, funext fun W ↦ by
      rw [show (φ₁ + φ₂) W = φ₁ W + φ₂ W from rfl, congrFun h₁ W, congrFun h₂ W]⟩
  obtain ⟨φ, hφ⟩ := hFS
  have hγ' : -1 < γ := by linarith
  set A : Vel 3 →L[ℝ] Vel 3 := diffCLM γ φ V with hAdef
  have hAeq : ∀ ξ, diffMatrix γ Fs V ξ = A ξ := fun ξ ↦ by
    rw [← hφ]; exact diffMatrix_eq_diffCLM hγ' φ V ξ
  have hFd : Differentiable ℝ Fs := hφ ▸ φ.differentiable
  have hfm : AEStronglyMeasurable Fs := hFd.continuous.aestronglyMeasurable
  have hfi' : Integrable fun w ↦ (1 + ‖w - 0‖) ^ (γ + 2) * Fs w := by
    rw [← hφ]; simpa using integrable_weight_mul_schwartz φ (by linarith)
  have hAs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y ↦ by
    rw [← hAeq, ← hAeq]; exact inner_diffMatrix_comm (by linarith) hfm hfi' V x y
  have hApos : ∀ ξ, 0 ≤ ⟪A ξ, ξ⟫ := fun ξ ↦ by
    have hMS := B'.isSchwartzFn_M s X
    have ha : 0 ≤ ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ := by
      unfold diffMatrix
      rw [real_inner_comm, ← integral_inner (lwp_integrable_kernel hγ hadm.le_two hMS V ξ)]
      refine integral_nonneg fun vs ↦ ?_
      rw [real_inner_smul_right, real_inner_comm]
      have hMn : 0 ≤ B'.M s X vs := by
        rw [B'.M_eq_mu]; exact (maxwellian_pos one_pos (by norm_num) _).le
      exact mul_nonneg hMn (inner_kernel_self_nonneg γ _ ξ)
    have := (hpar B' hB s hs.1.le (Ft s) hreg (hs0 s hsC) X V ξ).1
    rw [← hAeq]; linarith
  have hHess := cmp_trace_hess_nonneg hAs hApos
    (h2 ((cFW.sub cψW).add (contDiff_const.mul cΦW))) hminW
  have hcF := cmp_collision_D2 hγ ⟨φ, hφ⟩ (h2 cFW) V
  have hcψ := cmp_collision_D2 hγ ⟨φ, hφ⟩ (h2 cψW) V
  have hcΦ := cmp_collision_D2 hγ ⟨φ, hφ⟩ (h2 cΦW) V
  have hcomb : ∀ j, fderiv ℝ (fun x ↦ fderiv ℝ (fun W ↦ Fs W - ψ s X W +
      κ' * cmpWeight p X W) x (EuclideanSpace.basisFun (Fin 3) ℝ j)) V
      (A (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
      fderiv ℝ (fun x ↦ fderiv ℝ Fs x (EuclideanSpace.basisFun (Fin 3) ℝ j)) V
        (diffMatrix γ Fs V (EuclideanSpace.basisFun (Fin 3) ℝ j)) -
      fderiv ℝ (fun x ↦ fderiv ℝ (fun W ↦ ψ s X W) x (EuclideanSpace.basisFun (Fin 3) ℝ j))
        V (diffMatrix γ Fs V (EuclideanSpace.basisFun (Fin 3) ℝ j)) +
      κ' * fderiv ℝ (fun x ↦ fderiv ℝ (cmpWeight p X) x
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) V
        (diffMatrix γ Fs V (EuclideanSpace.basisFun (Fin 3) ℝ j)) := fun j ↦ by
    rw [hAeq]; exact cmp_fderiv_fderiv_comb (h2 cFW) (h2 cψW) (h2 cΦW) κ' V _ _
  simp_rw [hcomb, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hHess
  have hw0 : Fs V - ψ s X V + κ' * cmpWeight p X V = 0 := by
    have := hz0; rw [hκ'] at *; simpa [hFs, hΦ] using this
  have hQsum : 0 ≤ collision γ Fs Fs V - collision γ Fs (ψ s X) V +
      κ' * collision γ Fs (cmpWeight p X) V := by
    rw [hcF, hcψ, hcΦ]
    have : (Fs V - ψ s X V + κ' * cmpWeight p X V) * divergence (drift γ Fs) V = 0 := by
      rw [hw0, zero_mul]
    linarith only [hHess, this]
  -- conclude
  have hΦz : Φ z = cmpWeight p X V := rfl
  have hbar2 : κ' * (e * collision γ Fs (cmpWeight p X) V) < κ' * (lam * cmpWeight p X V +
      fderiv ℝ (fun Y ↦ cmpWeight p Y V) X (B'.cx • X + V) +
      fderiv ℝ (cmpWeight p X) V (B'.cv • V)) := mul_lt_mul_of_pos_left hbar' hκ'0
  have hQe := mul_nonneg he0.le hQsum
  rw [hΦz] at htime
  have hκe : κ * (Real.exp (lam * s) * (lam * 1)) = κ' * lam := by rw [hκ']; ring
  rw [hκe] at htime
  rw [← he] at hdeq hsub'
  linarith only [htime, hdeq, hsub', hY0, hW0, hbar2, hQe]

variable (hγ hc ht B Wt P) in
/-- **Helper: the barrier argument of the comparison principle** (BCGJVY §10.5). For a solution
`F̃` of (10.1) with `g = 0` in the small class and a subsolution `0 ≤ ψ ≤ K M`, on each `[0, s₁]`
there are `Φ > 0` and `λ` such that for every `κ > 0` the function
`w_κ = F − ψ + κ e^{λ s} Φ` (`F = M + M₁^{1/2}F̃`) is continuous on `[0, s₁] × ℝ⁶`, positive
outside a ball, and has no first zero. Ingredients (see `landau_comparison`):
* continuity: `F̃(s, ·)` is equi-Lipschitz on compacts for `s ∈ [0, s₁]` (`phase_pointwise_le`
  applied to `D_{α,β}F̃`, `|α| + |β| = 1`, with `SliceEmb.YkNormSq_Dab_le`) and continuous in `s`;
* positivity at infinity: `M₁^{1/2}|F̃| ≲ µ(V̊)^{1/2}ζ` (`phase_pointwise_le`), `ψ ≤ K M`, and
  `Φ = ⟨X⟩^q ⟨V⟩^{−p}` with `q > 0` (the `C̄_s`-dependence is harmless on `[0, s₁]`);
* no first zero: at such a point `∂_s w_κ ≤ 0`, `∇_{X,V} w_κ = 0`, `∇²_V w_κ ≥ 0`, so
  `Q(F, w_κ) = A[F] : ∇²_V w_κ ≥ 0` (`A[F] ≥ 0` for `ζ` small, `diffMatrix_perturb_le`), while
  `(∂_s + T)w_κ − ε_s⁻¹Q(F, w_κ) ≥ κ(∂_s + T − ε_s⁻¹Q(F, ·))(e^{λs}Φ) > 0` by the subsolution
  property, the equation for `F` (`isPerturbationSolution_iff`) and the choice `p > γ + 3`,
  `λ` large (`Q(F, ⟨V⟩^{−p}) ≤ −c|V|^γ⟨V⟩^{−p}` at large `|V|`).

**Status: proved (2026-11-17).** `Φ = ⟨X⟩⟨V⟩^{−p}` (`cmpWeight`) with `p` large (depending on
`C₀` of Lemma 5.1 and the constant of `∇·b[F]`), `λ` from the supersolution inequality
`cmp_barrier_super` (`ComparisonCoeff.lean`, with `e = ε_s⁻¹ ∈ [1, ε₀⁻¹e^{ωs₁}]`); continuity and
positivity at infinity from `cmp_continuousOn`, `cmp_decay` (`ComparisonCont.lean`); at a first
zero: `∂_s w ≤ 0` (`Toolkit.Calculus.HasDerivAt.nonpos_of_pos_left`), `∇_{X,V}w = 0`,
`tr(A[F]∇²_V w) ≥ 0` (`cmp_trace_hess_nonneg`: second-derivative test and `tr(AH) ≥ 0`), the
non-divergence form `cmp_collision_D2` and the pointwise equation
`cmp_selfSimilar_pointwise`. -/
theorem landau_comparison_barrier (hadm : Admissible γ B.r) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ ε₀, 0 < ε₀ → ε₀ ≤ 1 → ∀ B', B.Sibling B' →
    ∀ W1 T Ft, IsAugmentedSolutionOn H B' ε₀ 0 W1 T Ft →
      (∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) < ζ) →
      ∀ ψ : ℝ → PhaseFn, ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ ψ p.1 p.2.1 p.2.2) →
      (∃ K : ℝ, ∀ s, 0 ≤ s → ∀ X V, 0 ≤ ψ s X V ∧ ψ s X V ≤ K * B'.M s X V) →
      IsLandauSubsolution (landau γ hγ hc ht) B' ε₀ T
        (fun s X V ↦ B'.M s X V + √(B'.M1 s X V) * Ft s X V) ψ →
      ∀ s₁ ∈ Ico 0 T, ∃ Φ : Vel 3 × Vel 3 → ℝ, (∀ z, 0 < Φ z) ∧ ∃ lam : ℝ, ∀ κ, 0 < κ →
        ContinuousOn (fun p : ℝ × (Vel 3 × Vel 3) ↦ B'.M p.1 p.2.1 p.2.2 +
          √(B'.M1 p.1 p.2.1 p.2.2) * Ft p.1 p.2.1 p.2.2 - ψ p.1 p.2.1 p.2.2 +
            κ * Real.exp (lam * p.1) * Φ p.2) (Icc 0 s₁ ×ˢ univ) ∧
        (∃ R, ∀ s ∈ Icc 0 s₁, ∀ z : Vel 3 × Vel 3, R ≤ ‖z‖ → 0 < B'.M s z.1 z.2 +
          √(B'.M1 s z.1 z.2) * Ft s z.1 z.2 - ψ s z.1 z.2 + κ * Real.exp (lam * s) * Φ z) ∧
        ∀ s ∈ Ioc 0 s₁, ∀ z : Vel 3 × Vel 3,
          B'.M s z.1 z.2 + √(B'.M1 s z.1 z.2) * Ft s z.1 z.2 - ψ s z.1 z.2 +
            κ * Real.exp (lam * s) * Φ z = 0 →
          (∀ s' ∈ Ico 0 s, ∀ z' : Vel 3 × Vel 3, 0 < B'.M s' z'.1 z'.2 +
            √(B'.M1 s' z'.1 z'.2) * Ft s' z'.1 z'.2 - ψ s' z'.1 z'.2 +
              κ * Real.exp (lam * s') * Φ z') →
          (∀ z' : Vel 3 × Vel 3, 0 ≤ B'.M s z'.1 z'.2 + √(B'.M1 s z'.1 z'.2) * Ft s z'.1 z'.2 -
            ψ s z'.1 z'.2 + κ * Real.exp (lam * s) * Φ z') → False := by
  obtain ⟨ζA, p, hζA, hp, hbar⟩ := cmp_barrier_super hγ B Wt hadm P.ν_pos P.ν_le_one
  obtain ⟨ζ₀, hζ₀, hζ₀1, hpar⟩ := parabolicity hγ B Wt hadm P.ν P.ν_pos P.ν_le_one
  obtain ⟨Cd, hCd0, hCd⟩ := cmp_decay B Wt P.ν_pos P.ν_le_one (p + 1)
  refine ⟨min (min ζA ζ₀) 1, lt_min (lt_min hζA hζ₀) one_pos, ?_⟩
  intro ε₀ hε₀ hε₁ B' hB W1 T Ft hsol hsmall ψ hψ hψb hsub s₁ hs₁
  have hsA : ∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ ζA := fun s hs ↦
    ((hsmall s hs).le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hs0 : ∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ ζ₀ := fun s hs ↦
    ((hsmall s hs).le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hs1 : ∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ 1 := fun s hs ↦
    (hsmall s hs).le.trans (min_le_right _ _)
  have hr : B'.r = B.r := by simp [Background.r, hB.1]
  have hω : 0 ≤ omega γ B.r := hadm.omega_pos.le
  set E : ℝ := ε₀⁻¹ * Real.exp (omega γ B.r * s₁) with hE
  obtain ⟨lam, hlam⟩ := hbar E
  set Φ : Vel 3 × Vel 3 → ℝ := fun z ↦ cmpWeight p z.1 z.2 with hΦ
  have hΦpos : ∀ z, 0 < Φ z := fun z ↦
    mul_pos (bracket_pos _) (Real.rpow_pos_of_pos (bracket_pos _) _)
  have hsT : ∀ s ∈ Icc 0 s₁, s ∈ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hs₁.2⟩
  refine ⟨Φ, hΦpos, lam, fun κ hκ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact landau_comparison_barrier_step H p hB hsol hψ.continuous hs₁ hs1 lam rfl κ (Φ := Φ)
  · exact landau_comparison_barrier_step2 H hζ₀ hζ₀1 hCd hB hsol hψb hs1 lam rfl hsT hκ (Φ := Φ)
  · -- no first zero
    intro s hs z hz0 hbefore hat
    exact landau_comparison_barrier_final8 H hadm hζ₀ hζ₀1 hpar hε₀ hε₁ hB hsol hψ hsub hs₁ hsA hs0
        hr hω hE hlam hΦ hκ hs hz0 hbefore hat

variable (hγ hc ht B Wt P) in
/-- **Comparison principle** for the self-similar Landau equation (the maximum-principle part of
BCGJVY §10.5): if `F̃` solves (10.1) with `g = 0` (so `F = M + M₁^{1/2}F̃` solves the self-similar
Landau equation, `isPerturbationSolution_iff`) in the small class `‖F̃‖_{Y^{k_L}_{η̄}} < ζ` (so that
`Q(F, ·)` is uniformly parabolic, Lemma 10.5), then every smooth subsolution `0 ≤ ψ ≲ M` of the
equation linearized at `F` with `ψ(0) ≤ F(0)` stays below `F`. (`w = F − ψ` satisfies
`(∂_s + T)w ≥ ε_s⁻¹ Q(F, w)`; at infinity `w ≥ −M₁^{1/2}|F̃| − ψ → 0`.)

**Status: proved (2026-11-17, through `landau_comparison_barrier`).** No uniform-in-time
velocity moments are needed: `‖F̃(s)‖_{Y^{k_L}_{η̄}} < ζ` with `k_L = 22 ≥ 6` gives, by the
pointwise phase-space embedding (`phase_pointwise_le`, below),
`M₁^{1/2}|F̃| ≲ C̄_s^{−3}⟨X⟩^{−3(r−1)} µ(V̊)^{1/2} ζ ≲ µ(V̊)^{1/2} ζ` uniformly in `s`, so
`w = F − ψ ≥ −C µ(V̊)^{1/2}` (with `ψ ≤ K M`); the same bound on `∇F̃` and continuity in `s`
make `w` jointly continuous on `[0, s₁] × ℝ⁶`. Since `w` need not tend to `0` as `|X| → ∞`
(only `ψ ≤ K M` is assumed), the argument uses the barrier `w + κ e^{λ s} ⟨X⟩^q ⟨V⟩^{−p}`
(`q > 0`, `p > γ + 3`): `Q(F, ⟨V⟩^{−p}) ≤ −c|V|^γ⟨V⟩^{−p}` for large `|V|` (as for `F = M`, the
`−c[F]` term `2(γ+3)|·|^γ * F` is beaten by the tangential diffusion), the transport of `⟨X⟩^q`
is `O(|V|⟨X⟩^{q−1})`, and `λ` absorbs bounded velocities. At a first zero of the perturbed `w`
(compactness), `∂_s ≤ 0`, `∇ = 0`, `∇²_V ≥ 0` and `A[F] ≥ 0` (Lemma 10.5, `ζ` small) contradict
the strict inequality; then `κ → 0`. Inputs as for `gaussBarrier_subsolution`, plus the
linearity of `collision` in its second slot. -/
theorem landau_comparison (hadm : Admissible γ B.r) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ ε₀, 0 < ε₀ → ε₀ ≤ 1 → ∀ B', B.Sibling B' →
    ∀ W1 T Ft, IsAugmentedSolutionOn H B' ε₀ 0 W1 T Ft →
      (∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) < ζ) →
      ∀ ψ : ℝ → PhaseFn, ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ ψ p.1 p.2.1 p.2.2) →
      (∃ K : ℝ, ∀ s, 0 ≤ s → ∀ X V, 0 ≤ ψ s X V ∧ ψ s X V ≤ K * B'.M s X V) →
      IsLandauSubsolution (landau γ hγ hc ht) B' ε₀ T
        (fun s X V ↦ B'.M s X V + √(B'.M1 s X V) * Ft s X V) ψ →
      (∀ X V, ψ 0 X V ≤ B'.M 0 X V + √(B'.M1 0 X V) * Ft 0 X V) →
      ∀ s ∈ Ico 0 T, ∀ X V, ψ s X V ≤ B'.M s X V + √(B'.M1 s X V) * Ft s X V := by
  obtain ⟨ζ, hζ, hbar⟩ := landau_comparison_barrier hγ hc ht B Wt P H hadm
  refine ⟨ζ, hζ, fun ε₀ hε₀ hε₁ B' hB W1 T Ft hsol hsmall ψ hψ hψb hsub h0 s hs X V ↦ ?_⟩
  obtain ⟨Φ, hΦ, lam, hw⟩ := hbar ε₀ hε₀ hε₁ B' hB W1 T Ft hsol hsmall ψ hψ hψb hsub s hs
  -- for every `κ > 0`, `F − ψ + κ e^{λ s} Φ > 0`
  have key : ∀ κ, 0 < κ → 0 < B'.M s X V + √(B'.M1 s X V) * Ft s X V - ψ s X V +
      κ * Real.exp (lam * s) * Φ (X, V) := by
    intro κ hκ
    obtain ⟨hcont, ⟨R, hR⟩, htouch⟩ := hw κ hκ
    refine lwp_first_touch (w := fun s z ↦ B'.M s z.1 z.2 + √(B'.M1 s z.1 z.2) * Ft s z.1 z.2 -
      ψ s z.1 z.2 + κ * Real.exp (lam * s) * Φ z) hcont (fun z ↦ ?_) hR htouch s
      ⟨hs.1, le_rfl⟩ (X, V)
    have := h0 z.1 z.2
    have := mul_pos (mul_pos hκ (Real.exp_pos (lam * 0))) (hΦ z)
    linarith
  by_contra hneg
  push Not at hneg
  set d := ψ s X V - (B'.M s X V + √(B'.M1 s X V) * Ft s X V) with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hE := Real.exp_pos (lam * s)
  have hΦ0 := hΦ (X, V)
  have h := key (d / (2 * (Real.exp (lam * s) * Φ (X, V)))) (by positivity)
  have e : d / (2 * (Real.exp (lam * s) * Φ (X, V))) * Real.exp (lam * s) * Φ (X, V) = d / 2 := by
    field_simp
  rw [e] at h
  linarith

/-- `mu w` is bounded above by `1`. -/
theorem lwp_mu_le_one (w : Vel 3) : mu w ≤ 1 := by
  rw [mu_eq_gauss]
  have h1 : (2 * π * (3 / 5) : ℝ) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.two_le_pi]) (by norm_num)
  have h2 : gauss (5 / 6) w ≤ 1 := by
    unfold gauss; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖w‖]
  have h3 : 0 ≤ gauss (5 / 6) w := (Real.exp_pos _).le
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h3 zero_le_one
    _ = 1 := one_mul 1

/-- The barrier is smooth, nonnegative and `≤ c M` for `s ≥ 0`. -/
theorem gaussBarrier_props (Q : CollisionOperator) (B' : Background) {ε₀ c b l a : ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hb : 0 ≤ b) (hl : 0 ≤ l) (ha : 1 ≤ a)
    (hω : 0 ≤ omega Q.γ B'.r) :
    ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ gaussBarrier Q B' ε₀ c b l a p.1 p.2.1 p.2.2) ∧
    ∀ s, 0 ≤ s → ∀ X V, 0 ≤ gaussBarrier Q B' ε₀ c b l a s X V ∧
      gaussBarrier Q B' ε₀ c b l a s X V ≤ c * B'.M s X V := by
  have hMpos : ∀ s X V, 0 < B'.M s X V := fun s X V ↦ by
    rw [B'.M_eq_mu]; exact maxwellian_pos one_pos (by norm_num) _
  constructor
  · have hE : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ (B'.eps Q ε₀ p.1)⁻¹) := by
      unfold Background.eps
      exact (contDiff_const.mul (Real.contDiff_exp.comp
        ((contDiff_const.mul contDiff_fst).neg))).inv fun p ↦ (mul_pos hε₀ (Real.exp_pos _)).ne'
    have hM : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ B'.M p.1 p.2.1 p.2.2 ^ a) :=
      B'.contDiff_M.rpow_const_of_ne fun p ↦ (hMpos _ _ _).ne'
    have hj : ContDiff ℝ ∞ (fun v : Vel 3 ↦ bracket v) := by
      unfold bracket
      exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v ↦ by positivity
    have hJ : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ bracket p.2.1 ^ (-l)) :=
      (hj.rpow_const_of_ne fun v ↦ (by unfold bracket; positivity : 0 < bracket v).ne').comp
        (contDiff_snd.fst)
    exact ((contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_const.sub hE)))).mul hJ).mul hM
  · intro s hs X V
    have hM0 := hMpos s X V
    have hM1 : B'.M s X V ≤ 1 := by rw [B'.M_eq_mu]; exact lwp_mu_le_one _
    have hpow : B'.M s X V ^ a ≤ B'.M s X V := by
      calc B'.M s X V ^ a ≤ B'.M s X V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hM0 hM1 ha
        _ = B'.M s X V := Real.rpow_one _
    have hexp : Real.exp (b * (ε₀⁻¹ - (B'.eps Q ε₀ s)⁻¹)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      refine mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.2 ?_)
      unfold Background.eps
      have h1 : Real.exp (-(omega Q.γ B'.r * s)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      have h2 : 0 < Real.exp (-(omega Q.γ B'.r * s)) := Real.exp_pos _
      rw [inv_le_inv₀ hε₀ (by positivity)]
      nlinarith
    have hJ1 : 1 ≤ bracket X := by
      unfold bracket; exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg X])
    have hJ : bracket X ^ (-l) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by linarith)
    have hJ0 : 0 ≤ bracket X ^ (-l) := Real.rpow_nonneg (by linarith) _
    have hMa0 : 0 ≤ B'.M s X V ^ a := Real.rpow_nonneg hM0.le _
    unfold gaussBarrier
    refine ⟨by positivity, ?_⟩
    calc c * Real.exp (b * (ε₀⁻¹ - (B'.eps Q ε₀ s)⁻¹)) * bracket X ^ (-l) * B'.M s X V ^ a
        ≤ c * 1 * 1 * B'.M s X V := by gcongr
      _ = c * B'.M s X V := by ring

end Augmented

end KineticTheory.Landau.Implosion

end
