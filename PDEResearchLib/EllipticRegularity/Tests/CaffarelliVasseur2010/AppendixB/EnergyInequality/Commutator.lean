import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.EnergyInequality.Dissipation

/-!
# Appendix B, energy bound: the mollified energy flux at a fixed time

Fix a time slice: `g ∈ L² ∩ C_b`, a divergence-free `w ∈ L² ∩ C_b` which is `γ`-Hölder with
constant `M`, and a mollifier `ρ` (supported in `B̄_ε`, `ρ ≤ a`, `|∇ρ| ≤ b`). With
`G = g ∗ ρ` and `F(x) = ∫ g(y)(∇_y[ρ(x − y)] · w(y) − Λ_y[ρ(x − ·)](y)) dy` (the time derivative
of `G` given by the weak formulation), the **Constantin–E–Titi commutator estimate** reads

  `∫ G F ≤ 2 a b M ε^γ |B_ε| ε^{N+1} [g]²_{Ḣ^{1/2}}`   (`integral_mul_flux_le`).

Proof: `F = −div(g w ∗ ρ) − g ∗ Λρ`; the `Λ` term has a sign (`EnergyInequality/Dissipation`); integrating by
parts, `−∫ G div V = ∫ ∇G · V` with `V = (gw) ∗ ρ = r + G W`, `W = w ∗ ρ`; `∫ G ∇G · W = 0`
(`div W = 0`), and `|∇G · r| ≤ 2abMε^γ O²` with `O(x) = ∫_{B̄_ε(x)} |g(y) − g(x)| dy`,
`∫ O² ≤ |B_ε| ε^{N+1} [g]²_{Ḣ^{1/2}}`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal Convolution

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A linear form on `ℝᴺ` in coordinates: `L v = Σ_j v_j L(e_j)`. -/
theorem clm_apply_eq_sum (L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    L v = ∑ j, v j * L (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply]

/-- `∇_y[ρ(x − y)] = −∇ρ(x − y)`. -/
theorem fderiv_reflect {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) (x y v : E) :
    fderiv ℝ (fun y => ρ (x - y)) y v = -fderiv ℝ ρ (x - y) v := by
  have h1 : HasFDerivAt (fun y : E => x - y) (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 : HasFDerivAt (fun y => ρ (x - y)) _ y := (hρ (x - y)).hasFDerivAt.comp y h1
  rw [h2.fderiv]
  simp

/-- `Λ_y[ρ(x − ·)](y) = Λρ(x − y)`. -/
theorem fracLap_reflect (ρ : E → ℝ) (x y : E) :
    fracLap (fun y => ρ (x - y)) y = fracLap ρ (x - y) := by
  unfold fracLap
  congr 1
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [show x - (y + h) = x - y - h by abel, show x - (y - h) = x - y + h by abel]
  ring

/-- The hypotheses on a time slice: the mollifier `ρ` and the data `g`, `w`. -/
structure SliceHyp (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (B M γ ε a b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  cpt : HasCompactSupport ρ
  nonneg : ∀ z, 0 ≤ ρ z
  int_one : ∫ z, ρ z = 1
  supp : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ ε
  dsupp : ∀ z, fderiv ℝ ρ z ≠ 0 → ‖z‖ ≤ ε
  le_a : ∀ z, ρ z ≤ a
  dle_b : ∀ z, ‖fderiv ℝ ρ z‖ ≤ b
  g_cont : Continuous g
  g_bdd : ∀ y, |g y| ≤ B
  g_L2 : MemLp g 2 volume
  w_cont : Continuous w
  w_bdd : ∀ y, ‖w y‖ ≤ B
  w_L2 : ∀ j, MemLp (fun y => w y j) 2 volume
  holder : ∀ x y, ‖w x - w y‖ ≤ M * ‖x - y‖ ^ γ
  div_free : ∀ f : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∫ y, fderiv ℝ f y (w y) = 0
  ε_pos : 0 < ε
  M_nonneg : 0 ≤ M
  γ_nonneg : 0 ≤ γ


/-- The convolution `(u ∗ ρ)(x) = ∫ u(y) ρ(x − y) dy`. -/
def cv (ρ u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y, u y * ρ (x - y)

/-- The mollified flux `F(x) = ∫ g(y)(∇_y[ρ(x − y)] · w(y) − Λ_y[ρ(x − ·)](y)) dy`. -/
def flux (ρ g : EuclideanSpace ℝ (Fin N) → ℝ)
    (w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    ℝ :=
  ∫ y, g y * (fderiv ℝ (fun y => ρ (x - y)) y (w y) - fracLap (fun y => ρ (x - y)) y)

/-- The indicator `χ_ε` of the closed ball `B̄_ε(0)`. -/
def chi (ε : ℝ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε).indicator (fun _ => (1 : ℝ)) z

/-- The local oscillation `O(x) = ∫_{|y − x| ≤ ε} |g(y) − g(x)| dy`. -/
def osc (ε : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y, chi ε (x - y) * |g y - g x|

/-- The basis vector `e_j`. -/
def bv (j : Fin N) : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1

theorem chi_nonneg (ε : ℝ) (z : E) : 0 ≤ chi ε z := by
  unfold chi; by_cases hz : z ∈ closedBall (0 : E) ε <;> simp [hz]

theorem chi_le_one (ε : ℝ) (z : E) : chi ε z ≤ 1 := by
  unfold chi; by_cases hz : z ∈ closedBall (0 : E) ε <;> simp [hz]

theorem chi_eq_one {ε : ℝ} {z : E} (hz : ‖z‖ ≤ ε) : chi ε z = 1 := by
  unfold chi; rw [indicator_of_mem (by simpa using hz)]

theorem measurable_chi (ε : ℝ) : Measurable (chi (N := N) ε) :=
  measurable_const.indicator measurableSet_closedBall

theorem integrable_chi (ε : ℝ) : Integrable (chi (N := N) ε) :=
  (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).integrable_indicator
    measurableSet_closedBall

theorem integral_chi (ε : ℝ) :
    ∫ z, chi (N := N) ε z = (volume (closedBall (0 : E) ε)).toReal := by
  unfold chi
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def]

theorem chi_sq (ε : ℝ) (z : E) : chi ε z ^ 2 = chi ε z := by
  unfold chi; by_cases hz : z ∈ closedBall (0 : E) ε <;> simp [hz]

namespace SliceHyp

variable {ρ g : EuclideanSpace ℝ (Fin N) → ℝ}
  {w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {B M γ ε a b : ℝ}
  (h : SliceHyp ρ g w B M γ ε a b)

include h

theorem B_nonneg : 0 ≤ B := (abs_nonneg _).trans (h.g_bdd 0)

theorem a_nonneg : 0 ≤ a := (h.nonneg 0).trans (h.le_a 0)

theorem b_nonneg : 0 ≤ b := (norm_nonneg _).trans (h.dle_b 0)

theorem integrable_ρ : Integrable ρ := testFn_integrable h.smooth h.cpt

theorem differentiable_ρ : Differentiable ℝ ρ := h.smooth.differentiable (by simp)

/-- `y ↦ ∂_vρ(y)` is continuous, compactly supported and integrable. -/
theorem integrable_dρ (v : E) : Integrable (fun z => fderiv ℝ ρ z v) :=
  ((h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (h.cpt.fderiv_apply (𝕜 := ℝ) v)

theorem continuous_dρ (v : E) : Continuous (fun z => fderiv ℝ ρ z v) :=
  (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

omit h in
/-- `y ↦ u(y) k(x − y)` is integrable for `u` bounded continuous and `k ∈ L¹`. -/
theorem integrable_mul_sub {u k : E → ℝ} (hu : Continuous u) {c : ℝ} (hc : ∀ y, |u y| ≤ c)
    (hk : Integrable k) (x : E) : Integrable (fun y => u y * k (x - y)) :=
  (hk.comp_sub_left x).bdd_mul hu.aestronglyMeasurable (ae_of_all _ fun y => hc y)

/-- The components of `w` are bounded. -/
theorem w_comp_bdd (j : Fin N) (y : E) : |w y j| ≤ B := by
  refine le_trans ?_ (h.w_bdd y)
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (w y) j

theorem continuous_w_comp (j : Fin N) : Continuous (fun y => w y j) :=
  (PiLp.continuous_apply 2 _ j).comp h.w_cont

theorem gw_bdd (j : Fin N) (y : E) : |g y * w y j| ≤ B * B := by
  rw [abs_mul]; exact mul_le_mul (h.g_bdd y) (h.w_comp_bdd j y) (abs_nonneg _) h.B_nonneg

theorem continuous_gw (j : Fin N) : Continuous (fun y => g y * w y j) :=
  h.g_cont.mul (h.continuous_w_comp j)

theorem memLp_gw (j : Fin N) : MemLp (fun y => g y * w y j) 2 volume :=
  ((h.w_L2 j).const_mul B).of_le (h.continuous_gw j).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h.B_nonneg]
      exact mul_le_mul_of_nonneg_right (h.g_bdd y) (abs_nonneg _))

/-! ### The mollified quantities and their derivatives -/

/-- Convolutions with `ρ` of continuous functions are `C²`. -/
theorem contDiff_conv {u : E → ℝ} (hu : Continuous u) :
    ContDiff ℝ 2 (fun x => ∫ y, u y * ρ (x - y)) := by
  have e : u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ = fun x => ∫ y, u y * ρ (x - y) := by
    ext x; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← e]
  exact h.cpt.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (n := 2)
    hu.locallyIntegrable (h.smooth.of_le (by exact_mod_cast le_top))

theorem differentiable_conv {u : E → ℝ} (hu : Continuous u) :
    Differentiable ℝ (fun x => ∫ y, u y * ρ (x - y)) :=
  (h.contDiff_conv hu).differentiable (by norm_num)

/-- `∂_v(u ∗ ρ)(x) = ∫ u(y) ∂_vρ(x − y) dy`. -/
theorem fderiv_conv {u : E → ℝ} (hu : Continuous u) (x v : E) :
    fderiv ℝ (fun x => ∫ y, u y * ρ (x - y)) x v = ∫ y, u y * fderiv ℝ ρ (x - y) v := by
  have e : u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ = fun x => ∫ y, u y * ρ (x - y) := by
    ext x; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← e, (h.cpt.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hu.locallyIntegrable (h.smooth.of_le (by simp)) x).fderiv,
    convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hu.locallyIntegrable
      (h.cpt.fderiv ℝ) (h.smooth.continuous_fderiv (by simp)) x v]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem continuous_fderiv_conv {u : E → ℝ} (hu : Continuous u) (v : E) :
    Continuous (fun x => fderiv ℝ (fun x => ∫ y, u y * ρ (x - y)) x v) :=
  ((h.contDiff_conv hu).continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- `u ∗ ρ ∈ L²` for `u ∈ L²`. -/
theorem memLp_conv' {u : E → ℝ} (hu : MemLp u 2 volume) :
    MemLp (fun x => ∫ y, u y * ρ (x - y)) 2 volume :=
  (memLp_conv hu h.integrable_ρ).1

/-- `∂_v(u ∗ ρ) ∈ L²` for `u ∈ L²` continuous. -/
theorem memLp_fderiv_conv {u : E → ℝ} (hu : Continuous u) (hu2 : MemLp u 2 volume) (v : E) :
    MemLp (fun x => fderiv ℝ (fun x => ∫ y, u y * ρ (x - y)) x v) 2 volume := by
  simp_rw [h.fderiv_conv hu]
  exact (memLp_conv hu2 (h.integrable_dρ v)).1

/-- `|u ∗ ρ| ≤ c` for `|u| ≤ c`. -/
theorem abs_conv_le {u : E → ℝ} {c : ℝ} (hc : ∀ y, |u y| ≤ c) (x : E) :
    |∫ y, u y * ρ (x - y)| ≤ c := by
  calc |∫ y, u y * ρ (x - y)| ≤ ∫ y, c * ρ (x - y) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((h.integrable_ρ.comp_sub_left x).const_mul c)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg _)]
        exact mul_le_mul_of_nonneg_right (hc y) (h.nonneg _)
    _ = c := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun z => ρ z) volume x, h.int_one,
          mul_one]

/-! ### The flux in divergence form -/

/-- `∇ρ(x − y)` applied to `w(y)`, times `g(y)`, is integrable in `y`. -/
theorem integrable_g_dρ_w (x : E) : Integrable (fun y => g y * fderiv ℝ ρ (x - y) (w y)) := by
  refine Integrable.mono' (((testFn_integrable_fderiv h.smooth h.cpt).norm.comp_sub_left x).const_mul
    (B * B)) (h.g_cont.mul (((h.smooth.continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).clm_apply h.w_cont)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |g y| * |fderiv ℝ ρ (x - y) (w y)| ≤ B * (‖fderiv ℝ ρ (x - y)‖ * B) := by
        refine mul_le_mul (h.g_bdd y) ?_ (abs_nonneg _) h.B_nonneg
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ ρ (x - y)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (h.w_bdd y) (norm_nonneg _))
    _ = B * B * ‖fderiv ℝ ρ (x - y)‖ := by ring

/-- **Divergence form of the flux**: `F = −Σ_j ∂_j((g w_j) ∗ ρ) − g ∗ Λρ`. -/
theorem flux_eq (hN : 1 ≤ N) (x : E) :
    flux ρ g w x = -(∑ j, fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) - cv (fracLap ρ) g x := by
  have hΛ := integrable_fracLap hN h.smooth h.cpt
  have i1 := h.integrable_g_dρ_w x
  have i2 : Integrable (fun y => g y * fracLap ρ (x - y)) :=
    integrable_mul_sub h.g_cont h.g_bdd hΛ x
  have e1 : flux ρ g w x =
      -(∫ y, g y * fderiv ℝ ρ (x - y) (w y)) - ∫ y, g y * fracLap ρ (x - y) := by
    unfold flux
    simp_rw [fderiv_reflect h.differentiable_ρ, fracLap_reflect]
    rw [← integral_neg, ← integral_sub (f := fun y => -(g y * fderiv ℝ ρ (x - y) (w y)))
      (g := fun y => g y * fracLap ρ (x - y)) i1.neg i2]
    congr 1; funext y; ring
  rw [e1]
  congr 2
  have e2 : ∀ y, g y * fderiv ℝ ρ (x - y) (w y) =
      ∑ j, (g y * w y j) * fderiv ℝ ρ (x - y) (bv j) := fun y => by
    rw [clm_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [bv]; ring
  simp_rw [e2]
  rw [integral_finsetSum _ (fun j _ => integrable_mul_sub (h.continuous_gw j) (h.gw_bdd j)
    (h.integrable_dρ _) x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (h.fderiv_conv (h.continuous_gw j) x (bv j)).symm

/-! ### `L²` bounds -/

theorem fderiv_cv {u : E → ℝ} (hu : Continuous u) (x v : E) :
    fderiv ℝ (cv ρ u) x v = ∫ y, u y * fderiv ℝ ρ (x - y) v :=
  h.fderiv_conv hu x v

theorem memLp_G : MemLp (cv ρ g) 2 volume := h.memLp_conv' h.g_L2

theorem memLp_dG (v : E) : MemLp (fun x => fderiv ℝ (cv ρ g) x v) 2 volume :=
  h.memLp_fderiv_conv h.g_cont h.g_L2 v

theorem memLp_V (j : Fin N) : MemLp (cv ρ (fun y => g y * w y j)) 2 volume :=
  h.memLp_conv' (h.memLp_gw j)

theorem memLp_dV (j : Fin N) (v : E) :
    MemLp (fun x => fderiv ℝ (cv ρ (fun y => g y * w y j)) x v) 2 volume :=
  h.memLp_fderiv_conv (h.continuous_gw j) (h.memLp_gw j) v

theorem memLp_W (j : Fin N) : MemLp (cv ρ (fun y => w y j)) 2 volume :=
  h.memLp_conv' (h.w_L2 j)

theorem memLp_dW (j : Fin N) (v : E) :
    MemLp (fun x => fderiv ℝ (cv ρ (fun y => w y j)) x v) 2 volume :=
  h.memLp_fderiv_conv (h.continuous_w_comp j) (h.w_L2 j) v

theorem memLp_L (hN : 1 ≤ N) : MemLp (cv (fracLap ρ) g) 2 volume :=
  (memLp_conv h.g_L2 (integrable_fracLap hN h.smooth h.cpt)).1

theorem G_bdd (x : E) : |cv ρ g x| ≤ B := h.abs_conv_le h.g_bdd x

theorem continuous_G : Continuous (cv ρ g) := (h.contDiff_conv h.g_cont).continuous

/-- The flux is in `L²`, with `‖F‖₂ ≤ Σ_j ‖(g w_j) ∗ ∂_jρ‖₂ + ‖g ∗ Λρ‖₂`. -/
theorem memLp_flux (hN : 1 ≤ N) : MemLp (flux ρ g w) 2 volume ∧
    eLpNorm (flux ρ g w) 2 volume ≤ (∑ j, eLpNorm (fun y => g y * w y j) 2 volume *
      eLpNorm (fun z => fderiv ℝ ρ z (bv j)) 1 volume) +
      eLpNorm g 2 volume * eLpNorm (fracLap ρ) 1 volume := by
  have hfun : flux ρ g w = fun x =>
      -(∑ j, fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) - cv (fracLap ρ) g x :=
    funext (h.flux_eq hN)
  have hs : ∀ j, MemLp (fun x => fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) 2 volume ∧
      eLpNorm (fun x => fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) 2 volume ≤
        eLpNorm (fun y => g y * w y j) 2 volume *
          eLpNorm (fun z => fderiv ℝ ρ z (bv j)) 1 volume := fun j => by
    have := memLp_conv (h.memLp_gw j) (h.integrable_dρ (bv j))
    simp_rw [h.fderiv_cv (h.continuous_gw j)]
    exact this
  have hfs : (fun x => ∑ j, fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) =
      ∑ j, (fun x => fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) := by
    ext x; simp [Finset.sum_apply]
  have hsum : MemLp (fun x => ∑ j, fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) 2 volume := by
    rw [hfs]; exact memLp_finsetSum' (Finset.univ : Finset (Fin N)) (fun j _ => (hs j).1)
  have hL := memLp_conv h.g_L2 (integrable_fracLap hN h.smooth h.cpt)
  rw [hfun]
  refine ⟨hsum.neg.sub hL.1, ?_⟩
  refine (eLpNorm_sub_le hsum.neg.1 hL.1.1 (by norm_num)).trans (add_le_add ?_ hL.2)
  rw [show (-fun x => ∑ j, fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) =
    -(fun x => ∑ j, fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) from rfl, eLpNorm_neg]
  have := eLpNorm_sum_le (μ := (volume : Measure E)) (p := 2) (s := Finset.univ)
    (f := fun j x => fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j))
    (fun j _ => (hs j).1.1) (by norm_num)
  rw [hfs]
  exact this.trans (Finset.sum_le_sum fun j _ => (hs j).2)

/-! ### The commutator -/

/-- `ρ(x − y) ≤ a χ_ε(x − y)`. -/
theorem ρ_le_chi (z : E) : ρ z ≤ a * chi ε z := by
  by_cases hz : ρ z = 0
  · rw [hz]; exact mul_nonneg h.a_nonneg (chi_nonneg _ _)
  · rw [chi_eq_one (h.supp z hz), mul_one]; exact h.le_a z

/-- `‖∇ρ(z)‖ ≤ b χ_ε(z)`. -/
theorem dρ_le_chi (z : E) : ‖fderiv ℝ ρ z‖ ≤ b * chi ε z := by
  by_cases hz : fderiv ℝ ρ z = 0
  · rw [hz, norm_zero]; exact mul_nonneg h.b_nonneg (chi_nonneg _ _)
  · rw [chi_eq_one (h.dsupp z hz), mul_one]; exact h.dle_b z

theorem abs_g_sub_le (x y : E) : |g y - g x| ≤ 2 * B := by
  have := abs_sub (g y) (g x); linarith [h.g_bdd x, h.g_bdd y]

theorem integrable_osc_integrand (x : E) :
    Integrable (fun y => chi ε (x - y) * |g y - g x|) :=
  ((integrable_chi ε).comp_sub_left x).mul_bdd
    ((continuous_abs.comp (h.g_cont.sub continuous_const))).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_abs]; exact h.abs_g_sub_le x y)

omit h in
theorem osc_nonneg (x : E) : 0 ≤ osc ε g x :=
  integral_nonneg fun _ => mul_nonneg (chi_nonneg _ _) (abs_nonneg _)

/-- `∫ ρ(x − y)|g(y) − g(x)| dy ≤ a O(x)`. -/
theorem integral_ρ_abs_le (x : E) : ∫ y, ρ (x - y) * |g y - g x| ≤ a * osc ε g x := by
  rw [osc, ← integral_const_mul]
  refine integral_mono ?_ ((h.integrable_osc_integrand x).const_mul a) fun y => ?_
  · exact (h.integrable_ρ.comp_sub_left x).mul_bdd
      ((continuous_abs.comp (h.g_cont.sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_abs]; exact h.abs_g_sub_le x y)
  · simp only; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.ρ_le_chi _) (abs_nonneg _)

/-- `|g(x) − G(x)| ≤ a O(x)`. -/
theorem abs_g_sub_G_le (x : E) : |g x - cv ρ g x| ≤ a * osc ε g x := by
  have i1 : Integrable (fun y => g y * ρ (x - y)) :=
    integrable_mul_sub h.g_cont h.g_bdd h.integrable_ρ x
  have i2 : Integrable (fun y => g x * ρ (x - y)) := (h.integrable_ρ.comp_sub_left x).const_mul _
  have e : g x - cv ρ g x = -∫ y, (g y - g x) * ρ (x - y) := by
    have this : ∫ y, g x * ρ (x - y) = g x := by
      rw [integral_const_mul, integral_sub_left_eq_self (fun z => ρ z) volume x, h.int_one, mul_one]
    have hsub := integral_sub i1 i2
    rw [this] at hsub
    rw [cv, show (∫ y, (g y - g x) * ρ (x - y)) = ∫ y, (g y * ρ (x - y) - g x * ρ (x - y)) by
      congr 1; funext y; ring, hsub]
    ring
  rw [e, abs_neg]
  refine (abs_integral_le_integral_abs).trans ((le_of_eq ?_).trans (h.integral_ρ_abs_le x))
  congr 1; funext y; rw [abs_mul, abs_of_nonneg (h.nonneg _), mul_comm]

/-- `‖∇G(x)‖ ≤ b O(x)`. -/
theorem norm_dG_le (x : E) : ‖fderiv ℝ (cv ρ g) x‖ ≤ b * osc ε g x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.b_nonneg ((osc_nonneg (ε := ε) (g := g) x)))
    fun v => ?_
  rw [h.fderiv_cv h.g_cont]
  have i1 : Integrable (fun y => g y * fderiv ℝ ρ (x - y) v) :=
    integrable_mul_sub h.g_cont h.g_bdd (h.integrable_dρ v) x
  have i2 : Integrable (fun y => g x * fderiv ℝ ρ (x - y) v) :=
    ((h.integrable_dρ v).comp_sub_left x).const_mul _
  have e : ∫ y, g y * fderiv ℝ ρ (x - y) v = ∫ y, (g y - g x) * fderiv ℝ ρ (x - y) v := by
    have h0 : ∫ y, g x * fderiv ℝ ρ (x - y) v = 0 := by
      rw [integral_const_mul, integral_fderiv_sub_eq_zero h.smooth h.cpt, mul_zero]
    rw [← sub_zero (∫ y, g y * fderiv ℝ ρ (x - y) v), ← h0, ← integral_sub i1 i2]
    congr 1; funext y; ring
  rw [e, Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [osc, ← integral_const_mul, ← integral_mul_const]
  refine integral_mono (i1.sub i2 |>.congr (ae_of_all _ fun y => by simp only [Pi.sub_apply]; ring)).abs
    (((h.integrable_osc_integrand x).const_mul b).mul_const _) fun y => ?_
  simp only
  rw [abs_mul]
  calc |g y - g x| * |fderiv ℝ ρ (x - y) v| ≤ |g y - g x| * (b * chi ε (x - y) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ ρ (x - y)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (h.dρ_le_chi _) (norm_nonneg _))
    _ = b * (chi ε (x - y) * |g y - g x|) * ‖v‖ := by ring

/-- `V_j − G W_j = ∫ (g(y) − G(x))(w_j(y) − w_j(x)) ρ(x − y) dy`. -/
theorem V_sub_GW (j : Fin N) (x : E) :
    cv ρ (fun y => g y * w y j) x - cv ρ g x * cv ρ (fun y => w y j) x =
      ∫ y, (g y - cv ρ g x) * (w y j - w x j) * ρ (x - y) := by
  set c := cv ρ g x
  set d := w x j
  have hρx := h.integrable_ρ.comp_sub_left x
  have i1 : Integrable (fun y => g y * w y j * ρ (x - y)) :=
    integrable_mul_sub (h.continuous_gw j) (h.gw_bdd j) h.integrable_ρ x
  have i2 : Integrable (fun y => c * (w y j * ρ (x - y))) :=
    (integrable_mul_sub (h.continuous_w_comp j) (h.w_comp_bdd j) h.integrable_ρ x).const_mul c
  have i3 : Integrable (fun y => d * (g y * ρ (x - y))) :=
    (integrable_mul_sub h.g_cont h.g_bdd h.integrable_ρ x).const_mul d
  have i4 : Integrable (fun y => c * d * ρ (x - y)) := hρx.const_mul _
  have e : ∀ y, (g y - c) * (w y j - d) * ρ (x - y) =
      g y * w y j * ρ (x - y) - c * (w y j * ρ (x - y)) - d * (g y * ρ (x - y)) +
        c * d * ρ (x - y) := fun y => by ring
  simp_rw [e]
  rw [integral_add (f := fun y => g y * w y j * ρ (x - y) - c * (w y j * ρ (x - y)) -
      d * (g y * ρ (x - y))) (g := fun y => c * d * ρ (x - y)) ((i1.sub i2).sub i3) i4,
    integral_sub (f := fun y => g y * w y j * ρ (x - y) - c * (w y j * ρ (x - y)))
      (g := fun y => d * (g y * ρ (x - y))) (i1.sub i2) i3,
    integral_sub (f := fun y => g y * w y j * ρ (x - y)) (g := fun y => c * (w y j * ρ (x - y)))
      i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self (fun z => ρ z) volume x, h.int_one]
  simp only [cv, c]
  ring

/-- **The remainder** `Σ_j ∂_jG (V_j − G W_j) = ∫ (g(y) − G(x)) ρ(x − y) ∇G(x)·(w(y) − w(x)) dy`. -/
theorem remainder_eq (x : E) :
    ∑ j, fderiv ℝ (cv ρ g) x (bv j) *
        (cv ρ (fun y => g y * w y j) x - cv ρ g x * cv ρ (fun y => w y j) x) =
      ∫ y, (g y - cv ρ g x) * ρ (x - y) * fderiv ℝ (cv ρ g) x (w y - w x) := by
  simp_rw [h.V_sub_GW, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => ?_]
  · congr 1; funext y
    rw [clm_apply_eq_sum (fderiv ℝ (cv ρ g) x) (w y - w x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [bv, PiLp.sub_apply]; ring
  · have hb : ∀ y, |(g y - cv ρ g x) * (w y j - w x j)| ≤ (2 * B) * (2 * B) := fun y => by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by linarith [h.B_nonneg])
      · have := abs_sub (g y) (cv ρ g x); linarith [h.g_bdd y, h.G_bdd x]
      · have := abs_sub (w y j) (w x j); linarith [h.w_comp_bdd j y, h.w_comp_bdd j x]
    exact (integrable_mul_sub ((h.g_cont.sub continuous_const).mul
      ((h.continuous_w_comp j).sub continuous_const)) hb h.integrable_ρ x).const_mul _

/-- **Commutator bound**: `|Σ_j ∂_jG (V_j − G W_j)| ≤ 2abMε^γ O(x)²`. -/
theorem abs_remainder_le (x : E) :
    |∑ j, fderiv ℝ (cv ρ g) x (bv j) *
        (cv ρ (fun y => g y * w y j) x - cv ρ g x * cv ρ (fun y => w y j) x)| ≤
      2 * a * b * M * ε ^ γ * osc ε g x ^ 2 := by
  rw [h.remainder_eq]
  set L := fderiv ℝ (cv ρ g) x
  have hρx := h.integrable_ρ.comp_sub_left x
  have hgx : Integrable (fun y => ρ (x - y) * |g y - g x|) :=
    hρx.mul_bdd ((continuous_abs.comp (h.g_cont.sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_abs]; exact h.abs_g_sub_le x y)
  have hpt : ∀ y, |(g y - cv ρ g x) * ρ (x - y) * L (w y - w x)| ≤
      ‖L‖ * M * ε ^ γ * (ρ (x - y) * |g y - g x| + ρ (x - y) * |g x - cv ρ g x|) := by
    intro y
    by_cases hz : ρ (x - y) = 0
    · rw [hz]; simp
    have hxy : ‖x - y‖ ≤ ε := h.supp _ hz
    have hw : ‖w y - w x‖ ≤ M * ε ^ γ := by
      refine (h.holder y x).trans (mul_le_mul_of_nonneg_left ?_ h.M_nonneg)
      rw [norm_sub_rev]
      exact Real.rpow_le_rpow (norm_nonneg _) hxy h.γ_nonneg
    have hL : |L (w y - w x)| ≤ ‖L‖ * (M * ε ^ γ) := by
      rw [← Real.norm_eq_abs]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    have hg : |g y - cv ρ g x| ≤ |g y - g x| + |g x - cv ρ g x| := by
      have := abs_sub_le (g y) (g x) (cv ρ g x); linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (h.nonneg _)]
    calc |g y - cv ρ g x| * ρ (x - y) * |L (w y - w x)|
        ≤ (|g y - g x| + |g x - cv ρ g x|) * ρ (x - y) * (‖L‖ * (M * ε ^ γ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hg (h.nonneg _)) hL (abs_nonneg _)
            (mul_nonneg (by positivity) (h.nonneg _))
      _ = _ := by ring
  have hi : Integrable (fun y => (g y - cv ρ g x) * ρ (x - y) * L (w y - w x)) := by
    refine Integrable.mono' ((hgx.add (hρx.mul_const _)).const_mul (‖L‖ * M * ε ^ γ))
      ((((h.g_cont.sub continuous_const).mul (h.smooth.continuous.comp
        (continuous_const.sub continuous_id))).mul (L.continuous.comp
          (h.w_cont.sub continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hpt y)
  refine (abs_integral_le_integral_abs).trans ((integral_mono hi.abs
    ((hgx.add (hρx.mul_const _)).const_mul (‖L‖ * M * ε ^ γ)) hpt).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (f := fun y => ρ (x - y) * |g y - g x|)
    (g := fun y => ρ (x - y) * |g x - cv ρ g x|) hgx (hρx.mul_const _), integral_mul_const,
    integral_sub_left_eq_self (fun z => ρ z) volume x, h.int_one, one_mul]
  have h1 := h.integral_ρ_abs_le x
  have h2 := h.abs_g_sub_G_le x
  have h3 := h.norm_dG_le x
  have hO := (osc_nonneg (ε := ε) (g := g) x)
  have hε : 0 ≤ ε ^ γ := Real.rpow_nonneg h.ε_pos.le _
  calc ‖L‖ * M * ε ^ γ * ((∫ y, ρ (x - y) * |g y - g x|) + |g x - cv ρ g x|)
      ≤ (b * osc ε g x) * M * ε ^ γ * (a * osc ε g x + a * osc ε g x) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
          h.M_nonneg) hε) (add_le_add h1 h2)
          (add_nonneg (integral_nonneg fun y => mul_nonneg (h.nonneg _) (abs_nonneg _))
            (abs_nonneg _)) ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg h.b_nonneg hO) h.M_nonneg) hε
    _ = 2 * a * b * M * ε ^ γ * osc ε g x ^ 2 := by ring

/-! ### Cancellations -/

/-- **`div W = 0`** for `W = w ∗ ρ`: `Σ_j ∂_jW_j = 0`. -/
theorem sum_dW_eq_zero (x : E) : ∑ j, fderiv ℝ (cv ρ (fun y => w y j)) x (bv j) = 0 := by
  simp_rw [h.fderiv_cv (h.continuous_w_comp _)]
  rw [← integral_finsetSum _ (fun j _ => integrable_mul_sub (h.continuous_w_comp j)
    (h.w_comp_bdd j) (h.integrable_dρ _) x)]
  have e : ∀ y, ∑ j, w y j * fderiv ℝ ρ (x - y) (bv j) =
      -fderiv ℝ (fun y => ρ (x - y)) y (w y) := by
    intro y; rw [fderiv_reflect h.differentiable_ρ, neg_neg, clm_apply_eq_sum]; rfl
  simp_rw [e]
  have hc : HasCompactSupport (fun y => ρ (x - y)) := by
    have hK := h.cpt.isCompact.image (f := fun z : E => x - z) (by fun_prop)
    refine IsCompact.of_isClosed_subset hK (isClosed_tsupport _) ?_
    exact closure_minimal (fun y hy => ⟨x - y, subset_tsupport _ hy, by simp⟩) hK.isClosed
  rw [integral_neg, h.div_free (fun y => ρ (x - y)) (h.smooth.comp (contDiff_const.sub contDiff_id))
    hc, neg_zero]

/-- **Integration by parts against `W`**: `∫ G ∂_jG W_j = −½ ∫ G² ∂_jW_j`. -/
theorem integral_G_dG_W (j : Fin N) :
    ∫ x, cv ρ g x * fderiv ℝ (cv ρ g) x (bv j) * cv ρ (fun y => w y j) x =
      -(1 / 2) * ∫ x, cv ρ g x * cv ρ g x * fderiv ℝ (cv ρ (fun y => w y j)) x (bv j) := by
  set G := cv ρ g
  set W := cv ρ (fun y => w y j)
  have hGd : Differentiable ℝ G := h.differentiable_conv h.g_cont
  have hWd : Differentiable ℝ W := h.differentiable_conv (h.continuous_w_comp j)
  have hfd : ∀ x, fderiv ℝ (fun x => G x * G x) x (bv j) = 2 * (G x * fderiv ℝ G x (bv j)) := by
    intro x
    have h2 : HasFDerivAt (fun x => G x * G x) _ x := (hGd x).hasFDerivAt.mul (hGd x).hasFDerivAt
    rw [h2.fderiv]; simp; ring
  have hGm : AEStronglyMeasurable G volume := h.continuous_G.aestronglyMeasurable
  have hGb : ∀ᵐ x ∂(volume : Measure E), ‖G x‖ ≤ B := ae_of_all _ fun x => h.G_bdd x
  have i1 : Integrable (fun x => fderiv ℝ (fun x => G x * G x) x (bv j) * W x) := by
    simp_rw [hfd]
    have := ((h.memLp_dG (bv j)).integrable_mul (h.memLp_W j)).bdd_mul hGm hGb
    exact (this.const_mul 2).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  have i2 : Integrable (fun x => G x * G x * fderiv ℝ W x (bv j)) := by
    have := (h.memLp_G.integrable_mul (h.memLp_dW j (bv j))).bdd_mul hGm hGb
    exact this.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  have i3 : Integrable (fun x => G x * G x * W x) := by
    have := (h.memLp_G.integrable_mul (h.memLp_W j)).bdd_mul hGm hGb
    exact this.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x => G x * G x) (g := W) (v := bv j) i1 i2 i3
    (fun x _ => (hGd x).mul (hGd x)) (fun x _ => hWd x)
  simp_rw [hfd] at hibp
  rw [hibp, ← integral_neg, ← integral_const_mul]
  congr 1; funext x; ring

/-- `∫ G (∇G · W) = 0`. -/
theorem integral_G_dG_W_sum :
    ∫ x, cv ρ g x * ∑ j, fderiv ℝ (cv ρ g) x (bv j) * cv ρ (fun y => w y j) x = 0 := by
  have hGm : AEStronglyMeasurable (cv ρ g) volume := h.continuous_G.aestronglyMeasurable
  have hGb : ∀ᵐ x ∂(volume : Measure E), ‖cv ρ g x‖ ≤ B := ae_of_all _ fun x => h.G_bdd x
  have hi : ∀ j, Integrable (fun x => cv ρ g x * fderiv ℝ (cv ρ g) x (bv j) * cv ρ (fun y => w y j) x) :=
    fun j => (((h.memLp_dG (bv j)).integrable_mul (h.memLp_W j)).bdd_mul hGm hGb).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  have hi2 : ∀ j, Integrable (fun x => cv ρ g x * cv ρ g x * fderiv ℝ (cv ρ (fun y => w y j)) x (bv j)) :=
    fun j => ((h.memLp_G.integrable_mul (h.memLp_dW j (bv j))).bdd_mul hGm hGb).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun j _ => hi j]
  simp_rw [h.integral_G_dG_W, ← Finset.mul_sum]
  rw [← integral_finsetSum _ fun j _ => hi2 j]
  simp_rw [← Finset.mul_sum, h.sum_dW_eq_zero]
  simp

/-- **The energy flux**: `∫ G F = ∫ Σ_j ∂_jG (V_j − G W_j) − ∫ G (g ∗ Λρ)`. -/
theorem integral_G_flux (hN : 1 ≤ N) :
    ∫ x, cv ρ g x * flux ρ g w x =
      (∫ x, ∑ j, fderiv ℝ (cv ρ g) x (bv j) *
        (cv ρ (fun y => g y * w y j) x - cv ρ g x * cv ρ (fun y => w y j) x)) -
        ∫ x, cv ρ g x * cv (fracLap ρ) g x := by
  set G := cv ρ g
  have hGm : AEStronglyMeasurable G volume := h.continuous_G.aestronglyMeasurable
  have hGb : ∀ᵐ x ∂(volume : Measure E), ‖G x‖ ≤ B := ae_of_all _ fun x => h.G_bdd x
  have iGdV : ∀ j, Integrable (fun x => G x *
      fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j)) :=
    fun j => h.memLp_G.integrable_mul (h.memLp_dV j (bv j))
  have iGL : Integrable (fun x => G x * cv (fracLap ρ) g x) := h.memLp_G.integrable_mul (h.memLp_L hN)
  have idGV : ∀ j, Integrable (fun x => fderiv ℝ G x (bv j) * cv ρ (fun y => g y * w y j) x) :=
    fun j => (h.memLp_dG (bv j)).integrable_mul (h.memLp_V j)
  have idGGW : ∀ j, Integrable (fun x => G x * fderiv ℝ G x (bv j) * cv ρ (fun y => w y j) x) :=
    fun j => (((h.memLp_dG (bv j)).integrable_mul (h.memLp_W j)).bdd_mul hGm hGb).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  -- step 1: insert the divergence form
  have e1 : ∀ x, G x * flux ρ g w x = -(∑ j, G x * fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j))
      - G x * cv (fracLap ρ) g x := fun x => by rw [h.flux_eq hN, mul_sub, mul_neg, Finset.mul_sum]
  simp_rw [e1]
  rw [integral_sub (f := fun x => -∑ j, G x * fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j))
    (g := fun x => G x * cv (fracLap ρ) g x)
    ((integrable_finsetSum Finset.univ (fun j _ => iGdV j)).neg.congr (ae_of_all _ fun x => by simp)) iGL,
    integral_neg,
    integral_finsetSum _ fun j _ => iGdV j]
  congr 1
  -- step 2: integrate by parts
  have hibp : ∀ j, ∫ x, G x * fderiv ℝ (cv ρ (fun y => g y * w y j)) x (bv j) =
      -∫ x, fderiv ℝ G x (bv j) * cv ρ (fun y => g y * w y j) x := fun j =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (idGV j) (iGdV j)
      (h.memLp_G.integrable_mul (h.memLp_V j))
      (fun x _ => h.differentiable_conv h.g_cont x)
      (fun x _ => h.differentiable_conv (h.continuous_gw j) x)
  simp_rw [hibp, Finset.sum_neg_distrib, neg_neg]
  -- step 3: subtract the cancelling term
  have e2 : ∀ x, ∑ j, fderiv ℝ G x (bv j) *
      (cv ρ (fun y => g y * w y j) x - G x * cv ρ (fun y => w y j) x) =
      ∑ j, fderiv ℝ G x (bv j) * cv ρ (fun y => g y * w y j) x -
        G x * ∑ j, fderiv ℝ G x (bv j) * cv ρ (fun y => w y j) x := fun x => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  simp_rw [e2]
  have iS : Integrable (fun x => G x * ∑ j, fderiv ℝ G x (bv j) * cv ρ (fun y => w y j) x) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; exact integrable_finsetSum Finset.univ fun j _ => idGGW j
  rw [integral_sub (integrable_finsetSum Finset.univ fun j _ => idGV j) iS, h.integral_G_dG_W_sum,
    sub_zero, integral_finsetSum _ fun j _ => idGV j]

/-! ### The oscillation and the `Ḣ^{1/2}` energy -/

omit h in
/-- `(∫ f g)² ≤ ∫ f² ∫ g²`. -/
theorem sq_integral_mul_le {f k : E → ℝ} (hf : MemLp f 2 volume) (hk : MemLp k 2 volume) :
    (∫ x, f x * k x) ^ 2 ≤ (∫ x, f x ^ 2) * ∫ x, k x ^ 2 := by
  rw [integral_sq_eq_eLpNorm hf, integral_sq_eq_eLpNorm hk, ← mul_pow]
  have h1 := (abs_integral_le_integral_abs (f := fun x => f x * k x)).trans
    (integral_abs_mul_le hf hk)
  calc (∫ x, f x * k x) ^ 2 = |∫ x, f x * k x| ^ 2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 2

omit h in
/-- `χ_ε(x − ·) ∈ L²`. -/
theorem memLp_chi_sub (x : E) : MemLp (fun y => chi (N := N) ε (x - y)) 2 volume := by
  have h1 : MemLp (chi (N := N) ε) 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall 1 (Or.inr measure_closedBall_lt_top.ne)
  exact h1.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

omit h in
/-- `χ_ε(z)(g(y) − g(x))² ≤ ε^{N+1} (g(x) − g(y))² |x − y|^{−N−1}` for `z = x − y`. -/
theorem chi_mul_sq_le (hε : 0 < ε) (g : E → ℝ) (x y : E) :
    chi ε (x - y) * (g y - g x) ^ 2 ≤
      ε ^ (N + 1) * ((g x - g y) ^ 2 * ‖x - y‖ ^ (-((N : ℝ) + 1))) := by
  have hk : 0 ≤ ‖x - y‖ ^ (-((N : ℝ) + 1)) := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hxy : ‖x - y‖ ≤ ε
  · rw [chi_eq_one hxy, one_mul]
    rcases (norm_nonneg (x - y)).lt_or_eq with hpos | hzero
    · have e : ‖x - y‖ ^ (-((N : ℝ) + 1)) = (‖x - y‖ ^ (N + 1))⁻¹ := by
        rw [Real.rpow_neg (norm_nonneg _), show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hp : ‖x - y‖ ^ (N + 1) ≤ ε ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg _) hxy _
      have hpp : 0 < ‖x - y‖ ^ (N + 1) := pow_pos hpos _
      rw [e, show (g y - g x) ^ 2 = (g x - g y) ^ 2 by ring]
      have h1 : 1 ≤ ε ^ (N + 1) * (‖x - y‖ ^ (N + 1))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpp, one_mul]; exact hp
      nlinarith [sq_nonneg (g x - g y)]
    · have : x = y := sub_eq_zero.1 (norm_eq_zero.1 hzero.symm)
      subst this; simp
  · have : chi ε (x - y) = 0 := by
      unfold chi; rw [indicator_of_notMem (by simpa using hxy)]
    rw [this, zero_mul]; positivity

/-- **Oscillation vs. `Ḣ^{1/2}`**: `O(x)² ≤ |B_ε| ε^{N+1} ∫ (g(x) − g(y))² |x − y|^{−N−1} dy`. -/
theorem ofReal_osc_sq_le (x : E) :
    ENNReal.ofReal (osc ε g x ^ 2) ≤ ENNReal.ofReal ((volume (closedBall (0 : E) ε)).toReal *
      ε ^ (N + 1)) * ∫⁻ y, ENNReal.ofReal ((g x - g y) ^ 2 * ‖x - y‖ ^ (-((N : ℝ) + 1))) := by
  set V := (volume (closedBall (0 : E) ε)).toReal
  have hchi := memLp_chi_sub (N := N) (ε := ε) x
  have hk : MemLp (fun y => chi ε (x - y) * |g y - g x|) 2 volume := by
    refine (hchi.const_mul (2 * B)).of_le
      ((integrable_osc_integrand h x).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
      abs_of_nonneg (chi_nonneg ε _), abs_of_nonneg (by linarith [h.B_nonneg] : 0 ≤ 2 * B),
      mul_comm (2 * B)]
    exact mul_le_mul_of_nonneg_left (h.abs_g_sub_le x y) (chi_nonneg ε _)
  have e1 : osc ε g x = ∫ y, chi ε (x - y) * (chi ε (x - y) * |g y - g x|) := by
    unfold osc; congr 1; funext y; rw [← mul_assoc, ← sq, chi_sq]
  have hCS := sq_integral_mul_le hchi hk
  rw [← e1] at hCS
  have e2 : ∫ y, chi ε (x - y) ^ 2 = V := by
    simp_rw [chi_sq]; rw [integral_sub_left_eq_self (chi ε) volume x, integral_chi]
  have e3 : ∀ y, (chi ε (x - y) * |g y - g x|) ^ 2 = chi ε (x - y) * (g y - g x) ^ 2 := by
    intro y; rw [mul_pow, chi_sq, sq_abs]
  simp_rw [e3] at hCS
  rw [e2] at hCS
  have hi : Integrable (fun y => chi ε (x - y) * (g y - g x) ^ 2) := by
    have := (memLp_two_iff_integrable_sq hk.1).1 hk
    simpa [e3] using this
  calc ENNReal.ofReal (osc ε g x ^ 2)
      ≤ ENNReal.ofReal (V * ∫ y, chi ε (x - y) * (g y - g x) ^ 2) := ENNReal.ofReal_le_ofReal hCS
    _ = ENNReal.ofReal V * ∫⁻ y, ENNReal.ofReal (chi ε (x - y) * (g y - g x) ^ 2) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_integral_eq_lintegral_ofReal hi
          (ae_of_all _ fun y => mul_nonneg (chi_nonneg _ _) (sq_nonneg _))]
    _ ≤ ENNReal.ofReal V * ∫⁻ y, ENNReal.ofReal (ε ^ (N + 1)) *
          ENNReal.ofReal ((g x - g y) ^ 2 * ‖x - y‖ ^ (-((N : ℝ) + 1))) := by
        gcongr with y
        rw [← ENNReal.ofReal_mul (by have := h.ε_pos; positivity)]
        exact ENNReal.ofReal_le_ofReal (chi_mul_sq_le h.ε_pos g x y)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

/-- `O` is measurable. -/
theorem measurable_osc : Measurable (osc ε g) := by
  have hm : Measurable (fun p : E × E => chi ε (p.1 - p.2) * |g p.2 - g p.1|) := by
    have := measurable_chi (N := N) ε; have := h.g_cont.measurable; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `∫ O² ≤ |B_ε| ε^{N+1} [g]²_{Ḣ^{1/2}}` (and `O² ∈ L¹`). -/
theorem integral_osc_sq_le (hH : halfEnergy g ≠ ⊤) :
    Integrable (fun x => osc ε g x ^ 2) ∧ ∫ x, osc ε g x ^ 2 ≤
      (volume (closedBall (0 : E) ε)).toReal * ε ^ (N + 1) * (halfEnergy g).toReal := by
  set c := (volume (closedBall (0 : E) ε)).toReal * ε ^ (N + 1)
  have hc : 0 ≤ c := by have := h.ε_pos; positivity
  have hl : ∫⁻ x, ENNReal.ofReal (osc ε g x ^ 2) ≤ ENNReal.ofReal c * halfEnergy g := by
    unfold halfEnergy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => h.ofReal_osc_sq_le x
  have hfin : ∫⁻ x, ENNReal.ofReal (osc ε g x ^ 2) < ⊤ :=
    hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH.lt_top)
  have hm : AEStronglyMeasurable (fun x => osc ε g x ^ 2) volume :=
    (h.measurable_osc.pow_const 2).aestronglyMeasurable
  have hi : Integrable (fun x => osc ε g x ^ 2) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact hfin
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hm]
  calc (∫⁻ x, ENNReal.ofReal (osc ε g x ^ 2)).toReal ≤ (ENNReal.ofReal c * halfEnergy g).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH) hl
    _ = c * (halfEnergy g).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

/-! ### The commutator estimate -/

/-- **Constantin–E–Titi estimate on a time slice**:
`∫ G F ≤ 2abMε^γ |B_ε| ε^{N+1} [g]²_{Ḣ^{1/2}}`. -/
theorem integral_mul_flux_le (hN : 1 ≤ N) (hH : halfEnergy g ≠ ⊤) :
    ∫ x, cv ρ g x * flux ρ g w x ≤ 2 * a * b * M * ε ^ γ *
      ((volume (closedBall (0 : E) ε)).toReal * ε ^ (N + 1) * (halfEnergy g).toReal) := by
  rw [h.integral_G_flux hN]
  have hΛ : 0 ≤ ∫ x, cv ρ g x * cv (fracLap ρ) g x :=
    integral_conv_mul_conv_fracLap_nonneg hN h.smooth h.cpt h.g_cont h.g_bdd h.g_L2
  obtain ⟨hi, hle⟩ := h.integral_osc_sq_le hH
  set R : E → ℝ := fun x => ∑ j, fderiv ℝ (cv ρ g) x (bv j) *
    (cv ρ (fun y => g y * w y j) x - cv ρ g x * cv ρ (fun y => w y j) x)
  have hR : Integrable R := by
    refine Integrable.mono' (hi.const_mul (2 * a * b * M * ε ^ γ)) ?_
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.abs_remainder_le x)
    refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_)
    exact ((h.continuous_fderiv_conv h.g_cont (bv j)).mul
      ((h.contDiff_conv (h.continuous_gw j)).continuous.sub (h.continuous_G.mul
        (h.contDiff_conv (h.continuous_w_comp j)).continuous))).aestronglyMeasurable
  have hle2 : ∫ x, R x ≤ ∫ x, 2 * a * b * M * ε ^ γ * osc ε g x ^ 2 :=
    integral_mono hR (hi.const_mul _) fun x => (le_abs_self _).trans (h.abs_remainder_le x)
  rw [integral_const_mul] at hle2
  have hcoef : 0 ≤ 2 * a * b * M * ε ^ γ := by
    have := h.a_nonneg; have := h.b_nonneg; have := h.M_nonneg
    have := Real.rpow_nonneg h.ε_pos.le γ; positivity
  calc (∫ x, R x) - ∫ x, cv ρ g x * cv (fracLap ρ) g x ≤ ∫ x, R x := by linarith
    _ ≤ _ := hle2.trans (mul_le_mul_of_nonneg_left hle hcoef)

end SliceHyp

end CaffarelliVasseur2010
