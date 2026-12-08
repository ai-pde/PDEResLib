import PDEResearchLib.KineticTheory.Landau.Linearized
import PDEResearchLib.KineticTheory.Landau.Scaling

/-!
# Coercivity of the linearized Landau operator

BCGJVY (arXiv 2602.05981) Lemma 6.4 states `∫ L_M g · g ≤ −C̄_γ ‖P_m g‖²_σ` for the local
Maxwellians `M` of the construction, and proves it by the change of variables
`V̊ = (V − Ū)/C̄_s` from the coercivity of `L_μ` at a *fixed* Gaussian `μ`, which is quoted from
Guo [47, Lemma 5] (proved there by compactness; see the paper's footnote 5 and §2.5.2).

We follow exactly this structure:

* `GuoCoercive d γ δ` is Guo's estimate at the normalized Maxwellian `μ = M_{1,0,1}`, taken as a
  **hypothesis**: `δ > 0` and `−∫ (L_μ g) g ≥ δ |(I − P_μ) g|²_σ` for all `g ∈ C²_c(ℝᵈ)`.
  It is a theorem of Guo for `d = 3`, `γ ≥ −3`.
* `GuoCoercive.coercive_maxwellian` (**proved**): the same estimate, with the same `δ`, for every
  Maxwellian `M_{ρ,u,θ}` (`ρ ≥ 0`, `θ > 0`), and `GuoCoercive.integral_linOp_mul_self_le` in the
  paper's form. The transfer uses the exact scaling identities
  - `linOp_affine`: `L_{M_{ρ,u,θ}} g(u + √θ ξ) = ρ θ^{γ/2} L_μ g̃(ξ)`, `g̃ = g(u + √θ ·)`;
  - `sigmaNormSq_affine`: `|G|²_{σ,M_{ρ,u,θ}} = θ^{d/2} ρ θ^{γ/2} |G̃|²_{σ,μ}`;
  - `macroProj_affine`: `(P_{u,θ} g)(u + √θ ξ) = P_{0,1} g̃(ξ)`;
  - `integral_eq_pow_mul_integral_affine`: `∫ F = θ^{d/2} ∫ F(u + √θ ξ) dξ`,
  built on the dilation/translation covariance of `Q` (`KineticTheory/Equations/Landau/Scaling.lean`).

In particular the paper's reference Gaussian `μ = M_{1,0,3/5}` (BCGJVY (2.16)) and its local
Maxwellians are all covered by one hypothesis `GuoCoercive 3 γ δ`.
-/

open MeasureTheory Real Filter

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-! ### Affine changes of velocity variables -/

section Affine

variable {γ : ℝ} {l : ℝ} (a : Vel d)

/-- `∫ F(v) dv = l^d ∫ F(a + l ξ) dξ` for `l > 0`. -/
theorem integral_eq_pow_mul_integral_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hl : 0 < l) (F : Vel d → E) :
    ∫ v, F v = l ^ d • ∫ ξ, F (a + l • ξ) := by
  have h := Measure.integral_comp_smul (volume : Measure (Vel d)) (fun y => F (a + y)) l
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hl] at h
  rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_smul,
    integral_add_left_eq_self (fun v => F v) a]

/-- `Q(f, h)(a + l ξ) = l^{γ+d} Q(f(a + l ·), h(a + l ·))(ξ)`. -/
theorem collision_affine (hl : 0 < l) (f h : Vel d → ℝ) (ξ : Vel d) :
    collision γ f h (a + l • ξ) =
      l ^ (γ + d) * collision γ (fun x => f (a + l • x)) (fun x => h (a + l • x)) ξ := by
  have h1 := collision_comp_smul γ hl (fun y => f (y + a)) (fun y => h (y + a)) ξ
  rw [collision_comp_add_right] at h1
  have e1 : (fun x => f (a + l • x)) = fun x => f (l • x + a) := by funext x; rw [add_comm]
  have e2 : (fun x => h (a + l • x)) = fun x => h (l • x + a) := by funext x; rw [add_comm]
  rw [e1, e2, h1, add_comm (l • ξ) a, ← mul_assoc, ← rpow_add hl, add_neg_cancel, rpow_zero,
    one_mul]

/-- `A[f](a + l ξ) e = l^d l^{γ+2} A[f(a + l ·)](ξ) e`. -/
theorem diffMatrix_affine (hl : 0 < l) (f : Vel d → ℝ) (ξ e : Vel d) :
    diffMatrix γ f (a + l • ξ) e =
      (l ^ d * l ^ (γ + 2)) • diffMatrix γ (fun x => f (a + l • x)) ξ e := by
  have h1 := diffMatrix_comp_smul γ hl (fun y => f (y + a)) ξ e
  rw [diffMatrix_comp_add_right] at h1
  have e1 : (fun x => f (a + l • x)) = fun x => f (l • x + a) := by funext x; rw [add_comm]
  rw [e1, h1, smul_smul, add_comm (l • ξ) a, inv_rpow hl.le]
  have h1 : l ^ d ≠ 0 := pow_ne_zero _ hl.ne'
  have h2 : l ^ (γ + 2) ≠ 0 := (rpow_pos_of_pos hl _).ne'
  field_simp
  simp

/-- `∇[G(a + l ·)](ξ) = l ∇G(a + l ξ)`. -/
theorem gradient_affine (G : Vel d → ℝ) (ξ : Vel d) :
    gradient (fun x => G (a + l • x)) ξ = l • gradient G (a + l • ξ) := by
  have h1 := gradient_comp_smul l (fun y => G (y + a)) ξ
  rw [gradient_comp_add_right] at h1
  have e1 : (fun x => G (a + l • x)) = fun x => G (l • x + a) := by funext x; rw [add_comm]
  rw [e1, h1, add_comm (l • ξ) a]

end Affine

/-! ### The Maxwellian and its projection under `v = u + √θ ξ` -/

section Normalize

variable {γ θ : ℝ} {u : Vel d}

/-- If `0 < θ`, then `(√θ) ^ d` equals `θ ^ ((d : ℝ) / 2)`. -/
theorem sqrt_pow_eq_rpow (hθ : 0 < θ) : (√θ) ^ d = θ ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hθ.le]; ring_nf

/-- If `0 < θ`, then `maxwellian ρ u θ (u + √θ • ξ)` equals `ρ * θ ^ (-(d : ℝ) / 2) * maxwellian 1
0 1 ξ`. -/
theorem maxwellian_affine (hθ : 0 < θ) (ρ : ℝ) (ξ : Vel d) :
    maxwellian ρ u θ (u + √θ • ξ) = ρ * θ ^ (-(d : ℝ) / 2) * maxwellian 1 0 1 ξ := by
  rw [maxwellian_add_smul hθ, stdMaxwellian]

/-- If `0 < θ`, then `sqrtMaxwellian u θ (u + √θ • ξ)` equals `θ ^ (-(d : ℝ) / 4) * sqrtMaxwellian
0 1 ξ`. -/
theorem sqrtMaxwellian_affine (hθ : 0 < θ) (ξ : Vel d) :
    sqrtMaxwellian u θ (u + √θ • ξ) = θ ^ (-(d : ℝ) / 4) * sqrtMaxwellian 0 1 ξ := by
  rw [sqrtMaxwellian, maxwellian_affine hθ, one_mul, Real.sqrt_mul (by positivity),
    sqrtMaxwellian, Real.sqrt_eq_rpow, ← rpow_mul hθ.le]
  ring_nf

/-- If `0 < θ`, then `hydroPoly u θ i (u + √θ • ξ)` equals `hydroPoly 0 1 i ξ`. -/
theorem hydroPoly_affine (hθ : 0 < θ) (i : HydroIdx d) (ξ : Vel d) :
    hydroPoly u θ i (u + √θ • ξ) = hydroPoly 0 1 i ξ := by
  have hs : √θ ≠ 0 := (Real.sqrt_pos.2 hθ).ne'
  cases i with
  | mass => rfl
  | mom j =>
    simp only [hydroPoly, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
      PiLp.zero_apply, sub_zero, Real.sqrt_one, div_one]
    field_simp
  | energy =>
    simp only [hydroPoly, add_sub_cancel_left, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg θ), mul_pow, Real.sq_sqrt hθ.le, div_one]
    field_simp

/-- If `0 < θ`, then `macroBasis u θ i (u + √θ • ξ)` equals `θ ^ (-(d : ℝ) / 4) * macroBasis 0 1 i
ξ`. -/
theorem macroBasis_affine (hθ : 0 < θ) (i : HydroIdx d) (ξ : Vel d) :
    macroBasis u θ i (u + √θ • ξ) = θ ^ (-(d : ℝ) / 4) * macroBasis 0 1 i ξ := by
  have h := sqrtMaxwellian_affine (u := u) hθ ξ
  simp only [sqrtMaxwellian] at h
  rw [macroBasis, macroBasis, hydroPoly_affine hθ, h]
  ring

/-- The macroscopic projection commutes with the normalization:
`(P_{u,θ} g)(u + √θ ξ) = P_{0,1}[g(u + √θ ·)](ξ)`. -/
theorem macroProj_affine (hθ : 0 < θ) (g : Vel d → ℝ) (ξ : Vel d) :
    macroProj u θ g (u + √θ • ξ) = macroProj 0 1 (fun x => g (u + √θ • x)) ξ := by
  have hl : 0 < √θ := Real.sqrt_pos.2 hθ
  have hc : (√θ) ^ d * θ ^ (-(d : ℝ) / 4) * θ ^ (-(d : ℝ) / 4) = 1 := by
    rw [sqrt_pow_eq_rpow hθ, mul_assoc, ← rpow_add hθ, ← rpow_add hθ]; ring_nf; simp
  simp only [macroProj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_eq_pow_mul_integral_affine u hl, smul_eq_mul, macroBasis_affine hθ]
  simp only [macroBasis_affine hθ]
  have e : ∫ ξ, g (u + √θ • ξ) * (θ ^ (-(d : ℝ) / 4) * macroBasis 0 1 i ξ) =
      θ ^ (-(d : ℝ) / 4) * ∫ ξ, g (u + √θ • ξ) * macroBasis 0 1 i ξ := by
    rw [← integral_const_mul]; congr 1; funext ξ; ring
  rw [e]
  linear_combination (∫ ξ, g (u + √θ • ξ) * macroBasis 0 1 i ξ) * macroBasis 0 1 i ξ * hc

/-- **Scaling of the linearized operator** (BCGJVY Lemma 6.4, proof):
`L_{M_{ρ,u,θ}} g (u + √θ ξ) = ρ θ^{γ/2} L_μ g̃ (ξ)`, `g̃ = g(u + √θ ·)`, `μ = M_{1,0,1}`. -/
theorem linOp_affine (hθ : 0 < θ) (ρ : ℝ) (g : Vel d → ℝ) (ξ : Vel d) :
    linOp γ ρ u θ g (u + √θ • ξ) =
      ρ * θ ^ (γ / 2) * linOp γ 1 0 1 (fun x => g (u + √θ • x)) ξ := by
  have hl : 0 < √θ := Real.sqrt_pos.2 hθ
  have hM : (fun x => maxwellian ρ u θ (u + √θ • x)) =
      fun x => (ρ * θ ^ (-(d : ℝ) / 2)) * maxwellian 1 0 1 x :=
    funext fun x => maxwellian_affine hθ ρ x
  have hS : (fun x => sqrtMaxwellian u θ (u + √θ • x) * g (u + √θ • x)) =
      fun x => θ ^ (-(d : ℝ) / 4) * (sqrtMaxwellian 0 1 x * g (u + √θ • x)) := by
    funext x; rw [sqrtMaxwellian_affine hθ]; ring
  have hk : (√θ) ^ (γ + d) * θ ^ (-(d : ℝ) / 2) = θ ^ (γ / 2) := by
    rw [Real.sqrt_eq_rpow, ← rpow_mul hθ.le, ← rpow_add hθ]; ring_nf
  have hB : θ ^ (-(d : ℝ) / 4) ≠ 0 := (rpow_pos_of_pos hθ _).ne'
  have hs0 : sqrtMaxwellian (d := d) 0 1 ξ ≠ 0 := (sqrtMaxwellian_pos one_pos ξ).ne'
  rw [linOp, collision_affine u hl, collision_affine u hl, hM, hS, collision_const_mul,
    collision_const_mul, sqrtMaxwellian_affine hθ, linOp]
  set Q1 := collision γ (maxwellian 1 0 1) (fun x => sqrtMaxwellian 0 1 x * g (u + √θ • x)) ξ
  set Q2 := collision γ (fun x => sqrtMaxwellian 0 1 x * g (u + √θ • x)) (maxwellian 1 0 1) ξ
  rw [mul_inv, ← hk]
  field_simp

/-- **Scaling of the σ-norm**: `|G|²_{σ,M_{ρ,u,θ}} = θ^{d/2} ρ θ^{γ/2} |G̃|²_{σ,μ}`,
`G̃ = G(u + √θ ·)`. -/
theorem sigmaNormSq_affine (hθ : 0 < θ) (ρ : ℝ) (G : Vel d → ℝ) :
    sigmaNormSq γ ρ u θ G =
      (√θ) ^ d * (ρ * θ ^ (γ / 2)) * sigmaNormSq γ 1 0 1 (fun x => G (u + √θ • x)) := by
  have hl : 0 < √θ := Real.sqrt_pos.2 hθ
  set l := √θ with hldef
  have hl2 : l * l = θ := Real.mul_self_sqrt hθ.le
  have hM : (fun x => maxwellian ρ u θ (u + l • x)) =
      fun x => (ρ * θ ^ (-(d : ℝ) / 2)) * maxwellian 1 0 1 x :=
    funext fun x => maxwellian_affine hθ ρ x
  have hc : l ^ d * l ^ (γ + 2) * (ρ * θ ^ (-(d : ℝ) / 2)) * l⁻¹ * l⁻¹ = ρ * θ ^ (γ / 2) := by
    have h1 : l ^ (γ + 2) = θ ^ (γ / 2) * (l * l) := by
      rw [rpow_add hl, rpow_two, hldef, Real.sqrt_eq_rpow, ← rpow_mul hθ.le]; ring_nf
    have h2 : l ^ d * θ ^ (-(d : ℝ) / 2) = 1 := by
      rw [hldef, sqrt_pow_eq_rpow hθ, ← rpow_add hθ]; ring_nf; simp
    have h3 : l ^ (γ + 2) * l⁻¹ * l⁻¹ = θ ^ (γ / 2) := by rw [h1]; field_simp
    calc l ^ d * l ^ (γ + 2) * (ρ * θ ^ (-(d : ℝ) / 2)) * l⁻¹ * l⁻¹
        = (l ^ d * θ ^ (-(d : ℝ) / 2)) * ρ * (l ^ (γ + 2) * l⁻¹ * l⁻¹) := by ring
      _ = ρ * θ ^ (γ / 2) := by rw [h2, h3]; ring
  have hpt : ∀ ξ : Vel d,
      (⟪diffMatrix γ (maxwellian ρ u θ) (u + l • ξ) (gradient G (u + l • ξ)),
          gradient G (u + l • ξ)⟫ +
        ⟪diffMatrix γ (maxwellian ρ u θ) (u + l • ξ) ((2 * θ)⁻¹ • (u + l • ξ - u)),
          (2 * θ)⁻¹ • (u + l • ξ - u)⟫ * G (u + l • ξ) ^ 2) =
      ρ * θ ^ (γ / 2) *
        (⟪diffMatrix γ (maxwellian 1 0 1) ξ (gradient (fun x => G (u + l • x)) ξ),
            gradient (fun x => G (u + l • x)) ξ⟫ +
          ⟪diffMatrix γ (maxwellian 1 0 1) ξ (((2 : ℝ) * 1)⁻¹ • (ξ - 0)),
            ((2 : ℝ) * 1)⁻¹ • (ξ - 0)⟫ *
            G (u + l • ξ) ^ 2) := by
    intro ξ
    have hg : gradient G (u + l • ξ) = l⁻¹ • gradient (fun x => G (u + l • x)) ξ := by
      rw [gradient_affine, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    have hv : (2 * θ)⁻¹ • (u + l • ξ - u) = l⁻¹ • (((2 : ℝ) * 1)⁻¹ • (ξ - 0)) := by
      rw [add_sub_cancel_left, sub_zero, smul_smul, smul_smul, ← hl2]
      congr 1
      field_simp
    rw [hg, hv, diffMatrix_affine u hl, diffMatrix_affine u hl, hM, diffMatrix_const_mul,
      diffMatrix_const_mul, diffMatrix_smul_right, diffMatrix_smul_right]
    simp only [smul_smul, real_inner_smul_left, real_inner_smul_right]
    rw [← hc]
    ring
  rw [sigmaNormSq, integral_eq_pow_mul_integral_affine u hl, smul_eq_mul]
  simp_rw [hpt]
  rw [integral_const_mul, sigmaNormSq]
  ring

end Normalize

/-! ### Guo's coercivity estimate -/

/-- **Guo's coercivity estimate** for the normalized Maxwellian `μ = M_{1,0,1}`
(Guo [47, Lemma 5], *The Landau equation in a periodic box*, CMP 231 (2002)): `δ > 0` and for
every `g ∈ C²_c(ℝᵈ)`,

  `−∫ (L_μ g) g dv ≥ δ |(I − P_μ) g|²_σ`,

with `L_μ g = μ^{−1/2}[Q(μ, μ^{1/2} g) + Q(μ^{1/2} g, μ)]` (`linOp γ 1 0 1`), `P_μ` the
`L²(dv)`-orthogonal projection onto `span{μ^{1/2}, vᵢ μ^{1/2}, |v|² μ^{1/2}}` (`macroProj 0 1`) and
`|g|²_σ = ∫ A[μ]∇g·∇g + ¼ A[μ]v·v g²` (`sigmaNormSq γ 1 0 1`). Guo proves this for `d = 3` and
every `γ ≥ −3`, by a compactness argument (non-explicit `δ`; constructive versions: Mouhot,
Mouhot–Strain, Baranger–Mouhot). Our kernel omits the paper's factor `1/(8π)`, which only
rescales `δ`. -/
structure GuoCoercive (d : ℕ) (γ δ : ℝ) : Prop where
  /-- `δ` is positive. -/
  pos : 0 < δ
  /-- For compactly supported $C^2$ tests, the negative linearized collision pairing controls the
  squared sigma norm of the component orthogonal to the macroscopic modes with coercivity constant
  $\delta$. -/
  coercive : ∀ g : Vel d → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
    δ * sigmaNormSq γ 1 0 1 (fun v => g v - macroProj 0 1 g v) ≤
      -∫ v, linOp γ 1 0 1 g v * g v

variable {γ δ ρ θ : ℝ}

/-- **Coercivity around an arbitrary Maxwellian** (BCGJVY Lemma 6.4), derived from Guo's estimate
for `μ` by the scaling `v = u + √θ ξ`: for `ρ ≥ 0`, `θ > 0`, any `u`, and `g ∈ C²_c`,
`−∫ (L_M g) g ≥ δ |(I − P_M) g|²_σ` with the *same* `δ` (both sides scale by
`θ^{d/2} ρ θ^{γ/2}`). -/
theorem GuoCoercive.coercive_maxwellian (h : GuoCoercive d γ δ) (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (u : Vel d) {g : Vel d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    δ * sigmaNormSq γ ρ u θ (fun v => g v - macroProj u θ g v) ≤
      -∫ v, linOp γ ρ u θ g v * g v := by
  have hl : 0 < √θ := Real.sqrt_pos.2 hθ
  set g' : Vel d → ℝ := fun x => g (u + √θ • x) with hg'def
  have hg' : ContDiff ℝ 2 g' :=
    hg.comp (contDiff_const.add ((contDiff_const (c := √θ)).smul contDiff_id))
  have hg'c : HasCompactSupport g' :=
    hgc.comp_homeomorph ((Homeomorph.smulOfNeZero (√θ) hl.ne').trans (Homeomorph.addLeft u))
  have key := h.coercive g' hg' hg'c
  have hP : (fun x => g (u + √θ • x) - macroProj u θ g (u + √θ • x)) =
      fun v => g' v - macroProj 0 1 g' v := by
    funext x; rw [macroProj_affine hθ]
  have hL : ∫ v, linOp γ ρ u θ g v * g v =
      (√θ) ^ d * (ρ * θ ^ (γ / 2)) * ∫ v, linOp γ 1 0 1 g' v * g' v := by
    have e : ∀ ξ, linOp γ ρ u θ g (u + √θ • ξ) * g (u + √θ • ξ) =
        ρ * θ ^ (γ / 2) * (linOp γ 1 0 1 g' ξ * g' ξ) := fun ξ => by
      rw [linOp_affine hθ]; ring
    rw [integral_eq_pow_mul_integral_affine u hl, smul_eq_mul]
    simp_rw [e]
    rw [integral_const_mul]
    ring
  have hc : 0 ≤ (√θ) ^ d * (ρ * θ ^ (γ / 2)) := by positivity
  rw [sigmaNormSq_affine hθ, hP, hL]
  nlinarith [mul_le_mul_of_nonneg_left key hc]

/-- BCGJVY Lemma 6.4 in the paper's form: `∫ (L_M g) g ≤ −δ ‖P_m g‖²_σ`. -/
theorem GuoCoercive.integral_linOp_mul_self_le (h : GuoCoercive d γ δ) (hρ : 0 ≤ ρ)
    (hθ : 0 < θ) (u : Vel d) {g : Vel d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∫ v, linOp γ ρ u θ g v * g v ≤
      -(δ * sigmaNormSq γ ρ u θ (fun v => g v - macroProj u θ g v)) := by
  linarith [h.coercive_maxwellian hρ hθ u hg hgc]

end KineticTheory.Landau
