import PDEResearchLib.ConvexIntegration.BuildingBlocks.PeriodicBump
import PDEResearchLib.ConvexIntegration.Torus.Slices
import PDEResearchLib.ConvexIntegration.Torus.Calculus

/-!
# Mikado densities and fields (Proposition 4.1 of Modena–Székelyhidi), I: construction

For a profile `P` (smooth, supported in `(0,1)`, zero mean, unit `L²` norm) and a scale `μ`, the
**`j`-th pipe** is the product over the coordinates `i ≠ j` of the periodized concentrations

  `pipe P μ j x = ∏_{i ≠ j} pbump μ P.φ (x i − j/d)`,

a thin periodic tube of width `1/μ` around the line `{x i = j/d, i ≠ j}` in direction `eⱼ`
(the shift `j/d` separates the tubes of different directions). The **Mikado density** and
**Mikado field** are

  `mikadoDensity P a μ j = μ^a · pipe`,   `mikadoField P b μ j = μ^b · pipe · eⱼ`.

This file proves the structural properties (a), (c) of Proposition 4.1:

* periodicity and smoothness (`IsPeriodic.pipe`, `contDiff_pipe`);
* independence of the `j`-th coordinate, hence `div W = 0` and `div (Θ W) = 0`
  (`div_mikadoField`, `div_density_smul_field`);
* the tubes of different directions are disjoint for `d ≥ 3` and `μ > 2 d`
  (`pipe_mul_pipe_eq_zero`).

The integral identities and `L^r` bounds (b) are in `MikadoIntegrals.lean`.
-/

open MeasureTheory Set Torus
open scoped ContDiff

namespace ConvexIntegration

variable {d : ℕ}

/-- The `i`-th factor of the `j`-th pipe: `1` if `i = j`, else `pbump μ φ (· − j/d)`. -/
noncomputable def pipeFactor (P : Profile) (μ : ℝ) (j i : Fin d) (t : ℝ) : ℝ :=
  if i = j then 1 else pbump μ P.φ (t - (j : ℝ) / d)

/-- The `j`-th pipe `∏ᵢ pipeFactor P μ j i (x i)`. -/
noncomputable def pipe (P : Profile) (μ : ℝ) (j : Fin d) (x : Fin d → ℝ) : ℝ :=
  ∏ i, pipeFactor P μ j i (x i)

/-- The Mikado density `Θ^j_μ = μ^a pipe`. -/
noncomputable def mikadoDensity (P : Profile) (a μ : ℝ) (j : Fin d) (x : Fin d → ℝ) : ℝ :=
  μ ^ a * pipe P μ j x

/-- The Mikado field `W^j_μ = μ^b pipe · eⱼ`. -/
noncomputable def mikadoField (P : Profile) (b μ : ℝ) (j : Fin d) (x : Fin d → ℝ) : Fin d → ℝ :=
  (μ ^ b * pipe P μ j x) • unitVec j

section basic

variable (P : Profile) {μ : ℝ} {j : Fin d}

/-- `pipeFactor P μ j i` has period `1`. -/
theorem pipeFactor_periodic (μ : ℝ) (j i : Fin d) : Function.Periodic (pipeFactor P μ j i) 1 := by
  intro t
  unfold pipeFactor
  split_ifs
  · rfl
  · rw [show t + 1 - (j : ℝ) / d = t - (j : ℝ) / d + 1 by ring]
    exact pbump.periodic μ P.φ _

/-- If `2 ≤ μ`, then `pipeFactor P μ j i` is smooth. -/
theorem pipeFactor_contDiff (hμ : 2 ≤ μ) (j i : Fin d) : ContDiff ℝ ∞ (pipeFactor P μ j i) := by
  unfold pipeFactor
  split_ifs
  · exact contDiff_const
  · exact (pbump.contDiff P.smooth P.support_subset hμ).comp (contDiff_id.sub contDiff_const)

/-- `pipeFactor P μ j j t` equals one. -/
theorem pipeFactor_self (μ : ℝ) (j : Fin d) (t : ℝ) : pipeFactor P μ j j t = 1 := by
  simp [pipeFactor]

/-- If `i ≠ j`, then `pipeFactor P μ j i t` equals `pbump μ P.φ (t - (j : ℝ) / d)`. -/
theorem pipeFactor_of_ne (μ : ℝ) {j i : Fin d} (h : i ≠ j) (t : ℝ) :
    pipeFactor P μ j i t = pbump μ P.φ (t - (j : ℝ) / d) := by
  simp [pipeFactor, h]

/-- If `pipe P μ j` equals `∏ i, fun x : Fin d`, then `ℝ => pipeFactor P μ j i (x i)`. -/
theorem pipe_eq_prod_fun (μ : ℝ) (j : Fin d) :
    pipe P μ j = ∏ i, fun x : Fin d → ℝ => pipeFactor P μ j i (x i) := by
  funext x; simp [pipe, Finset.prod_apply]

/-- `ConvexIntegration.pipe P μ j` is periodic. -/
theorem IsPeriodic.pipe (μ : ℝ) (j : Fin d) : IsPeriodic (ConvexIntegration.pipe P μ j) := by
  intro m x
  unfold ConvexIntegration.pipe
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, latticePt_apply]
  have := (pipeFactor_periodic P μ j i).int_mul (m i)
  simpa using this (x i)

/-- If `2 ≤ μ`, then `pipe P μ j` is smooth. -/
theorem contDiff_pipe (hμ : 2 ≤ μ) (j : Fin d) : ContDiff ℝ ∞ (pipe P μ j) := by
  rw [pipe_eq_prod_fun]
  exact contDiff_prod' fun i _ => (pipeFactor_contDiff P hμ j i).comp (contDiff_apply ℝ ℝ i)

/-- If `2 ≤ μ`, then `pipe P μ j` is continuous. -/
theorem continuous_pipe (hμ : 2 ≤ μ) (j : Fin d) : Continuous (pipe P μ j) :=
  (contDiff_pipe P hμ j).continuous

/-- The pipe does not depend on the `j`-th coordinate. -/
theorem pipe_add_smul_unitVec (μ : ℝ) (j : Fin d) (x : Fin d → ℝ) (s : ℝ) :
    pipe P μ j (x + s • unitVec j) = pipe P μ j x := by
  unfold pipe
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp [pipeFactor_self]
  · simp [hij]

/-- `ConvexIntegration.mikadoDensity P a μ j` is periodic. -/
theorem IsPeriodic.mikadoDensity (a μ : ℝ) (j : Fin d) :
    IsPeriodic (ConvexIntegration.mikadoDensity P a μ j) :=
  (IsPeriodic.pipe P μ j).smul (μ ^ a)

/-- `ConvexIntegration.mikadoField P b μ j` is periodic. -/
theorem IsPeriodic.mikadoField (b μ : ℝ) (j : Fin d) :
    IsPeriodic (ConvexIntegration.mikadoField P b μ j) := fun m x => by
  simp only [ConvexIntegration.mikadoField]
  rw [(IsPeriodic.pipe P μ j) m x]

/-- If `2 ≤ μ`, then `mikadoDensity P a μ j` is smooth. -/
theorem contDiff_mikadoDensity (hμ : 2 ≤ μ) (a : ℝ) (j : Fin d) :
    ContDiff ℝ ∞ (mikadoDensity P a μ j) :=
  (contDiff_pipe P hμ j).const_smul (μ ^ a)

/-- If `2 ≤ μ`, then `mikadoField P b μ j` is smooth. -/
theorem contDiff_mikadoField (hμ : 2 ≤ μ) (b : ℝ) (j : Fin d) :
    ContDiff ℝ ∞ (mikadoField P b μ j) :=
  ((contDiff_pipe P hμ j).const_smul (μ ^ b)).smul contDiff_const

end basic

/-! ### Functions independent of one coordinate have vanishing partial derivative -/

/-- If `g` is differentiable and `∀ (x : Fin d → ℝ) (s : ℝ), g (x + s • unitVec j) = g x`, then
the partial derivative of `g` in direction `j` vanishes. -/
theorem pd_eq_zero_of_add_smul_unitVec {g : (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (j : Fin d)
    (h : ∀ (x : Fin d → ℝ) (s : ℝ), g (x + s • unitVec j) = g x) : pd j g = 0 := by
  funext x
  have hline : HasDerivAt (fun s : ℝ => x + s • unitVec j) (unitVec j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVec j)).const_add x
  have h1 : HasDerivAt (fun s : ℝ => g (x + s • unitVec j)) (fderiv ℝ g x (unitVec j)) 0 := by
    have := (hg (x + (0 : ℝ) • unitVec j)).hasFDerivAt.comp_hasDerivAt 0 hline
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun s : ℝ => g (x + s • unitVec j)) 0 0 := by
    have : (fun s : ℝ => g (x + s • unitVec j)) = fun _ => g x := funext fun s => h x s
    rw [this]; exact hasDerivAt_const _ _
  have := h1.unique h2
  simpa [pd] using this

section divergence

variable (P : Profile) {μ : ℝ}

/-- If `2 ≤ μ`, then the partial derivative of `pipe P μ j` in direction `j` vanishes. -/
theorem pd_pipe_self (hμ : 2 ≤ μ) (j : Fin d) : pd j (pipe P μ j) = 0 :=
  pd_eq_zero_of_add_smul_unitVec ((contDiff_pipe P hμ j).differentiable (by simp)) j
    (pipe_add_smul_unitVec P μ j)

/-- If `2 ≤ μ`, then the partial derivative of `fun x => pipe P μ j x ^ 2` in direction `j`
vanishes. -/
theorem pd_pipe_sq_self (hμ : 2 ≤ μ) (j : Fin d) : pd j (fun x => pipe P μ j x ^ 2) = 0 :=
  pd_eq_zero_of_add_smul_unitVec (((contDiff_pipe P hμ j).pow 2).differentiable (by simp)) j
    (fun x s => by simp [pipe_add_smul_unitVec])

/-- The `i`-th component of `c · pipe · eⱼ`. -/
theorem smul_unitVec_apply (c : ℝ) (j i : Fin d) :
    (c • unitVec j) i = if i = j then c else 0 := by
  simp [unitVec_apply]

/-- A field of the form `g eⱼ` with `g` independent of `xⱼ` is divergence-free. -/
theorem div_smul_unitVec_eq_zero {g : (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (j : Fin d)
    (h : ∀ (x : Fin d → ℝ) (s : ℝ), g (x + s • unitVec j) = g x) :
    div (fun x => g x • unitVec j) = 0 := by
  funext x
  unfold div
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have : (fun y => (g y • unitVec i) i) = g := by funext y; simp
    rw [this, pd_eq_zero_of_add_smul_unitVec hg i h]; rfl
  · have : (fun y => (g y • unitVec j) i) = fun _ => 0 := by funext y; simp [hij]
    rw [this, pd_const]; rfl

/-- `div W^j_μ = 0`. -/
theorem div_mikadoField (hμ : 2 ≤ μ) (b : ℝ) (j : Fin d) : div (mikadoField P b μ j) = 0 :=
  div_smul_unitVec_eq_zero (((contDiff_pipe P hμ j).const_smul (μ ^ b)).differentiable (by simp)) j
    (fun x s => by simp [pipe_add_smul_unitVec])

/-- `div (Θ^j_μ W^j_μ) = 0`. -/
theorem div_density_smul_field (hμ : 2 ≤ μ) (a b : ℝ) (j : Fin d) :
    div (fun x => mikadoDensity P a μ j x • mikadoField P b μ j x) = 0 := by
  have : (fun x => mikadoDensity P a μ j x • mikadoField P b μ j x)
      = fun x => (μ ^ a * μ ^ b * pipe P μ j x ^ 2) • unitVec j := by
    funext x; simp only [mikadoDensity, mikadoField, smul_smul]; ring_nf
  rw [this]
  exact div_smul_unitVec_eq_zero
    ((((contDiff_pipe P hμ j).pow 2).const_smul (μ ^ a * μ ^ b)).differentiable (by simp)) j
    (fun x s => by simp [pipe_add_smul_unitVec])

end divergence

/-! ### Supports: the pipes of different directions are disjoint -/

section support

variable (P : Profile) {μ : ℝ}

/-- Assume `0 < μ`, `pipe P μ j x ≠ 0`, and `i ≠ j`. Then `Int.fract (x i - (j : ℝ) / d)` is
strictly less than `μ⁻¹`. -/
theorem fract_lt_of_pipe_ne_zero (hμ : 0 < μ) {j : Fin d} {x : Fin d → ℝ} (hx : pipe P μ j x ≠ 0)
    {i : Fin d} (hij : i ≠ j) : Int.fract (x i - (j : ℝ) / d) < μ⁻¹ := by
  have := Finset.prod_ne_zero_iff.1 hx i (Finset.mem_univ i)
  rw [pipeFactor_of_ne P μ hij] at this
  exact pbump.fract_lt_of_ne_zero P.support_subset hμ this

/-- Two shifts `j/d ≠ k/d` cannot both be within `1/μ` of the same point (mod `1`) when
`μ > 2d`: the key arithmetic fact behind the disjointness of the pipes. -/
theorem fract_contra {j k : Fin d} (hjk : j ≠ k) {s : ℝ} (hμ : 2 * d < μ)
    (h1 : Int.fract (s - (j : ℝ) / d) < μ⁻¹) (h2 : Int.fract (s - (k : ℝ) / d) < μ⁻¹) : False := by
  have hd : (0 : ℝ) < d := by
    have : 0 < d := Fin.pos j
    exact_mod_cast this
  have hμ0 : (0 : ℝ) < μ := by linarith
  have hμinv : μ⁻¹ < 1 / (2 * d) := by
    rw [inv_lt_comm₀ hμ0 (by positivity), one_div, inv_inv]; exact hμ
  -- `fract s₁ − fract s₂ = (s₁ − s₂) − (⌊s₁⌋ − ⌊s₂⌋)` with `s₁ − s₂ = (k − j)/d`
  set n : ℤ := ⌊s - (j : ℝ) / d⌋ - ⌊s - (k : ℝ) / d⌋ with hn
  have key : Int.fract (s - (j : ℝ) / d) - Int.fract (s - (k : ℝ) / d)
      = ((k : ℝ) - j) / d - n := by
    simp only [Int.fract, hn]; push_cast; ring
  have hf1 := Int.fract_nonneg (s - (j : ℝ) / d)
  have hf2 := Int.fract_nonneg (s - (k : ℝ) / d)
  have hsmall : |((k : ℝ) - j) / d - n| < 1 / (2 * d) := by
    rw [← key, abs_lt]; constructor <;> linarith
  -- but `(k − j)/d − n = q / d` with `q = k − j − n d` a nonzero integer
  set q : ℤ := (k : ℤ) - j - n * d with hq
  have hqd : ((k : ℝ) - j) / d - n = (q : ℝ) / d := by
    rw [hq]; push_cast; field_simp
  have hq0 : q ≠ 0 := by
    intro h0
    have h0' : (k : ℤ) - j = n * d := by linear_combination h0
    have hk : (k : ℤ) < d := by exact_mod_cast k.2
    have hj : (j : ℤ) < d := by exact_mod_cast j.2
    have hk0 : (0 : ℤ) ≤ k := by positivity
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have hd' : (0 : ℤ) < d := by exact_mod_cast Fin.pos j
    rcases lt_trichotomy n 0 with hn' | hn' | hn'
    · nlinarith
    · rw [hn', zero_mul] at h0'
      exact hjk (Fin.ext (by omega))
    · nlinarith
  have hqabs : (1 : ℝ) ≤ |(q : ℝ)| := by
    have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
    exact_mod_cast this
  rw [hqd, abs_div, abs_of_pos hd] at hsmall
  have : (1 : ℝ) / d ≤ |(q : ℝ)| / d := by gcongr
  have : (1 : ℝ) / (2 * d) < 1 / d := one_div_lt_one_div_of_lt hd (by linarith)
  linarith

/-- **Disjointness of the pipes** (Proposition 4.1(c)): for `d ≥ 3` and `μ > 2d`,
`pipe P μ j · pipe P μ k = 0` for `j ≠ k`. -/
theorem pipe_mul_pipe_eq_zero (hd : 3 ≤ d) (hμ : 2 * d < μ) {j k : Fin d} (hjk : j ≠ k)
    (x : Fin d → ℝ) : pipe P μ j x * pipe P μ k x = 0 := by
  have hμ0 : (0 : ℝ) < μ := by
    have : (0 : ℝ) ≤ 2 * d := by positivity
    linarith
  by_contra h
  have hj : pipe P μ j x ≠ 0 := left_ne_zero_of_mul h
  have hk : pipe P μ k x ≠ 0 := right_ne_zero_of_mul h
  -- a third coordinate `i ∉ {j, k}`
  obtain ⟨i, hij, hik⟩ : ∃ i : Fin d, i ≠ j ∧ i ≠ k := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin d)) ⊆ {j, k} := fun i _ => by
      by_cases h1 : i = j
      · simp [h1]
      · simp [hcon i h1]
    have := Finset.card_le_card hsub
    have h2 : ({j, k} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
    simp at this
    omega
  exact fract_contra hjk hμ (fract_lt_of_pipe_ne_zero P hμ0 hj hij)
    (fract_lt_of_pipe_ne_zero P hμ0 hk hik)

/-- Assume `3 ≤ d`, `2 * d < μ`, and `j ≠ k`. Then `mikadoDensity P a μ j x * mikadoField P b μ k
x i` vanishes. -/
theorem mikadoDensity_mul_mikadoField_eq_zero (hd : 3 ≤ d) (hμ : 2 * d < μ) (a b : ℝ)
    {j k : Fin d} (hjk : j ≠ k) (x : Fin d → ℝ) (i : Fin d) :
    mikadoDensity P a μ j x * mikadoField P b μ k x i = 0 := by
  simp only [mikadoDensity, mikadoField, Pi.smul_apply, smul_eq_mul]
  have := pipe_mul_pipe_eq_zero P hd hμ hjk x
  calc μ ^ a * pipe P μ j x * (μ ^ b * pipe P μ k x * unitVec k i)
      = μ ^ a * μ ^ b * unitVec k i * (pipe P μ j x * pipe P μ k x) := by ring
    _ = 0 := by rw [this, mul_zero]

end support

end ConvexIntegration
