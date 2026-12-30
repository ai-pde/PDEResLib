import PDEResLib.KineticTheory.Foundations.Basic.MaxwellianMoments

/-!
# Hydrodynamic fields, collision invariants and the macroscopic projection

Hydrodynamic fields of a velocity distribution, the local Maxwellian, the collision invariants,
and the projection onto the macroscopic (fluid) modes `span{M, v₁M, …, v_dM, |v|²M}`, as used in
BCGJVY §2.2–2.3.

## Function-space setting

All objects are plain functions `Vel d → ℝ` and Bochner integrals, so that no `a.e.` classes
appear and projections can be evaluated pointwise.
* `HasFiniteMoments f` (`(1 + |v|²) f ∈ L¹`) is the hypothesis making mass, momentum and energy
  meaningful (and ensures `f pᵢ ∈ L¹` for all quadratic polynomials `pᵢ`).
* The projection `projM ρ u θ` is the orthogonal projection of `L²(M⁻¹ dv)`, `M = M_{ρ,u,θ}`,
  written as `∑ᵢ ⟪g, eᵢ⟫_{L²(M⁻¹)} eᵢ` with the inner product `⟪f, g⟫ = ∫ f g / M`; it is
  defined (and its properties hold) for every `g` with finite moments, not only `g ∈ L²(M⁻¹)`.
* `macroProj u θ` is BCGJVY's normalization (2.19)–(2.21): `L²(dv)` with `Φᵢ = pᵢ M₁^{1/2}`,
  `M₁ = M_{1,u,θ}`, conjugate to `projM 1 u θ` by `M₁^{1/2}` (`sqrt_mul_macroProj`).

## Main definitions

* `bulkVelocity f = (∫ f)⁻¹ ∫ f v`, `temperature f = (∫ f |v|² − ρ_f |u_f|²)/(d ρ_f)`
  (the density is `mass f`), `localMaxwellian f = M_{ρ_f, u_f, θ_f}`;
* `HydroIdx d`: the `d + 2` modes (`mass`, `mom j`, `energy`);
* `collisionMonomial`, `collisionInvariants d = span{1, v₁, …, v_d, |v|²}`;
* `hydroPoly u θ`: `1`, `(vⱼ − uⱼ)/√θ`, `(|v − u|²/θ − d)/√(2d)`;
* `hydroBasis ρ u θ i = M pᵢ / √ρ` (orthonormal basis in `L²(M⁻¹ dv)`), `projM ρ u θ`;
* `macroBasis u θ i = pᵢ M₁^{1/2}` (orthonormal in `L²(dv)`), `macroProj u θ`.

## Main statements

* `mass_localMaxwellian`, `momentum_localMaxwellian`, `energy_localMaxwellian`: `M_f` has the
  mass, momentum and energy of `f` (whenever `θ_f > 0`); `temperature_pos`: `θ_f > 0` for
  `f ≥ 0` with positive mass and finite energy; `mul_temperature_eq_integral`
  (`d ρ_f θ_f = ∫ f |v − u_f|²`); `localMaxwellian_maxwellian`.
* `isCollisionInvariant_iff_mem`: collision invariants `= span{1, v₁, …, v_d, |v|²}`.
* `integral_maxwellian_mul_quad_mul_quad` (Gram matrix of quadratic polynomials) and
  `integral_maxwellian_mul_hydroPoly_mul_hydroPoly` (`∫ M pᵢ pⱼ = ρ δᵢⱼ`);
  `integral_hydroBasis_mul_hydroBasis_div` (`∫ eᵢ eⱼ / M = δᵢⱼ`);
  `exists_eq_sum_hydroPoly` (every collision invariant is a combination of the `pᵢ`).
* `projM`: `projM_projM` (`P² = P`), `integral_projM_mul_div` (self-adjoint in `L²(M⁻¹)`),
  `projM_maxwellian` (`P M = M`), `projM_maxwellian_mul`, `projM_eq_self_iff` (range
  `= M · collision invariants`), `integral_projM_mul` (moments against collision invariants are
  preserved), `mass_sub_projM`, `momentum_sub_projM`, `energy_sub_projM` (`g − P g` has zero
  mass, momentum and energy).
* `macroProj`: `integral_macroBasis_mul_macroBasis` (BCGJVY (2.20)), `macroProj_macroProj`,
  `integral_macroProj_mul_eq`, `macroProj_macroBasis`, `integral_sub_macroProj_mul_macroBasis`,
  `sqrt_mul_macroProj`.

Orthonormality requires `d ≥ 1` (for `d = 0` the energy mode `(|v − u|²/θ − d)/√(2d)` vanishes).
-/

open MeasureTheory Real

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory

variable {d : ℕ}

/-! ### Velocity distributions with finite mass and energy -/

/-- `f` has finite mass and energy moments: `(1 + |v|²) f ∈ L¹`. -/
def HasFiniteMoments (f : Vel d → ℝ) : Prop :=
  Integrable fun v ↦ (1 + ‖v‖ ^ 2) * f v

namespace HasFiniteMoments

variable {f g : Vel d → ℝ}

/-- If `f` has finite moments, then `f` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable (hf : HasFiniteMoments f) : AEStronglyMeasurable f := by
  have hc : Continuous fun v : Vel d ↦ (1 + ‖v‖ ^ 2)⁻¹ :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀ fun v ↦
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖v‖)).ne'
  refine (hc.aestronglyMeasurable.mul (Integrable.aestronglyMeasurable hf)).congr
    (Filter.Eventually.of_forall fun v ↦ ?_)
  exact inv_mul_cancel_left₀ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖v‖)).ne' (f v)

/-- `f ψ` is integrable whenever `|ψ v| ≤ C (1 + |v|²)`. -/
theorem integrable_mul (hf : HasFiniteMoments f) {ψ : Vel d → ℝ}
    (hψ : AEStronglyMeasurable ψ) {C : ℝ} (hb : ∀ v, |ψ v| ≤ C * (1 + ‖v‖ ^ 2)) :
    Integrable fun v ↦ f v * ψ v := by
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hψ)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2)]
  calc |f v| * |ψ v| ≤ |f v| * (C * (1 + ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hb v) (abs_nonneg _)
    _ = C * ((1 + ‖v‖ ^ 2) * |f v|) := by ring

/-- The norm of `v` is bounded above by `1 + ‖v‖ ^ 2`. -/
theorem norm_le_one_add_sq (v : Vel d) : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by
  nlinarith [sq_nonneg (‖v‖ - 1)]

/-- If `f` has finite moments, then `f` is integrable. -/
theorem integrable (hf : HasFiniteMoments f) : Integrable f := by
  simpa using hf.integrable_mul (ψ := fun _ ↦ 1) aestronglyMeasurable_const
    (C := 1) fun v ↦ by simp

/-- If `f` has finite moments, then `fun v ↦ f v * ‖v‖ ^ 2` is integrable. -/
theorem integrable_mul_norm_sq (hf : HasFiniteMoments f) :
    Integrable fun v ↦ f v * ‖v‖ ^ 2 :=
  hf.integrable_mul (continuous_norm.pow 2).aestronglyMeasurable (C := 1) fun v ↦ by
    rw [abs_of_nonneg (by positivity)]; linarith

/-- If `f` has finite moments, then `fun v ↦ f v * ⟪a, v⟫` is integrable. -/
theorem integrable_mul_inner (hf : HasFiniteMoments f) (a : Vel d) :
    Integrable fun v ↦ f v * ⟪a, v⟫ :=
  hf.integrable_mul (continuous_const.inner continuous_id).aestronglyMeasurable (C := ‖a‖)
    fun v ↦ (abs_real_inner_le_norm a v).trans
      (mul_le_mul_of_nonneg_left (norm_le_one_add_sq v) (norm_nonneg a))

/-- If `f` has finite moments, then `fun v ↦ f v • v` is integrable. -/
theorem integrable_smul (hf : HasFiniteMoments f) : Integrable fun v ↦ f v • v := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.smul aestronglyMeasurable_id)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_one_add_sq v) (abs_nonneg _)

/-- If `f` has finite moments and `g` has finite moments, then `fun v ↦ f v + g v` has finite
moments. -/
theorem add (hf : HasFiniteMoments f) (hg : HasFiniteMoments g) :
    HasFiniteMoments fun v ↦ f v + g v :=
  (Integrable.add hf hg).congr (Filter.Eventually.of_forall fun _ ↦ (mul_add _ _ _).symm)

/-- If `f` has finite moments and `g` has finite moments, then `fun v ↦ f v - g v` has finite
moments. -/
theorem sub (hf : HasFiniteMoments f) (hg : HasFiniteMoments g) :
    HasFiniteMoments fun v ↦ f v - g v :=
  (Integrable.sub hf hg).congr (Filter.Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm)

/-- If `f` has finite moments, then `fun v ↦ c * f v` has finite moments. -/
theorem const_mul (hf : HasFiniteMoments f) (c : ℝ) : HasFiniteMoments fun v ↦ c * f v :=
  (Integrable.const_mul hf c).congr (Filter.Eventually.of_forall fun _ ↦ by ring)

end HasFiniteMoments

/-- Maxwellians have finite moments. -/
theorem hasFiniteMoments_maxwellian {ρ θ : ℝ} {u : Vel d} (hθ : 0 < θ) :
    HasFiniteMoments (maxwellian ρ u θ) := by
  have h : Integrable fun v ↦ maxwellian ρ u θ v * (1 + ‖v‖ ^ 2) := by maxwellian_integrable
  exact h.congr (Filter.Eventually.of_forall fun v ↦ mul_comm _ _)

/-- `M · P` has finite moments for polynomial-type `P`. -/
theorem PolyGrowth.hasFiniteMoments_maxwellian_mul {ρ θ : ℝ} {u : Vel d} {P : Vel d → ℝ}
    (hP : PolyGrowth P) (hθ : 0 < θ) : HasFiniteMoments fun v ↦ maxwellian ρ u θ v * P v := by
  have hq : PolyGrowth fun v : Vel d ↦ 1 + ‖v‖ ^ 2 := by poly_growth
  have h := (hP.mul hq).integrable_maxwellian_mul (ρ := ρ) (u := u) hθ
  exact h.congr (Filter.Eventually.of_forall fun v ↦ by ring)

/-! ### Hydrodynamic fields -/

/-- The bulk velocity `u_f = (∫ f)⁻¹ ∫ f v`. -/
def bulkVelocity (f : Vel d → ℝ) : Vel d := (mass f)⁻¹ • momentum f

/-- The temperature `θ_f = (∫ f |v|² − ρ_f |u_f|²) / (d ρ_f)`. -/
def temperature (f : Vel d → ℝ) : ℝ :=
  (energy f - mass f * ‖bulkVelocity f‖ ^ 2) / (d * mass f)

/-- The local Maxwellian `M_f = M_{ρ_f, u_f, θ_f}` with the hydrodynamic fields of `f`
(`ρ_f = mass f`). -/
def localMaxwellian (f : Vel d → ℝ) : Vel d → ℝ :=
  maxwellian (mass f) (bulkVelocity f) (temperature f)

variable {f : Vel d → ℝ}

/-- If `0 < temperature f`, then `mass f` is nonzero. -/
theorem mass_ne_zero_of_temperature_pos (h : 0 < temperature f) : mass f ≠ 0 := by
  intro h0; simp [temperature, h0] at h

/-- If `0 < temperature f`, then `(d : ℝ)` is nonzero. -/
theorem dim_ne_zero_of_temperature_pos (h : 0 < temperature f) : (d : ℝ) ≠ 0 := by
  intro h0; simp [temperature, h0] at h

/-- If `mass f ≠ 0`, then `momentum f` equals `mass f • bulkVelocity f`. -/
theorem momentum_eq_mass_smul_bulkVelocity (hρ : mass f ≠ 0) :
    momentum f = mass f • bulkVelocity f := by
  rw [bulkVelocity, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- If `0 < temperature f`, then `energy f` equals `mass f * (d * temperature f + ‖bulkVelocity f‖
^ 2)`. -/
theorem energy_eq_of_temperature_pos (hθ : 0 < temperature f) :
    energy f = mass f * (d * temperature f + ‖bulkVelocity f‖ ^ 2) := by
  have hρ := mass_ne_zero_of_temperature_pos hθ
  have hd := dim_ne_zero_of_temperature_pos hθ
  rw [temperature]; field_simp; ring

/-- `∫ f |v − u_f|² = ∫ f |v|² − ρ_f |u_f|²` (`= d ρ_f θ_f`). -/
theorem integral_mul_norm_sub_bulkVelocity_sq (hf : HasFiniteMoments f) (hρ : mass f ≠ 0) :
    ∫ v, f v * ‖v - bulkVelocity f‖ ^ 2 = energy f - mass f * ‖bulkVelocity f‖ ^ 2 := by
  set u := bulkVelocity f
  have e : ∀ v, f v * ‖v - u‖ ^ 2 = f v * ‖v‖ ^ 2 - 2 * (f v * ⟪u, v⟫) + ‖u‖ ^ 2 * f v := by
    intro v; rw [norm_sub_sq_real, real_inner_comm]; ring
  have hm : ∫ v, f v * ⟪u, v⟫ = mass f * ‖u‖ ^ 2 := by
    have h := integral_inner (𝕜 := ℝ) hf.integrable_smul u
    simp_rw [real_inner_smul_right] at h
    rw [h, ← momentum, momentum_eq_mass_smul_bulkVelocity hρ, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  simp_rw [e]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, hm]
  · simp only [energy, mass]; ring
  · exact hf.integrable_mul_norm_sq
  · exact (hf.integrable_mul_inner u).const_mul 2
  · exact hf.integrable_mul_norm_sq.sub ((hf.integrable_mul_inner u).const_mul 2)
  · exact hf.integrable.const_mul _

/-- `d ρ_f θ_f = ∫ f |v − u_f|²`. -/
theorem mul_temperature_eq_integral (hf : HasFiniteMoments f) (hρ : mass f ≠ 0) (hd : d ≠ 0) :
    d * mass f * temperature f = ∫ v, f v * ‖v - bulkVelocity f‖ ^ 2 := by
  rw [integral_mul_norm_sub_bulkVelocity_sq hf hρ, temperature]
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  field_simp

/-- A nonnegative distribution with positive mass and finite energy has positive temperature. -/
theorem temperature_pos (hf : HasFiniteMoments f) (hf0 : ∀ v, 0 ≤ f v) (hm : 0 < mass f)
    (hd : 0 < d) : 0 < temperature f := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set u := bulkVelocity f
  have hI : Integrable fun v ↦ f v * ‖v - u‖ ^ 2 :=
    hf.integrable_mul (by fun_prop) (C := 2 * (1 + ‖u‖ ^ 2)) fun v ↦ by
      rw [abs_of_nonneg (by positivity)]
      have h1 : ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
      nlinarith [norm_nonneg (v - u), norm_nonneg v, norm_nonneg u, sq_nonneg (‖v‖ - ‖u‖),
        mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖u‖)]
  have hpos : 0 < ∫ v, f v * ‖v - u‖ ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg (fun v ↦ mul_nonneg (hf0 v) (by positivity)) hI]
    have hsupp : 0 < volume (Function.support f) :=
      (integral_pos_iff_support_of_nonneg hf0 hf.integrable).1 hm
    have hsub : Function.support f ⊆ Function.support (fun v ↦ f v * ‖v - u‖ ^ 2) ∪ {u} := by
      intro v hv
      by_cases hvu : v = u
      · exact Or.inr hvu
      · left
        simp only [Function.mem_support] at hv ⊢
        exact mul_ne_zero hv (pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hvu)))
    refine hsupp.trans_le ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
    simp
  have hρ : mass f ≠ 0 := hm.ne'
  have h := mul_temperature_eq_integral hf hρ hd.ne'
  have hdm : (0 : ℝ) < d * mass f := mul_pos (Nat.cast_pos.2 hd) hm
  nlinarith

/-- The local Maxwellian has the mass of `f`. -/
theorem mass_localMaxwellian (hθ : 0 < temperature f) : mass (localMaxwellian f) = mass f :=
  mass_maxwellian hθ

/-- The local Maxwellian has the momentum of `f`. -/
theorem momentum_localMaxwellian (hθ : 0 < temperature f) :
    momentum (localMaxwellian f) = momentum f := by
  rw [localMaxwellian, momentum_maxwellian hθ,
    momentum_eq_mass_smul_bulkVelocity (mass_ne_zero_of_temperature_pos hθ)]

/-- The local Maxwellian has the energy of `f`. -/
theorem energy_localMaxwellian (hθ : 0 < temperature f) :
    energy (localMaxwellian f) = energy f := by
  rw [localMaxwellian, energy_maxwellian hθ, energy_eq_of_temperature_pos hθ]

section MaxwellianFields

variable {ρ θ : ℝ} {u : Vel d}

/-- If `ρ ≠ 0` and `0 < θ`, then `bulkVelocity (maxwellian ρ u θ)` equals `u`. -/
theorem bulkVelocity_maxwellian (hρ : ρ ≠ 0) (hθ : 0 < θ) :
    bulkVelocity (maxwellian ρ u θ) = u := by
  rw [bulkVelocity, mass_maxwellian hθ, momentum_maxwellian hθ, smul_smul, inv_mul_cancel₀ hρ,
    one_smul]

/-- Assume `ρ ≠ 0`, `d ≠ 0`, and `0 < θ`. Then `temperature (maxwellian ρ u θ)` equals `θ`. -/
theorem temperature_maxwellian (hρ : ρ ≠ 0) (hd : d ≠ 0) (hθ : 0 < θ) :
    temperature (maxwellian ρ u θ) = θ := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  rw [temperature, bulkVelocity_maxwellian hρ hθ, mass_maxwellian hθ, energy_maxwellian hθ]
  field_simp; ring

/-- A Maxwellian is its own local Maxwellian. -/
theorem localMaxwellian_maxwellian (hρ : ρ ≠ 0) (hd : d ≠ 0) (hθ : 0 < θ) :
    localMaxwellian (maxwellian ρ u θ) = maxwellian ρ u θ := by
  rw [localMaxwellian, mass_maxwellian hθ, bulkVelocity_maxwellian hρ hθ,
    temperature_maxwellian hρ hd hθ]

end MaxwellianFields

/-! ### Collision invariants -/

/-- Index set of the `d + 2` hydrodynamic modes: mass, the `d` momentum components, energy. -/
inductive HydroIdx (d : ℕ) where
  | mass
  | mom (j : Fin d)
  | energy
  deriving DecidableEq

namespace HydroIdx

/-- `HydroIdx d ≃ Unit ⊕ Fin d ⊕ Unit`. -/
def equivSum : HydroIdx d ≃ Unit ⊕ Fin d ⊕ Unit where
  toFun
    | mass => .inl ()
    | mom j => .inr (.inl j)
    | energy => .inr (.inr ())
  invFun
    | .inl _ => mass
    | .inr (.inl j) => mom j
    | .inr (.inr _) => energy
  left_inv i := by cases i <;> rfl
  right_inv x := by rcases x with _ | j | _ <;> rfl

/-- There are finitely many hydrodynamic indices. -/
instance : Fintype (HydroIdx d) := Fintype.ofEquiv _ equivSum.symm

/-- `∑ i, f i` equals `f mass + ∑ j, f (mom j) + f energy`. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (f : HydroIdx d → M) :
    ∑ i, f i = f mass + ∑ j, f (mom j) + f energy := by
  rw [← equivSum.symm.sum_comp]
  simp [Fintype.sum_sum_type, equivSum, add_assoc]

end HydroIdx

/-- The collision monomials `1, v₁, …, v_d, |v|²`. -/
def collisionMonomial : HydroIdx d → Vel d → ℝ
  | .mass, _ => 1
  | .mom j, v => v j
  | .energy, v => ‖v‖ ^ 2

/-- The space of collision invariants, `span{1, v₁, …, v_d, |v|²}`. -/
def collisionInvariants (d : ℕ) : Submodule ℝ (Vel d → ℝ) :=
  Submodule.span ℝ (Set.range (collisionMonomial (d := d)))

/-- `⟪b, v⟫` expands as the sum `∑ j, b j * v j`. -/
theorem inner_eq_sum_mul (b v : Vel d) : ⟪b, v⟫ = ∑ j, b j * v j := by
  simp [PiLp.inner_apply, mul_comm]

/-- The collision invariants are exactly `span{1, v₁, …, v_d, |v|²}`. -/
theorem isCollisionInvariant_iff_mem {ψ : Vel d → ℝ} :
    IsCollisionInvariant ψ ↔ ψ ∈ collisionInvariants d := by
  constructor
  · rintro ⟨a, b, c, h⟩
    have e : ψ = a • collisionMonomial .mass + ∑ j, b j • collisionMonomial (.mom j) +
        c • collisionMonomial .energy := by
      funext v
      simp [h, collisionMonomial, inner_eq_sum_mul, Finset.sum_apply]
    rw [e]
    refine add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      cases i with
      | mass => exact ⟨1, 0, 0, fun v ↦ by simp [collisionMonomial]⟩
      | mom j => exact ⟨0, EuclideanSpace.single j 1, 0, fun v ↦ by
          simp [collisionMonomial, EuclideanSpace.inner_single_left]⟩
      | energy => exact ⟨0, 0, 1, fun v ↦ by simp [collisionMonomial]⟩
    | zero => exact ⟨0, 0, 0, fun v ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, c, hx⟩ := hx
      obtain ⟨a', b', c', hy⟩ := hy
      exact ⟨a + a', b + b', c + c', fun v ↦ by simp [hx, hy, inner_add_left]; ring⟩
    | smul r x _ hx =>
      obtain ⟨a, b, c, hx⟩ := hx
      exact ⟨r * a, r • b, r * c, fun v ↦ by simp [hx, real_inner_smul_left]; ring⟩

/-- `fun v ↦ α + ⟪β, v - u⟫ + γ * ‖v - u‖ ^ 2` is a collision invariant. -/
theorem isCollisionInvariant_quad (α : ℝ) (β : Vel d) (γ : ℝ) (u : Vel d) :
    IsCollisionInvariant fun v ↦ α + ⟪β, v - u⟫ + γ * ‖v - u‖ ^ 2 :=
  ⟨α - ⟪β, u⟫ + γ * ‖u‖ ^ 2, β - (2 * γ) • u, γ, fun v ↦ by
    change α + ⟪β, v - u⟫ + γ * ‖v - u‖ ^ 2 = _
    rw [norm_sub_sq_real, inner_sub_right, inner_sub_left, real_inner_smul_left,
      real_inner_comm u v]; ring⟩

/-! ### The hydrodynamic basis -/

section Basis

variable {ρ θ : ℝ} {u : Vel d}

/-- The normalized hydrodynamic polynomials: `1`, `(vⱼ − uⱼ)/√θ`, `(|v − u|²/θ − d)/√(2d)`.
They are orthonormal in `L²(M_{1,u,θ})` (`integral_maxwellian_mul_hydroPoly_mul_hydroPoly`). -/
def hydroPoly (u : Vel d) (θ : ℝ) : HydroIdx d → Vel d → ℝ
  | .mass, _ => 1
  | .mom j, v => (v j - u j) / √θ
  | .energy, v => (‖v - u‖ ^ 2 / θ - d) / √(2 * d)

/-- Constant coefficient of `hydroPoly` in the form `α + ⟪β, v − u⟫ + γ |v − u|²`. -/
def hydroCoeffA (d : ℕ) : HydroIdx d → ℝ
  | .mass => 1
  | .mom _ => 0
  | .energy => -d / √(2 * d)

/-- Linear coefficient of `hydroPoly`. -/
def hydroCoeffB (θ : ℝ) : HydroIdx d → Vel d
  | .mass => 0
  | .mom j => (√θ)⁻¹ • EuclideanSpace.single j 1
  | .energy => 0

/-- Quadratic coefficient of `hydroPoly`. -/
def hydroCoeffC (θ : ℝ) : HydroIdx d → ℝ
  | .mass => 0
  | .mom _ => 0
  | .energy => (θ * √(2 * d))⁻¹

/-- `hydroPoly u θ i v` equals `hydroCoeffA d i + ⟪hydroCoeffB θ i, v - u⟫ + hydroCoeffC θ i * ‖v
- u‖ ^ 2`. -/
theorem hydroPoly_eq (i : HydroIdx d) (v : Vel d) :
    hydroPoly u θ i v =
      hydroCoeffA d i + ⟪hydroCoeffB θ i, v - u⟫ + hydroCoeffC θ i * ‖v - u‖ ^ 2 := by
  cases i with
  | mass => simp [hydroPoly, hydroCoeffA, hydroCoeffB, hydroCoeffC]
  | mom j =>
    simp [hydroPoly, hydroCoeffA, hydroCoeffB, hydroCoeffC, real_inner_smul_left,
      div_eq_inv_mul, EuclideanSpace.inner_single_left]
  | energy => simp only [hydroPoly, hydroCoeffA, hydroCoeffB, hydroCoeffC]; simp; ring

/-- `hydroPoly u θ i` is given pointwise by `fun v ↦ hydroCoeffA d i + ⟪hydroCoeffB θ i, v - u⟫ +
hydroCoeffC θ i * ‖v - u‖ ^ 2`. -/
theorem hydroPoly_fun_eq (i : HydroIdx d) :
    hydroPoly u θ i =
      fun v ↦ hydroCoeffA d i + ⟪hydroCoeffB θ i, v - u⟫ + hydroCoeffC θ i * ‖v - u‖ ^ 2 :=
  funext (hydroPoly_eq i)

/-- `hydroPoly u θ i` is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_hydroPoly (i : HydroIdx d) : PolyGrowth (hydroPoly u θ i) := by
  rw [hydroPoly_fun_eq]; poly_growth

/-- `hydroPoly u θ i` is continuous. -/
theorem continuous_hydroPoly (i : HydroIdx d) : Continuous (hydroPoly u θ i) :=
  (polyGrowth_hydroPoly i).1

/-- `hydroPoly u θ i` is a collision invariant. -/
theorem isCollisionInvariant_hydroPoly (i : HydroIdx d) :
    IsCollisionInvariant (hydroPoly u θ i) := by
  rw [hydroPoly_fun_eq]; exact isCollisionInvariant_quad _ _ _ _

/-- Quadratic growth bound for `α + ⟪β, v − u⟫ + γ |v − u|²`. -/
theorem abs_quad_le (α : ℝ) (β : Vel d) (γ : ℝ) (u v : Vel d) :
    |α + ⟪β, v - u⟫ + γ * ‖v - u‖ ^ 2| ≤
      (|α| + ‖β‖ * (1 + ‖u‖) + 2 * |γ| * (1 + ‖u‖ ^ 2)) * (1 + ‖v‖ ^ 2) := by
  have h1 : ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
  have hv := HasFiniteMoments.norm_le_one_add_sq v
  have h2 : ‖v - u‖ ≤ (1 + ‖u‖) * (1 + ‖v‖ ^ 2) := by nlinarith [norm_nonneg u, sq_nonneg ‖v‖]
  have h3 : ‖v - u‖ ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
    nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (v - u), sq_nonneg (‖v‖ - ‖u‖),
      mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖)]
  have hb : |⟪β, v - u⟫| ≤ ‖β‖ * ((1 + ‖u‖) * (1 + ‖v‖ ^ 2)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hc : |γ * ‖v - u‖ ^ 2| ≤ |γ| * (2 * (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖v - u‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have ha : |α| ≤ |α| * (1 + ‖v‖ ^ 2) := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
  calc |α + ⟪β, v - u⟫ + γ * ‖v - u‖ ^ 2| ≤ |α| + |⟪β, v - u⟫| + |γ * ‖v - u‖ ^ 2| :=
        abs_add_three _ _ _
    _ ≤ _ := by nlinarith

/-- There exists `C` such that for every `v`, the absolute value of `hydroPoly u θ i v` is bounded
above by `C * (1 + ‖v‖ ^ 2)`. -/
theorem exists_abs_hydroPoly_le (i : HydroIdx d) :
    ∃ C, ∀ v, |hydroPoly u θ i v| ≤ C * (1 + ‖v‖ ^ 2) :=
  ⟨_, fun v ↦ by rw [hydroPoly_eq]; exact abs_quad_le _ _ _ u v⟩

/-- `g · hydroPoly i` is integrable for `g` with finite moments. -/
theorem HasFiniteMoments.integrable_mul_hydroPoly {g : Vel d → ℝ} (hg : HasFiniteMoments g)
    (i : HydroIdx d) : Integrable fun v ↦ g v * hydroPoly u θ i v := by
  obtain ⟨C, hC⟩ := exists_abs_hydroPoly_le (u := u) (θ := θ) i
  exact hg.integrable_mul (continuous_hydroPoly i).aestronglyMeasurable hC

/-- Gram matrix of quadratic polynomials against a Maxwellian:
`∫ M (α + ⟪β,w⟫ + γ|w|²)(α' + ⟪β',w⟫ + γ'|w|²)
  = ρ (αα' + dθ(αγ' + α'γ) + θ⟪β,β'⟫ + d(d+2)θ² γγ')`, `w = v − u`. -/
theorem integral_maxwellian_mul_quad_mul_quad (hθ : 0 < θ) (α : ℝ) (β : Vel d) (γ α' : ℝ)
    (β' : Vel d) (γ' : ℝ) :
    ∫ v, maxwellian ρ u θ v * ((α + ⟪β, v - u⟫ + γ * ‖v - u‖ ^ 2) *
      (α' + ⟪β', v - u⟫ + γ' * ‖v - u‖ ^ 2)) =
      ρ * (α * α' + d * θ * (α * γ' + α' * γ) + θ * ⟪β, β'⟫ +
        d * (d + 2) * θ ^ 2 * (γ * γ')) := by
  have e : ∀ v, maxwellian ρ u θ v * ((α + ⟪β, v - u⟫ + γ * ‖v - u‖ ^ 2) *
      (α' + ⟪β', v - u⟫ + γ' * ‖v - u‖ ^ 2)) =
      α * α' * maxwellian ρ u θ v + α * (maxwellian ρ u θ v * ⟪β', v - u⟫) +
        α' * (maxwellian ρ u θ v * ⟪β, v - u⟫) +
        (α * γ' + α' * γ) * (maxwellian ρ u θ v * ‖v - u‖ ^ 2) +
        maxwellian ρ u θ v * (⟪β, v - u⟫ * ⟪β', v - u⟫) +
        γ' * (maxwellian ρ u θ v * (⟪β, v - u⟫ * ‖v - u‖ ^ 2)) +
        γ * (maxwellian ρ u θ v * (⟪β', v - u⟫ * ‖v - u‖ ^ 2)) +
        γ * γ' * (maxwellian ρ u θ v * ‖v - u‖ ^ 4) := by
    intro v; ring
  simp_rw [e]
  rw [integral_add, integral_add, integral_add, integral_add, integral_add, integral_add,
    integral_add]
  · simp only [integral_const_mul, integral_maxwellian hθ, integral_maxwellian_mul_inner_sub hθ,
      integral_maxwellian_mul_norm_sub_sq hθ,
      integral_maxwellian_mul_inner_sub_mul_inner_sub hθ,
      integral_maxwellian_mul_inner_sub_mul_norm_sub_sq hθ,
      integral_maxwellian_mul_norm_sub_pow_four hθ]
    ring
  all_goals maxwellian_integrable

/-- If `0 < d`, then `√(2 * (d : ℝ)) ^ 2` equals `2 * d`. -/
theorem sqrt_two_mul_sq (hd : 0 < d) : √(2 * (d : ℝ)) ^ 2 = 2 * d :=
  Real.sq_sqrt (by positivity)

/-- Orthogonality of the hydrodynamic polynomials:
`∫ M_{ρ,u,θ} pᵢ pⱼ = ρ δᵢⱼ`. -/
theorem integral_maxwellian_mul_hydroPoly_mul_hydroPoly (hθ : 0 < θ) (hd : 0 < d)
    (i j : HydroIdx d) :
    ∫ v, maxwellian ρ u θ v * (hydroPoly u θ i v * hydroPoly u θ j v) =
      if i = j then ρ else 0 := by
  simp_rw [hydroPoly_eq]
  rw [integral_maxwellian_mul_quad_mul_quad hθ]
  have hs : √θ ^ 2 = θ := Real.sq_sqrt hθ.le
  have hs0 : √θ ≠ 0 := (Real.sqrt_pos.2 hθ).ne'
  have h2 := sqrt_two_mul_sq hd
  have h20 : √(2 * (d : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hθ0 : θ ≠ 0 := hθ.ne'
  set s := √(2 * (d : ℝ))
  set r := √θ
  cases i <;> cases j <;>
    simp only [hydroCoeffA, mul_one, hydroCoeffC, mul_zero, add_zero, hydroCoeffB,
      inner_self_eq_norm_sq_to_K, norm_zero, RCLike.ofReal_real_eq_id, id_eq, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ↓reduceIte, inner_zero_left, reduceCtorEq,
      Nat.ofNat_nonneg, sqrt_mul, one_mul, mul_inv_rev, zero_mul, mul_eq_zero, inner_zero_right,
      real_inner_smul_right, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial,
      PiLp.single_apply, mul_ite, zero_add, HydroIdx.mom.injEq]
  · right; field_simp; ring
  · split_ifs
    · field_simp; rw [hs]
    · rfl
  · right; field_simp; ring
  · field_simp; rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- Every collision invariant is a combination of the hydrodynamic polynomials. -/
theorem exists_eq_sum_hydroPoly (hθ : 0 < θ) (hd : 0 < d) {ψ : Vel d → ℝ}
    (hψ : IsCollisionInvariant ψ) :
    ∃ c : HydroIdx d → ℝ, ∀ v, ψ v = ∑ i, c i * hydroPoly u θ i v := by
  obtain ⟨a, b, c, h⟩ := hψ
  have hs0 : √θ ≠ 0 := (Real.sqrt_pos.2 hθ).ne'
  have h20 : √(2 * (d : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨fun
    | .mass => a + ⟪b, u⟫ + c * ‖u‖ ^ 2 + c * d * θ
    | .mom j => √θ * (b j + 2 * c * u j)
    | .energy => c * θ * √(2 * d), fun v ↦ ?_⟩
  rw [HydroIdx.sum_eq]
  simp only [hydroPoly]
  have hsum : ∑ j : Fin d, √θ * (b j + 2 * c * u j) * ((v j - u j) / √θ) =
      ⟪b + (2 * c) • u, v - u⟫ := by
    rw [inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
  rw [hsum, h, inner_add_left, real_inner_smul_left]
  have hv : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * ⟪u, v - u⟫ + ‖u‖ ^ 2 := by
    have h' := norm_add_sq_real (v - u) u
    rw [sub_add_cancel] at h'
    rw [h', real_inner_comm]
  have hb : ⟪b, v⟫ = ⟪b, v - u⟫ + ⟪b, u⟫ := by rw [inner_sub_right]; ring
  rw [hv, hb]
  field_simp
  ring

end Basis

/-! ### The macroscopic projection in `L²(M⁻¹ dv)` -/

section Projection

variable {ρ θ : ℝ} {u : Vel d}

/-- The orthonormal basis `eᵢ = M pᵢ / √ρ` of `span{M, v₁M, …, v_dM, |v|²M}` in `L²(M⁻¹ dv)`,
`M = M_{ρ,u,θ}`: `M/√ρ`, `(vⱼ − uⱼ)/√θ · M/√ρ`, `(|v − u|²/θ − d)/√(2d) · M/√ρ`. -/
def hydroBasis (ρ : ℝ) (u : Vel d) (θ : ℝ) (i : HydroIdx d) (v : Vel d) : ℝ :=
  maxwellian ρ u θ v * hydroPoly u θ i v / √ρ

/-- Orthonormality of `hydroBasis` in `L²(M⁻¹ dv)`: `∫ eᵢ eⱼ / M = δᵢⱼ`. -/
theorem integral_hydroBasis_mul_hydroBasis_div (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d)
    (i j : HydroIdx d) :
    ∫ v, hydroBasis ρ u θ i v * hydroBasis ρ u θ j v / maxwellian ρ u θ v =
      if i = j then 1 else 0 := by
  have hr : √ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hr0 : √ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have e : ∀ v, hydroBasis ρ u θ i v * hydroBasis ρ u θ j v / maxwellian ρ u θ v =
      ρ⁻¹ * (maxwellian ρ u θ v * (hydroPoly u θ i v * hydroPoly u θ j v)) := by
    intro v
    have hM := (maxwellian_pos (u := u) hρ hθ v).ne'
    simp only [hydroBasis]
    field_simp
    rw [hr]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_maxwellian_mul_hydroPoly_mul_hydroPoly hθ hd]
  split_ifs <;> simp [hρ.ne']

/-- The orthogonal projection of `L²(M⁻¹ dv)` onto `span{M, v₁M, …, v_dM, |v|²M}`:
`P_M g = ∑ᵢ ⟪g, eᵢ⟫_{L²(M⁻¹)} eᵢ`. -/
def projM (ρ : ℝ) (u : Vel d) (θ : ℝ) (g : Vel d → ℝ) (v : Vel d) : ℝ :=
  ∑ i, (∫ w, g w * hydroBasis ρ u θ i w / maxwellian ρ u θ w) * hydroBasis ρ u θ i v

/-- The polynomial part of `P_M g`: `ρ⁻¹ ∑ᵢ (∫ g pᵢ) pᵢ`. -/
def projPoly (ρ : ℝ) (u : Vel d) (θ : ℝ) (g : Vel d → ℝ) (v : Vel d) : ℝ :=
  ∑ i, ρ⁻¹ * (∫ w, g w * hydroPoly u θ i w) * hydroPoly u θ i v

/-- `P_M g = M · ρ⁻¹ ∑ᵢ (∫ g pᵢ) pᵢ`. -/
theorem projM_eq (hρ : 0 < ρ) (hθ : 0 < θ) (g : Vel d → ℝ) :
    projM ρ u θ g = fun v ↦ maxwellian ρ u θ v * projPoly ρ u θ g v := by
  have hr : √ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hr0 : √ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have e : ∀ i w, g w * hydroBasis ρ u θ i w / maxwellian ρ u θ w =
      (√ρ)⁻¹ * (g w * hydroPoly u θ i w) := by
    intro i w
    have hM := (maxwellian_pos (u := u) hρ hθ w).ne'
    simp only [hydroBasis]; field_simp
  funext v
  simp_rw [projM, e, integral_const_mul, projPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hydroBasis]
  field_simp
  rw [hr]; ring

/-- `projPoly ρ u θ g` is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_projPoly (g : Vel d → ℝ) : PolyGrowth (projPoly ρ u θ g) :=
  PolyGrowth.sum _ fun i _ ↦ (PolyGrowth.const _).mul (polyGrowth_hydroPoly i)

/-- `projPoly ρ u θ g` is a collision invariant. -/
theorem isCollisionInvariant_projPoly (g : Vel d → ℝ) :
    IsCollisionInvariant (projPoly ρ u θ g) := by
  rw [isCollisionInvariant_iff_mem]
  have : projPoly ρ u θ g = ∑ i, (ρ⁻¹ * ∫ w, g w * hydroPoly u θ i w) • hydroPoly u θ i := by
    funext v; simp [projPoly, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (isCollisionInvariant_iff_mem.1 (isCollisionInvariant_hydroPoly i))

/-- `P_M g` lies in `M · span{1, v, |v|²}`. -/
theorem exists_projM_eq (hρ : 0 < ρ) (hθ : 0 < θ) (g : Vel d → ℝ) :
    ∃ ψ, IsCollisionInvariant ψ ∧ projM ρ u θ g = fun v ↦ maxwellian ρ u θ v * ψ v :=
  ⟨_, isCollisionInvariant_projPoly g, projM_eq hρ hθ g⟩

/-- Assume `0 < ρ`, `0 < θ`, and `P` is continuous and grows at most polynomially in velocity.
Then `fun v ↦ projM ρ u θ g v * P v` is integrable. -/
theorem integrable_projM_mul (hρ : 0 < ρ) (hθ : 0 < θ) (g : Vel d → ℝ) {P : Vel d → ℝ}
    (hP : PolyGrowth P) : Integrable fun v ↦ projM ρ u θ g v * P v := by
  rw [projM_eq hρ hθ]
  have := ((polyGrowth_projPoly (ρ := ρ) (u := u) (θ := θ) g).mul hP).integrable_maxwellian_mul
    (ρ := ρ) (u := u) hθ
  exact this.congr (Filter.Eventually.of_forall fun v ↦ by beta_reduce; ring)

/-- If `0 < ρ` and `0 < θ`, then `projM ρ u θ g` has finite moments. -/
theorem hasFiniteMoments_projM (hρ : 0 < ρ) (hθ : 0 < θ) (g : Vel d → ℝ) :
    HasFiniteMoments (projM ρ u θ g) := by
  rw [projM_eq hρ hθ]
  exact (polyGrowth_projPoly g).hasFiniteMoments_maxwellian_mul hθ

/-- `P_M` preserves the moments against the hydrodynamic polynomials. -/
theorem integral_projM_mul_hydroPoly (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) (g : Vel d → ℝ)
    (j : HydroIdx d) :
    ∫ v, projM ρ u θ g v * hydroPoly u θ j v = ∫ v, g v * hydroPoly u θ j v := by
  rw [projM_eq hρ hθ]
  have e : ∀ v, maxwellian ρ u θ v * projPoly ρ u θ g v * hydroPoly u θ j v =
      ∑ i, ρ⁻¹ * (∫ w, g w * hydroPoly u θ i w) *
        (maxwellian ρ u θ v * (hydroPoly u θ i v * hydroPoly u θ j v)) := by
    intro v; simp only [projPoly, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ ↦
    ((((polyGrowth_hydroPoly i).mul (polyGrowth_hydroPoly j)).integrable_maxwellian_mul
      (ρ := ρ) hθ).const_mul _)]
  simp_rw [integral_const_mul, integral_maxwellian_mul_hydroPoly_mul_hydroPoly hθ hd]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

/-- `P_M² = P_M`. -/
theorem projM_projM (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) (g : Vel d → ℝ) :
    projM ρ u θ (projM ρ u θ g) = projM ρ u θ g := by
  have h := integral_projM_mul_hydroPoly (u := u) hρ hθ hd g
  conv_lhs => rw [projM_eq hρ hθ]
  simp only [projPoly, h]
  rw [projM_eq hρ hθ]; rfl

/-- `P_M` preserves the moments against every collision invariant. -/
theorem integral_projM_mul (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) {g : Vel d → ℝ}
    (hg : HasFiniteMoments g) {ψ : Vel d → ℝ} (hψ : IsCollisionInvariant ψ) :
    ∫ v, projM ρ u θ g v * ψ v = ∫ v, g v * ψ v := by
  obtain ⟨c, hc⟩ := exists_eq_sum_hydroPoly (u := u) hθ hd hψ
  simp_rw [hc, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ ?_, integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_left_comm _ (c i)]
    rw [integral_const_mul, integral_const_mul, integral_projM_mul_hydroPoly hρ hθ hd]
  · exact ((hg.integrable_mul_hydroPoly i).const_mul (c i)).congr
      (Filter.Eventually.of_forall fun v ↦ by ring)
  · exact ((integrable_projM_mul hρ hθ g (polyGrowth_hydroPoly i)).const_mul (c i)).congr
      (Filter.Eventually.of_forall fun v ↦ by ring)

/-- `P_M g` has the mass of `g`. -/
theorem mass_projM (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) {g : Vel d → ℝ}
    (hg : HasFiniteMoments g) : mass (projM ρ u θ g) = mass g := by
  simpa [mass] using integral_projM_mul (u := u) hρ hθ hd hg (ψ := fun _ ↦ 1)
    ⟨1, 0, 0, fun v ↦ by simp⟩

/-- `P_M g` has the energy of `g`. -/
theorem energy_projM (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) {g : Vel d → ℝ}
    (hg : HasFiniteMoments g) : energy (projM ρ u θ g) = energy g :=
  integral_projM_mul (u := u) hρ hθ hd hg (ψ := fun v ↦ ‖v‖ ^ 2) ⟨0, 0, 1, fun v ↦ by simp⟩

/-- `P_M g` has the momentum of `g`. -/
theorem momentum_projM (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) {g : Vel d → ℝ}
    (hg : HasFiniteMoments g) : momentum (projM ρ u θ g) = momentum g := by
  refine ext_inner_left ℝ fun a ↦ ?_
  rw [momentum, momentum, ← integral_inner (hasFiniteMoments_projM hρ hθ g).integrable_smul,
    ← integral_inner hg.integrable_smul]
  simp_rw [real_inner_smul_right]
  exact integral_projM_mul (u := u) hρ hθ hd hg (ψ := fun v ↦ ⟪a, v⟫) ⟨0, a, 0, fun v ↦ by simp⟩

/-- `g − P_M g` has zero mass. -/
theorem mass_sub_projM (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) {g : Vel d → ℝ}
    (hg : HasFiniteMoments g) : mass (fun v ↦ g v - projM ρ u θ g v) = 0 := by
  rw [mass, integral_sub hg.integrable (hasFiniteMoments_projM hρ hθ g).integrable, ← mass,
    ← mass, mass_projM hρ hθ hd hg, sub_self]

/-- `g − P_M g` has zero momentum. -/
theorem momentum_sub_projM (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) {g : Vel d → ℝ}
    (hg : HasFiniteMoments g) : momentum (fun v ↦ g v - projM ρ u θ g v) = 0 := by
  simp_rw [momentum, sub_smul]
  rw [integral_sub hg.integrable_smul (hasFiniteMoments_projM hρ hθ g).integrable_smul, ← momentum,
    ← momentum, momentum_projM hρ hθ hd hg, sub_self]

/-- `g − P_M g` has zero energy. -/
theorem energy_sub_projM (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) {g : Vel d → ℝ}
    (hg : HasFiniteMoments g) : energy (fun v ↦ g v - projM ρ u θ g v) = 0 := by
  simp_rw [energy, sub_mul]
  rw [integral_sub hg.integrable_mul_norm_sq
    (hasFiniteMoments_projM hρ hθ g).integrable_mul_norm_sq, ← energy, ← energy,
    energy_projM hρ hθ hd hg, sub_self]

/-- `P_M` is self-adjoint in `L²(M⁻¹ dv)`: `∫ (P_M g) h / M = ∫ g (P_M h) / M`. -/
theorem integral_projM_mul_div (hρ : 0 < ρ) (hθ : 0 < θ) {g h : Vel d → ℝ}
    (hg : HasFiniteMoments g) (hh : HasFiniteMoments h) :
    ∫ v, projM ρ u θ g v * h v / maxwellian ρ u θ v =
      ∫ v, g v * projM ρ u θ h v / maxwellian ρ u θ v := by
  have key : ∀ (g h : Vel d → ℝ), HasFiniteMoments h →
      ∫ v, projM ρ u θ g v * h v / maxwellian ρ u θ v =
        ∑ i, ρ⁻¹ * (∫ w, g w * hydroPoly u θ i w) * ∫ w, h w * hydroPoly u θ i w := by
    intro g h hh
    have e : ∀ v, projM ρ u θ g v * h v / maxwellian ρ u θ v =
        ∑ i, ρ⁻¹ * (∫ w, g w * hydroPoly u θ i w) * (h v * hydroPoly u θ i v) := by
      intro v
      have hM := (maxwellian_pos (u := u) hρ hθ v).ne'
      rw [projM_eq hρ hθ]
      simp only [projPoly, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ ↦ (hh.integrable_mul_hydroPoly i).const_mul _]
    simp_rw [integral_const_mul]
  rw [key g h hh]
  simp_rw [mul_comm (g _) (projM ρ u θ h _)]
  rw [key h g hg]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- `P_M` fixes `M ψ` for every collision invariant `ψ`. -/
theorem projM_maxwellian_mul (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) {ψ : Vel d → ℝ}
    (hψ : IsCollisionInvariant ψ) :
    projM ρ u θ (fun v ↦ maxwellian ρ u θ v * ψ v) = fun v ↦ maxwellian ρ u θ v * ψ v := by
  obtain ⟨c, hc⟩ := exists_eq_sum_hydroPoly (u := u) hθ hd hψ
  rw [projM_eq hρ hθ]
  funext v
  congr 1
  have hcoef : ∀ i, ∫ w, maxwellian ρ u θ w * ψ w * hydroPoly u θ i w = ρ * c i := by
    intro i
    have e : ∀ w, maxwellian ρ u θ w * ψ w * hydroPoly u θ i w =
        ∑ k, c k * (maxwellian ρ u θ w * (hydroPoly u θ k w * hydroPoly u θ i w)) := by
      intro w; rw [hc, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun k _ ↦
      ((((polyGrowth_hydroPoly k).mul (polyGrowth_hydroPoly i)).integrable_maxwellian_mul
        (ρ := ρ) hθ).const_mul _)]
    simp_rw [integral_const_mul, integral_maxwellian_mul_hydroPoly_mul_hydroPoly hθ hd]
    simp [mul_comm]
  simp only [projPoly, hcoef]
  rw [hc v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- `P_M M = M`. -/
theorem projM_maxwellian (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) :
    projM ρ u θ (maxwellian ρ u θ) = maxwellian ρ u θ := by
  simpa using projM_maxwellian_mul (u := u) hρ hθ hd (ψ := fun _ ↦ 1) ⟨1, 0, 0, fun v ↦ by simp⟩

/-- The range of `P_M`: `P_M g = g` iff `g = M ψ` with `ψ` a collision invariant. -/
theorem projM_eq_self_iff (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) {g : Vel d → ℝ} :
    projM ρ u θ g = g ↔ ∃ ψ, IsCollisionInvariant ψ ∧ g = fun v ↦ maxwellian ρ u θ v * ψ v := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, e⟩ := exists_projM_eq (u := u) hρ hθ g
    exact ⟨ψ, hψ, h ▸ e⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact projM_maxwellian_mul hρ hθ hd hψ

end Projection

/-! ### BCGJVY's normalization: `L²(dv)` with `M₁^{1/2}` weights

BCGJVY (2.19)–(2.21) write `F = M + M₁^{1/2} F̃` with `M₁ = M_{1,u,θ}` and project `F̃` in
`L²(dv)` onto `span{Φᵢ}`, `Φᵢ = pᵢ M₁^{1/2}`. This is conjugate to `projM 1 u θ` by
`M₁^{1/2}` (`sqrt_mul_macroProj`). -/

section Macro

variable {θ : ℝ} {u : Vel d}

/-- `Φᵢ = pᵢ M₁^{1/2}`, `M₁ = M_{1,u,θ}`: `M₁^{1/2}`, `(vⱼ − uⱼ)/√θ M₁^{1/2}`,
`(|v − u|²/θ − d)/√(2d) M₁^{1/2}` (BCGJVY (2.20) for `d = 3`). -/
def macroBasis (u : Vel d) (θ : ℝ) (i : HydroIdx d) (v : Vel d) : ℝ :=
  hydroPoly u θ i v * √(maxwellian 1 u θ v)

/-- If `0 ≤ θ`, then `macroBasis u θ i v * macroBasis u θ j v` equals `maxwellian 1 u θ v *
(hydroPoly u θ i v * hydroPoly u θ j v)`. -/
theorem macroBasis_mul_macroBasis (hθ : 0 ≤ θ) (i j : HydroIdx d) (v : Vel d) :
    macroBasis u θ i v * macroBasis u θ j v =
      maxwellian 1 u θ v * (hydroPoly u θ i v * hydroPoly u θ j v) := by
  have h := Real.mul_self_sqrt (maxwellian_nonneg (u := u) zero_le_one hθ v)
  simp only [macroBasis]
  linear_combination hydroPoly u θ i v * hydroPoly u θ j v * h

/-- `macroBasis u θ i` is continuous. -/
theorem continuous_macroBasis (i : HydroIdx d) : Continuous (macroBasis u θ i) :=
  (continuous_hydroPoly i).mul continuous_maxwellian.sqrt

/-- If `0 < θ`, then `fun v ↦ macroBasis u θ i v * macroBasis u θ j v` is integrable. -/
theorem integrable_macroBasis_mul_macroBasis (hθ : 0 < θ) (i j : HydroIdx d) :
    Integrable fun v ↦ macroBasis u θ i v * macroBasis u θ j v := by
  simp_rw [macroBasis_mul_macroBasis hθ.le]
  exact ((polyGrowth_hydroPoly i).mul (polyGrowth_hydroPoly j)).integrable_maxwellian_mul hθ

/-- Orthonormality: `∫ Φᵢ Φⱼ = δᵢⱼ` (BCGJVY (2.20)). -/
theorem integral_macroBasis_mul_macroBasis (hθ : 0 < θ) (hd : 0 < d) (i j : HydroIdx d) :
    ∫ v, macroBasis u θ i v * macroBasis u θ j v = if i = j then 1 else 0 := by
  simp_rw [macroBasis_mul_macroBasis hθ.le]
  exact integral_maxwellian_mul_hydroPoly_mul_hydroPoly hθ hd i j

/-- If `0 < θ`, then `macroBasis u θ i` belongs to $L^2$. -/
theorem memLp_macroBasis (hθ : 0 < θ) (i : HydroIdx d) : MemLp (macroBasis u θ i) 2 := by
  rw [memLp_two_iff_integrable_sq (continuous_macroBasis i).aestronglyMeasurable]
  simpa [sq] using integrable_macroBasis_mul_macroBasis (u := u) hθ i i

/-- If `0 < θ` and `g` belongs to $L^2$, then `fun v ↦ g v * macroBasis u θ i v` is integrable.
-/
theorem MemLp.integrable_mul_macroBasis (hθ : 0 < θ) {g : Vel d → ℝ} (hg : MemLp g 2)
    (i : HydroIdx d) : Integrable fun v ↦ g v * macroBasis u θ i v :=
  hg.integrable_mul (memLp_macroBasis hθ i)

/-- BCGJVY's macroscopic projection `P_M g = ∑ᵢ ⟪g, Φᵢ⟫ Φᵢ` in `L²(dv)` (2.21a). -/
def macroProj (u : Vel d) (θ : ℝ) (g : Vel d → ℝ) (v : Vel d) : ℝ :=
  ∑ i, (∫ w, g w * macroBasis u θ i w) * macroBasis u θ i v

/-- If `∀ i, Integrable fun v ↦ h v * macroBasis u θ i v`, then `∫ v, macroProj u θ g v * h v`
expands as the sum `∑ i, (∫ w, g w * macroBasis u θ i w) * ∫ w, h w * macroBasis u θ i w`. -/
theorem integral_macroProj_mul (g : Vel d → ℝ) {h : Vel d → ℝ}
    (hh : ∀ i, Integrable fun v ↦ h v * macroBasis u θ i v) :
    ∫ v, macroProj u θ g v * h v =
      ∑ i, (∫ w, g w * macroBasis u θ i w) * ∫ w, h w * macroBasis u θ i w := by
  have e : ∀ v, macroProj u θ g v * h v =
      ∑ i, (∫ w, g w * macroBasis u θ i w) * (h v * macroBasis u θ i v) := by
    intro v; simp only [macroProj, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ ↦ (hh i).const_mul _]
  simp_rw [integral_const_mul]

/-- `P_M` preserves the coefficients: `⟪P_M g, Φⱼ⟫ = ⟪g, Φⱼ⟫`. -/
theorem integral_macroProj_mul_macroBasis (hθ : 0 < θ) (hd : 0 < d) (g : Vel d → ℝ)
    (j : HydroIdx d) :
    ∫ v, macroProj u θ g v * macroBasis u θ j v = ∫ v, g v * macroBasis u θ j v := by
  rw [integral_macroProj_mul g fun i ↦ by
    simpa [mul_comm] using integrable_macroBasis_mul_macroBasis (u := u) hθ i j]
  simp_rw [mul_comm (macroBasis u θ j _), integral_macroBasis_mul_macroBasis hθ hd]
  simp

/-- `P_M² = P_M`. -/
theorem macroProj_macroProj (hθ : 0 < θ) (hd : 0 < d) (g : Vel d → ℝ) :
    macroProj u θ (macroProj u θ g) = macroProj u θ g := by
  funext v
  change ∑ i, (∫ w, macroProj u θ g w * macroBasis u θ i w) * macroBasis u θ i v = _
  simp only [integral_macroProj_mul_macroBasis hθ hd]
  rfl

/-- `P_M Φⱼ = Φⱼ`; in particular `P_M M₁^{1/2} = M₁^{1/2}`. -/
theorem macroProj_macroBasis (hθ : 0 < θ) (hd : 0 < d) (j : HydroIdx d) :
    macroProj u θ (macroBasis u θ j) = macroBasis u θ j := by
  funext v
  simp only [macroProj, mul_comm (macroBasis u θ j _), integral_macroBasis_mul_macroBasis hθ hd]
  simp

/-- `P_M` is self-adjoint in `L²(dv)`. -/
theorem integral_macroProj_mul_eq {g h : Vel d → ℝ}
    (hg : ∀ i, Integrable fun v ↦ g v * macroBasis u θ i v)
    (hh : ∀ i, Integrable fun v ↦ h v * macroBasis u θ i v) :
    ∫ v, macroProj u θ g v * h v = ∫ v, g v * macroProj u θ h v := by
  have e : ∫ v, g v * macroProj u θ h v = ∫ v, macroProj u θ h v * g v :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ mul_comm _ _)
  rw [integral_macroProj_mul g hh, e, integral_macroProj_mul h hg]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `g − P_M g` is orthogonal to every `Φⱼ` (BCGJVY's `P_m = I − P_M`). -/
theorem integral_sub_macroProj_mul_macroBasis (hθ : 0 < θ) (hd : 0 < d) {g : Vel d → ℝ}
    (j : HydroIdx d) (hg : Integrable fun v ↦ g v * macroBasis u θ j v) :
    ∫ v, (g v - macroProj u θ g v) * macroBasis u θ j v = 0 := by
  have hP : Integrable fun v ↦ macroProj u θ g v * macroBasis u θ j v := by
    have e : (fun v ↦ macroProj u θ g v * macroBasis u θ j v) = fun v ↦
        ∑ i, (∫ w, g w * macroBasis u θ i w) * (macroBasis u θ i v * macroBasis u θ j v) := by
      funext v; simp only [macroProj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]
    exact integrable_finsetSum _ fun i _ ↦
      (integrable_macroBasis_mul_macroBasis hθ i j).const_mul _
  simp_rw [sub_mul]
  rw [integral_sub hg hP, integral_macroProj_mul_macroBasis hθ hd, sub_self]

/-- Conjugation with `projM`: `M₁^{1/2} P_M g = projM 1 u θ (M₁^{1/2} g)`. -/
theorem sqrt_mul_macroProj (hθ : 0 < θ) (g : Vel d → ℝ) (v : Vel d) :
    √(maxwellian 1 u θ v) * macroProj u θ g v =
      projM 1 u θ (fun w ↦ √(maxwellian 1 u θ w) * g w) v := by
  rw [projM_eq one_pos hθ]
  have h := Real.mul_self_sqrt (maxwellian_nonneg (u := u) zero_le_one hθ.le v)
  simp only [macroProj, projPoly, macroBasis, Finset.mul_sum, inv_one, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : ∫ w, g w * (hydroPoly u θ i w * √(maxwellian 1 u θ w)) =
      ∫ w, √(maxwellian 1 u θ w) * g w * hydroPoly u θ i w :=
    integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
  rw [e]
  linear_combination (∫ w, √(maxwellian 1 u θ w) * g w * hydroPoly u θ i w) *
    hydroPoly u θ i v * h

end Macro

end KineticTheory
