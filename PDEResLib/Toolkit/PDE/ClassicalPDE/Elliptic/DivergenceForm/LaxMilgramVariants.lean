import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.WeakSolutions

/-!
# Lax–Milgram variants for divergence-form operators with lower-order terms

This file complements `WeakSolutions.lean` (which treats `Lu = −Σ ∂ᵢ(aᵢⱼ ∂ⱼu)` with `L²` data)
with the variants that occur in the training problems:

* `IsCoercive.existsUnique_forall_eq` — the **Lax–Milgram theorem** in its textbook form: on a real
  Hilbert space, a bounded coercive bilinear form `B` and a bounded linear functional `F` determine
  a unique `u` with `B(u, v) = F(v)` for all `v` (packaging Mathlib's
  `IsCoercive.continuousLinearEquivOfBilin`).
* `Elliptic.IsWeakSolutionDual` — weak solutions of `Lu = F`, `u = 0` on `∂Ω`, for data
  `F ∈ H⁻¹(Ω) = (H¹₀(Ω))*` (`H1Neg volume Ω ℝ`); `existsUnique_weakSolutionDual_of_isCoercive` is
  Lax–Milgram for the form `parabilinform P` (any `ParabolicCoeffs`, i.e.
  `Lu = −Σ∂ᵢ(aᵢⱼ∂ⱼu) + Σ bᵢ ∂ᵢu + cu`).
* `Elliptic.bilinCLM_isCoercive_of_potential_ge` — **coercivity with a potential** `c ≥ −lam`
  a.e. (no drift), for `lam C_P < θ`, where `C_P` is the Poincaré constant of the domain; hence
  `existsUnique_weakSolutionDual_of_potential_ge`.
* `Elliptic.existsUnique_weakSolutionDual_shift` — the **`lam`-shift**: for every bounded,
  uniformly elliptic `P` (drift allowed) and `lam ≥ γ` (`γ` the Gårding constant), the operator
  `L + lam` has a unique weak solution for every `F ∈ H⁻¹` (Poincaré-free).
* `Elliptic.norm_le_of_isWeakSolutionDual` — the **a priori `H¹` bound**
  `‖u‖_{H¹} ≤ C (‖F‖_{H⁻¹} + ‖u‖_{L²})` for weak solutions of operators with drift
  (`C` depends on `θ`, the coefficient bound and the dimension only).
* `Elliptic.parabilinform_symm` — symmetry of the form for symmetric drift-free coefficients.
* Coefficient constructors: `driftFreeCoeffs a c` (`b ≡ 0`), `laplaceDriftCoeffs b`
  (`−Δ + Σ bᵢ∂ᵢ`), with their ellipticity/boundedness lemmas.
-/

open MeasureTheory Filter TopologicalSpace ParabolicCoeffs PDEResLib

namespace Elliptic

/-! ### The Lax–Milgram theorem -/

/-- **Lax–Milgram theorem.** Let `V` be a real Hilbert space, `B : V →L V →L ℝ` a bounded
bilinear form which is coercive (`∃ β > 0, B(v,v) ≥ β ‖v‖²`), and `F ∈ V*` a bounded linear
functional. Then there is a unique `u ∈ V` with `B(u, v) = F(v)` for all `v ∈ V`. -/
theorem _root_.IsCoercive.existsUnique_forall_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (F : V →L[ℝ] ℝ) :
    ∃! u : V, ∀ v : V, B u v = F v := by
  set f := (InnerProductSpace.toDual ℝ V).symm F with hf
  have hfw : ∀ w, inner ℝ f w = F w := fun w ↦ InnerProductSpace.toDual_symm_apply
  refine ⟨hB.continuousLinearEquivOfBilin.symm f, fun v ↦ ?_, fun u' hu' ↦ ?_⟩
  · have h := hB.continuousLinearEquivOfBilin_apply (hB.continuousLinearEquivOfBilin.symm f) v
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [← h, hfw]
  · have h : ∀ w, inner ℝ f w = B u' w := fun w ↦ by rw [hfw, hu' w]
    have := hB.unique_continuousLinearEquivOfBilin h
    rw [this, ContinuousLinearEquiv.symm_apply_apply]

/-- Lax–Milgram with the coercivity constant made explicit: if `β > 0` and `β ‖v‖² ≤ B(v,v)` for
all `v`, then every `F ∈ V*` has a unique `u` with `B(u, ·) = F`. -/
theorem existsUnique_forall_eq_of_coercive {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [CompleteSpace V] (B : V →L[ℝ] V →L[ℝ] ℝ) {β : ℝ} (hβ : 0 < β)
    (hcoer : ∀ v : V, β * ‖v‖ ^ 2 ≤ B v v) (F : V →L[ℝ] ℝ) :
    ∃! u : V, ∀ v : V, B u v = F v :=
  IsCoercive.existsUnique_forall_eq (B := B)
    ⟨β, hβ, fun v ↦ by rw [mul_assoc, ← sq]; exact hcoer v⟩ F

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### Weak solutions with `H⁻¹` data -/

/-- **Weak solution with `H⁻¹` data**: `u ∈ H¹₀(Ω)` is a weak solution of `Lu = F in Ω`,
`u = 0 on ∂Ω`, for `F ∈ H⁻¹(Ω) = (H¹₀(Ω))*`, when `B(u, v) = ⟨F, v⟩` for all `v ∈ H¹₀(Ω)`. -/
def IsWeakSolutionDual (P : ParabolicCoeffs d) (F : H1Neg volume Ω ℝ)
    (u : H1Zero volume Ω ℝ) : Prop :=
  ∀ v : H1Zero volume Ω ℝ, parabilinform P u v = F v

/-- For `L²` data `f`, viewed in `H⁻¹` through the inclusion `HkNeg.ofLp`, the `H⁻¹` notion
agrees with `IsWeakSolution`. -/
theorem isWeakSolutionDual_ofLp (P : ParabolicCoeffs d)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (u : H1Zero volume Ω ℝ) :
    IsWeakSolutionDual P (HkNeg.ofLp volume Ω 1 ℝ f) u ↔ IsWeakSolution P f u :=
  Iff.rfl

/-- **Lax–Milgram for `parabilinform`**: if the form is coercive on `H¹₀(Ω)`, every `F ∈ H⁻¹(Ω)`
has a unique weak solution. -/
theorem existsUnique_weakSolutionDual_of_isCoercive (P : ParabolicCoeffs d) {M : ℝ}
    (hM : P.IsBounded M) (hcoer : IsCoercive (bilinCLM (Ω := Ω) P hM))
    (F : H1Neg volume Ω ℝ) :
    ∃! u : H1Zero volume Ω ℝ, IsWeakSolutionDual P F u :=
  hcoer.existsUnique_forall_eq F

/-- **Uniqueness** from coercivity alone. -/
theorem IsWeakSolutionDual.unique_of_isCoercive (P : ParabolicCoeffs d) {M : ℝ}
    (hM : P.IsBounded M) (hcoer : IsCoercive (bilinCLM (Ω := Ω) P hM))
    {F : H1Neg volume Ω ℝ} {u u' : H1Zero volume Ω ℝ}
    (hu : IsWeakSolutionDual P F u) (hu' : IsWeakSolutionDual P F u') : u = u' :=
  (existsUnique_weakSolutionDual_of_isCoercive P hM hcoer F).unique hu hu'

/-! ### Coefficient bookkeeping -/

/-- No drift term: `b ≡ 0`. -/
def IsDriftFree (P : ParabolicCoeffs d) : Prop := ∀ i x, P.b i x = 0

/-- If `P` has only a second-order part, then `P` has vanishing drift. -/
theorem IsSecondOrderOnly.isDriftFree {P : ParabolicCoeffs d} (h : IsSecondOrderOnly P) :
    IsDriftFree P := h.1

/-- Coefficients with principal part `a`, no drift, potential `c`:
`Lu = −Σ ∂ᵢ(aᵢⱼ ∂ⱼu) + c u`. -/
noncomputable def driftFreeCoeffs (a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (c : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Measurable c) :
    ParabolicCoeffs d where
  a := a
  b _ _ := 0
  c := c
  aMeasurable := ha
  bMeasurable _ := measurable_const
  cMeasurable := hc

/-- If `∀ i j, Measurable (a i j)` and `c` is measurable, then `driftFreeCoeffs a ha c hc` has
vanishing drift. -/
theorem driftFreeCoeffs_isDriftFree (a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (c : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Measurable c) :
    IsDriftFree (driftFreeCoeffs a ha c hc) := fun _ _ ↦ rfl

/-- Uniformly bounded measurable principal coefficients and potential give bounded drift-free
coefficients. -/
theorem driftFreeCoeffs_isBounded (a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (c : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Measurable c)
    {Ma Mc : ℝ} (hMa : ∀ i j x, |a i j x| ≤ Ma) (hMc : ∀ x, |c x| ≤ Mc) :
    (driftFreeCoeffs a ha c hc).IsBounded (max Ma Mc) := by
  refine ⟨fun i j x ↦ (hMa i j x).trans (le_max_left _ _), fun i x ↦ ?_,
    fun x ↦ (hMc x).trans (le_max_right _ _)⟩
  change |(0 : ℝ)| ≤ max Ma Mc
  rw [abs_zero]
  exact le_trans (abs_nonneg _) ((hMc x).trans (le_max_right _ _))

/-- The form of `−Σ∂ᵢ(aᵢⱼ∂ⱼ·) + c`: `B(u,v) = ∫ Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv + ∫ c u v`. -/
theorem parabilinform_driftFreeCoeffs (a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (c : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Measurable c)
    (u v : H1Zero volume Ω ℝ) :
    parabilinform (driftFreeCoeffs a ha c hc) u v =
      ∫ x in Ω, ((∑ i, ∑ j,
          a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
        + c x * u.val x * v.val x) := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (∑ i, ∑ j, a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
      + (∑ i : Fin d, (0 : ℝ) * u.val.partialDerivLp i le_rfl x * v.val x)
      + c x * u.val x * v.val x = _
  simp only [zero_mul, Finset.sum_const_zero, add_zero]

/-- Coefficients of `−Δu + Σᵢ bᵢ ∂ᵢu`: `aᵢⱼ = δᵢⱼ`, drift `b`, `c = 0`. -/
noncomputable def laplaceDriftCoeffs (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : ∀ i, Measurable (b i)) : ParabolicCoeffs d where
  a i j _ := if i = j then 1 else 0
  b := b
  c _ := 0
  aMeasurable _ _ := measurable_const
  bMeasurable := hb
  cMeasurable := measurable_const

/-- A bounded measurable drift gives bounded coefficients for the Laplacian with drift. -/
theorem laplaceDriftCoeffs_isBounded (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : ∀ i, Measurable (b i)) {Mb : ℝ} (hMb : ∀ i x, |b i x| ≤ Mb) :
    (laplaceDriftCoeffs b hb).IsBounded (max 1 Mb) := by
  refine ⟨fun i j x ↦ ?_, fun i x ↦ (hMb i x).trans (le_max_right _ _), fun x ↦ ?_⟩
  · change |if i = j then (1 : ℝ) else 0| ≤ max 1 Mb
    split_ifs
    · rw [abs_one]; exact le_max_left _ _
    · rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)
  · change |(0 : ℝ)| ≤ max 1 Mb
    rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)

/-- `Σᵢⱼ δᵢⱼ ξᵢ ξⱼ = Σᵢ ξᵢ²`. -/
theorem sum_delta_mul (ξ η : Fin d → ℝ) :
    ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ξ i * η j = ∑ i, ξ i * η i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ∀ j, (if i = j then (1 : ℝ) else 0) * ξ i * η j =
      if i = j then ξ i * η j else 0 := fun j ↦ by split_ifs <;> ring
  simp_rw [h]
  exact (Finset.sum_ite_eq Finset.univ i fun j ↦ ξ i * η j).trans (ite_eq_left (Finset.mem_univ i))

/-- Adding a drift to the Laplacian preserves uniform parabolicity. -/
theorem laplaceDriftCoeffs_isUniformlyParabolic (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : ∀ i, Measurable (b i)) :
    (laplaceDriftCoeffs b hb).IsUniformlyParabolic Ω 1 := by
  refine ⟨one_pos, Eventually.of_forall fun x ξ ↦ ?_⟩
  change 1 * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ξ i * ξ j
  rw [sum_delta_mul, one_mul]
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ sq (ξ i))

/-- The form of `−Δ + Σ bᵢ∂ᵢ`: `B(u,v) = ∫ Du·Dv + Σᵢ ∫ bᵢ ∂ᵢu v`. -/
theorem parabilinform_laplaceDriftCoeffs (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : ∀ i, Measurable (b i)) (u v : H1Zero volume Ω ℝ) :
    parabilinform (laplaceDriftCoeffs b hb) u v =
      ∫ x in Ω, ((∑ i, u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp i le_rfl x)
        + ∑ i, b i x * u.val.partialDerivLp i le_rfl x * v.val x) := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * u.val.partialDerivLp i le_rfl x *
        v.val.partialDerivLp j le_rfl x)
      + (∑ i, b i x * u.val.partialDerivLp i le_rfl x * v.val x)
      + 0 * u.val x * v.val x = _
  rw [sum_delta_mul]; ring

/-! ### Symmetry -/

/-- For symmetric coefficients without drift, the form is symmetric. -/
theorem parabilinform_symm (P : ParabolicCoeffs d) (hsymm : P.IsSymmetric) (hb : IsDriftFree P)
    (u v : H1Zero volume Ω ℝ) : parabilinform P u v = parabilinform P v u := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hb' : ∀ i, P.b i x = 0 := fun i ↦ hb i x
  simp only [hb', zero_mul, Finset.sum_const_zero]
  have h : ∑ i, ∑ j, P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x =
      ∑ i, ∑ j, P.a i j x * v.val.partialDerivLp i le_rfl x * u.val.partialDerivLp j le_rfl x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm i j]; ring
  rw [h]; ring

/-! ### The `L²` pairing of two `H¹₀` functions -/

/-- `inner ℝ u.1.toLp v.1.toLp` is the integral `∫ x in Ω, u.1 x * v.1 x`. -/
theorem inner_toLp_eq_integral (u v : H1Zero volume Ω ℝ) :
    inner ℝ u.val.toLp v.val.toLp = ∫ x in Ω, u.val x * v.val x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.inner_apply]

/-! ### Coercivity with a potential `c ≥ −lam` -/

/-- **Coercivity with a bounded-below potential.** For drift-free coefficients with `|aᵢⱼ| ≤ M`,
uniform ellipticity `θ`, Poincaré constant `C_P` of the domain, and potential `c ≥ −lam` a.e. with
`0 ≤ lam`, `lam C_P < θ`, the form is coercive with constant `(θ − lam C_P)/(1 + C_P)`:
`B(u,u) ≥ θ‖Du‖² − lam‖u‖²_{L²} ≥ (θ − lamC_P)‖Du‖²`. -/
theorem bilinCLM_isCoercive_of_potential_ge (P : ParabolicCoeffs d) {M θ Cp lam : ℝ}
    (hM : P.IsBounded M) (hb : IsDriftFree P) (hell : P.IsUniformlyParabolic Ω θ)
    (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2)
    (hlam : 0 ≤ lam) (hlamθ : lam * Cp < θ)
    (hc : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), -lam ≤ P.c x) :
    IsCoercive (bilinCLM (Ω := Ω) P hM) := by
  have hMc := hM.2.2
  have hθ : 0 < θ := hell.1
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hpos : 0 < θ - lam * Cp := by linarith
  refine ⟨(θ - lam * Cp) / (1 + Cp), div_pos hpos h1Cp, fun u ↦ ?_⟩
  have huf : MemLp (u.val : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Ω) :=
    Lp.memLp u.val.toLp
  have hIC : Integrable (fun x ↦ P.c x * u.val x * u.val x) (volume.restrict Ω) :=
    coeff_integrable P.c P.cMeasurable.aestronglyMeasurable hMc _ _ huf huf
  have hbzero : (∫ x in Ω, (∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * u.val x)) = 0 := by
    have : (fun x ↦ ∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * u.val x) = fun _ ↦ 0 := by
      funext x
      have hb' : ∀ i, P.b i x = 0 := fun i ↦ hb i x
      simp only [hb', zero_mul, Finset.sum_const_zero]
    rw [this, integral_zero]
  -- gradient part `T` and `L²` part `L` of the `H¹` norm
  set T := ∑ i : Fin d, ‖u.val.partialDerivLp i le_rfl‖ ^ 2 with hT
  set L := ‖u.val.toLp‖ ^ 2 with hL
  have hsplitN : ‖u‖ ^ 2 = L + T := WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum u.val
  have hPoin : L ≤ Cp * T := by
    have h := hPoincare u
    rwa [WkpSpace.norm_derivLp_one_sq_eq_sum] at h
  -- principal part: θ T ≤ ∫ a-part
  have hgrad := parabilinform_principal_lower_norm P hell hM.1 u
  -- potential part: −lam L ≤ ∫ c u u
  have hcpart : -lam * L ≤ ∫ x in Ω, P.c x * u.val x * u.val x := by
    rw [hL, norm_sq_eq_integral_mul_self, ← integral_const_mul]
    refine integral_mono_ae ((huf.integrable_mul huf).const_mul (-lam)) hIC ?_
    filter_upwards [hc] with x hx
    have hsq : 0 ≤ u.val x * u.val x := mul_self_nonneg _
    calc -lam * (u.val x * u.val x) ≤ P.c x * (u.val x * u.val x) :=
      mul_le_mul_of_nonneg_right hx hsq
      _ = P.c x * u.val x * u.val x := by ring
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hkey : ‖u‖ ^ 2 ≤ (1 + Cp) * T := by rw [hsplitN]; linarith
  have hlamL : lam * L ≤ lam * (Cp * T) := mul_le_mul_of_nonneg_left hPoin hlam
  calc (θ - lam * Cp) / (1 + Cp) * ‖u‖ * ‖u‖
      = (θ - lam * Cp) / (1 + Cp) * ‖u‖ ^ 2 := by ring
    _ ≤ (θ - lam * Cp) / (1 + Cp) * ((1 + Cp) * T) :=
        mul_le_mul_of_nonneg_left hkey (div_nonneg hpos.le h1Cp.le)
    _ = θ * T - lam * (Cp * T) := by field_simp
    _ ≤ θ * T - lam * L := by linarith
    _ ≤ bilinCLM (Ω := Ω) P hM u u := by
        rw [bilinCLM_apply, parabilinform_eq_add P hM, hbzero, add_zero]
        linarith

/-- **Existence and uniqueness with a bounded-below potential**: for drift-free, bounded,
uniformly elliptic coefficients on a domain with Poincaré constant `C_P`, and `c ≥ −lam` a.e. with
`lam C_P < θ`, every `F ∈ H⁻¹(Ω)` has a unique weak solution in `H¹₀(Ω)`. -/
theorem existsUnique_weakSolutionDual_of_potential_ge (P : ParabolicCoeffs d) {M θ Cp lam : ℝ}
    (hM : P.IsBounded M) (hb : IsDriftFree P) (hell : P.IsUniformlyParabolic Ω θ)
    (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2)
    (hlam : 0 ≤ lam) (hlamθ : lam * Cp < θ)
    (hc : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), -lam ≤ P.c x)
    (F : H1Neg volume Ω ℝ) :
    ∃! u : H1Zero volume Ω ℝ, IsWeakSolutionDual P F u :=
  existsUnique_weakSolutionDual_of_isCoercive P hM
    (bilinCLM_isCoercive_of_potential_ge P hM hb hell hCp hPoincare hlam hlamθ hc) F

/-! ### The `lam`-shift -/

/-- The operator `L + lam`: same coefficients with potential `c + lam`. -/
noncomputable def _root_.ParabolicCoeffs.shift (P : ParabolicCoeffs d) (lam : ℝ) :
    ParabolicCoeffs d where
  a := P.a
  b := P.b
  c := fun x ↦ P.c x + lam
  aMeasurable := P.aMeasurable
  bMeasurable := P.bMeasurable
  cMeasurable := P.cMeasurable.add_const lam

/-- Shifting the zeroth-order coefficient preserves boundedness with the indicated enlarged
constant. -/
theorem shift_isBounded (P : ParabolicCoeffs d) (lam : ℝ) {M : ℝ} (hM : P.IsBounded M) :
    (P.shift lam).IsBounded (M + |lam|) := by
  obtain ⟨hMa, hMb, hMc⟩ := hM
  refine ⟨fun i j x ↦ (hMa i j x).trans (le_add_of_nonneg_right (abs_nonneg _)),
    fun i x ↦ (hMb i x).trans (le_add_of_nonneg_right (abs_nonneg _)), fun x ↦ ?_⟩
  change |P.c x + lam| ≤ M + |lam|
  exact (abs_add_le _ _).trans (add_le_add_left (hMc x) _)

/-- Shifting the zeroth-order coefficient preserves the uniform parabolicity constant. -/
theorem shift_isUniformlyParabolic (P : ParabolicCoeffs d) (lam : ℝ) {θ : ℝ}
    (hell : P.IsUniformlyParabolic Ω θ) : (P.shift lam).IsUniformlyParabolic Ω θ := hell

/-- `B_{L+lam}(u,v) = B_L(u,v) + lam (u, v)_{L²}`. -/
theorem parabilinform_shift (P : ParabolicCoeffs d) (lam : ℝ) {M : ℝ} (hM : P.IsBounded M)
    (u v : H1Zero volume Ω ℝ) :
    parabilinform (P.shift lam) u v
      = parabilinform P u v + lam * inner ℝ u.val.toLp v.val.toLp := by
  have hI := parabilinform_integrand_integrable P hM u v
  have hIuv : Integrable (fun x ↦ lam * (u.val x * v.val x)) (volume.restrict Ω) :=
    ((Lp.memLp u.val.toLp).integrable_mul (Lp.memLp v.val.toLp)).const_mul lam
  rw [inner_toLp_eq_integral, ← integral_const_mul]
  unfold parabilinform
  rw [← integral_add hI hIuv]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (∑ i, ∑ j, P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
      + (∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * v.val x)
      + (P.c x + lam) * u.val x * v.val x = _
  ring

/-- **Gårding constant** `γ = θ/2 + M + M²d/(2θ)`: `B(u,u) ≥ (θ/2)‖u‖²_{H¹} − γ‖u‖²_{L²}`. -/
noncomputable def gardingConst (d : ℕ) (θ M : ℝ) : ℝ := θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)

/-- **Coercivity of the shifted form**: for `lam ≥ γ`, `B_{L+lam}(u,u) ≥ (θ/2)‖u‖²_{H¹}`. -/
theorem bilinCLM_shift_isCoercive (P : ParabolicCoeffs d) {M θ : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hell : P.IsUniformlyParabolic Ω θ) (hM : P.IsBounded M) {lam : ℝ}
    (hlam : gardingConst d θ M ≤ lam) :
    IsCoercive (bilinCLM (Ω := Ω) (P.shift lam) (shift_isBounded P lam hM)) := by
  refine ⟨θ / 2, by positivity, fun u ↦ ?_⟩
  rw [bilinCLM_apply, parabilinform_shift P lam hM, real_inner_self_eq_norm_sq]
  have hg := half_mul_sq_sub_mul_sq_le_parabilinform P hθ hMpos hell hM u
  have hL0 : 0 ≤ ‖u.val.toLp‖ ^ 2 := sq_nonneg _
  have : gardingConst d θ M * ‖u.val.toLp‖ ^ 2 ≤ lam * ‖u.val.toLp‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hlam hL0
  unfold gardingConst at this
  nlinarith [hg, this]

/-- **Existence and uniqueness after a `lam`-shift** (Poincaré-free): for bounded, uniformly
elliptic coefficients (drift and potential allowed) and `lam ≥ γ`, the problem
`Lu + lamu = F in Ω`, `u = 0 on ∂Ω` has a unique weak solution for every `F ∈ H⁻¹(Ω)`. -/
theorem existsUnique_weakSolutionDual_shift (P : ParabolicCoeffs d) {M θ : ℝ} (hθ : 0 < θ)
    (hMpos : 0 < M) (hell : P.IsUniformlyParabolic Ω θ) (hM : P.IsBounded M) {lam : ℝ}
    (hlam : gardingConst d θ M ≤ lam) (F : H1Neg volume Ω ℝ) :
    ∃! u : H1Zero volume Ω ℝ, IsWeakSolutionDual (P.shift lam) F u :=
  existsUnique_weakSolutionDual_of_isCoercive (P.shift lam) (shift_isBounded P lam hM)
    (bilinCLM_shift_isCoercive P hθ hMpos hell hM hlam) F

/-! ### A priori `H¹` bound for operators with drift -/

/-- **A priori bound** `‖u‖_{H¹} ≤ C (‖F‖_{H⁻¹} + ‖u‖_{L²})` for every weak solution of
`Lu = F` with bounded (`M`), uniformly elliptic (`θ`) coefficients (drift and potential allowed),
`C = (1 + (d+1)M + θ)/θ`. Proof: test with `v = u`; `θ‖Du‖² ≤ B(u,u) + |drift| + |potential|
≤ ‖F‖‖u‖ + dM‖u‖‖u‖_{L²} + M‖u‖²_{L²}`. -/
theorem norm_le_of_isWeakSolutionDual (P : ParabolicCoeffs d) {M θ : ℝ} (hM : P.IsBounded M)
    (hell : P.IsUniformlyParabolic Ω θ) {F : H1Neg volume Ω ℝ} {u : H1Zero volume Ω ℝ}
    (hu : IsWeakSolutionDual P F u) :
    ‖u‖ ≤ (1 + ((d : ℝ) + 1) * M + θ) / θ * (‖F‖ + ‖u.val.toLp‖) := by
  have hsplit := parabilinform_eq_add P hM u u
  obtain ⟨hMa, hMb, hMc⟩ := hM
  have hθ : 0 < θ := hell.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMc 0)
  have huf : MemLp (u.val : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Ω) :=
    Lp.memLp u.val.toLp
  set ℓ := ‖u.val.toLp‖ with hℓ
  have hℓ0 : 0 ≤ ℓ := norm_nonneg _
  have hℓu : ℓ ≤ ‖u‖ := HkZero.norm_toLpCLM_apply_le (𝕜 := ℝ) u
  have hIb_term : ∀ i, Integrable
      (fun x ↦ P.b i x * u.val.partialDerivLp i le_rfl x * u.val x) (volume.restrict Ω) :=
    fun i ↦ coeff_integrable (P.b i) (P.bMeasurable i).aestronglyMeasurable (hMb i)
      _ _ (Lp.memLp _) huf
  -- gradient part
  set T := ∑ i : Fin d, ‖u.val.partialDerivLp i le_rfl‖ ^ 2 with hT
  have hsplitN : ‖u‖ ^ 2 = ℓ ^ 2 + T := WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum u.val
  have hgrad := parabilinform_principal_lower_norm P hell hMa u
  -- drift part: |∫ Σ bᵢ ∂ᵢu u| ≤ d M ‖u‖ ℓ
  have hdrift : |∫ x in Ω, (∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * u.val x)|
      ≤ (d : ℝ) * M * ‖u‖ * ℓ := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hIb_term i)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ i : Fin d,
        |∫ x in Ω, P.b i x * u.val.partialDerivLp i le_rfl x * u.val x| ≤ M * ‖u‖ * ℓ := by
      intro i
      refine (coeff_integral_bound_Lp (P.b i) (P.bMeasurable i).aestronglyMeasurable (hMb i)
        (u.val.partialDerivLp i le_rfl) u.val.toLp).trans ?_
      have hi : ‖u.val.partialDerivLp i le_rfl‖ ≤ ‖u‖ := u.val.norm_partialDerivLp_le i le_rfl
      calc M * (‖u.val.partialDerivLp i le_rfl‖ * ℓ) ≤ M * (‖u‖ * ℓ) := by gcongr
        _ = M * ‖u‖ * ℓ := by ring
    refine (Finset.sum_le_sum (fun i _ ↦ hstep i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- potential part: |∫ c u u| ≤ M ℓ²
  have hpot : |∫ x in Ω, P.c x * u.val x * u.val x| ≤ M * ℓ ^ 2 := by
    have h := coeff_integral_bound_Lp P.c P.cMeasurable.aestronglyMeasurable hMc
      u.val.toLp u.val.toLp
    rwa [← pow_two] at h
  -- the data functional
  have hF : parabilinform P u u ≤ ‖F‖ * ‖u‖ := by
    rw [hu u]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (F.le_opNorm u))
  -- combine: θ ‖u‖² ≤ ‖u‖ (‖F‖ + (dM + M + θ) ℓ)
  have hmain : θ * ‖u‖ ^ 2 ≤ ‖u‖ * (‖F‖ + ((d : ℝ) * M + M + θ) * ℓ) := by
    have hb := neg_abs_le (∫ x in Ω, (∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * u.val x))
    have hc := neg_abs_le (∫ x in Ω, P.c x * u.val x * u.val x)
    have hℓ2 : θ * ℓ ^ 2 ≤ θ * (ℓ * ‖u‖) := by
      apply mul_le_mul_of_nonneg_left _ hθ.le
      rw [sq]; exact mul_le_mul_of_nonneg_left hℓu hℓ0
    have hM2 : M * ℓ ^ 2 ≤ M * (ℓ * ‖u‖) := by
      apply mul_le_mul_of_nonneg_left _ hM0
      rw [sq]; exact mul_le_mul_of_nonneg_left hℓu hℓ0
    rw [hsplitN]
    nlinarith [hgrad, hdrift, hpot, hF, hsplit, hb, hc, hℓ2, hM2]
  have hC1 : 1 ≤ 1 + ((d : ℝ) + 1) * M + θ := by
    have : 0 ≤ ((d : ℝ) + 1) * M := by positivity
    linarith
  have hC2 : (d : ℝ) * M + M + θ ≤ 1 + ((d : ℝ) + 1) * M + θ := by linarith
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    exact mul_nonneg (div_nonneg (by linarith) hθ.le) (add_nonneg hF0 hℓ0)
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have hstep : θ * ‖u‖ ≤ ‖F‖ + ((d : ℝ) * M + M + θ) * ℓ := by
      have h := hmain
      rw [sq, ← mul_assoc, mul_comm θ ‖u‖, mul_assoc] at h
      exact le_of_mul_le_mul_left h hupos
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ, mul_comm]
    calc θ * ‖u‖ ≤ ‖F‖ + ((d : ℝ) * M + M + θ) * ℓ := hstep
      _ ≤ (1 + ((d : ℝ) + 1) * M + θ) * ‖F‖ + (1 + ((d : ℝ) + 1) * M + θ) * ℓ :=
          add_le_add (le_mul_of_one_le_left hF0 hC1) (mul_le_mul_of_nonneg_right hC2 hℓ0)
      _ = (1 + ((d : ℝ) + 1) * M + θ) * (‖F‖ + ℓ) := by ring

end Elliptic

namespace Elliptic

/-! ### Lax–Milgram with an affine constraint (nonzero Dirichlet data) -/

/-- **Lax–Milgram with an affine constraint.** Let `V ⊆ H` be a closed subspace of a real Hilbert
space, `B` a bounded bilinear form on `H` which is coercive on `V`, `g ∈ H` and `ℓ ∈ H*`. Then
there is a unique `u ∈ H` with `u − g ∈ V` and `B(u, φ) = ℓ(φ)` for all `φ ∈ V`. (For
`V = H¹₀(Ω)` this is the weak Dirichlet problem with boundary data `g`: write `u = g + v` and
solve `B(v, φ) = ℓ(φ) − B(g, φ)` on `V`.) -/
theorem existsUnique_of_isCoercive_on {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (B : H →L[ℝ] H →L[ℝ] ℝ) (V : Submodule ℝ H) (hV : IsClosed (V : Set H))
    {β : ℝ} (hβ : 0 < β) (hcoer : ∀ v ∈ V, β * ‖v‖ ^ 2 ≤ B v v) (g : H) (ℓ : H →L[ℝ] ℝ) :
    ∃! u : H, u - g ∈ V ∧ ∀ φ ∈ V, B u φ = ℓ φ := by
  have : CompleteSpace ↥V := hV.completeSpace_coe
  set ι := V.subtypeL
  set B_V : ↥V →L[ℝ] ↥V →L[ℝ] ℝ := B.bilinearComp ι ι with hBV
  have hBV_apply : ∀ v w : ↥V, B_V v w = B v w := fun v w ↦ rfl
  have hcoerV : ∀ v : ↥V, β * ‖v‖ ^ 2 ≤ B_V v v := fun v ↦ hcoer v v.property
  set ℓ_V : ↥V →L[ℝ] ℝ := (ℓ - B g).comp ι with hℓV
  have hℓV_apply : ∀ φ : ↥V, ℓ_V φ = ℓ φ - B g φ := fun φ ↦ rfl
  obtain ⟨v, hv, huniq⟩ := existsUnique_forall_eq_of_coercive B_V hβ hcoerV ℓ_V
  refine ⟨g + v, ⟨by simp, fun φ hφ ↦ ?_⟩, fun u' hu' ↦ ?_⟩
  · have h := hv ⟨φ, hφ⟩
    rw [hBV_apply, hℓV_apply] at h
    rw [map_add, add_apply]
    change B g φ + B (v : H) φ = ℓ φ
    linarith
  · obtain ⟨hmem, hsol⟩ := hu'
    have h : (⟨u' - g, hmem⟩ : ↥V) = v := by
      refine huniq _ fun φ ↦ ?_
      rw [hBV_apply, hℓV_apply]
      change B (u' - g) φ = ℓ φ - B g φ
      rw [map_sub, sub_apply, hsol φ φ.property]
    have h' : u' - g = (v : H) := congrArg Subtype.val h
    rw [← h']; abel

end Elliptic
