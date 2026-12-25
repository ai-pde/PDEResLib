import PDE.Equations.Elliptic.DivergenceForm.WeakSolutions

/-!
# Lax–Milgram variants for divergence-form operators with lower-order terms

This file complements `WeakSolutions.lean` (which treats `Lu = −Σ ∂ᵢ(aᵢⱼ ∂ⱼu)` with `L²` data)
with the variants that occur in the training problems:

* `Elliptic.laxMilgram` — the **Lax–Milgram theorem** in its textbook form: on a real Hilbert
  space, a bounded coercive bilinear form `B` and a bounded linear functional `F` determine a
  unique `u` with `B(u, v) = F(v)` for all `v` (packaging Mathlib's
  `IsCoercive.continuousLinearEquivOfBilin`).
* `Elliptic.IsWeakSolutionDual` — weak solutions of `Lu = F`, `u = 0` on `∂U`, for data
  `F ∈ H⁻¹(U) = (H¹₀(U))*`; `existsUnique_weakSolutionDual_of_isCoercive` is Lax–Milgram for the
  form `parabilinform P` (any `ParabolicCoeffs`, i.e. `Lu = −Σ∂ᵢ(aᵢⱼ∂ⱼu) + Σ bᵢ ∂ᵢu + cu`).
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

open MeasureTheory Filter ParabolicCoeffs

namespace Elliptic

/-! ### The Lax–Milgram theorem -/

/-- **Lax–Milgram theorem.** Let `V` be a real Hilbert space, `B : V →L V →L ℝ` a bounded
bilinear form which is coercive (`∃ β > 0, B(v,v) ≥ β ‖v‖²`), and `F ∈ V*` a bounded linear
functional. Then there is a unique `u ∈ V` with `B(u, v) = F(v)` for all `v ∈ V`. -/
theorem laxMilgram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) (F : V →L[ℝ] ℝ) :
    ∃! u : V, ∀ v : V, B u v = F v := by
  set f := (InnerProductSpace.toDual ℝ V).symm F with hf
  have hfw : ∀ w, inner ℝ f w = F w := fun w => InnerProductSpace.toDual_symm_apply
  refine ⟨hB.continuousLinearEquivOfBilin.symm f, fun v => ?_, fun u' hu' => ?_⟩
  · have h := hB.continuousLinearEquivOfBilin_apply (hB.continuousLinearEquivOfBilin.symm f) v
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [← h, hfw]
  · have h : ∀ w, inner ℝ f w = B u' w := fun w => by rw [hfw, hu' w]
    have := hB.unique_continuousLinearEquivOfBilin h
    rw [this, ContinuousLinearEquiv.symm_apply_apply]

/-- Lax–Milgram with the coercivity constant made explicit: if `β > 0` and `β ‖v‖² ≤ B(v,v)` for
all `v`, then every `F ∈ V*` has a unique `u` with `B(u, ·) = F`. -/
theorem laxMilgram_of_coercive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (B : V →L[ℝ] V →L[ℝ] ℝ) {β : ℝ} (hβ : 0 < β)
    (hcoer : ∀ v : V, β * ‖v‖ ^ 2 ≤ B v v) (F : V →L[ℝ] ℝ) :
    ∃! u : V, ∀ v : V, B u v = F v :=
  laxMilgram B ⟨β, hβ, fun v => by rw [mul_assoc, ← sq]; exact hcoer v⟩ F

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Weak solutions with `H⁻¹` data -/

/-- **Weak solution with `H⁻¹` data**: `u ∈ H¹₀(U)` is a weak solution of `Lu = F in U`,
`u = 0 on ∂U`, for `F ∈ H⁻¹(U) = (H¹₀(U))*`, when `B(u, v) = ⟨F, v⟩` for all `v ∈ H¹₀(U)`. -/
def IsWeakSolutionDual (P : ParabolicCoeffs d) (F : H1U0_dual d U hU) (u : H1U0 d U hU) : Prop :=
  ∀ v : H1U0 d U hU, parabilinform P u v = F v

/-- For `L²` data `f`, viewed in `H⁻¹` through the Gelfand-triple inclusion `L2ToHinvCLM`, the
`H⁻¹` notion agrees with `IsWeakSolution`. -/
theorem isWeakSolutionDual_L2ToHinvCLM (P : ParabolicCoeffs d) (f : Lp ℝ 2 (μU d U))
    (u : H1U0 d U hU) :
    IsWeakSolutionDual P (L2ToHinvCLM f) u ↔ IsWeakSolution P f u :=
  Iff.rfl

/-- **Lax–Milgram for `parabilinform`**: if the form is coercive on `H¹₀(U)`, every `F ∈ H⁻¹(U)`
has a unique weak solution. -/
theorem existsUnique_weakSolutionDual_of_isCoercive (P : ParabolicCoeffs d) {M : ℝ}
    (hM : P.IsBounded M) (hcoer : IsCoercive (bilinCLM (hU := hU) P hM))
    (F : H1U0_dual d U hU) :
    ∃! u : H1U0 d U hU, IsWeakSolutionDual P F u :=
  laxMilgram (bilinCLM (hU := hU) P hM) hcoer F

/-- **Uniqueness** from coercivity alone. -/
theorem IsWeakSolutionDual.unique_of_isCoercive (P : ParabolicCoeffs d) {M : ℝ}
    (hM : P.IsBounded M) (hcoer : IsCoercive (bilinCLM (hU := hU) P hM))
    {F : H1U0_dual d U hU} {u u' : H1U0 d U hU}
    (hu : IsWeakSolutionDual P F u) (hu' : IsWeakSolutionDual P F u') : u = u' :=
  (existsUnique_weakSolutionDual_of_isCoercive P hM hcoer F).unique hu hu'

/-! ### Coefficient bookkeeping -/

/-- No drift term: `b ≡ 0`. -/
def IsDriftFree (P : ParabolicCoeffs d) : Prop := ∀ i x, P.b i x = 0

theorem IsSecondOrderOnly.isDriftFree {P : ParabolicCoeffs d} (h : IsSecondOrderOnly P) :
    IsDriftFree P := h.1

/-- Coefficients with principal part `a`, no drift, potential `c`:
`Lu = −Σ ∂ᵢ(aᵢⱼ ∂ⱼu) + c u`. -/
noncomputable def driftFreeCoeffs (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (c : (Fin d → ℝ) → ℝ) (hc : Measurable c) :
    ParabolicCoeffs d where
  a := a
  b _ _ := 0
  c := c
  aMeasurable := ha
  bMeasurable _ := measurable_const
  cMeasurable := hc

theorem driftFreeCoeffs_isDriftFree (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (c : (Fin d → ℝ) → ℝ) (hc : Measurable c) :
    IsDriftFree (driftFreeCoeffs a ha c hc) := fun _ _ => rfl

theorem driftFreeCoeffs_isBounded (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (c : (Fin d → ℝ) → ℝ) (hc : Measurable c)
    {Ma Mc : ℝ} (hMa : ∀ i j x, |a i j x| ≤ Ma) (hMc : ∀ x, |c x| ≤ Mc) :
    (driftFreeCoeffs a ha c hc).IsBounded (max Ma Mc) := by
  refine ⟨fun i j x => (hMa i j x).trans (le_max_left _ _), fun i x => ?_,
    fun x => (hMc x).trans (le_max_right _ _)⟩
  show |(0 : ℝ)| ≤ max Ma Mc
  rw [abs_zero]
  exact le_trans (abs_nonneg _) ((hMa i i x).trans (le_max_left _ _))

/-- The form of `−Σ∂ᵢ(aᵢⱼ∂ⱼ·) + c`: `B(u,v) = ∫ Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv + ∫ c u v`. -/
theorem parabilinform_driftFreeCoeffs (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (c : (Fin d → ℝ) → ℝ) (hc : Measurable c)
    (u v : H1U0 d U hU) :
    parabilinform (driftFreeCoeffs a ha c hc) u v =
      ∫ x, ((∑ i, ∑ j, a i j x * partialU i u x * partialU j v x)
        + c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) ∂(μU d U) := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (∑ i, ∑ j, a i j x * partialU i u x * partialU j v x)
      + (∑ i : Fin d, (0 : ℝ) * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
      + c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x = _
  simp only [zero_mul, Finset.sum_const_zero, add_zero]

/-- Coefficients of `−Δu + Σᵢ bᵢ ∂ᵢu`: `aᵢⱼ = δᵢⱼ`, drift `b`, `c = 0`. -/
noncomputable def laplaceDriftCoeffs (b : Fin d → (Fin d → ℝ) → ℝ)
    (hb : ∀ i, Measurable (b i)) : ParabolicCoeffs d where
  a i j _ := if i = j then 1 else 0
  b := b
  c _ := 0
  aMeasurable _ _ := measurable_const
  bMeasurable := hb
  cMeasurable := measurable_const

theorem laplaceDriftCoeffs_isBounded (b : Fin d → (Fin d → ℝ) → ℝ)
    (hb : ∀ i, Measurable (b i)) {Mb : ℝ} (hMb : ∀ i x, |b i x| ≤ Mb) :
    (laplaceDriftCoeffs b hb).IsBounded (max 1 Mb) := by
  refine ⟨fun i j x => ?_, fun i x => (hMb i x).trans (le_max_right _ _), fun x => ?_⟩
  · show |if i = j then (1 : ℝ) else 0| ≤ max 1 Mb
    split_ifs
    · rw [abs_one]; exact le_max_left _ _
    · rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)
  · show |(0 : ℝ)| ≤ max 1 Mb
    rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)

/-- `Σᵢⱼ δᵢⱼ ξᵢ ξⱼ = Σᵢ ξᵢ²`. -/
theorem sum_delta_mul (ξ η : Fin d → ℝ) :
    ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ξ i * η j = ∑ i, ξ i * η i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ j, (if i = j then (1 : ℝ) else 0) * ξ i * η j =
      if i = j then ξ i * η j else 0 := fun j => by split_ifs <;> ring
  simp_rw [h]
  exact (Finset.sum_ite_eq Finset.univ i fun j => ξ i * η j).trans (if_pos (Finset.mem_univ i))

theorem laplaceDriftCoeffs_isUniformlyParabolic (b : Fin d → (Fin d → ℝ) → ℝ)
    (hb : ∀ i, Measurable (b i)) :
    (laplaceDriftCoeffs b hb).IsUniformlyParabolic U 1 := by
  refine ⟨one_pos, Eventually.of_forall fun x ξ => ?_⟩
  show 1 * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ξ i * ξ j
  rw [sum_delta_mul, one_mul]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => sq (ξ i))

/-- The form of `−Δ + Σ bᵢ∂ᵢ`: `B(u,v) = ∫ Du·Dv + Σᵢ ∫ bᵢ ∂ᵢu v`. -/
theorem parabilinform_laplaceDriftCoeffs (b : Fin d → (Fin d → ℝ) → ℝ)
    (hb : ∀ i, Measurable (b i)) (u v : H1U0 d U hU) :
    parabilinform (laplaceDriftCoeffs b hb) u v =
      ∫ x, ((∑ i, partialU i u x * partialU i v x)
        + ∑ i, b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x) ∂(μU d U) := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * partialU i u x * partialU j v x)
      + (∑ i, b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
      + 0 * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x = _
  rw [sum_delta_mul]; ring

/-! ### Symmetry -/

/-- For symmetric coefficients without drift, the form is symmetric. -/
theorem parabilinform_symm (P : ParabolicCoeffs d) (hsymm : P.IsSymmetric) (hb : IsDriftFree P)
    (u v : H1U0 d U hU) : parabilinform P u v = parabilinform P v u := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hb' : ∀ i, P.b i x = 0 := fun i => hb i x
  simp only [hb', zero_mul, Finset.sum_const_zero]
  have h : ∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x =
      ∑ i, ∑ j, P.a i j x * partialU i v x * partialU j u x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm i j]; ring
  rw [h]; ring

/-! ### The `L²` pairing of two `H¹₀` functions -/

theorem inner_toLp_eq_integral (u v : H1U0 d U hU) :
    inner ℝ (WkpU.toLp u.val) (WkpU.toLp v.val)
      = ∫ x, (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(WkpU.memLp u.val).coeFn_toLp, (WkpU.memLp v.val).coeFn_toLp] with x hux hvx
  rw [Real.inner_apply]
  have hux' : (WkpU.toLp u.val : (Fin d → ℝ) → ℝ) x = (u : (Fin d → ℝ) → ℝ) x := hux
  have hvx' : (WkpU.toLp v.val : (Fin d → ℝ) → ℝ) x = (v : (Fin d → ℝ) → ℝ) x := hvx
  rw [hux', hvx']

/-! ### Coercivity with a potential `c ≥ −lam` -/

set_option maxHeartbeats 800000 in
/-- **Coercivity with a bounded-below potential.** For drift-free coefficients with `|aᵢⱼ| ≤ M`,
uniform ellipticity `θ`, Poincaré constant `C_P` of the domain, and potential `c ≥ −lam` a.e. with
`0 ≤ lam`, `lam C_P < θ`, the form is coercive with constant `(θ − lam C_P)/(1 + C_P)`:
`B(u,u) ≥ θ‖Du‖² − lam‖u‖²_{L²} ≥ (θ − lamC_P)‖Du‖²`. -/
theorem bilinCLM_isCoercive_of_potential_ge (P : ParabolicCoeffs d) {M θ Cp lam : ℝ}
    (hM : P.IsBounded M) (hb : IsDriftFree P) (hell : P.IsUniformlyParabolic U θ)
    (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
    (hlam : 0 ≤ lam) (hlamθ : lam * Cp < θ)
    (hc : ∀ᵐ x ∂(μU d U), -lam ≤ P.c x) :
    IsCoercive (bilinCLM (hU := hU) P hM) := by
  have hMa := hM.1
  have hMb := hM.2.1
  have hMc := hM.2.2
  have hθ : 0 < θ := hell.1
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hpos : 0 < θ - lam * Cp := by linarith
  refine ⟨(θ - lam * Cp) / (1 + Cp), div_pos hpos h1Cp, fun u => ?_⟩
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  have huf : MemLp (fun x => (u : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp u.val
  -- integrability of the three groups
  have hIa : ∀ i j, Integrable
      (fun x => P.a i j x * partialU i u x * partialU j u x) (μU d U) :=
    fun i j => coeff_integrable (P.a i j) (P.aMeasurable i j) (hMa i j) _ _ (hpu i) (hpu j)
  have hIA : Integrable
      (fun x => ∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hIa i j))
  have hIB : Integrable
      (fun x => ∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    integrable_finsetSum _ (fun i _ =>
      coeff_integrable (P.b i) (P.bMeasurable i) (hMb i) _ _ (hpu i) huf)
  have hIC : Integrable
      (fun x => P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    coeff_integrable P.c P.cMeasurable hMc _ _ huf huf
  have hIAB : Integrable
      (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x)
        + (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x)) (μU d U) := hIA.add hIB
  have hsplit : parabilinform P u u
      = (∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) ∂(μU d U))
        + (∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) ∂(μU d U))
        + (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U)) := by
    unfold parabilinform
    rw [integral_add hIAB hIC, integral_add hIA hIB]
  have hbzero : (∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) ∂(μU d U))
      = 0 := by
    have : (fun x => ∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x)
        = fun _ => 0 := by
      funext x
      have hb' : ∀ i, P.b i x = 0 := fun i => hb i x
      simp only [hb', zero_mul, Finset.sum_const_zero]
    rw [this, integral_zero]
  -- gradient part `T` and `L²` part `L` of the `H¹` norm
  set T := ∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2 with hT
  set L := ‖WkpU.toLp u.val‖ ^ 2 with hL
  have hsplitN : ‖u‖ ^ 2 = L + T := by
    rw [H1_norm_sq_split u,
        sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2)]
    exact congrArg (‖WkpU.toLp u.val‖ ^ 2 + ·) (Finset.sum_congr rfl (fun i _ => rfl))
  have hPoin : L ≤ Cp * T := by
    have h := hPoincare u
    rw [sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2)] at h
    exact h.trans (le_of_eq (congrArg (Cp * ·) (Finset.sum_congr rfl (fun i _ => rfl))))
  -- principal part: θ T ≤ ∫ a-part
  have hgrad : θ * T ≤ ∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) ∂(μU d U) := by
    have h := parabilinform_principal_lower P hell hMa u
    rwa [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (norm_toLp_sq (partialU i u) (hpu i)).symm)] at h
  -- potential part: −lam L ≤ ∫ c u u
  have hcpart : -lam * L ≤ ∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x
      ∂(μU d U) := by
    have hL_eq : L = ∫ x, (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U) :=
      norm_toLp_sq _ huf
    rw [hL_eq, ← integral_const_mul]
    refine integral_mono_ae ((huf.integrable_mul huf).const_mul (-lam)) hIC ?_
    filter_upwards [hc] with x hx
    have hsq : 0 ≤ (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x := mul_self_nonneg _
    calc -lam * ((u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x)
        ≤ P.c x * ((u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x) :=
          mul_le_mul_of_nonneg_right hx hsq
      _ = P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x := by ring
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hkey : ‖u‖ ^ 2 ≤ (1 + Cp) * T := by rw [hsplitN]; linarith
  have hlamL : lam * L ≤ lam * (Cp * T) := mul_le_mul_of_nonneg_left hPoin hlam
  calc (θ - lam * Cp) / (1 + Cp) * ‖u‖ * ‖u‖
      = (θ - lam * Cp) / (1 + Cp) * ‖u‖ ^ 2 := by ring
    _ ≤ (θ - lam * Cp) / (1 + Cp) * ((1 + Cp) * T) :=
        mul_le_mul_of_nonneg_left hkey (div_nonneg hpos.le h1Cp.le)
    _ = θ * T - lam * (Cp * T) := by field_simp
    _ ≤ θ * T - lam * L := by linarith
    _ ≤ bilinCLM (hU := hU) P hM u u := by
        rw [bilinCLM_apply, hsplit, hbzero, add_zero]
        linarith

/-- **Existence and uniqueness with a bounded-below potential**: for drift-free, bounded,
uniformly elliptic coefficients on a domain with Poincaré constant `C_P`, and `c ≥ −lam` a.e. with
`lam C_P < θ`, every `F ∈ H⁻¹(U)` has a unique weak solution in `H¹₀(U)`. -/
theorem existsUnique_weakSolutionDual_of_potential_ge (P : ParabolicCoeffs d) {M θ Cp lam : ℝ}
    (hM : P.IsBounded M) (hb : IsDriftFree P) (hell : P.IsUniformlyParabolic U θ)
    (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
    (hlam : 0 ≤ lam) (hlamθ : lam * Cp < θ)
    (hc : ∀ᵐ x ∂(μU d U), -lam ≤ P.c x) (F : H1U0_dual d U hU) :
    ∃! u : H1U0 d U hU, IsWeakSolutionDual P F u :=
  existsUnique_weakSolutionDual_of_isCoercive P hM
    (bilinCLM_isCoercive_of_potential_ge P hM hb hell hCp hPoincare hlam hlamθ hc) F

/-! ### The `lam`-shift -/

/-- The operator `L + lam`: same coefficients with potential `c + lam`. -/
noncomputable def _root_.ParabolicCoeffs.shift (P : ParabolicCoeffs d) (lam : ℝ) :
    ParabolicCoeffs d where
  a := P.a
  b := P.b
  c := fun x => P.c x + lam
  aMeasurable := P.aMeasurable
  bMeasurable := P.bMeasurable
  cMeasurable := P.cMeasurable.add_const lam

theorem shift_isBounded (P : ParabolicCoeffs d) (lam : ℝ) {M : ℝ} (hM : P.IsBounded M) :
    (P.shift lam).IsBounded (M + |lam|) := by
  obtain ⟨hMa, hMb, hMc⟩ := hM
  refine ⟨fun i j x => (hMa i j x).trans (le_add_of_nonneg_right (abs_nonneg _)),
    fun i x => (hMb i x).trans (le_add_of_nonneg_right (abs_nonneg _)), fun x => ?_⟩
  show |P.c x + lam| ≤ M + |lam|
  exact (abs_add_le _ _).trans (add_le_add_left (hMc x) _)

theorem shift_isUniformlyParabolic (P : ParabolicCoeffs d) (lam : ℝ) {θ : ℝ}
    (hell : P.IsUniformlyParabolic U θ) : (P.shift lam).IsUniformlyParabolic U θ := hell

/-- `B_{L+lam}(u,v) = B_L(u,v) + lam (u, v)_{L²}`. -/
theorem parabilinform_shift (P : ParabolicCoeffs d) (lam : ℝ) {M : ℝ} (hM : P.IsBounded M)
    (u v : H1U0 d U hU) :
    parabilinform (P.shift lam) u v
      = parabilinform P u v + lam * inner ℝ (WkpU.toLp u.val) (WkpU.toLp v.val) := by
  have huf : MemLp (fun x => (u : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp u.val
  have hvf : MemLp (fun x => (v : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp v.val
  have hI := parabilinform_integrand_integrable P hM u v
  have hIuv : Integrable
      (fun x => lam * ((u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x)) (μU d U) :=
    (huf.integrable_mul hvf).const_mul lam
  rw [inner_toLp_eq_integral, ← integral_const_mul]
  unfold parabilinform
  rw [← integral_add hI hIuv]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x)
      + (∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
      + (P.c x + lam) * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x = _
  ring

/-- **Gårding constant** `γ = θ/2 + M + M²d/(2θ)`: `B(u,u) ≥ (θ/2)‖u‖²_{H¹} − γ‖u‖²_{L²}`. -/
noncomputable def gardingConst (d : ℕ+) (θ M : ℝ) : ℝ := θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)

/-- **Coercivity of the shifted form**: for `lam ≥ γ`, `B_{L+lam}(u,u) ≥ (θ/2)‖u‖²_{H¹}`. -/
theorem bilinCLM_shift_isCoercive (P : ParabolicCoeffs d) {M θ : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hell : P.IsUniformlyParabolic U θ) (hM : P.IsBounded M) {lam : ℝ}
    (hlam : gardingConst d θ M ≤ lam) :
    IsCoercive (bilinCLM (hU := hU) (P.shift lam) (shift_isBounded P lam hM)) := by
  refine ⟨θ / 2, by positivity, fun u => ?_⟩
  rw [bilinCLM_apply, parabilinform_shift P lam hM, real_inner_self_eq_norm_sq]
  have hg := parabilinform_garding P hθ hMpos hell hM u
  have hL0 : 0 ≤ ‖WkpU.toLp u.val‖ ^ 2 := sq_nonneg _
  have : gardingConst d θ M * ‖WkpU.toLp u.val‖ ^ 2 ≤ lam * ‖WkpU.toLp u.val‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hlam hL0
  unfold gardingConst at this
  nlinarith [hg, this]

/-- **Existence and uniqueness after a `lam`-shift** (Poincaré-free): for bounded, uniformly
elliptic coefficients (drift and potential allowed) and `lam ≥ γ`, the problem
`Lu + lamu = F in U`, `u = 0 on ∂U` has a unique weak solution for every `F ∈ H⁻¹(U)`. -/
theorem existsUnique_weakSolutionDual_shift (P : ParabolicCoeffs d) {M θ : ℝ} (hθ : 0 < θ)
    (hMpos : 0 < M) (hell : P.IsUniformlyParabolic U θ) (hM : P.IsBounded M) {lam : ℝ}
    (hlam : gardingConst d θ M ≤ lam) (F : H1U0_dual d U hU) :
    ∃! u : H1U0 d U hU, IsWeakSolutionDual (P.shift lam) F u :=
  existsUnique_weakSolutionDual_of_isCoercive (P.shift lam) (shift_isBounded P lam hM)
    (bilinCLM_shift_isCoercive P hθ hMpos hell hM hlam) F

/-! ### A priori `H¹` bound for operators with drift -/

set_option maxHeartbeats 800000 in
/-- **A priori bound** `‖u‖_{H¹} ≤ C (‖F‖_{H⁻¹} + ‖u‖_{L²})` for every weak solution of
`Lu = F` with bounded (`M`), uniformly elliptic (`θ`) coefficients (drift and potential allowed),
`C = (1 + (d+1)M + θ)/θ`. Proof: test with `v = u`; `θ‖Du‖² ≤ B(u,u) + |drift| + |potential|
≤ ‖F‖‖u‖ + dM‖u‖‖u‖_{L²} + M‖u‖²_{L²}`. -/
theorem norm_le_of_isWeakSolutionDual (P : ParabolicCoeffs d) {M θ : ℝ} (hM : P.IsBounded M)
    (hell : P.IsUniformlyParabolic U θ) {F : H1U0_dual d U hU} {u : H1U0 d U hU}
    (hu : IsWeakSolutionDual P F u) :
    ‖u‖ ≤ (1 + ((d : ℝ) + 1) * M + θ) / θ * (‖F‖ + ‖WkpU.toLp u.val‖) := by
  obtain ⟨hMa, hMb, hMc⟩ := hM
  have hθ : 0 < θ := hell.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMc 0)
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  have huf : MemLp (fun x => (u : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp u.val
  have hLb : ‖huf.toLp (fun x => (u : (Fin d → ℝ) → ℝ) x)‖ = ‖WkpU.toLp u.val‖ := rfl
  set ℓ := ‖WkpU.toLp u.val‖ with hℓ
  have hℓ0 : 0 ≤ ℓ := norm_nonneg _
  have hℓu : ℓ ≤ ‖u‖ := H1U0.l2_norm_le_norm u
  -- integrability of the three groups
  have hIa : ∀ i j, Integrable
      (fun x => P.a i j x * partialU i u x * partialU j u x) (μU d U) :=
    fun i j => coeff_integrable (P.a i j) (P.aMeasurable i j) (hMa i j) _ _ (hpu i) (hpu j)
  have hIA : Integrable
      (fun x => ∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hIa i j))
  have hIb_term : ∀ i, Integrable
      (fun x => P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    fun i => coeff_integrable (P.b i) (P.bMeasurable i) (hMb i) _ _ (hpu i) huf
  have hIB : Integrable
      (fun x => ∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => hIb_term i)
  have hIC : Integrable
      (fun x => P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    coeff_integrable P.c P.cMeasurable hMc _ _ huf huf
  have hIAB : Integrable
      (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x)
        + (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x)) (μU d U) := hIA.add hIB
  have hsplit : parabilinform P u u
      = (∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) ∂(μU d U))
        + (∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) ∂(μU d U))
        + (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U)) := by
    unfold parabilinform
    rw [integral_add hIAB hIC, integral_add hIA hIB]
  -- gradient part
  set T := ∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2 with hT
  have hsplitN : ‖u‖ ^ 2 = ℓ ^ 2 + T := by
    rw [H1_norm_sq_split u,
        sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2)]
    exact congrArg (‖WkpU.toLp u.val‖ ^ 2 + ·) (Finset.sum_congr rfl (fun i _ => rfl))
  have hgrad : θ * T ≤ ∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) ∂(μU d U) := by
    have h := parabilinform_principal_lower P hell hMa u
    rwa [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (norm_toLp_sq (partialU i u) (hpu i)).symm)] at h
  -- drift part: |∫ Σ bᵢ ∂ᵢu u| ≤ d M ‖u‖ ℓ
  have hdrift : |∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) ∂(μU d U)|
      ≤ (d : ℝ) * M * ‖u‖ * ℓ := by
    rw [integral_finsetSum Finset.univ (fun i _ => hIb_term i)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ i : Fin d,
        |∫ x, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U)| ≤ M * ‖u‖ * ℓ := by
      intro i
      refine (coeff_integral_bound (P.b i) (P.bMeasurable i) (hMb i)
        (partialU i u) (fun x => (u : (Fin d → ℝ) → ℝ) x) (hpu i) huf).trans ?_
      rw [hLb]
      have hi : ‖(hpu i).toLp (partialU i u)‖ ≤ ‖u‖ := partialU_derivtoLp_le u i
      calc M * (‖(hpu i).toLp (partialU i u)‖ * ℓ) ≤ M * (‖u‖ * ℓ) := by gcongr
        _ = M * ‖u‖ * ℓ := by ring
    refine (Finset.sum_le_sum (fun i _ => hstep i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- potential part: |∫ c u u| ≤ M ℓ²
  have hpot : |∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
      ≤ M * ℓ ^ 2 := by
    have h := coeff_integral_bound P.c P.cMeasurable hMc
      (fun x => (u : (Fin d → ℝ) → ℝ) x) (fun x => (u : (Fin d → ℝ) → ℝ) x) huf huf
    rw [hLb] at h
    rwa [← pow_two] at h
  -- the data functional
  have hF : parabilinform P u u ≤ ‖F‖ * ‖u‖ := by
    rw [hu u]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (F.le_opNorm u))
  -- combine: θ ‖u‖² ≤ ‖u‖ (‖F‖ + (dM + M + θ) ℓ)
  have hmain : θ * ‖u‖ ^ 2 ≤ ‖u‖ * (‖F‖ + ((d : ℝ) * M + M + θ) * ℓ) := by
    have hb := neg_abs_le (∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x)
      ∂(μU d U))
    have hc := neg_abs_le (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x
      ∂(μU d U))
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
`V = H¹₀(U)` this is the weak Dirichlet problem with boundary data `g`: write `u = g + v` and
solve `B(v, φ) = ℓ(φ) − B(g, φ)` on `V`.) -/
theorem existsUnique_of_isCoercive_on {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (B : H →L[ℝ] H →L[ℝ] ℝ) (V : Submodule ℝ H) (hV : IsClosed (V : Set H))
    {β : ℝ} (hβ : 0 < β) (hcoer : ∀ v ∈ V, β * ‖v‖ ^ 2 ≤ B v v) (g : H) (ℓ : H →L[ℝ] ℝ) :
    ∃! u : H, u - g ∈ V ∧ ∀ φ ∈ V, B u φ = ℓ φ := by
  haveI : CompleteSpace ↥V := hV.completeSpace_coe
  set ι := V.subtypeL
  set B_V : ↥V →L[ℝ] ↥V →L[ℝ] ℝ := B.bilinearComp ι ι with hBV
  have hBV_apply : ∀ v w : ↥V, B_V v w = B v w := fun v w => rfl
  have hcoerV : ∀ v : ↥V, β * ‖v‖ ^ 2 ≤ B_V v v := fun v => hcoer v v.2
  set ℓ_V : ↥V →L[ℝ] ℝ := (ℓ - B g).comp ι with hℓV
  have hℓV_apply : ∀ φ : ↥V, ℓ_V φ = ℓ φ - B g φ := fun φ => rfl
  obtain ⟨v, hv, huniq⟩ := laxMilgram_of_coercive B_V hβ hcoerV ℓ_V
  refine ⟨g + v, ⟨by simp, fun φ hφ => ?_⟩, fun u' hu' => ?_⟩
  · have h := hv ⟨φ, hφ⟩
    rw [hBV_apply, hℓV_apply] at h
    rw [map_add, add_apply]
    show B g φ + B (v : H) φ = ℓ φ
    linarith
  · obtain ⟨hmem, hsol⟩ := hu'
    have h : (⟨u' - g, hmem⟩ : ↥V) = v := by
      refine huniq _ fun φ => ?_
      rw [hBV_apply, hℓV_apply]
      show B (u' - g) φ = ℓ φ - B g φ
      rw [map_sub, sub_apply, hsol φ φ.2]
    have h' : u' - g = (v : H) := congrArg Subtype.val h
    rw [← h']; abel

end Elliptic
