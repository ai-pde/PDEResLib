import PDE.Methods.Galerkin.Parabolic.ParabolicFormProperties
import PDE.FunctionSpaces.SobolevSpace.BochnerSpaces

/-!
# The weak formulation and the Galerkin approximation forms

The two definitional layers of the existence proof:

* **weak form** (Evans §7.1.1.b): admissible time test functions (`IsTimeTestFn`), the weak
  time derivative in the Gelfand triple `H¹₀ ⊂ L² ⊂ H⁻¹` (`IsWeakTimeDeriv`), and the
  notion of **weak solution** (`IsWeakSolution`);
* **energy-estimate forms**: the Galerkin approximations `uₘ = ∑ dₖ(t) • wₖ` and
  `uₘ' = ∑ dₖ'(t) • wₖ` (`uapprox`, `u'approx`) with the basis-combination identities for
  their `L²` projections, norms and pairings (`galerkin_combo_*`, `uapprox_L2_normSq`,
  `uapprox_inner_basis`, `u'approx_inner_basis`).
-/

open MeasureTheory ENNReal Filter Topology NNReal


variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable (P : ParabolicCoeffs d)

-- Evans Def 5 §7.1.1.b: weak solution to `∂_t u + L(t) u = f`, `u(0) = g`, homogeneous Dirichlet
-- on `∂U`.  The Gelfand-triple pair is `u ∈ L²(0,T;H¹₀)`, `u' ∈ L²(0,T;H⁻¹)`.  The relation that
-- `u'` is the weak time derivative of `u` (§5.9.2 Bochner-IBP identification) is now PART of
-- `IsWeakSolution` (the `IsWeakTimeDeriv` conjunct), discharged at the Galerkin limit by
-- `isWeakTimeDeriv_of_weak_limits`.  Only the initial condition `u(0) = g` (needing the
-- `u ∈ C([0,T];L²)` regularity) remains omitted; `g` is retained as its placeholder.

/-- Admissible time test function: `C¹`, compactly supported inside the open interval `(0,T)`. -/
def IsTimeTestFn (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo 0 T

/-- `w` is the **weak time derivative** of `u` in the Gelfand triple `H¹₀ ⊂ L² ⊂ H⁻¹`: for every
`H¹₀` test vector `v` and every admissible time bump `φ`, integration by parts holds,
`∫₀ᵀ φ'(t)·⟨u(t),v⟩ dt = −∫₀ᵀ φ(t)·⟨w(t),v⟩ dt`. -/
def IsWeakTimeDeriv (T : ℝ)
    (u : L2TH10U d U hU T) (w : L2TH10U_dual d U hU T) : Prop :=
  ∀ (v : H1U0 d U hU) (φ : ℝ → ℝ), IsTimeTestFn T φ →
    (∫ t in Set.Icc (0:ℝ) T, deriv φ t * ((H1U0_inclusion_Hinv (u t)) v))
      = - ∫ t in Set.Icc (0:ℝ) T, φ t * ((w t) v)

/-- **Weak solution (Evans §7.1.2).**  A pair `(u, u')` where `u'` is the weak time derivative of
`u` (Gelfand-triple sense) *and* the weak formulation `⟨u'(t),v⟩ + B(t)[u,v] = ⟨f(t),v⟩` holds
a.e. `t` for every test vector `v`. -/
noncomputable def IsWeakSolution
    (P : ℝ → ParabolicCoeffs d) (T : ℝ)
    (f : L2TL2 d U T) (_g : Lp ℝ 2 (μU d U))
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) : Prop :=
  IsWeakTimeDeriv T u u' ∧
  ∀ (v : H1U0 d U hU),
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
      (u' t) v + parabilinform (P t) (u t) v
        = inner ℝ (f t) (WkpU.toLp v.val)




noncomputable def uapprox
    (G : GalerkinBasis d U hU) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) :
    ℝ → H1U0 d U hU :=
  fun t => ∑ k : Fin m, dCoeffs k t • G.w k.val

noncomputable def u'approx
    (G : GalerkinBasis d U hU) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) :
    ℝ → H1U0 d U hU :=
  fun t => ∑ k : Fin m, deriv (dCoeffs k) t • G.w k.val

-- u'_m(t) = ∑ d_k'(t) w_k, the pointwise time derivative of the Galerkin approx




-- `WkpU.toLp_smul`, `toLp_add`, `toLpₗ`, `toLp_sum`, and `WkpU.toLpCLM`
-- live in `SobolevSpaces` next to `WkpU.toLp`.

/--Tolp only applies on basis vectors-/
lemma galerkin_combo_toLp {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) {m : ℕ} (a : Fin m → ℝ) :
    WkpU.toLp (∑ k : Fin m, a k • G.w (k : ℕ)).val
      = ∑ k : Fin m, a k • WkpU.toLp (G.w (k : ℕ)).val := by
  have hval : (∑ k : Fin m, a k • G.w (k : ℕ)).val = ∑ k : Fin m, a k • (G.w (k : ℕ)).val := by
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [hval, WkpU.toLp_sum]

/-- Parsevals for galerkin basis -/
lemma galerkin_combo_normSq {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) {m : ℕ} (a : Fin m → ℝ) :
    ‖WkpU.toLp (∑ k : Fin m, a k • G.w (k : ℕ)).val‖ ^ 2 = ∑ k : Fin m, a k ^ 2 := by
  have hon : Orthonormal ℝ (fun k : Fin m => WkpU.toLp (G.w (k : ℕ)).val) :=
    G.orthonormal_L2.comp _ Fin.val_injective
  rw [galerkin_combo_toLp, ← real_inner_self_eq_norm_sq, hon.inner_sum a a Finset.univ]
  simp only [RCLike.conj_to_real, pow_two]

/-- Orthonormal pairing of basis vectors -/
lemma galerkin_combo_inner {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) {m : ℕ} (a : Fin m → ℝ) (j : Fin m) :
    inner ℝ (WkpU.toLp (∑ k : Fin m, a k • G.w (k : ℕ)).val) (WkpU.toLp (G.w (j : ℕ)).val)
      = a j := by
  have hon : Orthonormal ℝ (fun k : Fin m => WkpU.toLp (G.w (k : ℕ)).val) :=
    G.orthonormal_L2.comp _ Fin.val_injective
  rw [galerkin_combo_toLp, hon.inner_left_fintype a j]
  simp only [RCLike.conj_to_real]

/-- u_approxl2norm -/
lemma uapprox_L2_normSq {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) (t : ℝ) :
    ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2 = ∑ k : Fin m, dCoeffs k t ^ 2 :=
  galerkin_combo_normSq G (fun k => dCoeffs k t)

/-- u_approx inner prod with basis vecs -/
lemma uapprox_inner_basis {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) (t : ℝ) (j : Fin m) :
    inner ℝ (WkpU.toLp (uapprox G dCoeffs t).val) (WkpU.toLp (G.w (j : ℕ)).val) = dCoeffs j t :=
  galerkin_combo_inner G (fun k => dCoeffs k t) j

/-- u'approxwithbasisvecs-/
lemma u'approx_inner_basis {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) (t : ℝ) (j : Fin m) :
    inner ℝ (WkpU.toLp (u'approx G dCoeffs t).val) (WkpU.toLp (G.w (j : ℕ)).val)
      = deriv (dCoeffs j) t :=
  galerkin_combo_inner G (fun k => deriv (dCoeffs k) t) j
