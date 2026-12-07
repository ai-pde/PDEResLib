import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.RegularFamily.RfFamilyJoint
import PDEResearchLib.KineticTheory.Implosion.Spaces.ProjMacroAux
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.RegularFM

/-!
# Regular families: weighted bounds for the macroscopic coefficients

Auxiliary for `rf_FE_family`, `rf_projMicro_family` (`Reformulation.lean`). For a regular family
`G` the coefficients `cᵢ(s, X) = ⟨G(s), Φᵢ(s)⟩_V` (`rfCoef`) and their time derivatives have the
weighted bounds `⟨X⟩^{η+2n}|∇ⁿ_X ∂_s^j cᵢ(s, X)|² ≤ Ψ(X)`, `j ≤ 1`, uniformly for `s ∈ [−T, T]`,
with `Ψ ∈ L¹` (`RfMaj`, `rf_coef_maj`, `rf_dcoef_maj`). Proof: Leibniz in `X`, Cauchy–Schwarz in
`V` against the Gaussian bounds `|∂^α_X ∂_s^j Φᵢ| ≲_T ⟨X⟩^{−|α|} e^{−a|V − Ū|²}`
(`SymCalcT.basis_time_bound`, `j ≤ 1`), so that
`⟨X⟩^{η+2n}|∇ⁿ ⟨f, φ⟩_V|² ≲ Σ_{|α| ≤ n} ⟨X⟩^{η+2|α|} ‖∂^α_X f(X, ·)‖²_{L²}`
(`rf_moment_deriv_le`, constants depending only on the Gaussian bounds), and the
`IsRegularFamily` bounds of `G`, `∂_s G`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos bracket_rpow_nonneg bracket_weight_split one_le_bracket)
open Background.FMAux

/-! ### Majorants of weighted derivatives, uniform in time -/

/-- `∇ⁿ c(s)` has the weight `⟨X⟩^{η+2n}` in `L²`, uniformly for `s ∈ [−T, T]`: a single
integrable majorant for all `s`. -/
def RfMaj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (η T : ℝ)
    (c : ℝ → Vel 3 → E) : Prop :=
  ∀ n : ℕ, ∃ Ψ : Vel 3 → ℝ≥0∞, Measurable Ψ ∧ ∫⁻ X, Ψ X < ⊤ ∧ ∀ σ ∈ Icc (-T) T, ∀ X,
    ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n (c σ) X‖ ^ 2) ≤ Ψ X

section Maj

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {η T : ℝ}

/-- Weighted square-integrable derivative majorants on a fixed time window are closed under
addition of families. -/
theorem RfMaj.add {c d : ℝ → Vel 3 → E} (hc : RfMaj η T c) (hd : RfMaj η T d)
    (hcs : ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (c σ))
    (hds : ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (d σ)) :
    RfMaj η T (fun σ X => c σ X + d σ X) := by
  intro n
  obtain ⟨Ψ₁, m₁, i₁, h₁⟩ := hc n
  obtain ⟨Ψ₂, m₂, i₂, h₂⟩ := hd n
  refine ⟨fun X => 2 * Ψ₁ X + 2 * Ψ₂ X, (m₁.const_mul 2).add (m₂.const_mul 2), ?_,
    fun σ hσ X => ?_⟩
  · rw [lintegral_add_left (m₁.const_mul 2), lintegral_const_mul _ m₁,
      lintegral_const_mul _ m₂]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) i₁, ENNReal.mul_lt_top (by simp) i₂⟩
  · have e : iteratedFDeriv ℝ n (fun X => c σ X + d σ X) X =
        iteratedFDeriv ℝ n (c σ) X + iteratedFDeriv ℝ n (d σ) X :=
      fun_iteratedFDeriv_add_apply ((hcs σ hσ).contDiffAt.of_le (by exact_mod_cast le_top))
        ((hds σ hσ).contDiffAt.of_le (by exact_mod_cast le_top))
    have hw := bracket_rpow_nonneg X (η + 2 * (n : ℝ))
    set a := ‖iteratedFDeriv ℝ n (c σ) X‖
    set b := ‖iteratedFDeriv ℝ n (d σ) X‖
    have hab : ‖iteratedFDeriv ℝ n (fun X => c σ X + d σ X) X‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      rw [e]
      have h := norm_add_le (iteratedFDeriv ℝ n (c σ) X) (iteratedFDeriv ℝ n (d σ) X)
      have h0 := norm_nonneg (iteratedFDeriv ℝ n (c σ) X + iteratedFDeriv ℝ n (d σ) X)
      nlinarith [sq_nonneg (a - b), norm_nonneg (iteratedFDeriv ℝ n (c σ) X),
        norm_nonneg (iteratedFDeriv ℝ n (d σ) X)]
    calc ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
          ‖iteratedFDeriv ℝ n (fun X => c σ X + d σ X) X‖ ^ 2)
        ≤ ENNReal.ofReal (2 * (bracket X ^ (η + 2 * (n : ℝ)) * a ^ 2) +
            2 * (bracket X ^ (η + 2 * (n : ℝ)) * b ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_le_mul_of_nonneg_left hab hw]
      _ = 2 * ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * a ^ 2) +
            2 * ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * b ^ 2) := by
          rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg hw (sq_nonneg _)))
            (mul_nonneg (by norm_num) (mul_nonneg hw (sq_nonneg _))),
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num)]
          simp
      _ ≤ 2 * Ψ₁ X + 2 * Ψ₂ X := by gcongr; exacts [h₁ σ hσ X, h₂ σ hσ X]

/-- Assume the spatial derivatives of `c` admit weighted square-integrable majorants on the time
window `T` at exponent `η` and `∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (c σ)`. Then the spatial
derivatives of `fun σ X => L (c σ X)` admit weighted square-integrable majorants on the time
window `T` at exponent `η`. -/
theorem RfMaj.clm {c : ℝ → Vel 3 → F} (hc : RfMaj η T c)
    (hcs : ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (c σ))
    (L : F →L[ℝ] E) : RfMaj η T (fun σ X => L (c σ X)) := by
  intro n
  obtain ⟨Ψ, m, i, h⟩ := hc n
  refine ⟨fun X => ENNReal.ofReal (‖L‖ ^ 2) * Ψ X, m.const_mul _, ?_, fun σ hσ X => ?_⟩
  · rw [lintegral_const_mul _ m]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top i
  · have hle : ‖iteratedFDeriv ℝ n (fun X => L (c σ X)) X‖ ≤
        ‖L‖ * ‖iteratedFDeriv ℝ n (c σ) X‖ :=
      L.norm_iteratedFDeriv_comp_left (f := c σ) (x := X) (n := n) (hcs σ hσ).contDiffAt
        (by exact_mod_cast le_top)
    have hw := bracket_rpow_nonneg X (η + 2 * (n : ℝ))
    calc ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
          ‖iteratedFDeriv ℝ n (fun X => L (c σ X)) X‖ ^ 2)
        ≤ ENNReal.ofReal (‖L‖ ^ 2 * (bracket X ^ (η + 2 * (n : ℝ)) *
            ‖iteratedFDeriv ℝ n (c σ) X‖ ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := pow_le_pow_left₀ (norm_nonneg _) hle 2
          rw [mul_pow] at this
          nlinarith
      _ = ENNReal.ofReal (‖L‖ ^ 2) * ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
            ‖iteratedFDeriv ℝ n (c σ) X‖ ^ 2) := ENNReal.ofReal_mul (sq_nonneg _)
      _ ≤ ENNReal.ofReal (‖L‖ ^ 2) * Ψ X := by gcongr; exact h σ hσ X

/-- The spatial derivatives of `fun _ _ => (0 : E)` admit weighted square-integrable majorants on
the time window `T` at exponent `η`. -/
theorem rf_maj_zero : RfMaj η T (fun _ _ => (0 : E)) := fun n =>
  ⟨0, measurable_const, by simp, fun σ _ X => by simp⟩

/-- If `∀ i ∈ s, RfMaj η T (c i)` and `∀ i ∈ s, ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (c i σ)`, then the
spatial derivatives of `(fun σ X => ∑ i ∈ s, c i σ X)` admit weighted square-integrable majorants
on the time window `T` at exponent `η`. -/
theorem RfMaj.sum {ι : Type*} (s : Finset ι) {c : ι → ℝ → Vel 3 → E}
    (hc : ∀ i ∈ s, RfMaj η T (c i))
    (hcs : ∀ i ∈ s, ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (c i σ)) :
    RfMaj η T (fun σ X => ∑ i ∈ s, c i σ X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rf_maj_zero : RfMaj η T (fun _ _ => (0 : E)))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine (hc a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        fun i hi => hcs i (Finset.mem_insert_of_mem hi)) (hcs a (Finset.mem_insert_self a s))
      fun σ hσ => ContDiff.sum fun i hi => hcs i (Finset.mem_insert_of_mem hi) σ hσ

/-- The summed weighted squared derivatives of two families with integrable majorants have finite
integral under the time supremum. -/
theorem RfMaj.lintegral_sup_add_lt_top {c d : ℝ → Vel 3 → E} (hc : RfMaj η T c)
    (hd : RfMaj η T d) (n : ℕ) :
    ∫⁻ X, ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      (‖iteratedFDeriv ℝ n (c σ) X‖ ^ 2 + ‖iteratedFDeriv ℝ n (d σ) X‖ ^ 2)) < ⊤ := by
  obtain ⟨Ψ₁, m₁, i₁, h₁⟩ := hc n
  obtain ⟨Ψ₂, -, i₂, h₂⟩ := hd n
  refine lt_of_le_of_lt (lintegral_mono fun X => iSup₂_le fun σ hσ => ?_)
    (show ∫⁻ X, (Ψ₁ X + Ψ₂ X) < ⊤ by
      rw [lintegral_add_left m₁]; exact ENNReal.add_lt_top.2 ⟨i₁, i₂⟩)
  have hw := bracket_rpow_nonneg X (η + 2 * (n : ℝ))
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (h₁ σ hσ X) (h₂ σ hσ X)

end Maj

/-! ### The moment estimate -/

/-- The Gaussian integral `∫ e^{−b|V|²} dV`. -/
def rfM (b : ℝ) : ℝ≥0∞ := ∫⁻ V : Vel 3, ENNReal.ofReal (Real.exp (-b * ‖V‖ ^ 2))

/-- If `0 < b`, then `rfM b` is finite. -/
theorem rfM_lt_top {b : ℝ} (hb : 0 < b) : rfM b < ⊤ :=
  (integrable_exp_neg_mul_sq_norm hb).lintegral_lt_top

/-- `‖g‖²_{L²} ≤ ⟨X⟩^{−2k} K² ∫ e^{−2a|V|²}` for `|g| ≤ K ⟨X⟩^{−k} e^{−a|V − Ū|²}`. -/
theorem rf_lint_sq_gauss_le (B : Background) {g : Vel 3 → ℝ} {K a : ℝ} {X : Vel 3} {k : ℕ}
    (hg : ∀ V, |g V| ≤ K * (bracket X)⁻¹ ^ k * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2))) :
    ∫⁻ V, ENNReal.ofReal (g V ^ 2) ≤
      ENNReal.ofReal (((bracket X)⁻¹ ^ k) ^ 2) * (ENNReal.ofReal (K ^ 2) * rfM (2 * a)) := by
  have hpt : ∀ V, ENNReal.ofReal (g V ^ 2) ≤ ENNReal.ofReal (((bracket X)⁻¹ ^ k) ^ 2 * K ^ 2) *
      ENNReal.ofReal (Real.exp (-(2 * a) * ‖V - B.Ubar X‖ ^ 2)) := by
    intro V
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : g V ^ 2 ≤ (K * (bracket X)⁻¹ ^ k * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg V) 2
    have h2 : Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) ^ 2 =
        Real.exp (-(2 * a) * ‖V - B.Ubar X‖ ^ 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc g V ^ 2 ≤ _ := h1
      _ = ((bracket X)⁻¹ ^ k) ^ 2 * K ^ 2 * Real.exp (-(2 * a) * ‖V - B.Ubar X‖ ^ 2) := by
          rw [← h2]; ring
  calc ∫⁻ V, ENNReal.ofReal (g V ^ 2)
      ≤ ∫⁻ V, ENNReal.ofReal (((bracket X)⁻¹ ^ k) ^ 2 * K ^ 2) *
          ENNReal.ofReal (Real.exp (-(2 * a) * ‖V - B.Ubar X‖ ^ 2)) := lintegral_mono hpt
    _ = ENNReal.ofReal (((bracket X)⁻¹ ^ k) ^ 2 * K ^ 2) * rfM (2 * a) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rfM,
          lintegral_sub_right_eq_self
            (fun V => ENNReal.ofReal (Real.exp (-(2 * a) * ‖V‖ ^ 2))) (B.Ubar X)]
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- If `f` is jointly smooth, then the map `fun W => pdXV α β f X W` is continuous. -/
theorem rf_continuous_pdXV_slice {f : PhaseFn} (hf : PhaseCalc.Sm f) (α β : MI) (X : Vel 3) :
    Continuous fun W => pdXV α β f X W := by
  have e : pdXV α β f = PhaseCalc.ddL (PhaseCalc.lst α β) f := PhaseCalc.pdXV_eq hf α β
  rw [e]
  exact (hf.ddLs _).continuous.comp (continuous_const.prodMk continuous_id)

/-- The constant `Σ_{|α| ≤ n} K_α² ∫ e^{−2a_α|V|²}`. -/
def rfKmax (n : ℕ) (K a : MI → ℝ) : ℝ≥0∞ :=
  ∑ p ∈ miPairs n, ENNReal.ofReal (K p.1 ^ 2) * rfM (2 * a p.1)

/-- `Σ_{|α| ≤ n} ∫ ⟨X⟩^{η+2|α|} |∂^α_X f(X, V)|² dV`. -/
def rfS (η : ℝ) (n : ℕ) (f : PhaseFn) (X : Vel 3) : ℝ≥0∞ :=
  ∑ p ∈ miPairs n, ∫⁻ V, ENNReal.ofReal (bracket X ^ (η + 2 * (p.1.abs : ℝ)) * pdXV p.1 0 f X V ^ 2)

/-- The number of Leibniz terms of `∂^l(fφ)`. -/
def rfNL (l : List (Fin 3)) : ℕ := ((l, ([] : List (Fin 3))) :: PhaseCalc.partsNR l).length

/-- If `∀ α, 0 < a α`, then `rfKmax n K a` is finite. -/
theorem rfKmax_lt_top (n : ℕ) (K a : MI → ℝ) (ha : ∀ α, 0 < a α) : rfKmax n K a < ⊤ :=
  ENNReal.sum_lt_top.2 fun p _ =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (rfM_lt_top (by linarith [ha p.1]))

/-- One Leibniz term: `⟨X⟩^{η+2n} ‖∂^{α₁}f‖²_{L²} ‖∂^{α₂}φ‖²_{L²} ≤ K_max S(X)` for
`|α₁| + |α₂| = n`. -/
theorem rf_moment_term_le (B : Background) (η : ℝ) (n : ℕ) (K a : MI → ℝ) {f φ : PhaseFn}
    (hb : ∀ α X V, |pdXV α 0 φ X V| ≤
      K α * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a α * ‖V - B.Ubar X‖ ^ 2)))
    (X : Vel 3) (α₁ α₂ : MI) (hs : α₁.abs + α₂.abs = n) :
    ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ))) *
      ((∫⁻ W, ENNReal.ofReal (pdXV α₁ 0 f X W ^ 2)) *
        ∫⁻ W, ENNReal.ofReal (pdXV α₂ 0 φ X W ^ 2)) ≤ rfKmax n K a * rfS η n f X := by
  have hw0 := bracket_rpow_nonneg X (η + 2 * (n : ℝ))
  have h2 := rf_lint_sq_gauss_le B (k := α₂.abs) (fun V => hb α₂ X V)
  have hwt : bracket X ^ (η + 2 * (n : ℝ)) * ((bracket X)⁻¹ ^ α₂.abs) ^ 2 =
      bracket X ^ (η + 2 * (α₁.abs : ℝ)) := by
    have := bracket_weight_split X η α₁.abs α₂.abs
    rwa [hs] at this
  have hK : ENNReal.ofReal (K α₂ ^ 2) * rfM (2 * a α₂) ≤ rfKmax n K a := by
    unfold rfKmax
    have key := Finset.single_le_sum (f := fun p : MI × MI => ENNReal.ofReal (K p.1 ^ 2) *
      rfM (2 * a p.1)) (fun _ _ => zero_le)
      ((PhaseCalc.mem_miPairs (p := (α₂, (0 : MI)))).2
        (show α₂.abs + (0 : MI).abs ≤ n by rw [miabs_zero]; omega))
    dsimp only at key
    exact key
  have hS1 : ∫⁻ W, ENNReal.ofReal (bracket X ^ (η + 2 * (α₁.abs : ℝ)) * pdXV α₁ 0 f X W ^ 2) ≤
      rfS η n f X := by
    unfold rfS
    have key := Finset.single_le_sum (f := fun p : MI × MI => ∫⁻ V, ENNReal.ofReal
      (bracket X ^ (η + 2 * (p.1.abs : ℝ)) * pdXV p.1 0 f X V ^ 2)) (fun _ _ => zero_le)
      ((PhaseCalc.mem_miPairs (p := (α₁, (0 : MI)))).2
        (show α₁.abs + (0 : MI).abs ≤ n by rw [miabs_zero]; omega))
    dsimp only at key
    exact key
  have hlin : ENNReal.ofReal (bracket X ^ (η + 2 * (α₁.abs : ℝ))) *
      ∫⁻ W, ENNReal.ofReal (pdXV α₁ 0 f X W ^ 2) =
      ∫⁻ W, ENNReal.ofReal (bracket X ^ (η + 2 * (α₁.abs : ℝ)) * pdXV α₁ 0 f X W ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun W => (ENNReal.ofReal_mul (bracket_rpow_nonneg X _)).symm
  calc ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ))) *
        ((∫⁻ W, ENNReal.ofReal (pdXV α₁ 0 f X W ^ 2)) *
          ∫⁻ W, ENNReal.ofReal (pdXV α₂ 0 φ X W ^ 2))
      ≤ ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ))) *
        ((∫⁻ W, ENNReal.ofReal (pdXV α₁ 0 f X W ^ 2)) *
          (ENNReal.ofReal (((bracket X)⁻¹ ^ α₂.abs) ^ 2) *
            (ENNReal.ofReal (K α₂ ^ 2) * rfM (2 * a α₂)))) := by gcongr
    _ = (ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ((bracket X)⁻¹ ^ α₂.abs) ^ 2) *
          ∫⁻ W, ENNReal.ofReal (pdXV α₁ 0 f X W ^ 2)) *
          (ENNReal.ofReal (K α₂ ^ 2) * rfM (2 * a α₂)) := by
        rw [ENNReal.ofReal_mul hw0]; ring
    _ ≤ rfS η n f X * rfKmax n K a := by rw [hwt, hlin]; gcongr
    _ = rfKmax n K a * rfS η n f X := mul_comm _ _

/-- The Leibniz expansion of `∂^l ∫ f φ dV`. -/
theorem rf_dXL_moment_eq {η : ℝ} {f φ : PhaseFn} (hf : IsPhaseRegular η f)
    (hφ : PhaseCalc.Sm φ) (hL : LDX (fun Y W => f Y W * φ Y W)) (l : List (Fin 3))
    (X : Vel 3) (L : List (List (Fin 3) × List (Fin 3)))
    (hLdef : L = (l, ([] : List (Fin 3))) :: PhaseCalc.partsNR l) :
    PhaseCalc.dXL l (Iv fun Y W => f Y W * φ Y W) X = ∫ W, ∑ t : Fin L.length,
      pdXV (PhaseCalc.cnt (L[t.1]).1) 0 f X W * pdXV (PhaseCalc.cnt (L[t.1]).2) 0 φ X W := by
  subst hLdef
  have hfS : PhaseCalc.Sm f := hf.1
  rw [congrFun (hL.dXL_Iv l) X]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  have hfW : ContDiff ℝ ∞ (fun Y => f Y W) := hfS.comp (contDiff_id.prodMk contDiff_const)
  have hφW : ContDiff ℝ ∞ (fun Y => φ Y W) := hφ.comp (contDiff_id.prodMk contDiff_const)
  show PhaseCalc.ddL (l.map PhaseCalc.eX) (fun Y W => f Y W * φ Y W) X W = _
  beta_reduce
  rw [ddL_eX_slice hL.1, dXL_mul hfW hφW l X, Fin.sum_univ_fun_getElem
    ((l, ([] : List (Fin 3))) :: PhaseCalc.partsNR l)
    (fun q => pdXV (PhaseCalc.cnt q.1) 0 f X W * pdXV (PhaseCalc.cnt q.2) 0 φ X W),
    List.map_cons, List.sum_cons]
  congr 1
  · rw [dXL_slice_eq hfS, PhaseCalc.cnt_nil]; simp [pdXV]
  · congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [dXL_slice_eq hfS, dXL_slice_eq hφ]

/-- One list of directions: `⟨X⟩^{η+2n}|∂^l ∫ f φ dV|² ≤ N_l² K_max S(X)`. -/
theorem rf_dXL_moment_le (B : Background) (η : ℝ) (n : ℕ) (K a : MI → ℝ) {f φ : PhaseFn}
    (hf : IsPhaseRegular η f) (hφ : PhaseCalc.Sm φ)
    (hb : ∀ α X V, |pdXV α 0 φ X V| ≤
      K α * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a α * ‖V - B.Ubar X‖ ^ 2)))
    (hL : LDX (fun Y W => f Y W * φ Y W)) (l : List (Fin 3)) (hl : l.length = n) (X : Vel 3) :
    ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      PhaseCalc.dXL l (Iv fun Y W => f Y W * φ Y W) X ^ 2) ≤
      (rfNL l : ℝ≥0∞) ^ 2 * rfKmax n K a * rfS η n f X := by
  have hfS : PhaseCalc.Sm f := hf.1
  have hw0 := bracket_rpow_nonneg X (η + 2 * (n : ℝ))
  obtain ⟨L, hLdef⟩ : ∃ L, L = (l, ([] : List (Fin 3))) :: PhaseCalc.partsNR l := ⟨_, rfl⟩
  have hNL : rfNL l = L.length := by rw [hLdef]; rfl
  have hspec : ∀ q ∈ L, (PhaseCalc.cnt q.1).abs + (PhaseCalc.cnt q.2).abs = n := by
    intro q hq
    rw [hLdef, List.mem_cons] at hq
    rcases hq with h0 | hp
    · rw [h0, PhaseCalc.cnt_nil, PhaseCalc.miabs_cnt, hl]; simp [MI.abs]
    · rw [cnt_le_of_parts hp, hl]
  have hexp := rf_dXL_moment_eq hf hφ hL l X L hLdef
  have hCS := ofReal_sq_integral_sum_le (Finset.univ : Finset (Fin L.length))
    (fun t W => pdXV (PhaseCalc.cnt (L[t.1]).1) 0 f X W)
    (fun t W => pdXV (PhaseCalc.cnt (L[t.1]).2) 0 φ X W)
    (fun t => rf_continuous_pdXV_slice hfS _ _ X) (fun t => rf_continuous_pdXV_slice hφ _ _ X)
  rw [Finset.card_univ, Fintype.card_fin] at hCS
  have hterm : ∀ t : Fin L.length, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ))) *
      ((∫⁻ W, ENNReal.ofReal (pdXV (PhaseCalc.cnt (L[t.1]).1) 0 f X W ^ 2)) *
        ∫⁻ W, ENNReal.ofReal (pdXV (PhaseCalc.cnt (L[t.1]).2) 0 φ X W ^ 2)) ≤
      rfKmax n K a * rfS η n f X := fun t =>
    rf_moment_term_le B η n K a hb X _ _ (hspec _ (List.getElem_mem t.2))
  calc ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        PhaseCalc.dXL l (Iv fun Y W => f Y W * φ Y W) X ^ 2)
      = ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ))) *
          ENNReal.ofReal (PhaseCalc.dXL l (Iv fun Y W => f Y W * φ Y W) X ^ 2) :=
        ENNReal.ofReal_mul hw0
    _ ≤ ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ))) * ((L.length : ℝ≥0∞) *
          ∑ t : Fin L.length, (∫⁻ W, ENNReal.ofReal
            (pdXV (PhaseCalc.cnt (L[t.1]).1) 0 f X W ^ 2)) *
            ∫⁻ W, ENNReal.ofReal (pdXV (PhaseCalc.cnt (L[t.1]).2) 0 φ X W ^ 2)) := by
        rw [hexp]; gcongr
    _ = (L.length : ℝ≥0∞) * ∑ t : Fin L.length, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ))) *
          ((∫⁻ W, ENNReal.ofReal (pdXV (PhaseCalc.cnt (L[t.1]).1) 0 f X W ^ 2)) *
            ∫⁻ W, ENNReal.ofReal (pdXV (PhaseCalc.cnt (L[t.1]).2) 0 φ X W ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
    _ ≤ (L.length : ℝ≥0∞) * ∑ _t : Fin L.length, rfKmax n K a * rfS η n f X :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hterm t) zero_le
    _ = (rfNL l : ℝ≥0∞) ^ 2 * rfKmax n K a * rfS η n f X := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNL]
        ring

/-- `f φ` is locally dominated when `φ` has the Gaussian bounds. -/
theorem rf_LDX_of_gauss (B : Background) {η : ℝ} {K a : MI → ℝ} (ha : ∀ α, 0 < a α)
    {f φ : PhaseFn} (hf : IsPhaseRegular η f) (hφ : PhaseCalc.Sm φ)
    (hb : ∀ α X V, |pdXV α 0 φ X V| ≤
      K α * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a α * ‖V - B.Ubar X‖ ^ 2))) :
    LDX (fun Y W => f Y W * φ Y W) := LDX_mul hf hφ fun X₀ α => ⟨|K α|, fun Y _ W => by
  have h1 := hb α Y W
  have hJY := bracket_pos Y
  have h2 : (bracket Y)⁻¹ ^ α.abs ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 hJY.le) (inv_le_one_of_one_le₀ (one_le_bracket Y))
  have h3 : Real.exp (-(a α * ‖W - B.Ubar Y‖ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [ha α, sq_nonneg ‖W - B.Ubar Y‖])
  have h4 : 1 ≤ bracket W ^ (2 * (α.abs + 2)) :=
    one_le_pow₀ (one_le_bracket W)
  have h0 : 0 ≤ (bracket Y)⁻¹ ^ α.abs * Real.exp (-(a α * ‖W - B.Ubar Y‖ ^ 2)) :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 hJY.le) _) (Real.exp_pos _).le
  have h5 : K α * (bracket Y)⁻¹ ^ α.abs * Real.exp (-(a α * ‖W - B.Ubar Y‖ ^ 2)) ≤ |K α| := by
    calc K α * (bracket Y)⁻¹ ^ α.abs * Real.exp (-(a α * ‖W - B.Ubar Y‖ ^ 2))
        ≤ |K α| * ((bracket Y)⁻¹ ^ α.abs * Real.exp (-(a α * ‖W - B.Ubar Y‖ ^ 2))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |K α| * (1 * 1) := by gcongr
      _ = |K α| := by ring
  calc |pdXV α 0 φ Y W| ≤ |K α| := h1.trans h5
    _ ≤ |K α| * bracket W ^ (2 * (α.abs + 2)) := le_mul_of_one_le_right (abs_nonneg _) h4⟩

/-- **Weighted bound for the `X`-derivatives of a moment** `∫ f φ dV`: if
`|∂^α_X φ| ≤ K_α ⟨X⟩^{−|α|} e^{−a_α|V − Ū|²}` for all `α`, then
`⟨X⟩^{η+2n}|∇ⁿ ∫ f φ dV|² ≤ C Σ_{|α| ≤ n} ∫ ⟨X⟩^{η+2|α|} |∂^α_X f|² dV`, with `C` depending only
on `(K, a, n)`. -/
theorem rf_moment_deriv_le (B : Background) (η : ℝ) (n : ℕ) (K a : MI → ℝ)
    (ha : ∀ α, 0 < a α) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f φ : PhaseFn), IsPhaseRegular η f → PhaseCalc.Sm φ →
      (∀ α X V, |pdXV α 0 φ X V| ≤
        K α * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a α * ‖V - B.Ubar X‖ ^ 2))) →
      ∀ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        ‖iteratedFDeriv ℝ n (Iv fun Y W => f Y W * φ Y W) X‖ ^ 2) ≤ C * rfS η n f X := by
  refine ⟨ENNReal.ofReal (3 ^ n) * ∑ r : Fin n → Fin 3,
    ((rfNL (List.ofFn r) : ℝ≥0∞) ^ 2 * rfKmax n K a), ?_, fun f φ hf hφ hb X => ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun r _ =>
      ENNReal.mul_lt_top (by simp) (rfKmax_lt_top n K a ha))
  have hL : LDX (fun Y W => f Y W * φ Y W) := rf_LDX_of_gauss B ha hf hφ hb
  have hIv : ContDiff ℝ ∞ (Iv fun Y W => f Y W * φ Y W) := hL.contDiff
  have hw0 := bracket_rpow_nonneg X (η + 2 * (n : ℝ))
  have hA : ‖iteratedFDeriv ℝ n (Iv fun Y W => f Y W * φ Y W) X‖ ≤
      ∑ r : Fin n → Fin 3, |PhaseCalc.dXL (List.ofFn r) (Iv fun Y W => f Y W * φ Y W) X| := by
    refine (PhaseCalc.norm_le_sum_basis _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r _ => by rw [dXL_ofFn hIv]
  have hsq : ‖iteratedFDeriv ℝ n (Iv fun Y W => f Y W * φ Y W) X‖ ^ 2 ≤ (3 ^ n : ℝ) *
      ∑ r : Fin n → Fin 3, PhaseCalc.dXL (List.ofFn r) (Iv fun Y W => f Y W * φ Y W) X ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Fin 3)))
      (f := fun r => |PhaseCalc.dXL (List.ofFn r) (Iv fun Y W => f Y W * φ Y W) X|)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, sq_abs] at h1
    calc ‖iteratedFDeriv ℝ n (Iv fun Y W => f Y W * φ Y W) X‖ ^ 2
        ≤ (∑ r : Fin n → Fin 3,
            |PhaseCalc.dXL (List.ofFn r) (Iv fun Y W => f Y W * φ Y W) X|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hA 2
      _ ≤ _ := by exact_mod_cast h1
  calc ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        ‖iteratedFDeriv ℝ n (Iv fun Y W => f Y W * φ Y W) X‖ ^ 2)
      ≤ ENNReal.ofReal ((3 ^ n : ℝ) * ∑ r : Fin n → Fin 3, bracket X ^ (η + 2 * (n : ℝ)) *
          PhaseCalc.dXL (List.ofFn r) (Iv fun Y W => f Y W * φ Y W) X ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left hsq hw0
    _ = ENNReal.ofReal (3 ^ n) * ∑ r : Fin n → Fin 3, ENNReal.ofReal
          (bracket X ^ (η + 2 * (n : ℝ)) *
            PhaseCalc.dXL (List.ofFn r) (Iv fun Y W => f Y W * φ Y W) X ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg hw0 (sq_nonneg _)]
    _ ≤ ENNReal.ofReal (3 ^ n) * ∑ r : Fin n → Fin 3,
          (rfNL (List.ofFn r) : ℝ≥0∞) ^ 2 * rfKmax n K a * rfS η n f X := by
        gcongr with r
        exact rf_dXL_moment_le B η n K a hf hφ hb hL _ List.length_ofFn X
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

end KineticTheory.Landau.Implosion

end
