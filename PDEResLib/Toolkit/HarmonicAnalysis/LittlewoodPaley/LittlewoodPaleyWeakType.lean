import PDEResLib.Toolkit.HarmonicAnalysis.Interpolation.MarcinkiewiczWeak11Strong22
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleyKernelEstimates
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareSublinear
import PDEResLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundDecomposition

/-!
# Weak type `(1,1)` of the smooth Littlewood–Paley square function

Let `ψ ∈ 𝓢(ℝⁿ, ℂ)`, `n ≥ 1`, generate a smooth Littlewood–Paley decomposition
(`LittlewoodPaleySquare.IsSmoothDecomposition ψ`) and `Sf = (∑_k |ψ_k ⋆ f|²)^{1/2}` the square
function. We prove the **weak type `(1,1)` estimate**

  `|{Sf > λ}| ≤ (C/λ) ‖f‖₁`   for all integrable `f` and `λ > 0`

(`IsSmoothDecomposition.weakType11`), by the Calderón–Zygmund method. The part of the argument
that does not depend on the operator is `volume_lt_le_of_goodPart_of_badPart`:

* `f = g + b` at height `λ` (`CalderonZygmund.goodPart`, `badPart`), `‖g‖_∞ ≤ 2^n λ`, `‖g‖₁ ≤ ‖f‖₁`,
  `b = ∑_Q b_Q` with `b_Q = 𝟙_Q (f − ⨍_Q f)` on the Calderón–Zygmund cubes `Q`, `∑_Q |Q| ≤ ‖f‖₁/λ`;
* `S f ≤ S g + S b` (`squareFunction_le_add`), so `{Sf > λ} ⊆ {Sg > λ/2} ∪ Ω* ∪ ({Sb > λ/2} ∖ Ω*)`,
  where `Ω* = ⋃_Q Q*` with `Q* = closedBall c_Q (2 n 2^j)` the enlarged cubes,
  `|Ω*| ≤ (2n)^n |B(0,1)| ‖f‖₁/λ` (`volume_enlargedSet_le`);
* good part: Chebyshev and the `L²` bound, `|{Sg > λ/2}| ≤ 4A ‖g‖₂²/λ² ≤ 4A 2^n ‖f‖₁/λ`;
* bad part: by the mean-zero property `P_k b_Q (x) = ∫_Q (ψ_k(x − y) − ψ_k(x − c_Q)) b_Q(y) dy`
  (`proj_badPart_eq`), so by the Hörmander condition (`exists_hormander_bound`)
  `∫_{(Q*)ᶜ} ∑_k |P_k b_Q| ≤ C_H ‖b_Q‖₁` (`lintegral_compl_enlargedCube_le`); since
  `S b ≤ ∑_k |P_k b| ≤ ∑_Q ∑_k |P_k b_Q|`, `∫_{(Ω*)ᶜ} Sb ≤ C_H ∑_Q ‖b_Q‖₁ ≤ 2 C_H ‖f‖₁`
  (`lintegral_compl_enlargedSet_squareFunction_le`), and Chebyshev gives
  `|{Sb > λ/2} ∖ Ω*| ≤ 4C_H ‖f‖₁/λ`.
-/

open MeasureTheory SchwartzMap Metric Set CalderonZygmund
open scoped ENNReal

noncomputable section

namespace LittlewoodPaleySquare

variable {n : ℕ}

/-! ### The pieces of a bad part: the mean-zero representation -/

/-- **Mean-zero representation**: `P_k b_Q (x) = ∫_Q (ψ_k(x − y) − ψ_k(x − c_Q)) b_Q(y) dy`. -/
theorem proj_badPart_eq (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (k : ℤ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ) (Q : DyadicCube n)
    (x : EuclideanSpace ℝ (Fin n)) :
    proj ψ k (badPart f l Q) x =
      ∫ y in Q.set, (dilatedKernel ψ k (x - y) - dilatedKernel ψ k (x - Q.corner)) *
        badPart f l Q y := by
  have hb : Integrable (badPart f l Q) := integrable_badPart hf Q
  have h1 : Integrable (fun y ↦ dilatedKernel ψ k (x - y) * badPart f l Q y) :=
    integrable_proj_integrand ψ k hb x
  have h2 : Integrable (fun y ↦ dilatedKernel ψ k (x - Q.corner) * badPart f l Q y) :=
    hb.const_mul _
  have h3 : ∫ y in Q.set, dilatedKernel ψ k (x - Q.corner) * badPart f l Q y = 0 := by
    rw [integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ badPart_of_notMem hy,
      integral_badPart, mul_zero]
  simp_rw [sub_mul]
  rw [integral_sub h1.integrableOn h2.integrableOn, h3, sub_zero, proj,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [badPart_of_notMem hy, mul_zero]]

/-- `∑_k |P_k b_Q (x)| ≤ ∫_Q (∑_k |ψ_k(x − y) − ψ_k(x − c_Q)|) |b_Q(y)| dy`. -/
theorem tsum_enorm_proj_badPart_le (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ) (Q : DyadicCube n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑' k : ℤ, ‖proj ψ k (badPart f l Q) x‖ₑ ≤
      ∫⁻ y in Q.set,
        (∑' k : ℤ, ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k (x - Q.corner)‖ₑ) *
          ‖badPart f l Q y‖ₑ := by
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun k ↦ ?_]
  · refine tsum_le_tsum fun k ↦ ?_
    rw [proj_badPart_eq ψ k hf l Q x]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp_rw [eNorm_mul])
  · have hc : Continuous fun y ↦ dilatedKernel ψ k (x - y) - dilatedKernel ψ k (x - Q.corner) :=
      ((dilatedKernel ψ k).continuous.comp (continuous_const.sub continuous_id)).sub
        continuous_const
    exact hc.measurable.eNorm.aemeasurable.mul
      (integrable_badPart hf Q).aestronglyMeasurable.eNorm.restrict

/-! ### Enlarged cubes -/

/-- The enlarged cube `Q* = closedBall c_Q (2 n 2^j)` (every point of `Q` is within `n 2^j` of the
corner `c_Q`). -/
def enlargedCube (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBall Q.corner (2 * (n * 2 ^ Q.j))

/-- The complement of the enlarged cube. -/
theorem compl_enlargedCube (Q : DyadicCube n) :
    (enlargedCube Q)ᶜ = {x | 2 * (n * 2 ^ Q.j) < ‖x - Q.corner‖} := by
  ext x
  simp [enlargedCube, mem_closedBall, dist_eq_norm, not_le]

/-- The enlarged cubes are measurable. -/
theorem measurableSet_enlargedCube (Q : DyadicCube n) : MeasurableSet (enlargedCube Q) :=
  isClosed_closedBall.measurableSet

/-- `|Q*| = (2n)^n |B(0,1)| |Q|`. -/
theorem volume_enlargedCube (Q : DyadicCube n) :
    volume (enlargedCube Q) =
      ENNReal.ofReal ((2 * n : ℝ) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        volume Q.set := by
  have hj := DyadicCube.two_zpow_pos Q.j
  rw [enlargedCube, Measure.addHaar_closedBall volume _ (by positivity), finrank_euclideanSpace_fin,
    DyadicCube.volume_set, ← ENNReal.ofReal_pow hj.le, mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  congr 3
  ring

/-- `∫_Q ‖b_Q‖ = ∫ ‖b_Q‖`. -/
theorem setLIntegral_enorm_badPart {f : EuclideanSpace ℝ (Fin n) → ℂ} (l : ℝ) (Q : DyadicCube n) :
    ∫⁻ y in Q.set, ‖badPart f l Q y‖ₑ = ∫⁻ y, ‖badPart f l Q y‖ₑ :=
  setLIntegral_eq_of_support_subset fun y hy ↦ by_contra fun h ↦ hy (by
    simp [badPart_of_notMem h])

/-- **The bad part against a kernel**: if `F ≥ 0` is measurable and `∫_{(Q*)ᶜ} F(x, y) dx ≤ C < ∞`
for all `y ∈ Q`, then `∫_{(Q*)ᶜ} ∫_Q F(x, y) ‖b_Q(y)‖ dy dx ≤ C ‖b_Q‖₁`. -/
theorem lintegral_compl_enlargedCube_mul_badPart_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ) (Q : DyadicCube n)
    (h : ∀ y ∈ Q.set, ∫⁻ x in (enlargedCube Q)ᶜ, F x y ≤ C) :
    ∫⁻ x in (enlargedCube Q)ᶜ, ∫⁻ y in Q.set, F x y * ‖badPart f l Q y‖ₑ ≤
      C * ∫⁻ x, ‖badPart f l Q x‖ₑ := by
  have hprod : AEMeasurable (Function.uncurry fun x y ↦ F x y * ‖badPart f l Q y‖ₑ)
      ((volume.restrict (enlargedCube Q)ᶜ).prod (volume.restrict Q.set)) :=
    hF.aemeasurable.mul (integrable_badPart hf Q).aestronglyMeasurable.eNorm.restrict.comp_snd
  rw [lintegral_lintegral_swap hprod, ← setLIntegral_enorm_badPart, ← lintegral_const_mul' _ _ hC]
  refine setLIntegral_mono' Q.measurableSet_set fun y hy ↦ ?_
  rw [lintegral_mul_const' _ _ eNorm_ne_top]
  gcongr
  exact h y hy

/-- **The bad part away from its cube**: `∫_{(Q*)ᶜ} ∑_k |P_k b_Q| ≤ C_H ‖b_Q‖₁`, with the Hörmander
constant `C_H` of `ψ` (independent of `f`, `λ`, `Q`). -/
theorem lintegral_compl_enlargedCube_le (hn : 0 < n) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ), Integrable f →
      ∀ (l : ℝ) (Q : DyadicCube n),
        ∫⁻ x in (enlargedCube Q)ᶜ, ∑' k : ℤ, ‖proj ψ k (badPart f l Q) x‖ₑ ≤
          C * ∫⁻ x, ‖badPart f l Q x‖ₑ := by
  obtain ⟨C, hC, hH⟩ := exists_hormander_bound ψ
  refine ⟨C, hC, fun f hf l Q ↦ (lintegral_mono fun x ↦ tsum_enorm_proj_badPart_le ψ hf l Q x).trans
    (lintegral_compl_enlargedCube_mul_badPart_le (F := fun x y ↦ ∑' k : ℤ,
      ‖dilatedKernel ψ k (x - y) - dilatedKernel ψ k (x - Q.corner)‖ₑ) (by fun_prop) hC hf l Q
      fun y hy ↦ ?_)⟩
  rw [compl_enlargedCube]
  exact hH Q.corner y _ (by positivity) (DyadicCube.norm_sub_le_of_mem hy Q.corner_mem_set)

/-- `P_k (f − g) = ∑_Q P_k b_Q` pointwise. -/
theorem proj_sub_goodPart_eq_tsum (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (k : ℤ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    proj ψ k (f - goodPart f l) x =
      ∑' Q : czCubes f l, proj ψ k (badPart f l (Q : DyadicCube n)) x := by
  have hb : Integrable (f - goodPart f l) := integrable_sub_goodPart hf
  have hint := integrable_proj_integrand ψ k hb x
  rw [proj, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := czSet f l)
      (fun y hy ↦ by rw [sub_goodPart_eq_zero_of_notMem hy, mul_zero]),
    ← iUnion_czCubes_subtype,
    integral_iUnion (fun Q ↦ Q.val.measurableSet_set) pairwise_disjoint_czCubes_subtype
      hint.integrableOn]
  refine tsum_congr fun Q ↦ ?_
  rw [← integral_indicator Q.val.measurableSet_set, proj]
  congr 1
  funext y
  rw [Set.indicator_mul_right, indicator_sub_goodPart Q.property]

/-- The union `Ω* = ⋃_Q Q*` of the enlarged Calderón–Zygmund cubes. -/
def enlargedSet (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ Q ∈ czCubes f l, enlargedCube Q

/-- The union of the enlarged cubes is measurable. -/
theorem measurableSet_enlargedSet {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ} :
    MeasurableSet (enlargedSet f l) :=
  MeasurableSet.biUnion countable_czCubes fun Q _ ↦ measurableSet_enlargedCube Q

/-- A point outside the enlarged set is outside each enlarged cube. -/
theorem compl_enlargedSet_subset {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ} {Q : DyadicCube n}
    (hQ : Q ∈ czCubes f l) : (enlargedSet f l)ᶜ ⊆ (enlargedCube Q)ᶜ :=
  Set.compl_subset_compl.mpr
    (Set.subset_biUnion_of_mem (u := fun Q : DyadicCube n ↦ enlargedCube Q) hQ)

/-- `|Ω*| ≤ (2n)^n |B(0,1)| ‖f‖₁ / λ`. -/
theorem volume_enlargedSet_le {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ} (hl : 0 < l) :
    volume (enlargedSet f l) ≤
      ENNReal.ofReal ((2 * n : ℝ) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ((∫⁻ x, ‖f x‖ₑ) / ENNReal.ofReal l) := by
  refine (measure_biUnion_le volume countable_czCubes fun Q : DyadicCube n ↦
    enlargedCube Q).trans ?_
  simp_rw [volume_enlargedCube]
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact tsum_volume_czCubes_le hl

/-! ### The bad part outside `Ω*` -/

/-- `∫_{(Ω*)ᶜ} S(f − g) ≤ 2 C_H ‖f‖₁`. -/
theorem lintegral_compl_enlargedSet_squareFunction_le (hn : 0 < n)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ), Integrable f → ∀ l : ℝ,
      ∫⁻ x in (enlargedSet f l)ᶜ, squareFunction ψ (f - goodPart f l) x ≤ C * ∫⁻ x, ‖f x‖ₑ := by
  obtain ⟨C, hC, hbad⟩ := lintegral_compl_enlargedCube_le hn ψ
  refine ⟨2 * C, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC, fun f hf l ↦ ?_⟩
  have hmeas : ∀ Q : czCubes f l, AEMeasurable
      (fun x ↦ ∑' k : ℤ, ‖proj ψ k (badPart f l (Q : DyadicCube n)) x‖ₑ)
      (volume.restrict (enlargedSet f l)ᶜ) := fun Q ↦
    (Measurable.tsum fun k ↦
      (continuous_proj_of_integrable ψ k (integrable_badPart hf _)).measurable.eNorm).aemeasurable
  refine (lintegral_mono fun x ↦ ?_).trans ((lintegral_tsum hmeas).trans_le ?_)
  · refine (squareFunction_le_tsum_enorm ψ _ x).trans
      ((tsum_le_tsum fun k ↦ ?_).trans_eq tsum_comm)
    rw [proj_sub_goodPart_eq_tsum ψ k hf l x]
    exact eNorm_tsum_le_tsum_eNorm
  · refine (tsum_le_tsum fun Q : czCubes f l ↦
      (lintegral_mono_set (compl_enlargedSet_subset Q.property)).trans (hbad f hf l Q)).trans ?_
    rw [ENNReal.tsum_mul_left, mul_comm 2 C, mul_assoc]
    gcongr
    exact tsum_lintegral_enorm_badPart_le

/-! ### Assembly -/

/-- The Chebyshev bound on the restricted measure:
`|{Sb > λ/2} ∖ Ω*| ≤ (∫_{(Ω*)ᶜ} Sb) / (λ/2)`. -/
theorem volume_inter_compl_le {s : Set (EuclideanSpace ℝ (Fin n))}
    {S : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hS : Measurable S) {l : ℝ} (hl : 0 < l) :
    volume ({x | ENNReal.ofReal (l / 2) < S x} ∩ sᶜ) ≤
      (∫⁻ x in sᶜ, S x) / ENNReal.ofReal (l / 2) := by
  rw [← Measure.restrict_apply (measurableSet_lt measurable_const hS)]
  exact (measure_mono fun _ hx ↦ (Set.mem_ofPred.1 hx).le).trans
    (meas_ge_le_lintegral_div hS.aemeasurable
      (ENNReal.ofReal_pos.mpr (half_pos hl)).ne' ENNReal.ofReal_ne_top)

/-- **The Calderón–Zygmund argument for weak type `(1,1)`**. Let `f` be integrable, `λ > 0`, and let
`f = g + b` be the Calderón–Zygmund decomposition at height `λ` (`g = goodPart f λ`), with the
enlarged set `Ω*`. Let `S f ≤ S g + S b` pointwise, where `S g` satisfies the weak `L²` bound
`|{S g > λ/2}| ≤ A ‖g‖₂² / (λ/2)²` and `∫_{(Ω*)ᶜ} S b ≤ C_H ‖f‖₁`. Then
`|{S f > λ}| ≤ (4A 2^n + (2n)^n |B(0,1)| + 2 C_H) ‖f‖₁ / λ`. The functions `S f`, `S g`, `S b` are
arbitrary, so this applies to every sublinear operator. -/
theorem volume_lt_le_of_goodPart_of_badPart (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) {l : ℝ} (hl : 0 < l) {Sf Sg Sb : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hS : ∀ x, Sf x ≤ Sg x + Sb x) (hSb : Measurable Sb) {A : ℝ} (hA : 0 ≤ A) {CH : ℝ≥0∞}
    (hCH : CH ≠ ∞)
    (hgood : volume {x | ENNReal.ofReal (l / 2) < Sg x} ≤
      ENNReal.ofReal A * (∫⁻ x, ‖goodPart f l x‖ₑ ^ 2) / ENNReal.ofReal (l / 2) ^ 2)
    (hbad : ∫⁻ x in (enlargedSet f l)ᶜ, Sb x ≤ CH * ∫⁻ x, ‖f x‖ₑ) :
    volume {x | ENNReal.ofReal l < Sf x} ≤
      ENNReal.ofReal ((4 * A * 2 ^ n + (2 * n : ℝ) ^ n *
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal + 2 * CH.toReal) / l) *
          ∫⁻ x, ‖f x‖ₑ := by
  set B : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hB
  have hBt : B ≠ ∞ := measure_ball_lt_top.ne
  set c₁ : ℝ := 4 * A * 2 ^ n with hc₁
  set c₂ : ℝ := (2 * n : ℝ) ^ n * B.toReal with hc₂
  set c₃ : ℝ := 2 * CH.toReal with hc₃
  set I : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ with hI
  have hl2 : 0 < l / 2 := by positivity
  -- the splitting
  have hsplit : {x | ENNReal.ofReal l < Sf x} ⊆
      {x | ENNReal.ofReal (l / 2) < Sg x} ∪
        (enlargedSet f l ∪ ({x | ENNReal.ofReal (l / 2) < Sb x} ∩
          (enlargedSet f l)ᶜ)) := fun x hx ↦
    (MarcinkiewiczWeak11.lt_half_or_lt_half hl (hS x) hx).imp_right fun h2 ↦
      (em (x ∈ enlargedSet f l)).imp_right fun hΩ ↦ ⟨h2, hΩ⟩
  -- the three pieces
  have hgood₁ : volume {x | ENNReal.ofReal (l / 2) < Sg x} ≤
      ENNReal.ofReal (c₁ / l) * I := by
    have e : c₁ / l = A * (2 ^ n * l) / (l / 2) ^ 2 := by
      rw [hc₁]
      field_simp
      ring
    have h2 := lintegral_enorm_goodPart_sq_le hn hf hl
    refine (hgood.trans (by gcongr)).trans_eq (b := ENNReal.ofReal A *
      (2 ^ n * ENNReal.ofReal l * I) / ENNReal.ofReal (l / 2) ^ 2) ?_
    rw [e, ENNReal.ofReal_div_of_pos (x := A * (2 ^ n * l)) (by positivity), ENNReal.ofReal_mul hA,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hl2.le]
    simp only [div_eq_mul_inv]
    ring
  have hΩ : volume (enlargedSet f l) ≤ ENNReal.ofReal (c₂ / l) * I := by
    refine (volume_enlargedSet_le hl).trans (le_of_eq ?_)
    rw [← hB, hc₂, ENNReal.ofReal_div_of_pos hl, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hBt, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hbadpart : volume ({x | ENNReal.ofReal (l / 2) < Sb x} ∩
      (enlargedSet f l)ᶜ) ≤ ENNReal.ofReal (c₃ / l) * I := by
    refine (volume_inter_compl_le hSb hl).trans ((ENNReal.div_le_div_right hbad _).trans_eq ?_)
    have e : c₃ / l = CH.toReal / (l / 2) := by rw [hc₃]; field_simp
    rw [e, ENNReal.ofReal_div_of_pos hl2, ENNReal.ofReal_toReal hCH, ENNReal.mul_div_right_comm]
  -- sum
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ((add_le_add hgood₁
    ((measure_union_le _ _).trans (add_le_add hΩ hbadpart))).trans_eq ?_))
  rw [add_div, add_div, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), add_mul, add_mul, add_assoc]

/-- **Weak type `(1,1)` for the Littlewood–Paley square function**: for `n ≥ 1` and a smooth
Littlewood–Paley decomposition `ψ` on `ℝⁿ`, there is `C > 0` with
`|{Sf > λ}| ≤ (C/λ) ‖f‖₁` for all integrable `f` and all `λ > 0`. -/
theorem IsSmoothDecomposition.weakType11 (hn : 0 < n) {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : IsSmoothDecomposition ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f → ∀ l : ℝ, 0 < l →
      volume {x | ENNReal.ofReal l < squareFunction ψ f x} ≤
        ENNReal.ofReal (C / l) * eLpNorm f 1 volume := by
  obtain ⟨A, hA0, hA⟩ := h.volume_lt_squareFunction_le
  obtain ⟨CH, hCH, hbad⟩ := lintegral_compl_enlargedSet_squareFunction_le hn ψ
  refine ⟨4 * A * 2 ^ n + (2 * n : ℝ) ^ n *
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal + 2 * CH.toReal + 1, by positivity,
    fun f hf l hl ↦ ?_⟩
  have hgi : Integrable (goodPart f l) := integrable_goodPart hf
  have hbi : Integrable (f - goodPart f l) := integrable_sub_goodPart hf
  rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop)]
  refine (volume_lt_le_of_goodPart_of_badPart hn hf hl
    (squareFunction_le_add ψ (fun x ↦ (add_sub_cancel (goodPart f l x) (f x)).symm) hgi hbi)
    (measurable_squareFunction ψ hbi) hA0 hCH (hA _ hgi (l / 2) (by positivity))
    (hbad f hf l)).trans ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (by linarith) hl.le)) _

end LittlewoodPaleySquare

end
