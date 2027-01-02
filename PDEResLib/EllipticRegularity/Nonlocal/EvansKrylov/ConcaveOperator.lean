import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.JumpAverages
import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Semicontinuous

/-!
# The concave nonlocal operator

The operator `I v(x) = inf_i (∫ δ(v, x, y) k_i(y) dy + f_i(x))`, for kernels comparable to
`(2 − σ) |y|^{−d−σ}` and equi-Lipschitz functions `f_i`. It is elliptic, and it commutes with
translations up to the modulus of continuity of the functions `f_i`; so the comparison and existence
theorems for the Dirichlet problem apply to it.

## Main results

* `concaveNonlocal`: the operator.
* `isNonlocalElliptic_concaveNonlocal`, `hasTranslationModulus_concaveNonlocal`: its properties.
* `isNonlocalUpperSub_concaveNonlocal`, `isNonlocalLowerSuper_concaveNonlocal`: pointwise
  inequalities imply the inequalities in the viscosity sense.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), §1.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ lam Lam F : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {g v : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **The concave nonlocal operator** `I v(x) = inf_i (∫ δ(v, x, y) k_i(y) dy + f_i(x))`. -/
def concaveNonlocal (k f : ι → EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ i, ((∫ y, secondDiff v x y * k i y) + f i x)

/-- The value of the concave operator at the function zero. -/
theorem concaveNonlocal_zero (k f : ι → E → ℝ) (x : E) : concaveNonlocal k f 0 x = ⨅ i, f i x := by
  simp [concaveNonlocal, secondDiff]

/-- The concave operator does not change under the addition of constants. -/
theorem concaveNonlocal_add_const (k f : ι → E → ℝ) (v : E → ℝ) (c : ℝ) (x : E) :
    concaveNonlocal k f (fun y ↦ v y + c) x = concaveNonlocal k f v x := by
  simp only [concaveNonlocal, secondDiff_add_const]

/-- Second differences which are integrable against the model kernel are integrable against jump
kernels. -/
theorem IsJumpKernel.integrable_secondDiff_mul {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k)
    (hσ : σ ≤ 2) (hl : 0 ≤ lam) (hv : AEStronglyMeasurable v volume) {x : E}
    (hi : Integrable fun y ↦ secondDiff v x y * nlKernel d σ y) :
    Integrable fun y ↦ secondDiff v x y * k y :=
  integrable_mul_of_abs_le_kernel hi (aestronglyMeasurable_secondDiff hv x) hk.measurable
    (hk.abs_le hσ hl)

/-- The integral against a jump kernel is at most `Λ` times the size of the second differences. -/
theorem IsJumpKernel.abs_integral_secondDiff_mul_le {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k)
    (hσ : σ ≤ 2) (hl : 0 ≤ lam) {h : E → ℝ} (hi : Integrable fun y ↦ h y * nlKernel d σ y) :
    |∫ y, h y * k y| ≤ (2 - σ) * Lam * ∫ y, |h y| * nlKernel d σ y :=
  abs_integral_le_integral_abs.trans (integral_abs_mul_le_of_abs_le_kernel hi (hk.abs_le hσ hl))

/-- The difference of the integrals of the second differences of two functions against a jump
kernel. -/
theorem IsJumpKernel.abs_integral_secondDiff_sub_le {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k)
    (hσ : σ ≤ 2) (hl : 0 ≤ lam) {v w : E → ℝ} {x x' : E} (hv : AEStronglyMeasurable v volume)
    (hw : AEStronglyMeasurable w volume)
    (hvi : Integrable fun y ↦ secondDiff v x y * nlKernel d σ y)
    (hwi : Integrable fun y ↦ secondDiff w x' y * nlKernel d σ y) :
    |(∫ y, secondDiff v x y * k y) - ∫ y, secondDiff w x' y * k y| ≤
      (2 - σ) * Lam * ∫ y, |secondDiff v x y - secondDiff w x' y| * nlKernel d σ y := by
  rw [← integral_sub (hk.integrable_secondDiff_mul hσ hl hv hvi)
    (hk.integrable_secondDiff_mul hσ hl hw hwi)]
  simp only [← sub_mul]
  exact hk.abs_integral_secondDiff_mul_le hσ hl
    ((hvi.sub hwi).congr (.of_forall fun y ↦ (sub_mul _ _ _).symm))

/-- **Monotonicity at touching points**: if `v ≤ w` with equality at `x`, then the integral of the
second differences of `v` at `x` against a jump kernel is at most the one of `w`. -/
theorem IsJumpKernel.integral_secondDiff_mono {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k)
    (hσ : σ ≤ 2) (hl : 0 ≤ lam) {v w : E → ℝ} {x : E} (hv : AEStronglyMeasurable v volume)
    (hw : AEStronglyMeasurable w volume)
    (hvi : Integrable fun y ↦ secondDiff v x y * nlKernel d σ y)
    (hwi : Integrable fun y ↦ secondDiff w x y * nlKernel d σ y) (hvw : v ≤ w) (hx : v x = w x) :
    ∫ y, secondDiff v x y * k y ≤ ∫ y, secondDiff w x y * k y := by
  refine integral_mono (hk.integrable_secondDiff_mul hσ hl hv hvi)
    (hk.integrable_secondDiff_mul hσ hl hw hwi) fun y ↦
      mul_le_mul_of_nonneg_right ?_ (hk.nonneg hσ hl y)
  rw [secondDiff, secondDiff, hx]
  linarith [hvw (x + y), hvw (x - y)]

/-- The infimum in the definition of the concave operator is over a set which is bounded below. -/
theorem bddBelow_range_concaveNonlocal (hσ : σ ≤ 2) (hl : 0 ≤ lam)
    (hk : ∀ i, IsJumpKernel σ lam Lam (k i)) {x : E} (hb : BddBelow (range fun i ↦ f i x))
    (hi : Integrable fun y ↦ secondDiff v x y * nlKernel d σ y) :
    BddBelow (range fun i ↦ (∫ y, secondDiff v x y * k i y) + f i x) := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨_, forall_mem_range.2 fun i ↦ add_le_add
    (abs_le.1 ((hk i).abs_integral_secondDiff_mul_le hσ hl hi)).1 (hB (mem_range_self i))⟩

/-- **The concave operator is elliptic.** -/
theorem isNonlocalElliptic_concaveNonlocal [Nonempty ι] (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hk : ∀ i, IsJumpKernel σ lam Lam (k i))
    (hb : ∀ x ∈ Ω, BddBelow (range fun i ↦ f i x)) :
    IsNonlocalElliptic σ lam Lam Ω (concaveNonlocal k f) := by
  refine IsNonlocalElliptic.iInf (J := fun i v x ↦ linearNonlocal (fun _ ↦ k i) v x + f i x) hσ0
    (fun i ↦ (isNonlocalElliptic_linearNonlocal hd hσ0 hσ hl hlL (fun _ _ ↦ (hk i).measurable)
      (fun _ _ ↦ (hk i).lower) (fun _ _ ↦ (hk i).upper)).add_fun (f i)) fun x hx ↦ ?_
  simpa [linearNonlocal, secondDiff] using hb x hx

/-- Infima of two families which differ by at most `c` differ by at most `c`; the families need not
be bounded below. -/
theorem abs_iInf_sub_iInf_le [Nonempty ι] {a b : ι → ℝ} {c : ℝ} (h : ∀ i, |a i - b i| ≤ c) :
    |(⨅ i, a i) - ⨅ i, b i| ≤ c := by
  have key {a b : ι → ℝ} (h : ∀ i, |a i - b i| ≤ c) (ha : BddBelow (range a)) :
      BddBelow (range b) ∧ (⨅ i, a i) - c ≤ ⨅ i, b i := by
    have h1 (i : ι) : (⨅ i, a i) - c ≤ b i := by linarith [ciInf_le ha i, (abs_le.1 (h i)).2]
    exact ⟨⟨_, forall_mem_range.2 h1⟩, le_ciInf h1⟩
  have h' (i : ι) : |b i - a i| ≤ c := (abs_sub_comm _ _).trans_le (h i)
  by_cases ha : BddBelow (range a)
  · obtain ⟨hb, h1⟩ := key h ha
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith [(key h' hb).2]⟩
  · rw [Real.iInf_of_not_bddBelow ha, Real.iInf_of_not_bddBelow fun hb ↦ ha (key h' hb).1, sub_zero,
      abs_zero]
    exact (abs_nonneg _).trans (h (Classical.arbitrary ι))

/-- Lipschitz continuous functions `f_i` with a common constant in the unit ball: the infimum at a
point is controlled by the infimum at the origin. -/
theorem bddBelow_and_abs_iInf_le_of_lipschitz [Nonempty ι] {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖)
    (hb : BddBelow (range fun i ↦ f i 0)) {x : E} (hx : x ∈ ball (0 : E) 1) :
    BddBelow (range fun i ↦ f i x) ∧ |⨅ i, f i x| ≤ |⨅ i, f i 0| + F := by
  have h0 (i : ι) : |f i x - f i 0| ≤ F := by
    refine (hf i x hx 0 (mem_ball_self one_pos)).trans (mul_le_of_le_one_right hF ?_)
    simpa using (mem_ball_zero_iff.1 hx).le
  obtain ⟨b, hb⟩ := hb
  refine ⟨⟨b - F, forall_mem_range.2 fun i ↦ ?_⟩, ?_⟩
  · linarith [(abs_le.1 (h0 i)).1, hb (mem_range_self i)]
  · linarith [abs_iInf_sub_iInf_le h0, abs_sub_abs_le_abs_sub (⨅ i, f i x) (⨅ i, f i 0)]

/-- **The concave operator almost commutes with translations**, if the functions `f_i` are Lipschitz
continuous with the same constant. -/
theorem hasTranslationModulus_concaveNonlocal [Nonempty ι]
    (hf : ∀ i, ∀ x ∈ Ω, ∀ x' ∈ Ω, |f i x - f i x'| ≤ F * ‖x - x'‖) :
    HasTranslationModulus σ (concaveNonlocal k f) Ω fun t ↦ F * t := by
  refine ⟨by simpa using (continuous_const_mul F).tendsto 0, fun x hx a hxa v _ ↦
    abs_iInf_sub_iInf_le fun i ↦ ?_⟩
  simpa [secondDiff_comp_add, add_sub_add_left_eq_sub] using hf i x hx (x + a) hxa

open Classical in
/-- **Pointwise subsolutions are viscosity subsolutions** of `I v ≥ g`. -/
theorem isNonlocalUpperSub_concaveNonlocal [Nonempty ι] (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hk : ∀ i, IsJumpKernel σ lam Lam (k i)) (hvw : IntegrableWeighted σ v)
    (hvc : ContinuousOn v Ω)
    (hi : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff v x y * nlKernel d σ y)
    (h : ∀ x ∈ Ω, ∀ i, g x ≤ (∫ y, secondDiff v x y * k i y) + f i x) :
    IsNonlocalUpperSub σ (concaveNonlocal k f) g Ω v := by
  refine ⟨hvw, hvc.upperSemicontinuousOn, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦
    le_ciInf fun i ↦ (h x hx i).trans (add_le_add_left ?_ _)⟩
  have hT := isNonlocalAdmissible_piecewise hσ0 hvw hN hxN hφ hM
  exact (hk i).integral_secondDiff_mono hσ.le hl hvw.aestronglyMeasurable
    hT.weighted.aestronglyMeasurable (hi x hx) (hT.integrable hd hσ0 hσ)
    (le_piecewise hle fun _ _ ↦ le_rfl) (by rw [piecewise_eq_of_mem _ _ _ hxN, hφx])

open Classical in
/-- **Pointwise supersolutions are viscosity supersolutions** of `I v ≤ g`. -/
theorem isNonlocalLowerSuper_concaveNonlocal (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hk : ∀ i, IsJumpKernel σ lam Lam (k i)) (hb : ∀ x ∈ Ω, BddBelow (range fun i ↦ f i x))
    (hvw : IntegrableWeighted σ v) (hvc : ContinuousOn v Ω)
    (hi : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff v x y * nlKernel d σ y)
    (h : ∀ x ∈ Ω, ∀ ε : ℝ, 0 < ε → ∃ i, (∫ y, secondDiff v x y * k i y) + f i x ≤ g x + ε) :
    IsNonlocalLowerSuper σ (concaveNonlocal k f) g Ω v := by
  refine ⟨hvw, hvc.lowerSemicontinuousOn, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦
    le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨i, hiε⟩ := h x hx ε hε
  have hT := isNonlocalAdmissible_piecewise hσ0 hvw hN hxN hφ hM
  have hTi := hT.integrable hd hσ0 hσ
  refine (ciInf_le (bddBelow_range_concaveNonlocal hσ.le hl hk (hb x hx) hTi) i).trans
    (le_trans (add_le_add_left ?_ _) hiε)
  exact (hk i).integral_secondDiff_mono hσ.le hl hT.weighted.aestronglyMeasurable
    hvw.aestronglyMeasurable hTi (hi x hx) (piecewise_le hle fun _ _ ↦ le_rfl)
    (by rw [piecewise_eq_of_mem _ _ _ hxN, hφx])

end EllipticRegularity
