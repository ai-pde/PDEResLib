import PDEResLib.EllipticRegularity.Elliptic.Boundary.ReflectedEquation
import PDEResLib.EllipticRegularity.Elliptic.Schauder.FirstOrder

/-!
# Affine approximation up to a flat boundary

A weak solution in `B_R(z) ∩ H`, `z ∈ H`, with zero boundary values on `B_R(z) ∩ ∂H` is
approximated at `z` by affine functions with the error `r^{1+α}` in the square mean over
`B_r(z) ∩ H`, for symmetric `A(z)`. The constants do not depend on the distance of `z` to `∂H`. The
proof extends the solution by the conormal reflection for `A(z)` and applies the approximation
theorem for interior points, which uses the Hölder condition only at `z`.

## Main results

* `exists_affine_approx_halfSpace`: the approximation by affine functions at one point.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **The conormal direction** of an elliptic matrix. -/
theorem exists_conormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {A₀ : E →L[ℝ] E} {lam Lam : ℝ}
    (hlam : 0 < lam) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) (hup : ‖A₀‖ ≤ Lam)
    (hsym : ∀ x y, inner ℝ (A₀ x) y = inner ℝ x (A₀ y)) :
    ∃ v : E, ℓ v = 1 ∧ reflectCoeff ℓ v A₀ = A₀ ∧ reflectionBound ℓ v ≤ 1 + 2 * (Lam / lam) := by
  set n := (InnerProductSpace.toDual ℝ E).symm ℓ with hn
  have h1 : ∀ x, ℓ x = inner ℝ n x := fun x ↦ (InnerProductSpace.toDual_symm_apply).symm
  have hnn : ‖n‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ _
  have hℓ0 : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  set t := inner ℝ (A₀ n) n with ht
  have ht1 : lam * ‖ℓ‖ ^ 2 ≤ t := hnn ▸ hlow n
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hv : ℓ (t⁻¹ • A₀ n) = 1 := by
    rw [map_smul, h1, real_inner_comm, ← ht, smul_eq_mul, inv_mul_cancel₀ ht0.ne']
  refine ⟨t⁻¹ • A₀ n, hv, conormal_reflection_coeff hsym h1 hv (t := t) ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
  · have hLam : 0 ≤ Lam := (norm_nonneg _).trans hup
    have h2 : ‖ℓ‖ * ‖t⁻¹ • A₀ n‖ ≤ Lam / lam := by
      calc ‖ℓ‖ * ‖t⁻¹ • A₀ n‖ ≤ ‖ℓ‖ * ((lam * ‖ℓ‖ ^ 2)⁻¹ * (Lam * ‖ℓ‖)) := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le]
            gcongr
            exact hnn ▸ A₀.le_of_opNorm_le hup n
        _ = _ := by field_simp
    unfold reflectionBound
    linarith

/-- If `f = g` on a measurable set `S`, then the norm of `f` over `S` is at most the norm of `g`. -/
theorem eLpNorm_restrict_le_of_eqOn {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {ν : Measure X} {S : Set X} (hS : MeasurableSet S) {f g : X → G} {p : ℝ≥0∞} (h : EqOn f g S) :
    eLpNorm f p (ν.restrict S) ≤ eLpNorm g p ν :=
  (eLpNorm_congr_ae (ae_restrict_of_forall_mem hS h)).trans_le
    (eLpNorm_mono_measure g Measure.restrict_le_self)

/-- Points of a ball around a point `z` of the half-space are reflected into a larger ball. -/
theorem hyperplaneReflection_mem_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) {c L R : ℝ} (hL0 : 0 < L) (hL : reflectionBound ℓ v ≤ L)
    {z x : E} (hz : c ≤ ℓ z) (hx : x ∈ ball z (R / L)) (hxc : ℓ x ≤ c) :
    hyperplaneReflection ℓ hv c x ∈ ball z R := by
  have h1 : L * dist x z < L * (R / L) := by gcongr; exact hx
  rw [mul_div_cancel₀ _ hL0.ne'] at h1
  exact ((dist_hyperplaneReflection_le hv c hz hxc).trans (by gcongr)).trans_lt h1

/-- **The average of the odd extension** over a ball around a point of the half-space. -/
theorem eLpNorm_reflectGlue_avgMeasure_le {z : 𝔼 d} {ℓ : (𝔼 d) →L[ℝ] ℝ} {v : 𝔼 d} (hv : ℓ v = 1)
    {c r R X : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hB : ∀ x ∈ ball z r, ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ ball z R) {u : (𝔼 d) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (ball z R ∩ halfSpace ℓ c)))
    (hX : eLpNorm u 2 (((euclidean d).avgMeasure z R).restrict (halfSpace ℓ c)) ≤
      ENNReal.ofReal X) (hX0 : 0 ≤ X) :
    eLpNorm (reflectGlue ℓ hv c u fun x ↦ -u x) 2 ((euclidean d).avgMeasure z r) ≤
      ENNReal.ofReal (2 * (R / r) ^ (d : ℕ) * X) := by
  have hR : 0 < R := hr.trans_le hrR
  have h1 := eLpNorm_reflectGlue_le (B := ⟨ball z R, isOpen_ball⟩)
    (B' := ⟨ball z r, isOpen_ball⟩) hv hB (ball_subset_ball hrR)
    one_le_two (volume (ball z r))⁻¹ (g₁ := u) hu.neg
  have h2 : (volume (ball z r))⁻¹ • volume.restrict (ball z R ∩ halfSpace ℓ c) =
      ENNReal.ofReal ((R / r) ^ (d : ℕ)) •
        ((euclidean d).avgMeasure z R).restrict (halfSpace ℓ c) := by
    have h4 := CylinderGeometry.inv_measure_cyl (G := euclidean d) z hr hR
    rw [show (euclidean d).dim = ((d : ℕ) : ℝ) from rfl, Real.rpow_natCast] at h4
    rw [CylinderGeometry.avgMeasure, Measure.restrict_smul,
      Measure.restrict_restrict (halfSpace ℓ c).isOpen.measurableSet, inter_comm, smul_smul, ← h4]
    rfl
  have h3 : eLpNorm u 2 ((volume (ball z r))⁻¹ • volume.restrict (ball z R ∩ halfSpace ℓ c)) ≤
      ENNReal.ofReal ((R / r) ^ (d : ℕ) * X) := by
    rw [h2, ENNReal.ofReal_mul (by positivity)]
    exact (CylinderGeometry.eLpNorm_smul_measure_le_mul one_le_two
      (ENNReal.one_le_ofReal.2 (one_le_pow₀ ((one_le_div hr).2 hrR))) u _).trans (by gcongr)
  rw [eLpNorm_neg] at h1
  refine (h1.trans (add_le_add h3 h3)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **The Hölder condition for glued functions.** If `g` satisfies the Hölder condition at the point
`z` of the half-space, and `Φ` maps `g(z)` to itself with `‖Φ y − g(z)‖ ≤ M ‖y − g(z)‖`, then the
gluing of `g` and `Φ ∘ g` satisfies the Hölder condition at `z`. -/
theorem ae_norm_reflectGlue_sub_le {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
    {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) {c α K L M : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hK : 0 ≤ K) (hL : reflectionBound ℓ v ≤ L) (hM : 1 ≤ M) {B B' : Opens E}
    (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B) (hBB : B' ≤ B) {z : E}
    (hz : c < ℓ z) {g : E → G} {Φ : G → G} (hΦ : ∀ y, ‖Φ y - g z‖ ≤ M * ‖y - g z‖)
    (hg : ∀ x ∈ (B ⊓ halfSpace ℓ c : Opens E), ‖g x - g z‖ ≤ K * dist x z ^ α) :
    ∀ᵐ x ∂volume.restrict (B' : Set E), ‖reflectGlue ℓ hv c g (fun x ↦ Φ (g x)) x -
      reflectGlue ℓ hv c g (fun x ↦ Φ (g x)) z‖ ≤ M * L * K * dist x z ^ α := by
  have hL1 : 1 ≤ L := (one_le_reflectionBound ℓ v).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hLα : L ^ α ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 hα1.le
  filter_upwards [ae_restrict_mem B'.isOpen.measurableSet,
    ae_restrict_of_ae (ae_apply_ne (c := c) hv)] with x hxB hxc
  rw [reflectGlue_of_lt hv hz]
  rcases lt_or_gt_of_ne hxc with h | h
  · rw [reflectGlue_of_le hv h.le]
    have h1 : dist (hyperplaneReflection ℓ hv c x) z ^ α ≤ L * dist x z ^ α := by
      calc dist (hyperplaneReflection ℓ hv c x) z ^ α ≤ (L * dist x z) ^ α := by
            gcongr
            exact (dist_hyperplaneReflection_le hv c hz.le h.le).trans (by gcongr)
        _ = L ^ α * dist x z ^ α := Real.mul_rpow hL0.le dist_nonneg
        _ ≤ _ := by gcongr
    have h2 : hyperplaneReflection ℓ hv c x ∈ (B ⊓ halfSpace ℓ c : Opens E) := ⟨hB x hxB h.le, by
      change c < ℓ (hyperplaneReflection ℓ hv c x)
      rw [apply_hyperplaneReflection]
      linarith⟩
    calc _ ≤ M * (K * (L * dist x z ^ α)) := (hΦ _).trans (by
          gcongr
          exact (hg _ h2).trans (by gcongr))
      _ = _ := by ring
  · rw [reflectGlue_of_lt hv h]
    refine (hg x ⟨hBB hxB, h⟩).trans ?_
    gcongr
    exact le_mul_of_one_le_left hK (one_le_mul_of_one_le_of_one_le hM hL1)

/-- **The reflected equation with normalized data.** The odd extension of a weak solution `u` in
`B ∩ H`, for the field `F − F₀` instead of `F`. -/
private theorem reflectGlue_sub_const {ℓ : (𝔼 d) →L[ℝ] ℝ} {v F₀ : 𝔼 d} {c lam Lam B : ℝ}
    (hv : ℓ v = 1) {V V' : Opens (𝔼 d)} (hVb : Bornology.IsBounded (V : Set (𝔼 d)))
    (hS : ∀ x ∈ V', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ V) (hVV : V' ≤ V)
    {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b F : (𝔼 d) → 𝔼 d} {f u : (𝔼 d) → ℝ}
    (hu : IsWeakSolution (V ⊓ halfSpace ℓ c) A b f F u)
    (hu0 : MemWkp volume V 2 1 ((halfSpace ℓ c : Set (𝔼 d)).indicator u))
    (hA : IsEllipticCoeff (V ⊓ halfSpace ℓ c) lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict (V ⊓ halfSpace ℓ c : Opens (𝔼 d))))
    (hB : ∀ᵐ x ∂volume.restrict (V ⊓ halfSpace ℓ c : Opens (𝔼 d)), ‖b x‖ ≤ B)
    (hf : IntegrableOn f (V ⊓ halfSpace ℓ c : Opens (𝔼 d)))
    (hF : MemLp (fun x ↦ F x - F₀) 2 (volume.restrict (V ⊓ halfSpace ℓ c : Opens (𝔼 d)))) :
    IsWeakSolution V' (reflectGlue ℓ hv c A fun x ↦ reflectCoeff ℓ v (A x))
      (reflectGlue ℓ hv c b fun x ↦ reflectionLinear ℓ v (b x)) (reflectGlue ℓ hv c f fun x ↦ -f x)
      (reflectGlue ℓ hv c (fun x ↦ F x - F₀) fun x ↦ -reflectionLinear ℓ v (F x - F₀))
      (reflectGlue ℓ hv c u fun x ↦ -u x) := by
  have hfin : volume ((V ⊓ halfSpace ℓ c : Opens (𝔼 d)) : Set (𝔼 d)) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left hVb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict ((V ⊓ halfSpace ℓ c : Opens (𝔼 d)) : Set (𝔼 d))) :=
    isFiniteMeasure_restrict.2 hfin
  have hF2 : MemLp F 2 (volume.restrict (V ⊓ halfSpace ℓ c : Opens (𝔼 d))) :=
    (hF.add (memLp_const F₀)).ae_eq (.of_forall fun x ↦ sub_add_cancel _ _)
  have h1 := hu.sub_affine hA hfin (hVb.subset inter_subset_left) hb hB hf.locallyIntegrableOn hF2
    0 0 0 F₀
  simp only [map_zero, zero_apply, add_zero, sub_zero] at h1
  exact h1.reflectGlue hv hS hVV hVb.measure_lt_top.ne hu0
    ((hA.memLp_flux hu.1).integrable one_le_two) (hF.integrable one_le_two)
    ((memLp_drift hb hB hu.1).integrable one_le_two) hf

/-- **Approximation by affine functions up to a flat boundary.** Let `u` be a weak solution in
`B_R(z) ∩ H`, `z ∈ H`, whose extension by zero is in `H¹(B_R(z))`, where `A(z)` is symmetric and `A`
and `F` satisfy the Hölder condition at `z`. Then there is an affine function which approximates `u`
with the error `C (X + K_F R^{1+α} + R^{2−d/q} ‖f‖_{L^q}) (r/(σR))^{1+α}` in the square mean over
`B_r(z) ∩ H` for all `r ≤ σ R`, where `X` is the square mean of `u` over `B_R(z) ∩ H`. -/
theorem exists_affine_approx_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 1 < q) (hαq : α ≤ 1 - d / q) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧ ∀ (z : 𝔼 d) (R : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (c : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ) (KA KF : ℝ≥0) (B X : ℝ),
      0 < R → ℓ ≠ 0 → c < ℓ z →
      IsWeakSolution (⟨ball z R, isOpen_ball⟩ ⊓ halfSpace ℓ c) A b f F u →
      MemWkp volume ⟨ball z R, isOpen_ball⟩ 2 1 ((halfSpace ℓ c : Set (𝔼 d)).indicator u) →
      IsEllipticCoeff (⟨ball z R, isOpen_ball⟩ ⊓ halfSpace ℓ c) lam Lam A →
      (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) →
      (∀ x ∈ ball z R ∩ halfSpace ℓ c, ‖A x - A z‖ ≤ KA * dist x z ^ α) → KA * R ^ α ≤ κ →
      AEStronglyMeasurable b (volume.restrict (ball z R ∩ halfSpace ℓ c)) →
      (∀ᵐ x ∂volume.restrict (ball z R ∩ halfSpace ℓ c), ‖b x‖ ≤ B) → 0 ≤ B → B * R ≤ κ →
      MemLp f q (volume.restrict (ball z R ∩ halfSpace ℓ c)) →
      AEStronglyMeasurable F (volume.restrict (ball z R ∩ halfSpace ℓ c)) →
      (∀ x ∈ ball z R ∩ halfSpace ℓ c, ‖F x - F z‖ ≤ KF * dist x z ^ α) → 0 ≤ X →
      eLpNorm u 2 (((euclidean d).avgMeasure z R).restrict (halfSpace ℓ c)) ≤ ENNReal.ofReal X →
      ∃ (c₀ : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ σ * R →
        eLpNorm (fun y ↦ u y - (c₀ + l (y - z))) 2
          (((euclidean d).avgMeasure z r).restrict (halfSpace ℓ c)) ≤
          ENNReal.ofReal (C * (X + (KF * R ^ (1 + α) + R ^ (2 - (d : ℝ) / q) *
            (eLpNorm f q (volume.restrict (ball z R ∩ halfSpace ℓ c))).toReal)) *
              (r / (σ * R)) ^ (1 + α)) := by
  set L : ℝ := 1 + 2 * (|Lam| / lam)
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  obtain ⟨σ, C, hσ, hσ1, hC, hpt⟩ := exists_affine_approx_of_isWeakSolution d hα hα1 hq hαq
    (by positivity : 0 < lam / L ^ 2) (L ^ 2 * Lam) (L ^ 3 * κ)
  set D : ℝ := (L / σ) ^ (d : ℕ)
  have hD0 : 0 < D := by positivity
  refine ⟨σ / L, C * (2 * D + L ^ 2 + 2), by positivity, (div_le_one hL0).2 (hσ1.trans hL1),
    by positivity, fun z R ℓ c A b F f u KA KF B X hR hℓ hz hu hu0 hA hsym hAh hKA hb hB hB0 hBR hf
      hFm hFh hX hXu ↦ ?_⟩
  set U : Opens (𝔼 d) := ⟨ball z R, isOpen_ball⟩ ⊓ halfSpace ℓ c
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (𝔼 d))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  have hκ : 0 ≤ κ := (by positivity : 0 ≤ B * R).trans hBR
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq.le
  -- the conormal reflection at `z`
  obtain ⟨hlow, hup⟩ := hA.of_continuousWithinAt (ae_restrict_mem U.isOpen.measurableSet)
    (continuousWithinAt_of_norm_sub_le hα hAh) (⟨mem_ball_self hR, hz⟩ : z ∈ U)
  obtain ⟨v, hv, hrefl, hvL⟩ := exists_conormal hℓ hlam hlow (hup.trans (le_abs_self _)) hsym
  set R' := R / L with hR'
  have hR'0 : 0 < R' := by positivity
  have hRR : R' ≤ R := div_le_self hR.le hL1
  have hSB : ∀ x ∈ ball z R', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ ball z R :=
    fun x hx hxc ↦ hyperplaneReflection_mem_ball hv hL0 hvL hz.le hx hxc
  have hBB : (⟨ball z R', isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball z R, isOpen_ball⟩ :=
    ball_subset_ball hRR
  have hTn : ‖reflectionLinear ℓ v‖ ≤ L := (norm_reflectionLinear_le ℓ v).trans hvL
  have hT0 := zero_le_one.trans (one_le_reflectionBound ℓ v)
  -- the equation for the odd extension
  have hF₁m : AEStronglyMeasurable (fun x ↦ F x - F z) (volume.restrict (U : Set (𝔼 d))) :=
    hFm.sub aestronglyMeasurable_const
  have hw := reflectGlue_sub_const (V' := ⟨ball z R', isOpen_ball⟩) (F₀ := F z) hv isBounded_ball
    hSB hBB hu hu0 hA hb hB (hf.integrable hq1) (.of_bound hF₁m (KF * R ^ α)
      (ae_restrict_of_forall_mem U.isOpen.measurableSet fun x hx ↦ (hFh x hx).trans (by
        gcongr
        exact (mem_ball.1 hx.1).le)))
  have hAe := hA.reflectGlue hv hSB hBB hvL
  set A' := reflectGlue ℓ hv c A fun x ↦ reflectCoeff ℓ v (A x)
  set b' := reflectGlue ℓ hv c b fun x ↦ reflectionLinear ℓ v (b x)
  set f' := reflectGlue ℓ hv c f fun x ↦ -f x
  set F' := reflectGlue ℓ hv c (fun x ↦ F x - F z) fun x ↦ -reflectionLinear ℓ v (F x - F z)
  set w := reflectGlue ℓ hv c u fun x ↦ -u x
  -- the Hölder conditions at `z`
  have hA'h : ∀ᵐ x ∂volume.restrict (ball z R'), ‖A' x - A' z‖ ≤ L ^ 3 * KA * dist x z ^ α := by
    have h1 := ae_norm_reflectGlue_sub_le (B' := ⟨ball z R', isOpen_ball⟩) hv hα hα1 KA.coe_nonneg
      hvL (one_le_pow₀ hL1 : 1 ≤ L ^ 2) hSB hBB hz (g := A) (Φ := reflectCoeff ℓ v) (fun y ↦ by
        nth_rewrite 1 [← hrefl]
        rw [← reflectCoeff_sub]
        exact (norm_reflectCoeff_le _).trans (by gcongr)) hAh
    filter_upwards [h1] with x hx using hx.trans_eq (by ring)
  have hF'h : ∀ᵐ x ∂volume.restrict (ball z R'), ‖F' x - F' z‖ ≤ L ^ 2 * KF * dist x z ^ α := by
    have h1 := ae_norm_reflectGlue_sub_le (B' := ⟨ball z R', isOpen_ball⟩) hv hα hα1 KF.coe_nonneg
      hvL hL1 hSB hBB hz (g := fun x ↦ F x - F z) (Φ := fun y ↦ -reflectionLinear ℓ v y)
      (fun y ↦ by simpa using (reflectionLinear ℓ v).le_of_opNorm_le hTn y)
      fun x hx ↦ by simpa using hFh x hx
    filter_upwards [h1] with x hx using hx.trans_eq (by ring)
  have hF'm : AEStronglyMeasurable F' (volume.restrict (ball z R')) :=
    aestronglyMeasurable_reflectGlue hv hSB hBB hF₁m
      ((reflectionLinear ℓ v).continuous.comp_aestronglyMeasurable hF₁m).neg
  have hb'm : AEStronglyMeasurable b' (volume.restrict (ball z R')) :=
    aestronglyMeasurable_reflectGlue hv hSB hBB hb
      ((reflectionLinear ℓ v).continuous.comp_aestronglyMeasurable hb)
  have hb'B : ∀ᵐ x ∂volume.restrict (ball z R'), ‖b' x‖ ≤ L * B :=
    ae_reflectGlue hv hSB hBB (p := fun y : 𝔼 d ↦ ‖y‖ ≤ L * B)
      (hB.mono fun x hx ↦ hx.trans (le_mul_of_one_le_left hB0 hL1))
      (hB.mono fun x hx ↦ ((reflectionLinear ℓ v).le_of_opNorm_le hTn _).trans (by gcongr))
  -- the norms of the data and of the solution
  set nf := (eLpNorm f q (volume.restrict (ball z R ∩ halfSpace ℓ c))).toReal
  have hnf0 : 0 ≤ nf := ENNReal.toReal_nonneg
  have hf'n : (eLpNorm f' q (volume.restrict (ball z R'))).toReal ≤ 2 * nf := by
    have h1 := eLpNorm_reflectGlue_le hv hSB hBB hq1 1 (g₁ := f) hf.aestronglyMeasurable.neg
    rw [one_smul, one_smul, eLpNorm_neg, ← two_mul] at h1
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hf.eLpNorm_ne_top) h1).trans_eq
      (by simp [nf])
  have hσR : σ / L * R = σ * R' := by rw [hR']; ring
  have hρR' : σ * R' ≤ R' := mul_le_of_le_one_left hR'0.le hσ1
  have hwX : eLpNorm w 2 ((euclidean d).avgMeasure z (σ * R')) ≤ ENNReal.ofReal (2 * D * X) := by
    have h1 := eLpNorm_reflectGlue_avgMeasure_le hv (by positivity) (hρR'.trans hRR)
      (fun x hx ↦ hSB x (ball_subset_ball hρR' hx)) hu.1.memLp.aestronglyMeasurable hXu hX
    rwa [show R / (σ * R') = L / σ by rw [hR']; field_simp] at h1
  obtain ⟨c₀, l, hcl⟩ := hpt z R' A' b' F' f' w (⟨L ^ 3, by positivity⟩ * KA)
    (⟨L ^ 2, by positivity⟩ * KF) (L * B) (2 * D * X) hR'0 hw hAe hA'h
    (by
      calc L ^ 3 * KA * R' ^ α ≤ L ^ 3 * KA * R ^ α := by gcongr
        _ = L ^ 3 * (KA * R ^ α) := by ring
        _ ≤ _ := by gcongr) hb'm hb'B (by positivity)
    (by
      calc L * B * R' ≤ L * B * R := by gcongr
        _ = L * (B * R) := by ring
        _ ≤ L ^ 3 * κ := by
            gcongr
            exact le_self_pow₀ hL1 (by norm_num)) (memLp_reflectGlue hv hSB hBB hf hf.neg) hF'm hF'h
    (by positivity) hwX
  refine ⟨c₀, l, fun r hr hrσ ↦ (eLpNorm_restrict_le_of_eqOn (halfSpace ℓ c).isOpen.measurableSet
    (g := fun y ↦ w y - (c₀ + l (y - z))) fun y hy ↦ ?_).trans
    ((hcl r hr (hrσ.trans_eq hσR)).trans (ENNReal.ofReal_le_ofReal ?_))⟩
  · exact congrArg (· - (c₀ + l (y - z))) (reflectGlue_of_lt hv hy).symm
  rw [hσR]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h2 : holderDataNorm α (⟨L ^ 2, by positivity⟩ * KF : ℝ≥0) f' q z R' ≤
      L ^ 2 * (KF * R ^ (1 + α)) + 2 * (R ^ (2 - (d : ℝ) / q) * nf) := by
    have h3 : 0 ≤ 2 - (d : ℝ) / q := by linarith
    calc L ^ 2 * KF * R' ^ (1 + α) + R' ^ (2 - (d : ℝ) / q) *
          (eLpNorm f' q (volume.restrict (ball z R'))).toReal ≤
          L ^ 2 * KF * R ^ (1 + α) + R ^ (2 - (d : ℝ) / q) * (2 * nf) := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ KF * R ^ (1 + α) := by positivity
  have h5 : 0 ≤ R ^ (2 - (d : ℝ) / q) * nf := by positivity
  have h6 : 0 ≤ (L ^ 2 + 2) * X + 2 * D * (KF * R ^ (1 + α) + R ^ (2 - (d : ℝ) / q) * nf) +
      2 * (KF * R ^ (1 + α)) + L ^ 2 * (R ^ (2 - (d : ℝ) / q) * nf) := by positivity
  linarith

end EllipticRegularity
