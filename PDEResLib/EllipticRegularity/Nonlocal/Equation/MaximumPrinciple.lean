import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import PDEResLib.EllipticRegularity.Nonlocal.Equation.DirichletForm
import PDEResLib.EllipticRegularity.Nonlocal.Equation.TestFunctions

/-!
# The weak maximum principle for nonlocal equations

Weak subsolutions of `L_K u ≤ 0` in a bounded open set `Ω` which are nonpositive outside `Ω` are
nonpositive. The kernel need not be symmetric, and there is no smallness condition on its
antisymmetric part.

## Main results

* `ae_nonpos_of_nonlocalForm_nonpos`: the weak maximum principle.
* `ae_le_of_nonlocalForm_le`: the comparison principle.

## Implementation notes

The truncations `w = (u − k)₊` satisfy `E(w, w) ≤ 0`. The antisymmetric part of the kernel only
acts on pairs of points where both values of `u` are above `k` and are different. As `k` increases
to the essential supremum of `u` there are no such pairs in the limit, and the normalized
truncations have a limit in `L²` by compactness, which contradicts the Poincaré inequality.

## References

* M. Felsinger, M. Kassmann, P. Voigt, *The Dirichlet problem for nonlocal operators*, Math. Z. 279
  (2015).
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {u v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Levels increasing to the essential supremum**: if `u` is not a.e. nonpositive there are levels
`kⱼ ≥ 0`, below the essential supremum of `u`, such that a.e. pair of points has values which are
eventually equal or not both above `kⱼ`. -/
theorem exists_levels (hu : ¬ ∀ᵐ x : E, u x ≤ 0) :
    ∃ k : ℕ → ℝ, (∀ j, 0 ≤ k j) ∧ (∀ j, ¬ ∀ᵐ x : E, u x ≤ k j) ∧
      ∀ᵐ z : E × E ∂volume.prod volume, ∀ᶠ j in atTop,
        ¬ (k j < u z.1 ∧ k j < u z.2 ∧ u z.1 ≠ u z.2) := by
  set M := essSup (fun x : E ↦ (u x : EReal)) volume
  have hM : ∀ᵐ x : E, (u x : EReal) ≤ M := ae_le_essSup
  have hM0 : 0 < M := not_le.1 fun h ↦ hu (hM.mono fun x hx ↦ by exact_mod_cast hx.trans h)
  obtain ⟨c, -, hc, hlim⟩ := exists_seq_strictMono_tendsto' hM0
  have hcr (j : ℕ) : ((c j).toReal : EReal) = c j :=
    EReal.coe_toReal (hc j).2.ne_top (EReal.bot_lt_zero.trans (hc j).1).ne'
  have key {t : ℝ} (ht : (t : EReal) < M) : ∀ᶠ j in atTop, t ≤ (c j).toReal :=
    (hlim.eventually (lt_mem_nhds ht)).mono fun j hj ↦ by
      rw [← hcr] at hj
      exact_mod_cast hj.le
  refine ⟨fun j ↦ (c j).toReal, fun j ↦ EReal.toReal_nonneg (hc j).1.le, fun j h ↦
    (hc j).2.not_ge (essSup_le_of_ae_le _ (h.mono fun x hx ↦ ?_)), ?_⟩
  · rw [← hcr j]
    exact EReal.coe_le_coe_iff.2 hx
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM,
      Measure.quasiMeasurePreserving_snd.ae hM] with z h1 h2
    rcases h1.lt_or_eq with h3 | h3
    · exact (key h3).mono fun j hj h ↦ h.1.not_ge hj
    rcases h2.lt_or_eq with h4 | h4
    · exact (key h4).mono fun j hj h ↦ h.2.1.not_ge hj
    · exact .of_forall fun j h ↦ h.2.2 (by exact_mod_cast h3.trans h4.symm)

/-- **The pointwise inequality for truncations**. The antisymmetric part of the kernel only enters
where both values are above the level `k` and are different. -/
theorem mul_sq_max_sub_le {κ T a b k K₁ K₂ : ℝ} (hlam : 0 < lam) (hκ : 0 ≤ κ)
    (h1 : lam * κ ≤ K₁) (h2 : lam * κ ≤ K₂) (hT : 0 ≤ T) (hD : (K₁ - K₂) ^ 2 ≤ T * κ) :
    lam / 2 * ((max (a - k) 0 - max (b - k) 0) ^ 2 * κ) ≤
      (a - b) * (max (a - k) 0 * K₁ - max (b - k) 0 * K₂) +
        lam⁻¹ * ((max (a - k) 0 ^ 2 + max (b - k) 0 ^ 2) *
          if k < a ∧ k < b ∧ a ≠ b then T else 0) := by
  by_cases h : k < a ∧ k < b ∧ a ≠ b
  · rw [ite_eq_left h, max_eq_left (by linarith [h.1]), max_eq_left (by linarith [h.2.1])]
    have := mul_sq_sub_le_nonlocalIntegrand (a := a - k) (b := b - k) hlam hκ h1 h2 hT hD
    rw [sub_sub_sub_cancel_right] at this ⊢
    rwa [inv_mul_eq_div]
  rw [ite_eq_right h, mul_zero, mul_zero, add_zero]
  rcases eq_or_ne a b with rfl | hab
  · simp
  set p := max (a - k) 0
  set q := max (b - k) 0
  have hp : 0 ≤ p := le_max_right _ _
  have hq : 0 ≤ q := le_max_right _ _
  have hpq : p * q = 0 := by
    rcases le_or_gt a k with ha | ha
    · simp [p, ha]
    · simp [q, not_lt.1 fun hb ↦ h ⟨ha, hb, hab⟩]
  have hp' : p * (a - k - p) = 0 := by
    rcases le_total a k with ha | ha <;> simp [p, ha]
  have hq' : q * (b - k - q) = 0 := by
    rcases le_total b k with hb | hb <;> simp [q, hb]
  have h3 : p ^ 2 ≤ (a - b) * p := by nlinarith [le_max_left (b - k) 0]
  have h4 : q ^ 2 ≤ (b - a) * q := by nlinarith [le_max_left (a - k) 0]
  have hκ' := mul_nonneg hlam.le hκ
  have h5 := mul_le_mul h3 h1 hκ' ((sq_nonneg p).trans h3)
  have h6 := mul_le_mul h4 h2 hκ' ((sq_nonneg q).trans h4)
  have h7 : (p - q) ^ 2 = p ^ 2 + q ^ 2 := by linear_combination -2 * hpq
  rw [h7]
  linarith [mul_nonneg (sq_nonneg p) hκ', mul_nonneg (sq_nonneg q) hκ']

/-- The part of the relative antisymmetric part of the kernel which acts on the truncation at the
level `k`. -/
def activeDrift (s : ℝ) (K : E → E → ℝ) (u : E → ℝ) (k : ℝ) (z : E × E) : ℝ :=
  if k < u z.1 ∧ k < u z.2 ∧ u z.1 ≠ u z.2 then kernelDrift s K z else 0

/-- The active part is nonnegative and at most the whole antisymmetric part. -/
theorem activeDrift_mem (s : ℝ) (K : E → E → ℝ) (u : E → ℝ) (k : ℝ) (z : E × E) :
    0 ≤ activeDrift s K u k z ∧ activeDrift s K u k z ≤ kernelDrift s K z := by
  have h := kernelDrift_nonneg s K z
  unfold activeDrift
  split_ifs <;> exact ⟨by first | exact h | exact le_rfl, by first | exact le_rfl | exact h⟩

/-- The active part is measurable. -/
theorem measurable_activeDrift (hK : Measurable (Function.uncurry K)) (hu : Measurable u)
    (s k : ℝ) : Measurable (activeDrift s K u k) := by
  have h1 : Measurable fun z : E × E ↦ u z.1 := hu.comp measurable_fst
  have h2 : Measurable fun z : E × E ↦ u z.2 := hu.comp measurable_snd
  refine Measurable.ite ?_ (measurable_kernelDrift hK s) measurable_const
  exact (measurableSet_lt measurable_const h1).inter ((measurableSet_lt measurable_const h2).inter
    (measurableSet_eq_fun h1 h2).compl)

/-- The active part is symmetric. -/
theorem activeDrift_swap (s : ℝ) (K : E → E → ℝ) (u : E → ℝ) (k : ℝ) (z : E × E) :
    activeDrift s K u k z.swap = activeDrift s K u k z := by
  unfold activeDrift
  rw [kernelDrift_swap]
  refine if_congr ?_ rfl rfl
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

/-- `g(x)²` times the active part is integrable, for `g ∈ L²`. -/
theorem integrable_sq_mul_activeDrift (hK : IsNonlocalKernel s lam Lam A K) (hu : Measurable u)
    (k : ℝ) {g : E → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun z : E × E ↦ g z.1 ^ 2 * activeDrift s K u k z) (volume.prod volume) := by
  refine (integrable_sq_mul_kernelDrift hK hg).mono' ((hg.aestronglyMeasurable.comp_fst.pow 2).mul
    (measurable_activeDrift hK.measurable hu s k).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  obtain ⟨h1, h2⟩ := activeDrift_mem s K u k z
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h1)]
  exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- The integral of `g(x)²` against the active part is at most `A ∫ g²`. -/
theorem integral_sq_mul_activeDrift_le (hK : IsNonlocalKernel s lam Lam A K) (hu : Measurable u)
    (k : ℝ) {g : E → ℝ} (hg : MemLp g 2 volume) :
    ∫ z : E × E, g z.1 ^ 2 * activeDrift s K u k z ∂(volume.prod volume) ≤ A * ∫ x, g x ^ 2 :=
  (integral_mono (integrable_sq_mul_activeDrift hK hu k hg) (integrable_sq_mul_kernelDrift hK hg)
    fun z ↦ mul_le_mul_of_nonneg_left (activeDrift_mem s K u k z).2 (sq_nonneg _)).trans
      (integral_sq_mul_kernelDrift_le hK hg)

/-- **The energy of truncations** is controlled by `E(u, (u − k)₊)` and the active part of the
kernel. -/
theorem gagliardoSq_max_sub_le (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hum : Measurable u) (hu : HasLocalEnergy s Ω' u) (hΩ' : IsOpen Ω') {k : ℝ}
    (hw : IsNonlocalTest s Ω' fun x ↦ max (u x - k) 0) :
    gagliardoSq s (fun x ↦ max (u x - k) 0) ≤
      4 / lam * nonlocalForm K u (fun x ↦ max (u x - k) 0) + 4 / lam ^ 2 *
        ∫ z : E × E, max (u z.1 - k) 0 ^ 2 * activeDrift s K u k z ∂(volume.prod volume) := by
  have hlam := hK.lam_pos
  have h := mul_gagliardoSq_le_of_ae_le (integrable_nonlocalIntegrand hs hK hu hΩ' hw)
    hw.integrable_sq_sub (activeDrift_swap s K u k)
      (integrable_sq_mul_activeDrift hK hum k hw.memLp)
    (hK.ae_bounds.mono fun z hz ↦ mul_sq_max_sub_le hlam (by positivity) hz.1 hz.2.1
      (kernelDrift_nonneg s K z) (sq_sub_eq_kernelDrift_mul s K z).le)
  refine (le_of_eq ?_).trans
    ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 / lam)).trans_eq ?_)
  · field_simp
  · field_simp

/-- Truncations at nonnegative levels are test functions of the Dirichlet problem, for `u ≤ 0`
outside `Ω`. -/
theorem HasLocalEnergy.isDirichletTest_max_sub (hs : 0 < s) (hΩ : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω') (hu : HasLocalEnergy s Ω' u)
    (h0 : ∀ x ∉ Ω, u x ≤ 0) {k : ℝ} (hk : 0 ≤ k) :
    IsDirichletTest s Ω fun x ↦ max (u x - k) 0 := by
  have hz : ∀ x ∉ Ω, max (u x - k) 0 = 0 := fun x hx ↦ max_eq_right (by linarith [h0 x hx])
  have hw := hu.max_sub hs k
  have hsub : tsupport (fun x ↦ max (u x - k) 0) ⊆ closure Ω := closure_mono fun x hx ↦ by
    by_contra h
    exact hx (hz x h)
  have h := isNonlocalTest_of_tsupport hs hΩ' hw.weighted.aestronglyMeasurable
    (hΩ.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hcl)
    hw.memLp hw.energy
  exact ⟨⟨h.memLp, h.energy⟩, hz⟩

/-- **The active part vanishes in the limit**: if `vⱼ → g` in `L²` and the levels increase to the
essential supremum of `u`, the integrals of `vⱼ(x)²` against the active parts tend to `0`. -/
theorem tendsto_integral_sq_mul_activeDrift (hK : IsNonlocalKernel s lam Lam A K)
    (hu : Measurable u) {k : ℕ → ℝ}
    (hk : ∀ᵐ z : E × E ∂volume.prod volume, ∀ᶠ j in atTop,
      ¬ (k j < u z.1 ∧ k j < u z.2 ∧ u z.1 ≠ u z.2)) {v : ℕ → E → ℝ} {g : E → ℝ}
    (hv : ∀ j, MemLp (v j) 2 volume) (hg : MemLp g 2 volume)
    (hlim : Tendsto (fun j ↦ eLpNorm (v j - g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ z : E × E, v j z.1 ^ 2 * activeDrift s K u (k j) z ∂(volume.prod volume))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun j ↦ ∫ z : E × E, g z.1 ^ 2 * activeDrift s K u (k j) z
      ∂(volume.prod volume)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure E).prod volume)
      (F := fun j z ↦ g z.1 ^ 2 * activeDrift s K u (k j) z) (f := fun _ ↦ 0)
      (fun z ↦ g z.1 ^ 2 * kernelDrift s K z)
      (fun j ↦ (integrable_sq_mul_activeDrift hK hu (k j) hg).aestronglyMeasurable)
      (integrable_sq_mul_kernelDrift hK hg) (fun j ↦ .of_forall fun z ↦ ?_) ?_
    · simpa using h
    · obtain ⟨h1, h2⟩ := activeDrift_mem s K u (k j) z
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h1)]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    · filter_upwards [hk] with z hz
      refine tendsto_const_nhds.congr' (hz.mono fun j hj ↦ ?_)
      simp only [activeDrift]
      rw [ite_eq_right hj, mul_zero]
  have h2 : Tendsto (fun j ↦ ∫ x, (v j - g) x ^ 2) atTop (𝓝 0) := by
    simpa using L2Convergence.tendsto_integral_sq (f₀ := 0) (fun j ↦ (hv j).sub hg) MemLp.zero
      (by simpa using hlim)
  have h3 : Tendsto (fun j ↦ 2 * (A * ∫ x, (v j - g) x ^ 2) + 2 * ∫ z : E × E,
      g z.1 ^ 2 * activeDrift s K u (k j) z ∂(volume.prod volume)) atTop (𝓝 0) := by
    simpa using ((h2.const_mul A).const_mul 2).add (h1.const_mul 2)
  refine squeeze_zero (fun j ↦ integral_nonneg fun z ↦
    mul_nonneg (sq_nonneg _) (activeDrift_mem s K u (k j) z).1) (fun j ↦ ?_) h3
  have hd := (hv j).sub hg
  have h4 := integrable_sq_mul_activeDrift hK hu (k j) hd
  have h5 := integrable_sq_mul_activeDrift hK hu (k j) hg
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (integral_sq_mul_activeDrift_le hK hu (k j) hd) two_pos.le) le_rfl)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h4.const_mul 2) (h5.const_mul 2)]
  refine integral_mono (integrable_sq_mul_activeDrift hK hu (k j) (hv j))
    ((h4.const_mul 2).add (h5.const_mul 2)) fun z ↦ ?_
  have h8 : v j z.1 ^ 2 ≤ 2 * ((v j - g) z.1 ^ 2 + g z.1 ^ 2) := by
    simpa using add_sq_le (a := (v j - g) z.1) (b := g z.1)
  exact (mul_le_mul_of_nonneg_right h8 (activeDrift_mem s K u (k j) z).1).trans_eq (by ring)

/-- The maximum principle for measurable functions which are nonpositive outside `Ω`. -/
private theorem ae_nonpos_aux (hd : 0 < d) (hs : 0 < s) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    (hK : IsNonlocalKernel s lam Lam A K) (hum : Measurable u) (hu : HasLocalEnergy s Ω' u)
    (h0 : ∀ x ∉ Ω, u x ≤ 0)
    (h : ∀ φ : E → ℝ, IsDirichletTest s Ω φ → (∀ x, 0 ≤ φ x) → nonlocalForm K u φ ≤ 0) :
    ∀ᵐ x : E, u x ≤ 0 := by
  by_contra hcon
  have hlam := hK.lam_pos
  have hA := hK.drift_nonneg
  obtain ⟨k, hk0, hkne, hk⟩ := exists_levels hcon
  obtain ⟨P, hP, hpoin⟩ := exists_integral_sq_le_gagliardoSq (Ω := Ω) hd hs hΩ
  set w : ℕ → E → ℝ := fun j x ↦ max (u x - k j) 0
  have hw : ∀ j, IsDirichletTest s Ω (w j) := fun j ↦
    hu.isDirichletTest_max_sub hs hΩ hΩ' hcl h0 (hk0 j)
  have hN : ∀ j, 0 < ∫ x, w j x ^ 2 := fun j ↦ by
    refine (integral_nonneg fun x ↦ sq_nonneg (w j x)).lt_of_ne' fun hz ↦ hkne j ?_
    rw [integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (w j x))
      (hw j).memLp.integrable_sq] at hz
    filter_upwards [hz] with x hx
    have := pow_eq_zero_iff two_ne_zero |>.1 hx
    linarith [le_max_left (u x - k j) 0]
  set a : ℕ → ℝ := fun j ↦ (√(∫ x, w j x ^ 2))⁻¹
  have ha : ∀ j, a j ^ 2 * ∫ x, w j x ^ 2 = 1 := fun j ↦ by
    rw [inv_pow, Real.sq_sqrt (hN j).le, inv_mul_cancel₀ (hN j).ne']
  set v : ℕ → E → ℝ := fun j x ↦ a j * w j x
  have hv : ∀ j, IsDirichletTest s Ω (v j) := fun j ↦
    ⟨(hw j).toHasGlobalEnergy.const_mul _, fun x hx ↦ by simp only [v, (hw j).zero x hx, mul_zero]⟩
  have hv1 : ∀ j, ∫ x, v j x ^ 2 = 1 := fun j ↦ by
    simp only [v, mul_pow]
    rw [integral_const_mul, ha]
  -- the energy inequality for the normalized truncations
  have hen : ∀ j, gagliardoSq s (v j) ≤ 4 / lam ^ 2 *
      ∫ z : E × E, v j z.1 ^ 2 * activeDrift s K u (k j) z ∂(volume.prod volume) := fun j ↦ by
    have h0 : 4 / lam * nonlocalForm K u (w j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (h _ (hw j) fun x ↦ le_max_right _ _)
    have h1 := mul_le_mul_of_nonneg_left ((gagliardoSq_max_sub_le hs hK hum hu hΩ'
      ((hw j).isNonlocalTest hΩ hcl)).trans (add_le_of_nonpos_left h0)) (sq_nonneg (a j))
    rw [← gagliardoSq_const_mul] at h1
    refine h1.trans_eq ?_
    simp only [v, mul_pow, mul_assoc]
    rw [integral_const_mul]
    ring
  have hI : ∀ j, ∫ z : E × E, v j z.1 ^ 2 * activeDrift s K u (k j) z ∂(volume.prod volume) ≤
      A := fun j ↦ by
    simpa [hv1] using integral_sq_mul_activeDrift_le hK hum (k j) (hv j).memLp
  -- compactness
  set M : ℝ := 1 + 4 / lam ^ 2 * A
  have hM : 0 ≤ 4 / lam ^ 2 * A := by positivity
  have hle {t : ℝ≥0∞} (ht : t ≠ ⊤) (h1 : t.toReal ^ 2 ≤ 1 + 4 / lam ^ 2 * A) :
      t ≤ ENNReal.ofReal M :=
    (ENNReal.le_ofReal_iff_toReal_le ht (by positivity)).2
      (by nlinarith [ENNReal.toReal_nonneg (a := t)])
  obtain ⟨g, θ, hθ, hg, -, hlim⟩ := exists_subseq_tendsto_of_isDirichletTest hs hΩ hΩm hv
    (M := M) (fun j ↦ hle (hv j).memLp.eLpNorm_ne_top (by
      rw [toReal_eLpNorm_sq_eq_integral (hv j).memLp, hv1]
      linarith)) fun j ↦ hle (hv j).energy.ne (by
      rw [← (hv j).gagliardoSq_eq]
      have := mul_le_mul_of_nonneg_left (hI j) (by positivity : 0 ≤ 4 / lam ^ 2)
      linarith [hen j])
  have h1 := tendsto_integral_sq_mul_activeDrift hK hum (k := fun n ↦ k (θ n))
    (hk.mono fun z hz ↦ hθ.tendsto_atTop.eventually hz) (fun n ↦ (hv (θ n)).memLp) hg hlim
  have h2 := h1.const_mul (P * (4 / lam ^ 2))
  rw [mul_zero] at h2
  refine absurd (ge_of_tendsto' h2 fun n ↦ ?_) (by norm_num : ¬ (1 : ℝ) ≤ 0)
  have h3 := hpoin _ (hv (θ n))
  rw [hv1] at h3
  rw [mul_assoc]
  exact h3.trans (mul_le_mul_of_nonneg_left (hen _) hP.le)

/-- **The weak maximum principle**: let `Ω` be bounded and open, and `u` of local energy in a
neighbourhood `Ω'` of the closure of `Ω`, with `L_K u ≤ 0` in `Ω` and `u ≤ 0` a.e. outside `Ω`.
Then `u ≤ 0` a.e. The kernel is not assumed to be symmetric. -/
theorem ae_nonpos_of_nonlocalForm_nonpos (hd : 0 < d) (hs : 0 < s) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    (hK : IsNonlocalKernel s lam Lam A K) (hu : HasLocalEnergy s Ω' u)
    (h0 : ∀ᵐ x : E, x ∉ Ω → u x ≤ 0)
    (h : ∀ φ : E → ℝ, IsDirichletTest s Ω φ → (∀ x, 0 ≤ φ x) → nonlocalForm K u φ ≤ 0) :
    ∀ᵐ x : E, u x ≤ 0 := by
  classical
  have hm := hu.weighted.aestronglyMeasurable
  set u₁ : E → ℝ := hm.mk u
  have hu₁ : Measurable u₁ := hm.stronglyMeasurable_mk.measurable
  set u₂ : E → ℝ := Ω.piecewise u₁ fun x ↦ min (u₁ x) 0
  have he : u =ᵐ[volume] u₂ := by
    filter_upwards [h0, hm.ae_eq_mk] with x hx hx'
    by_cases hxΩ : x ∈ Ω <;> simp [u₂, u₁, hxΩ, ← hx', hx]
  have h2 := ae_nonpos_aux hd hs hΩ hΩm hΩ' hcl hK
    (hu₁.piecewise hΩm (hu₁.min measurable_const)) (hu.congr_ae he)
    (fun x hx ↦ by
      rw [piecewise_eq_of_notMem _ _ _ hx]
      exact min_le_right _ _)
    fun φ hφ hφ0 ↦ (nonlocalForm_congr_ae_left he K φ) ▸ h φ hφ hφ0
  filter_upwards [he, h2] with x hx hx'
  rwa [hx]

/-- Sums of functions of local energy are of local energy. -/
theorem HasLocalEnergy.add (hu : HasLocalEnergy s Ω u) (hv : HasLocalEnergy s Ω v) :
    HasLocalEnergy s Ω (u + v) :=
  ⟨hu.weighted.add hv.weighted, fun C hC hC' ↦ (hu.memLp C hC hC').add (hv.memLp C hC hC'),
    fun C hC hC' ↦ (fracDiffENorm_add_le one_le_two).trans_lt
      (ENNReal.add_lt_top.2 ⟨hu.energy C hC hC', hv.energy C hC hC'⟩)⟩

/-- Differences of functions of local energy are of local energy. -/
theorem HasLocalEnergy.sub (hu : HasLocalEnergy s Ω u) (hv : HasLocalEnergy s Ω v) :
    HasLocalEnergy s Ω (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- **The comparison principle**: if `L_K u ≤ L_K v` weakly in `Ω` and `u ≤ v` a.e. outside `Ω`,
then `u ≤ v` a.e. -/
theorem ae_le_of_nonlocalForm_le (hd : 0 < d) (hs : 0 < s) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    (hK : IsNonlocalKernel s lam Lam A K) (hu : HasLocalEnergy s Ω' u)
    (hv : HasLocalEnergy s Ω' v) (h0 : ∀ᵐ x : E, x ∉ Ω → u x ≤ v x)
    (h : ∀ φ : E → ℝ, IsDirichletTest s Ω φ → (∀ x, 0 ≤ φ x) →
      nonlocalForm K u φ ≤ nonlocalForm K v φ) :
    ∀ᵐ x : E, u x ≤ v x := by
  have h1 := ae_nonpos_of_nonlocalForm_nonpos hd hs hΩ hΩm hΩ' hcl hK (hu.sub hv)
    (h0.mono fun x hx hxΩ ↦ sub_nonpos.2 (hx hxΩ)) fun φ hφ hφ0 ↦ ?_
  · exact h1.mono fun x hx ↦ sub_nonpos.1 hx
  · have hφ' := hφ.isNonlocalTest hΩ hcl
    have e := nonlocalForm_add_left_of_integrable (integrable_nonlocalIntegrand hs hK (hu.sub hv)
      hΩ' hφ') (integrable_nonlocalIntegrand hs hK hv hΩ' hφ')
    rw [sub_add_cancel] at e
    linarith [h φ hφ hφ0]

end EllipticRegularity
