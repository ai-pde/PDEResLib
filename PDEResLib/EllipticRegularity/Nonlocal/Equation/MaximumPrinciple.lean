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
  set S : Set ℝ := {c | ∀ᵐ x : E, Real.arctan (u x) ≤ c}
  have hS1 : Real.pi / 2 ∈ S := by
    change ∀ᵐ x : E, Real.arctan (u x) ≤ Real.pi / 2
    exact .of_forall fun x ↦ (Real.arctan_lt_pi_div_two (u x)).le
  have hS0 : ∀ c ∈ S, 0 < c := fun c hc ↦ by
    by_contra h
    refine hu (hc.mono fun x hx ↦ ?_)
    rw [← Real.arctan_le_arctan_iff, Real.arctan_zero]
    exact hx.trans (not_lt.1 h)
  have hbdd : BddBelow S := ⟨0, fun c hc ↦ (hS0 c hc).le⟩
  set M := sInf S
  have hMπ : M ≤ Real.pi / 2 := csInf_le hbdd hS1
  have hM : ∀ᵐ x : E, Real.arctan (u x) ≤ M := by
    have h : ∀ n : ℕ, ∀ᵐ x : E, Real.arctan (u x) ≤ M + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨c, hc, hcM⟩ := exists_lt_of_csInf_lt ⟨_, hS1⟩
        (show M < M + 1 / ((n : ℝ) + 1) by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
      exact hc.mono fun x hx ↦ hx.trans hcM.le
    filter_upwards [ae_all_iff.2 h] with x hx
    have hlim : Tendsto (fun n : ℕ ↦ M + 1 / ((n : ℝ) + 1)) atTop (𝓝 (M + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim hx
  have hM0 : 0 < M := hS0 M hM
  set c : ℕ → ℝ := fun j ↦ M * (1 - 1 / ((j : ℝ) + 1))
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ by
    have : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    exact mul_nonneg hM0.le (by linarith)
  have hcM : ∀ j, c j < M := fun j ↦ by
    have := Nat.one_div_pos_of_nat (α := ℝ) (n := j)
    simp only [c]
    nlinarith
  have hclim : Tendsto c atTop (𝓝 M) := by
    have : Tendsto (fun j : ℕ ↦ M * (1 - 1 / ((j : ℝ) + 1))) atTop (𝓝 (M * (1 - 0))) :=
      (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).const_mul M
    rwa [sub_zero, mul_one] at this
  have hle : ∀ j t, t ≤ Real.tan (c j) ↔ Real.arctan t ≤ c j := fun j t ↦ by
    rw [← Real.arctan_le_arctan_iff, Real.arctan_tan (by linarith [hc0 j, Real.pi_pos])
      ((hcM j).trans_le hMπ)]
  refine ⟨fun j ↦ Real.tan (c j), fun j ↦ Real.tan_nonneg_of_nonneg_of_le_pi_div_two (hc0 j)
    ((hcM j).le.trans hMπ), fun j h ↦ ?_, ?_⟩
  · exact (hcM j).not_ge (csInf_le hbdd (h.mono fun x hx ↦ (hle j _).1 hx))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM,
      Measure.quasiMeasurePreserving_snd.ae hM] with z h1 h2
    rcases h1.lt_or_eq with h3 | h3
    · filter_upwards [hclim.eventually (lt_mem_nhds h3)] with j hj h
      exact h.1.not_ge ((hle j _).2 hj.le)
    rcases h2.lt_or_eq with h4 | h4
    · filter_upwards [hclim.eventually (lt_mem_nhds h4)] with j hj h
      exact h.2.1.not_ge ((hle j _).2 hj.le)
    · exact .of_forall fun j h ↦ h.2.2 (Real.arctan_injective (h3.trans h4.symm))

/-- **The pointwise inequality for truncations**. The antisymmetric part of the kernel only enters
where both values are above the level `k` and are different. -/
theorem mul_sq_max_sub_le {κ T a b k K₁ K₂ : ℝ} (hlam : 0 < lam) (hκ : 0 ≤ κ)
    (h1 : lam * κ ≤ K₁) (h2 : lam * κ ≤ K₂) (hT : 0 ≤ T) (hD : (K₁ - K₂) ^ 2 ≤ T * κ) :
    lam / 2 * ((max (a - k) 0 - max (b - k) 0) ^ 2 * κ) ≤
      (a - b) * (max (a - k) 0 * K₁ - max (b - k) 0 * K₂) +
        lam⁻¹ * ((max (a - k) 0 ^ 2 + max (b - k) 0 ^ 2) *
          if k < a ∧ k < b ∧ a ≠ b then T else 0) := by
  have hK₁ : 0 ≤ K₁ := (by positivity : 0 ≤ lam * κ).trans h1
  have hK₂ : 0 ≤ K₂ := (by positivity : 0 ≤ lam * κ).trans h2
  have hone : ∀ {p q K₀ : ℝ}, k < p → q ≤ k → lam * κ ≤ K₀ →
      lam / 2 * ((p - k) ^ 2 * κ) ≤ (p - q) * ((p - k) * K₀) := fun {p q K₀} hp hq hK₀ ↦ by
    have h3 : (p - k) * (p - k) ≤ (p - q) * (p - k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : (p - k) * (p - k) * (lam * κ) ≤ (p - q) * (p - k) * K₀ :=
      mul_le_mul h3 hK₀ (by positivity) (mul_nonneg (by linarith) (by linarith))
    have h5 : 0 ≤ (p - k) ^ 2 * (lam * κ) := by positivity
    nlinarith
  rcases lt_or_ge k a with ha | ha
  · rcases lt_or_ge k b with hb | hb
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      by_cases hab : a = b
      · subst hab
        simp
      · rw [ite_eq_left ⟨ha, hb, hab⟩]
        have := mul_sq_sub_le_nonlocalIntegrand (a := a - k) (b := b - k) hlam hκ h1 h2 hT hD
        rw [show a - k - (b - k) = a - b by ring] at this ⊢
        rwa [inv_mul_eq_div]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith),
        ite_eq_right fun h ↦ hb.not_gt h.2.1, zero_mul, sub_zero, sub_zero, mul_zero, mul_zero,
        add_zero]
      exact hone ha hb h1
  · rcases lt_or_ge k b with hb | hb
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), ite_eq_right fun h ↦ ha.not_gt h.1,
        zero_mul, zero_sub, zero_sub, mul_zero, mul_zero, add_zero, neg_sq]
      have := hone hb ha h2
      linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      simp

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

/-- **The energy of truncations** is controlled by `E(u, (u − k)₊)` and the active part of the
kernel. -/
theorem gagliardoSq_max_sub_le (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hum : Measurable u) (hu : HasLocalEnergy s Ω' u) (hΩ' : IsOpen Ω') {k : ℝ}
    (hw : IsNonlocalTest s Ω' fun x ↦ max (u x - k) 0) :
    gagliardoSq s (fun x ↦ max (u x - k) 0) ≤
      4 / lam * nonlocalForm K u (fun x ↦ max (u x - k) 0) + 4 / lam ^ 2 *
        ∫ z : E × E, max (u z.1 - k) 0 ^ 2 * activeDrift s K u k z ∂(volume.prod volume) := by
  have hlam := hK.lam_pos
  set w : E → ℝ := fun x ↦ max (u x - k) 0
  have h1 := integrable_sq_mul_activeDrift hK hum k hw.memLp
  have e : (fun z : E × E ↦ w z.2 ^ 2 * activeDrift s K u k z) =
      (fun z : E × E ↦ w z.1 ^ 2 * activeDrift s K u k z) ∘ Prod.swap := by
    funext z
    simp only [Function.comp_apply, activeDrift_swap, Prod.fst_swap]
  have h2 : Integrable (fun z : E × E ↦ w z.2 ^ 2 * activeDrift s K u k z)
      (volume.prod volume) := by
    rw [e]
    exact h1.swap
  have h3 : ∫ z : E × E, w z.2 ^ 2 * activeDrift s K u k z ∂(volume.prod volume) =
      ∫ z : E × E, w z.1 ^ 2 * activeDrift s K u k z ∂(volume.prod volume) := by
    rw [e]
    exact integral_prod_swap (μ := (volume : Measure E)) (ν := (volume : Measure E))
      fun z : E × E ↦ w z.1 ^ 2 * activeDrift s K u k z
  have h4 : Integrable (fun z : E × E ↦ (w z.1 ^ 2 + w z.2 ^ 2) * activeDrift s K u k z)
      (volume.prod volume) := by
    simp only [add_mul]
    exact h1.add h2
  have hi := integrable_nonlocalIntegrand hs hK hu hΩ' hw
  have h5 : ∫ z : E × E, lam / 2 * ((w z.1 - w z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      ∂(volume.prod volume) ≤ ∫ z : E × E, (nonlocalIntegrand K u w z +
        lam⁻¹ * ((w z.1 ^ 2 + w z.2 ^ 2) * activeDrift s K u k z)) ∂(volume.prod volume) := by
    refine integral_mono_ae (hw.integrable_sq_sub.const_mul _) (hi.add (h4.const_mul _)) ?_
    filter_upwards [hK.ae_bounds] with z hz
    exact mul_sq_max_sub_le hlam (by positivity) hz.1 hz.2.1 (kernelDrift_nonneg s K z)
      (sq_sub_eq_kernelDrift_mul s K z).le
  rw [integral_const_mul, integral_add hi (h4.const_mul _), integral_const_mul] at h5
  have h6 : ∫ z : E × E, (w z.1 ^ 2 + w z.2 ^ 2) * activeDrift s K u k z ∂(volume.prod volume) =
      2 * ∫ z : E × E, w z.1 ^ 2 * activeDrift s K u k z ∂(volume.prod volume) := by
    simp only [add_mul]
    rw [integral_add h1 h2, h3]
    ring
  rw [h6] at h5
  have h7 : lam / 2 * gagliardoSq s w ≤ 2 * nonlocalForm K u w +
      lam⁻¹ * (2 * ∫ z : E × E, w z.1 ^ 2 * activeDrift s K u k z ∂(volume.prod volume)) := by
    rw [gagliardoSq, nonlocalForm]
    linarith
  calc gagliardoSq s w = 2 / lam * (lam / 2 * gagliardoSq s w) := by field_simp
    _ ≤ 2 / lam * (2 * nonlocalForm K u w + lam⁻¹ * (2 *
        ∫ z : E × E, w z.1 ^ 2 * activeDrift s K u k z ∂(volume.prod volume))) := by gcongr
    _ = _ := by field_simp; ring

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

/-- The energy is quadratic. -/
theorem gagliardoSq_const_mul (s a : ℝ) (φ : E → ℝ) :
    gagliardoSq s (fun x ↦ a * φ x) = a ^ 2 * gagliardoSq s φ := by
  unfold gagliardoSq
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  ring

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
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).pow 2
    simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact h.congr fun j ↦ toReal_eLpNorm_sq_eq_integral ((hv j).sub hg)
  have h3 : Tendsto (fun j ↦ 2 * (A * ∫ x, (v j - g) x ^ 2) + 2 * ∫ z : E × E,
      g z.1 ^ 2 * activeDrift s K u (k j) z ∂(volume.prod volume)) atTop (𝓝 0) := by
    simpa using ((h2.const_mul A).const_mul 2).add (h1.const_mul 2)
  refine squeeze_zero (fun j ↦ integral_nonneg fun z ↦
    mul_nonneg (sq_nonneg _) (activeDrift_mem s K u (k j) z).1) (fun j ↦ ?_) h3
  have hd := (hv j).sub hg
  have h4 := integrable_sq_mul_kernelDrift hK hd
  have h5 := integrable_sq_mul_activeDrift hK hu (k j) hg
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (integral_sq_mul_kernelDrift_le hK hd) two_pos.le) le_rfl)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h4.const_mul 2) (h5.const_mul 2)]
  refine integral_mono (integrable_sq_mul_activeDrift hK hu (k j) (hv j))
    ((h4.const_mul 2).add (h5.const_mul 2)) fun z ↦ ?_
  obtain ⟨h6, h7⟩ := activeDrift_mem s K u (k j) z
  have h8 : v j z.1 ^ 2 ≤ 2 * (v j z.1 - g z.1) ^ 2 + 2 * g z.1 ^ 2 := by
    nlinarith [sq_nonneg (v j z.1 - 2 * g z.1)]
  have h9 := mul_le_mul_of_nonneg_right h8 h6
  have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (v j z.1 - g z.1))
  simp only [Pi.sub_apply]
  linarith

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
    have h1 := integral_sq_mul_kernelDrift_le hK (hv j).memLp
    rw [hv1, mul_one] at h1
    refine le_trans (integral_mono (integrable_sq_mul_activeDrift hK hum _ (hv j).memLp)
      (integrable_sq_mul_kernelDrift hK (hv j).memLp) fun z ↦ ?_) h1
    exact mul_le_mul_of_nonneg_left (activeDrift_mem s K u (k j) z).2 (sq_nonneg _)
  -- compactness
  set M : ℝ := 1 + 4 / lam ^ 2 * A
  have hM : 0 ≤ 4 / lam ^ 2 * A := by positivity
  have hle : ∀ {t : ℝ≥0∞}, t ≠ ⊤ → t.toReal ^ 2 ≤ 1 + 4 / lam ^ 2 * A → t ≤ ENNReal.ofReal M :=
    fun {t} ht h1 ↦ by
      rw [← ENNReal.ofReal_toReal ht]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [ENNReal.toReal_nonneg (a := t)]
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
    by_cases hxΩ : x ∈ Ω
    · exact hx'.trans (piecewise_eq_of_mem Ω u₁ _ hxΩ).symm
    · refine Eq.trans ?_ (piecewise_eq_of_notMem Ω u₁ _ hxΩ).symm
      change u x = min (hm.mk u x) 0
      rw [← hx', min_eq_left (hx hxΩ)]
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
    have e : nonlocalForm K (u - v) φ = nonlocalForm K u φ - nonlocalForm K v φ := by
      unfold nonlocalForm
      rw [← mul_sub, ← integral_sub (integrable_nonlocalIntegrand hs hK hu hΩ' hφ')
        (integrable_nonlocalIntegrand hs hK hv hΩ' hφ')]
      congr 2
      funext z
      simp only [nonlocalIntegrand, Pi.sub_apply]
      ring
    rw [e]
    exact sub_nonpos.2 (h φ hφ hφ0)

end EllipticRegularity
