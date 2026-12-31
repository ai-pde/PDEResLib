import PDEResLib.KineticTheory.Transport.WeakSolutions.Energy.EnergyIdentity

/-! # The energy identity with a phase potential

A weak solution of `∂ₜf + v·∇ₓf = F + c f` with `F ∈ L²(0, T; W')` and an unbounded phase potential
`|c(x, v)| ≤ m(v)`, `m` continuous, satisfies
`‖f(t)‖² = ‖f₀‖² + 2 ∫₀ᵗ (F(f) + ∫ c f²)` for a.e. `t`, provided `∫∫ m(v) f² < ∞`.

## Main results

* `TransportEnergySpace.IsWeakSolution.cutoffOp`: `χ_n(v) f` solves the equation with the
  `W'`-valued source `F ∘ χ_n + c χ_n f` and no potential.
* `TransportEnergySpace.IsWeakSolution.ae_energy_eq_of_damping`: the energy identity.
* `TransportEnergySpace.IsWeakSolution.ae_energy_eq_of_bounded_damping`: the case `|c| ≤ C`, with
  no further integrability hypothesis.

## Proof outline

The velocity cutoff `χ_n` commutes with free transport and makes the potential bounded, so the
cutoff solution has the energy identity of `EnergyIdentity.lean`. As `n → ∞` the norms and the
source pairing converge by the strong convergence of the cutoffs, and the potential term by
dominated convergence in `(t, x, v)` under `∫∫ m(v) f² < ∞`.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- Free transport annihilates functions of velocity. -/
theorem transportDeriv_velocity (w : Vel d → ℝ) (p : Vel d × Vel d) :
    transportDeriv (fun z : Vel d × Vel d ↦ w z.2) p = 0 := by
  simp [transportDeriv]

/-- Pointwise bound for the potential term with a bounded multiplier. -/
private theorem norm_mul_mul_sq_le {c : Vel d × Vel d → ℝ} {m : Vel d → ℝ}
    (hcm : ∀ z, |c z| ≤ m z.2) {k K : ℝ} (hk : |k| ≤ K) (z : Vel d × Vel d) (g : ℝ) :
    ‖c z * k * g ^ 2‖ ≤ K * (m z.2 * g ^ 2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg g)]
  calc |c z| * |k| * g ^ 2 ≤ m z.2 * K * g ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hcm z) hk (abs_nonneg _)
          ((abs_nonneg _).trans (hcm z))) (sq_nonneg _)
    _ = K * (m z.2 * g ^ 2) := by ring

/-- Bound for the integral of the potential term with a bounded multiplier. -/
private theorem norm_integral_mul_mul_sq_le {c : Vel d × Vel d → ℝ} {m : Vel d → ℝ}
    (hcm : ∀ z, |c z| ≤ m z.2) {k g : Vel d × Vel d → ℝ} {K : ℝ} (hk : ∀ z, |k z| ≤ K)
    (hint : Integrable (fun z ↦ m z.2 * g z ^ 2) volume) :
    ‖∫ z, c z * k z * g z ^ 2‖ ≤ K * ∫ z, m z.2 * g z ^ 2 := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hint.const_mul K)
    (ae_of_all _ fun z ↦ norm_mul_mul_sq_le hcm (hk z) z (g z))

namespace TransportEnergySpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (E : TransportEnergySpace d W) {T : ℝ} {c : Vel d × Vel d → ℝ}
  (hc : AEStronglyMeasurable c volume) {m : Vel d → ℝ} (hm : Continuous m)
  (hcm : ∀ z, |c z| ≤ m z.2)

/-- The transport operator commutes with velocity cutoffs. -/
theorem phaseTestTransport_phaseTestMul_cutoff (n : ℕ) (φ : phaseTestFunctions d) :
    phaseTestTransport (phaseTestMul (E.contDiff_cutoff_snd n) φ) =
      phaseTestMul (E.contDiff_cutoff_snd n) (phaseTestTransport φ) := by
  apply Subtype.ext
  funext p
  have hw : Differentiable ℝ fun z : Vel d × Vel d ↦ E.cutoff n z.2 :=
    (E.contDiff_cutoff_snd n).differentiable (by simp)
  have hφ : Differentiable ℝ φ.val := φ.property.1.differentiable (by simp)
  change transportDeriv ((fun z : Vel d × Vel d ↦ E.cutoff n z.2) * φ.val) p =
    E.cutoff n p.2 * transportDeriv φ.val p
  rw [transportDeriv_mul hw hφ, transportDeriv_velocity, zero_mul, add_zero]

include hm hcm in
/-- The potential times a velocity cutoff is bounded. -/
theorem exists_norm_potential_mul_cutoff_le (n : ℕ) :
    ∃ B, ∀ z : Vel d × Vel d, ‖c z * E.cutoff n z.2‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hm.mul (E.continuous_cutoff n).norm).bounded_above_of_compact_support
    (E.hasCompactSupport_cutoff n).norm.mul_left
  refine ⟨B, fun z ↦ ?_⟩
  rw [norm_mul, Real.norm_eq_abs (c z)]
  exact (mul_le_mul_of_nonneg_right (hcm z) (norm_nonneg _)).trans
    ((Real.le_norm_self _).trans (hB z.2))

/-- Multiplication by the cut-off potential `c(x, v) χ_n(v)` on the pivot. -/
def potentialCutoffL2 (n : ℕ) : L² →L[ℝ] L² :=
  C0Semigroup.mulL2 (fun z ↦ c z * E.cutoff n z.2)
    (hc.mul ((E.continuous_cutoff n).comp continuous_snd).aestronglyMeasurable) _
    (E.exists_norm_potential_mul_cutoff_le hm hcm n).choose_spec

/-- The cut-off potential acts by multiplication. -/
theorem coeFn_potentialCutoffL2 (n : ℕ) (g : L²) :
    (E.potentialCutoffL2 hc hm hcm n g : Vel d × Vel d → ℝ) =ᵐ[volume]
      fun z ↦ c z * E.cutoff n z.2 * g z :=
  C0Semigroup.coeFn_mulL2 _ _ _ _ g

/-- The cut-off potential paired with a cut-off function. -/
theorem inner_potentialCutoffL2 (n : ℕ) (g : L²) :
    ⟪E.potentialCutoffL2 hc hm hcm n g,
      mulVelocityL2 (E.cutoff n) (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) g⟫ =
      ∫ z, c z * E.cutoff n z.2 ^ 2 * g z ^ 2 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [E.coeFn_potentialCutoffL2 hc hm hcm n g, coeFn_mulVelocityL2 _ _ g] with z h₁ h₂
  rw [Real.inner_apply, h₁, h₂]
  ring

/-- The source of the cutoff solution: `F(t) ∘ χ_n + c χ_n f(t)`. -/
def cutoffSource (F : ℝ → StrongDual ℝ W) (u : ℝ → W) (n : ℕ) : ℝ → StrongDual ℝ W :=
  fun t ↦ (F t).comp (E.cutoffOp n) +
    E.toGelfandTriple.j (E.potentialCutoffL2 hc hm hcm n (E.toL2 (u t)))

/-- The source with the cut-off potential, applied to the cut-off solution. -/
theorem cutoffSource_apply_cutoffOp (F : ℝ → StrongDual ℝ W) (u : ℝ → W) (n : ℕ) (t : ℝ) :
    E.cutoffSource hc hm hcm F u n t (E.cutoffOp n (u t)) =
      F t (E.cutoffOp n (E.cutoffOp n (u t))) +
        ∫ z, c z * E.cutoff n z.2 ^ 2 * E.toL2 (u t) z ^ 2 := by
  simp only [cutoffSource, add_apply, ContinuousLinearMap.comp_apply,
    PDEResLib.GelfandTriple.j_apply,
    toGelfandTriple_ι, toL2_cutoffOp, inner_potentialCutoffL2]

/-- The source with the cut-off potential is square integrable in time. -/
theorem memLp_cutoffSource {F : ℝ → StrongDual ℝ W} {u : ℝ → W}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (n : ℕ) : MemLp (E.cutoffSource hc hm hcm F u n) 2 (volume.restrict (Ioo 0 T)) := by
  have h₁ := ((ContinuousLinearMap.compL ℝ W W ℝ).flip (E.cutoffOp n)).comp_memLp' hF
  have h₂ := (E.toGelfandTriple.j.comp
    ((E.potentialCutoffL2 hc hm hcm n).comp E.toL2)).comp_memLp' hu
  exact (h₁.add h₂).ae_eq (ae_of_all _ fun t ↦ rfl)

/-- The velocity cutoff of a solution solves the equation with a `W'` source and no potential. -/
theorem IsWeakSolution.cutoffOp {F : ℝ → StrongDual ℝ W} {u₀ : L²} {u : ℝ → W}
    (h : E.IsWeakSolution T c F u₀ u) (n : ℕ) :
    E.IsWeakSolution T 0 (E.cutoffSource hc hm hcm F u n)
      (mulVelocityL2 (E.cutoff n) (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) u₀)
      (fun t ↦ E.cutoffOp n (u t)) := by
  intro φ η hη hηc hτ
  have e := h (phaseTestMul (E.contDiff_cutoff_snd n) φ) η hη hηc hτ
  have h₁ (g : L²) (ψ : phaseTestFunctions d) :
      ∫ z, (mulVelocityL2 (E.cutoff n) (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) g) z *
        ψ.val z = ∫ z, g z * (phaseTestMul (E.contDiff_cutoff_snd n) ψ).val z := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulVelocityL2 (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) g]
      with z hz
    rw [hz, phaseTestMul_apply]
    ring
  have h₂ (g : L²) :
      ∫ z, (mulVelocityL2 (E.cutoff n) (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) g) z *
        transportDeriv φ.val z =
          ∫ z, g z * transportDeriv (phaseTestMul (E.contDiff_cutoff_snd n) φ).val z := by
    rw [← phaseTestTransport_apply (phaseTestMul _ φ), phaseTestTransport_phaseTestMul_cutoff]
    exact h₁ g (phaseTestTransport φ)
  have h₃ (t : ℝ) : E.cutoffSource hc hm hcm F u n t (E.ofTest φ) =
      F t (E.ofTest (phaseTestMul (E.contDiff_cutoff_snd n) φ)) +
        ∫ z, c z * E.toL2 (u t) z * (phaseTestMul (E.contDiff_cutoff_snd n) φ).val z := by
    simp only [cutoffSource, add_apply, ContinuousLinearMap.comp_apply, cutoffOp_ofTest,
      PDEResLib.GelfandTriple.j_apply, toGelfandTriple_ι, toL2_ofTest, inner_phaseTestL2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [E.coeFn_potentialCutoffL2 hc hm hcm n (E.toL2 (u t))] with z hz
    rw [hz, phaseTestMul_apply]
    ring
  simp only [toL2_cutoffOp, h₁, h₂, h₃, Pi.zero_apply, zero_mul, integral_zero, add_zero]
  exact e

include hc hm hcm in
/-- **Energy identity with a phase potential**: for a weak solution of `∂ₜf + v·∇ₓf = F + c f` with
`|c(x, v)| ≤ m(v)` and `∫₀ᵀ∫ m(v) f² < ∞`,
`‖f(t)‖² = ‖f₀‖² + 2 ∫₀ᵗ (F(f) + ∫ c f²)` for a.e. `t ∈ (0, T)`. -/
theorem IsWeakSolution.ae_energy_eq_of_damping {F : ℝ → StrongDual ℝ W} {u₀ : L²} {u : ℝ → W}
    (h : E.IsWeakSolution T c F u₀ u) (hT : 0 < T)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hDt : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun z ↦ m z.2 * E.toL2 (u t) z ^ 2) volume)
    (hD : IntegrableOn (fun t ↦ ∫ z, m z.2 * E.toL2 (u t) z ^ 2) (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖E.toL2 (u t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, (F τ (u τ) + ∫ z, c z * E.toL2 (u τ) z ^ 2) := by
  set μ := volume.restrict (Ioo (0 : ℝ) T)
  have hD' : Integrable (fun τ ↦ ∫ z, m z.2 * E.toL2 (u τ) z ^ 2) μ := hD
  obtain ⟨K, hK⟩ := E.exists_abs_cutoff_le
  obtain ⟨C, hC⟩ := E.exists_norm_cutoffOp_le
  have hC' (n : ℕ) (x : W) : ‖E.cutoffOp n x‖ ≤ max C 0 * ‖x‖ :=
    (hC n x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hQQ (n : ℕ) (x : W) :
      ‖(E.cutoffOp n).comp (E.cutoffOp n) x‖ ≤ max C 0 * max C 0 * ‖x‖ := by
    rw [ContinuousLinearMap.comp_apply, mul_assoc]
    exact (hC' n _).trans (mul_le_mul_of_nonneg_left (hC' n x) (le_max_right _ _))
  -- the cut-off potential terms
  have hbm (n : ℕ) : AEStronglyMeasurable
      (fun τ ↦ ∫ z, c z * E.cutoff n z.2 ^ 2 * E.toL2 (u τ) z ^ 2) μ := by
    simp only [← E.inner_potentialCutoffL2 hc hm hcm n]
    exact (((ContinuousLinearMap.continuous _).inner (ContinuousLinearMap.continuous _)).comp
      E.toL2.continuous).comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hbb (n : ℕ) : ∀ᵐ τ ∂μ, ‖∫ z, c z * E.cutoff n z.2 ^ 2 * E.toL2 (u τ) z ^ 2‖ ≤
      K ^ 2 * ∫ z, m z.2 * E.toL2 (u τ) z ^ 2 := by
    filter_upwards [hDt] with τ hτ
    exact norm_integral_mul_mul_sq_le hcm (k := fun z ↦ E.cutoff n z.2 ^ 2)
      (fun z ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK n z.2) 2) hτ
  have hblim : ∀ᵐ τ ∂μ, Tendsto (fun n ↦ ∫ z, c z * E.cutoff n z.2 ^ 2 * E.toL2 (u τ) z ^ 2)
      atTop (𝓝 (∫ z, c z * E.toL2 (u τ) z ^ 2)) := by
    filter_upwards [hDt] with τ hτ
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ K ^ 2 * (m z.2 * E.toL2 (u τ) z ^ 2)) (fun n ↦ ?_) (hτ.const_mul _)
      (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · exact (hc.mul
        ((((E.continuous_cutoff n).comp continuous_snd).pow 2).aestronglyMeasurable)).mul
        ((Lp.aestronglyMeasurable _).pow 2)
    · have hk : |E.cutoff n z.2 ^ 2| ≤ K ^ 2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK n z.2) 2
      exact norm_mul_mul_sq_le hcm hk z _
    · have hl := (((E.tendsto_cutoff z.2).pow 2).const_mul (c z)).mul_const (E.toL2 (u τ) z ^ 2)
      rwa [one_pow, mul_one] at hl
  have hbi (n : ℕ) : Integrable
      (fun τ ↦ ∫ z, c z * E.cutoff n z.2 ^ 2 * E.toL2 (u τ) z ^ 2) μ :=
    (hD'.const_mul _).mono' (hbm n) (hbb n)
  have hbi₀ : Integrable (fun τ ↦ ∫ z, c z * E.toL2 (u τ) z ^ 2) μ := by
    refine hD'.mono' (aestronglyMeasurable_of_tendsto_ae atTop hbm hblim) ?_
    filter_upwards [hDt] with τ hτ
    simpa using norm_integral_mul_mul_sq_le hcm (k := fun _ ↦ 1) (K := 1) (by simp) hτ
  have hai (n : ℕ) : Integrable (fun τ ↦ F τ (E.cutoffOp n (E.cutoffOp n (u τ)))) μ :=
    PDEResLib.GelfandTriple.integrable_dual_apply
      (((E.cutoffOp n).comp (E.cutoffOp n)).comp_memLp' hu) hF
  have hai₀ : Integrable (fun τ ↦ F τ (u τ)) μ :=
    PDEResLib.GelfandTriple.integrable_dual_apply hu hF
  -- the cut-off energy identities
  have hn : ∀ᵐ t ∂μ, ∀ n, ‖E.toL2 (E.cutoffOp n (u t))‖ ^ 2 =
      ‖mulVelocityL2 (E.cutoff n) (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) u₀‖ ^ 2 +
        2 * ∫ τ in 0..t, E.cutoffSource hc hm hcm F u n τ (E.cutoffOp n (u τ)) :=
    ae_all_iff.2 fun n ↦ (h.cutoffOp E hc hm hcm n).ae_energy_eq E hT
      ((E.cutoffOp n).comp_memLp' hu) (E.memLp_cutoffSource hc hm hcm hu hF n)
  filter_upwards [hn, ae_restrict_mem measurableSet_Ioo] with t htn ht
  have hsub : Ioc 0 t ⊆ Ioo 0 T := Ioc_subset_Ioo_right ht.2
  have hii {g : ℝ → ℝ} (hg : Integrable g μ) : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (IntegrableOn.mono_set hg hsub)
  have hμ : volume.restrict (Ioc 0 t) ≤ μ := Measure.restrict_mono hsub le_rfl
  have hA₃ : Tendsto (fun n ↦ ∫ τ in 0..t, F τ (E.cutoffOp n (E.cutoffOp n (u τ)))) atTop
      (𝓝 (∫ τ in 0..t, F τ (u τ))) :=
    PDEResLib.GelfandTriple.tendsto_source_pairing_intervalIntegral
      (fun n ↦ (E.cutoffOp n).comp (E.cutoffOp n)) hQQ
      (fun x ↦ tendsto_apply_apply_of_norm_le hC' (E.tendsto_cutoffOp x) (E.tendsto_cutoffOp x))
      hu hF ht
  have hA₄ : Tendsto
      (fun n ↦ ∫ τ in 0..t, ∫ z, c z * E.cutoff n z.2 ^ 2 * E.toL2 (u τ) z ^ 2) atTop
      (𝓝 (∫ τ in 0..t, ∫ z, c z * E.toL2 (u τ) z ^ 2)) := by
    simp only [intervalIntegral.integral_of_le ht.1.le]
    exact tendsto_integral_of_dominated_convergence _ (fun n ↦ (hbm n).mono_measure hμ)
      ((hD'.const_mul _).mono_measure hμ)
      (fun n ↦ ae_restrict_of_ae_restrict_of_subset hsub (hbb n))
      (ae_restrict_of_ae_restrict_of_subset hsub hblim)
  have hM (g : L²) := tendsto_mulVelocityL2 E.continuous_cutoff E.exists_abs_cutoff_le' hK
    E.tendsto_cutoff g
  have hL : Tendsto (fun n ↦ ‖E.toL2 (E.cutoffOp n (u t))‖ ^ 2) atTop
      (𝓝 (‖E.toL2 (u t)‖ ^ 2)) := by
    simp only [toL2_cutoffOp]
    exact (hM _).norm.pow 2
  rw [intervalIntegral.integral_add (hii hai₀) (hii hbi₀)]
  refine tendsto_nhds_unique hL (Tendsto.congr (fun n ↦ ?_)
    (((hM u₀).norm.pow 2).add ((hA₃.add hA₄).const_mul 2)))
  rw [htn n]
  simp only [E.cutoffSource_apply_cutoffOp hc hm hcm]
  rw [intervalIntegral.integral_add (hii (hai n)) (hii (hbi n))]

include hc in
/-- **Energy identity with a bounded phase potential** `|c| ≤ C`:
`‖f(t)‖² = ‖f₀‖² + 2 ∫₀ᵗ (F(f) + ∫ c f²)` for a.e. `t ∈ (0, T)`. -/
theorem IsWeakSolution.ae_energy_eq_of_bounded_damping {F : ℝ → StrongDual ℝ W} {u₀ : L²}
    {u : ℝ → W} (h : E.IsWeakSolution T c F u₀ u) (hT : 0 < T)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {C : ℝ} (hC : ∀ z, |c z| ≤ C) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖E.toL2 (u t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, (F τ (u τ) + ∫ z, c z * E.toL2 (u τ) z ^ 2) := by
  have hsq (g : L²) : ∫ z, C * g z ^ 2 = C * ‖g‖ ^ 2 := by
    rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [Real.inner_apply, sq]
  refine h.ae_energy_eq_of_damping E hc (m := fun _ ↦ C) continuous_const hC hT hu hF
    (ae_of_all _ fun t ↦ (Lp.memLp _).integrable_sq.const_mul C) ?_
  simp only [hsq]
  exact ((E.toL2.comp_memLp' hu).integrable_norm_pow two_ne_zero).const_mul C

end TransportEnergySpace

end KineticTheory
