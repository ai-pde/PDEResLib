import PDEResLib.KineticTheory.Transport.LinearCauchy.WeakSolution
import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.DualityExistence

/-!
# Existence of weak solutions by duality (kinetic layer)

The kinetic layer of the duality existence method (Lions' transposition method): a weak solution
`f ∈ L²((0, T) × phase space, dt ⊗ ν)` of the linear kinetic Cauchy problem

  `∂ₜ f + v · ∇ₓ f = L(t) f + S`,   `f(0) = f₀`

(`LinearCauchy.IsWeakSolution`) exists as soon as the adjoint problem satisfies a backward energy
inequality in `L²(ν)`: for every test function `ψ` (smooth, compactly supported, time support in
`(−∞, T)`) and every `t ∈ [0, T]`,

  `∫ ψ(t)² dν + α ∫ₜᵀ N ψ ≤ λ ∫ₜᵀ ∫ ψ² dν ds + 2 ∫ₜᵀ ∫ (P†ψ) ψ dν ds`,

with `P†ψ = −∂ₜψ − v · ∇ₓψ − L*(t) ψ` (`LinearCauchy.formalAdjoint`) and a dissipation `N ≥ 0`,
and the data functional is bounded by `M (‖ψ(0)‖_{L²(ν)} + (α ∫₀ᵀ N ψ)^{1/2})`.

The proof applies the time layer (`TimeDependent.exists_inner_eq_of_backward_energy_le`) with
`H = L²(ν)`, the time profile `t ↦ [ψ(t, ·)]` (continuous by
`TimeDependent.continuous_sectionLp_of_hasCompactSupport`) and the adjoint image
`t ↦ [P†ψ(t, ·)]`, an element of `L²(0, T; L²(ν))` through `TimeDependent.lpUncurry`; the Bochner
solution is turned back into a function `f(t, x, v)` by `lpUncurry`, and the Bochner pairing into
the iterated integral of `IsWeakSolution` by `TimeDependent.integral_inner_lpUncurry_symm_real`.

## Main results

* `LinearCauchy.exists_integral_mul_formalAdjoint_eq`: for any linear data functional `ℓ` bounded
  as above there is `f ∈ L²` with `∫₀ᵀ ∫ f P†ψ dν dt = ℓ ψ` for all test functions `ψ`.
* `LinearCauchy.exists_isWeakSolution_of_adjoint_estimate`: existence of a weak solution with
  `‖f‖_{L²} ≤ 2 K M`, `K = backwardEnergyConst 0 T λ`.
* `LinearCauchy.exists_isWeakSolution_of_memLp`: the case `f₀ ∈ L²(ν)`, `S = 0`, with
  `M = ‖f₀‖_{L²(ν)}`.

## Implementation notes

* `ν` is any measure on phase space that is finite on compact sets (`volume`, or
  `volume.withDensity w` with `w` locally integrable); see `WeakSolution.lean` for the meaning of
  the weak formulation for weighted `ν`.
* `L*(t)` is an arbitrary map on phase-space functions; it needs to be linear only on test
  functions and only for `t ∈ (0, T)`, and `(t, x, v) ↦ (L*(t) ψ(t, ·))(x, v)` must be in
  `L²((0, T) × phase space)` (this includes measurability).

## References

* J.-L. Lions, *Équations différentielles opérationnelles et problèmes aux limites*, 1961.
* R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *Uncertainty principle and kinetic
  equations*, J. Funct. Anal. 255 (2008), Prop. 8.1;
  *Global existence and full regularity of the Boltzmann equation without angular cutoff*,
  Comm. Math. Phys. 304 (2011), Thm. 4.2.
-/

open MeasureTheory Set PDEResLib.TimeDependent

open scoped RealInnerProductSpace ENNReal Interval

noncomputable section

namespace KineticTheory.LinearCauchy

variable {d : ℕ} {ν : Measure (Vel d × Vel d)} [IsFiniteMeasureOnCompacts ν]

omit [IsFiniteMeasureOnCompacts ν] in
/-- If `g` belongs to $L^2$ with respect to `ν` and `h` belongs to $L^2$ with respect to `ν`, then
`⟪hg.toLp g, hh.toLp h⟫` is the integral `∫ p, g p * h p ∂ν`. -/
private theorem inner_toLp {g h : Vel d × Vel d → ℝ} (hg : MemLp g 2 ν) (hh : MemLp h 2 ν) :
    ⟪hg.toLp g, hh.toLp h⟫ = ∫ p, g p * h p ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with p h1 h2
  rw [h1, h2, Real.inner_apply]

/-- `‖[ψ(t, ·)]‖²_{L²(ν)} = ∫ ψ(t, ·)² dν` for a test function `ψ`. -/
private theorem norm_sectionLp_sq {I : Set ℝ} {ψ : ℝ × (Vel d × Vel d) → ℝ}
    (hψ : IsTimeTestFunction I ψ) (t : ℝ) :
    ‖sectionLp 2 ν ψ t‖ ^ 2 = ∫ p, ψ (t, p) ^ 2 ∂ν := by
  have hm : MemLp (fun p ↦ ψ (t, p)) 2 ν :=
    memLp_prodMk_left_of_hasCompactSupport hψ.1.continuous hψ.2.1 t
  simp_rw [sectionLp_of_memLp hm, ← real_inner_self_eq_norm_sq, inner_toLp hm hm, sq]

/-- **Existence by duality, general data functional.** If `L*(t)` is linear on test functions for
`t ∈ (0, T)`, `L*(t) ψ(t, ·)` is in `L²`, the adjoint backward energy inequality holds and the
linear functional `ℓ` on test functions satisfies
`|ℓ ψ| ≤ M (‖ψ(0)‖_{L²(ν)} + (α ∫₀ᵀ N ψ)^{1/2})`, then there is `f ∈ L²((0, T) × phase space)`
with `‖f‖ ≤ 2 K M` (`K = backwardEnergyConst 0 T λ`) and `∫₀ᵀ ∫ f P†ψ dν dt = ℓ ψ` for every test
function `ψ`, the pairing being absolutely convergent. -/
theorem exists_integral_mul_formalAdjoint_eq {T α lam M : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hM : 0 ≤ M) (Ladj : ℝ → (Vel d × Vel d → ℝ) → Vel d × Vel d → ℝ)
    (hadd : ∀ t ∈ Ioo 0 T, ∀ φ₁ φ₂, IsTestFunction φ₁ → IsTestFunction φ₂ →
      Ladj t (φ₁ + φ₂) = Ladj t φ₁ + Ladj t φ₂)
    (hsmul : ∀ t ∈ Ioo 0 T, ∀ (c : ℝ) φ, IsTestFunction φ → Ladj t (c • φ) = c • Ladj t φ)
    (hL : ∀ ψ, IsTimeTestFunction (Iio T) ψ → MemLp (fun q ↦ Ladj q.1 (fun p ↦ ψ (q.1, p)) q.2)
      2 ((volume.restrict (Ioo 0 T)).prod ν))
    (N : (ℝ × (Vel d × Vel d) → ℝ) → ℝ → ℝ)
    (hN : ∀ ψ, IsTimeTestFunction (Iio T) ψ → ∀ s ∈ Icc 0 T, 0 ≤ N ψ s)
    (hE : ∀ ψ, IsTimeTestFunction (Iio T) ψ → ∀ t ∈ Icc 0 T,
      (∫ p, ψ (t, p) ^ 2 ∂ν) + α * (∫ s in t..T, N ψ s) ≤
        lam * (∫ s in t..T, ∫ p, ψ (s, p) ^ 2 ∂ν) +
          2 * ∫ s in t..T, ∫ p, formalAdjoint Ladj ψ (s, p) * ψ (s, p) ∂ν)
    (ℓ : timeTestFunctions d (Iio T) →ₗ[ℝ] ℝ)
    (hℓ : ∀ ψ : timeTestFunctions d (Iio T), |ℓ ψ| ≤
      M * (√(∫ p, (ψ : ℝ × (Vel d × Vel d) → ℝ) (0, p) ^ 2 ∂ν) + √(α * ∫ s in (0)..T, N ψ s))) :
    ∃ f : ℝ → Vel d × Vel d → ℝ,
      MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod ν) ∧
      (eLpNorm (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod ν)).toReal ≤
        2 * backwardEnergyConst 0 T lam * M ∧
      ∀ ψ : timeTestFunctions d (Iio T),
        Integrable (fun q ↦ f q.1 q.2 * formalAdjoint Ladj ψ q)
            ((volume.restrict (Ioo 0 T)).prod ν) ∧
          ∫ t in Ioo 0 T, ∫ p, f t p * formalAdjoint Ladj ψ (t, p) ∂ν = ℓ ψ := by
  have : IsSeparable ν := isSeparable_of_sigmaFinite _
  set μ := volume.restrict (Ioo (0 : ℝ) T)
  set U := lpUncurry ℝ (E := ℝ) (μ := μ) (ν := ν) (p := 2) ENNReal.ofNat_ne_top
  have hP : ∀ ψ : timeTestFunctions d (Iio T), MemLp (formalAdjoint Ladj ψ) 2 (μ.prod ν) := fun ψ ↦
    (memLp_transportAdjoint ψ.property 2 _).sub (hL ψ ψ.property)
  have hfst : ∀ᵐ q ∂(μ.prod ν), q.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  -- the adjoint image `t ↦ [P†ψ(t, ·)]` in `L²(0, T; L²(ν))`
  let Pstar : timeTestFunctions d (Iio T) →ₗ[ℝ] Lp (Lp ℝ 2 ν) 2 μ :=
    { toFun := fun ψ ↦ U.symm ((hP ψ).toLp _)
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← map_add, ← MemLp.toLp_add]
        refine congrArg U.symm (MemLp.toLp_congr _ _ ?_)
        filter_upwards [hfst] with q hq
        exact formalAdjoint_add ψ₁.property ψ₂.property (hadd q.1 hq)
      map_smul' := fun c ψ ↦ by
        rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]
        refine congrArg U.symm (MemLp.toLp_congr _ _ ?_)
        filter_upwards [hfst] with q hq
        exact formalAdjoint_smul ψ.property c (hsmul q.1 hq) }
  have hPstar : ∀ ψ : timeTestFunctions d (Iio T), ∀ᵐ s ∂μ, (Pstar ψ s : Vel d × Vel d → ℝ) =ᵐ[ν]
      fun p ↦ formalAdjoint Ladj ψ (s, p) := fun ψ ↦ by
    filter_upwards [lpUncurry_symm_apply_ae ℝ ENNReal.ofNat_ne_top ((hP ψ).toLp _),
      Measure.ae_ae_of_ae_prod (hP ψ).coeFn_toLp] with s h1 h2
    exact h1.trans h2
  -- the time profile `t ↦ [ψ(t, ·)]`
  have hsec : ∀ (ψ : timeTestFunctions d (Iio T)) (s : ℝ),
      (sectionLp 2 ν ψ.val s : Vel d × Vel d → ℝ) =ᵐ[ν] fun p ↦ ψ.val (s, p) := fun ψ s ↦ by
    rw [sectionLp_of_memLp
      (memLp_prodMk_left_of_hasCompactSupport ψ.property.1.continuous ψ.property.2.1 s)]
    exact MemLp.coeFn_toLp _
  have hinner : ∀ ψ : timeTestFunctions d (Iio T), ∀ t ∈ Icc 0 T,
      ∫ s in t..T, ⟪(Pstar ψ : ℝ → Lp ℝ 2 ν) s, sectionLp 2 ν ψ.val s⟫ =
        ∫ s in t..T, ∫ p, formalAdjoint Ladj ψ (s, p) * ψ.val (s, p) ∂ν :=
      fun ψ t ht ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hPstar ψ),
      compl_mem_ae_iff.2 (measure_singleton T)] with s hs hsT hsI
    rw [uIoc_of_le ht.2] at hsI
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hs ⟨ht.1.trans_lt hsI.1, lt_of_le_of_ne hsI.2 hsT⟩, hsec ψ s] with p h1 h2
    rw [h1, h2, Real.inner_apply]
  obtain ⟨G, hG, hGn⟩ := exists_inner_eq_of_backward_energy_le hT hα hM
    (fun ψ : timeTestFunctions d (Iio T) ↦ sectionLp 2 ν ψ.val) Pstar
    (fun ψ : timeTestFunctions d (Iio T) ↦ N ψ)
    (fun ψ ↦ (continuous_sectionLp_of_hasCompactSupport ψ.property.1.continuous
      ψ.property.2.1).continuousOn)
    (fun ψ ↦ hN ψ ψ.property)
    (fun ψ t ht ↦ by
      rw [norm_sectionLp_sq ψ.property, hinner ψ t ht,
        intervalIntegral.integral_congr fun s _ ↦ norm_sectionLp_sq (ν := ν) ψ.property s]
      exact hE ψ ψ.property t ht)
    ℓ (fun ψ ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sectionLp_sq ψ.property]
      exact hℓ ψ)
  -- back to a function of `(t, x, v)`
  set g := U G
  refine ⟨fun t p ↦ g (t, p), Lp.memLp g, ?_, fun ψ ↦ ⟨(Lp.memLp g).integrable_mul (hP ψ), ?_⟩⟩
  · change (eLpNorm g 2 (μ.prod ν)).toReal ≤ _
    rwa [← Lp.norm_def, LinearIsometryEquiv.norm_map]
  · rw [← hG ψ, L2.inner_def, show G = U.symm g from (U.symm_apply_apply G).symm]
    exact (integral_inner_lpUncurry_symm_real g (hPstar ψ)).symm

/-- **Existence of a weak solution by duality** (Lions' transposition method; AMUXY 2008 JFA
Prop. 8.1, AMUXY 2011 CMP Thm. 4.2, existence part). If `L*(t)` is linear on test functions for
`t ∈ (0, T)`, `L*(t) ψ(t, ·) ∈ L²((0, T) × phase space)`, the adjoint problem satisfies the
backward energy inequality

  `∫ ψ(t)² dν + α ∫ₜᵀ N ψ ≤ λ ∫ₜᵀ ∫ ψ² dν ds + 2 ∫ₜᵀ ∫ (P†ψ) ψ dν ds`,   `t ∈ [0, T]`,

and the data satisfy `|∫ f₀ ψ(0) dν + ∫₀ᵀ ∫ S ψ dν dt| ≤ M (‖ψ(0)‖_{L²(ν)} + (α ∫₀ᵀ N ψ)^{1/2})`,
then the Cauchy problem `∂ₜ f + v · ∇ₓ f = L(t) f + S`, `f(0) = f₀` has a weak solution
`f ∈ L²((0, T) × phase space)` with `‖f‖ ≤ 2 K M`, `K = backwardEnergyConst 0 T λ`. The data
need only pair integrably with test functions. Uniqueness and further regularity are not
claimed (they do not follow from this argument). -/
theorem exists_isWeakSolution_of_adjoint_estimate {T α lam M : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hM : 0 ≤ M) (Ladj : ℝ → (Vel d × Vel d → ℝ) → Vel d × Vel d → ℝ)
    (hadd : ∀ t ∈ Ioo 0 T, ∀ φ₁ φ₂, IsTestFunction φ₁ → IsTestFunction φ₂ →
      Ladj t (φ₁ + φ₂) = Ladj t φ₁ + Ladj t φ₂)
    (hsmul : ∀ t ∈ Ioo 0 T, ∀ (c : ℝ) φ, IsTestFunction φ → Ladj t (c • φ) = c • Ladj t φ)
    (hL : ∀ ψ, IsTimeTestFunction (Iio T) ψ → MemLp (fun q ↦ Ladj q.1 (fun p ↦ ψ (q.1, p)) q.2)
      2 ((volume.restrict (Ioo 0 T)).prod ν))
    (N : (ℝ × (Vel d × Vel d) → ℝ) → ℝ → ℝ)
    (hN : ∀ ψ, IsTimeTestFunction (Iio T) ψ → ∀ s ∈ Icc 0 T, 0 ≤ N ψ s)
    (hE : ∀ ψ, IsTimeTestFunction (Iio T) ψ → ∀ t ∈ Icc 0 T,
      (∫ p, ψ (t, p) ^ 2 ∂ν) + α * (∫ s in t..T, N ψ s) ≤
        lam * (∫ s in t..T, ∫ p, ψ (s, p) ^ 2 ∂ν) +
          2 * ∫ s in t..T, ∫ p, formalAdjoint Ladj ψ (s, p) * ψ (s, p) ∂ν)
    (S : ℝ → Vel d × Vel d → ℝ) (f₀ : Vel d × Vel d → ℝ)
    (hf₀ : ∀ ψ, IsTimeTestFunction (Iio T) ψ → Integrable (fun p ↦ f₀ p * ψ (0, p)) ν)
    (hS : ∀ ψ, IsTimeTestFunction (Iio T) ψ →
      Integrable (fun q ↦ S q.1 q.2 * ψ q) ((volume.restrict (Ioo 0 T)).prod ν))
    (hdata : ∀ ψ, IsTimeTestFunction (Iio T) ψ →
      |(∫ p, f₀ p * ψ (0, p) ∂ν) + ∫ t in Ioo 0 T, ∫ p, S t p * ψ (t, p) ∂ν| ≤
        M * (√(∫ p, ψ (0, p) ^ 2 ∂ν) + √(α * ∫ s in (0)..T, N ψ s))) :
    ∃ f : ℝ → Vel d × Vel d → ℝ,
      MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod ν) ∧
      (eLpNorm (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod ν)).toReal ≤
        2 * backwardEnergyConst 0 T lam * M ∧
      IsWeakSolution ν Ladj S f₀ f T := by
  let ℓ : timeTestFunctions d (Iio T) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ ↦ (∫ p, f₀ p * (ψ : ℝ × (Vel d × Vel d) → ℝ) (0, p) ∂ν) +
        ∫ q, S q.1 q.2 * (ψ : ℝ × (Vel d × Vel d) → ℝ) q ∂((volume.restrict (Ioo 0 T)).prod ν)
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        rw [integral_add (hf₀ _ ψ₁.property) (hf₀ _ ψ₂.property),
          integral_add (hS _ ψ₁.property) (hS _ ψ₂.property)]
        ring
      map_smul' := fun c ψ ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm _ c, integral_const_mul]
        ring }
  have hℓ : ∀ ψ : timeTestFunctions d (Iio T), ℓ ψ = (∫ p, f₀ p * ψ.val (0, p) ∂ν) +
      ∫ t in Ioo 0 T, ∫ p, S t p * ψ.val (t, p) ∂ν := fun ψ ↦ by
    simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [integral_prod _ (hS _ ψ.property)]
  obtain ⟨f, hf, hfn, hw⟩ := exists_integral_mul_formalAdjoint_eq hT hα hM Ladj hadd hsmul hL N
    hN hE ℓ fun ψ ↦ (hℓ ψ).symm ▸ hdata ψ ψ.property
  exact ⟨f, hf, hfn, fun ψ hψ ↦ ⟨(hw ⟨ψ, hψ⟩).1, (hw ⟨ψ, hψ⟩).2.trans (hℓ ⟨ψ, hψ⟩)⟩⟩

/-- **Existence by duality for square-integrable initial data**: under the hypotheses of
`exists_isWeakSolution_of_adjoint_estimate` on the operator, every `f₀ ∈ L²(ν)` is the initial
datum of a weak solution of `∂ₜ f + v · ∇ₓ f = L(t) f` with `‖f‖_{L²} ≤ 2 K ‖f₀‖_{L²(ν)}`,
`K = backwardEnergyConst 0 T λ`. -/
theorem exists_isWeakSolution_of_memLp {T α lam : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (Ladj : ℝ → (Vel d × Vel d → ℝ) → Vel d × Vel d → ℝ)
    (hadd : ∀ t ∈ Ioo 0 T, ∀ φ₁ φ₂, IsTestFunction φ₁ → IsTestFunction φ₂ →
      Ladj t (φ₁ + φ₂) = Ladj t φ₁ + Ladj t φ₂)
    (hsmul : ∀ t ∈ Ioo 0 T, ∀ (c : ℝ) φ, IsTestFunction φ → Ladj t (c • φ) = c • Ladj t φ)
    (hL : ∀ ψ, IsTimeTestFunction (Iio T) ψ → MemLp (fun q ↦ Ladj q.1 (fun p ↦ ψ (q.1, p)) q.2)
      2 ((volume.restrict (Ioo 0 T)).prod ν))
    (N : (ℝ × (Vel d × Vel d) → ℝ) → ℝ → ℝ)
    (hN : ∀ ψ, IsTimeTestFunction (Iio T) ψ → ∀ s ∈ Icc 0 T, 0 ≤ N ψ s)
    (hE : ∀ ψ, IsTimeTestFunction (Iio T) ψ → ∀ t ∈ Icc 0 T,
      (∫ p, ψ (t, p) ^ 2 ∂ν) + α * (∫ s in t..T, N ψ s) ≤
        lam * (∫ s in t..T, ∫ p, ψ (s, p) ^ 2 ∂ν) +
          2 * ∫ s in t..T, ∫ p, formalAdjoint Ladj ψ (s, p) * ψ (s, p) ∂ν)
    {f₀ : Vel d × Vel d → ℝ} (hf₀ : MemLp f₀ 2 ν) :
    ∃ f : ℝ → Vel d × Vel d → ℝ,
      MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod ν) ∧
      (eLpNorm (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod ν)).toReal ≤
        2 * backwardEnergyConst 0 T lam * (eLpNorm f₀ 2 ν).toReal ∧
      IsWeakSolution ν Ladj 0 f₀ f T := by
  have hψ0 : ∀ ψ, IsTimeTestFunction (Iio T) ψ → MemLp (fun p ↦ ψ (0, p)) 2 ν := fun ψ hψ ↦
    memLp_prodMk_left_of_hasCompactSupport hψ.1.continuous hψ.2.1 0
  refine exists_isWeakSolution_of_adjoint_estimate hT hα ENNReal.toReal_nonneg Ladj hadd hsmul
    hL N hN hE 0 f₀ (fun ψ hψ ↦ hf₀.integrable_mul (hψ0 ψ hψ)) (fun _ _ ↦ by simp)
    fun ψ hψ ↦ ?_
  have hCS := abs_real_inner_le_norm (hf₀.toLp f₀) ((hψ0 ψ hψ).toLp _)
  have h2 : ‖(hψ0 ψ hψ).toLp _‖ = √(∫ p, ψ (0, p) ^ 2 ∂ν) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_toLp]
    simp_rw [sq]
  rw [inner_toLp, Lp.norm_toLp, h2] at hCS
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
  refine hCS.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    ENNReal.toReal_nonneg)

end KineticTheory.LinearCauchy
