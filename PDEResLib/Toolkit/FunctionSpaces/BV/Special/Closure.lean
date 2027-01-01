import PDEResLib.Toolkit.FunctionSpaces.BV.Special.SBV
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.DunfordPettis

/-!
# The closure theorem for `SBV` in dimension one

Let `Ω ⊆ ℝ` be a bounded open set and `wₙ ∈ SBV(Ω; F)` with `wₙ → u` in `L¹(Ω)`. If the variations
are bounded, every `wₙ` has at most `N` jumps and the absolutely continuous parts of the gradients
are uniformly integrable, then `u ∈ SBV(Ω; F)`, `u` has at most `N` jumps, and the absolutely
continuous parts converge weakly in `L¹(Ω)` to that of `u`.

Without the bound on the jumps this fails: every function is a limit of step functions. The theorem
in higher dimensions (Ambrosio's closure theorem) is not proved here.

## Main results

* `PDEResLib.MemBV.ofCLM_acGradient_ae_eq`: the absolutely continuous part of the gradient, read off
  from a representation of the gradient by a density for `μ + s` with `s` singular to `μ`.
* `PDEResLib.MemSBV.exists_atoms`: the gradient of a special function on the line with at most `N`
  jumps, as a density and `N` atoms.
* `PDEResLib.memSBV_of_gradFunctional_eq`: conversely, such a gradient belongs to a special
  function.
* `PDEResLib.memSBV_of_tendsto_real`: **the closure theorem**.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Reading off the absolutely continuous part -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {u : E → F}

/-- **The absolutely continuous part from a representation**: if the gradient of `u` is `g (μ + s)`
on `Ω` with `s` singular to `μ`, then the absolutely continuous part has density `g`. -/
theorem MemBV.ofCLM_acGradient_ae_eq (hu : MemBV μ Ω u) {s : Measure E} [IsFiniteMeasure s]
    (hs : s ⟂ₘ μ) {g : E → HSHom E F} (hg : IntegrableOn g Ω (μ + s))
    (h : ∀ Φ : 𝓓(Ω, HSHom E F),
      ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ = -∫ x in Ω, ⟪g x, Φ x⟫ ∂(μ + s)) :
    (fun x ↦ HSHom.ofCLM E F (acGradient μ Ω u x)) =ᵐ[μ.restrict Ω] g := by
  have hmΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hfc : IsFiniteMeasureOnCompacts (μ + s) := ⟨fun K hK ↦ by
    rw [add_apply]
    exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, measure_lt_top s K⟩⟩
  set ν := μ + s
  have hV : variationMeasure μ Ω u = (ν.restrict Ω).withDensity fun x ↦ ‖g x‖ₑ :=
    variationMeasure_eq_withDensity hu.locallyIntegrableOn hg h
  have hle : μ.restrict Ω ≤ ν.restrict Ω :=
    Measure.restrict_mono_measure (Measure.le_add_right le_rfl) _
  -- the polar decomposition
  have hgm : AEMeasurable (fun x ↦ ‖g x‖ₑ) (ν.restrict Ω) := hg.aestronglyMeasurable.eNorm
  have hgt : ∀ᵐ x ∂ν.restrict Ω, ‖g x‖ₑ < ⊤ := .of_forall fun x ↦ eNorm_lt_top
  have hpol : (fun x ↦ ‖g x‖ • gradDensity μ Ω u x) =ᵐ[ν.restrict Ω] g := by
    have hgi : IntegrableOn (fun x ↦ ‖g x‖ • gradDensity μ Ω u x) Ω ν := by
      have h1 := hu.integrable_gradDensity
      rw [hV, integrable_withDensity_iff_integrable_smul₀' hgm hgt] at h1
      simpa only [toReal_eNorm, IntegrableOn] using h1
    refine ae_eq_of_forall_integral_inner_testFunction hgi hg fun Φ ↦ ?_
    have h1 := (hu.integral_inner_fieldDiv_eq Φ).symm.trans (h Φ)
    rw [neg_inj, hV, integral_withDensity_eq_integral_toReal_smul₀ hgm hgt] at h1
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [toReal_eNorm, real_inner_smul_left, smul_eq_mul]
  -- the density of the absolutely continuous part
  have hrn : (variationMeasure μ Ω u).rnDeriv μ =ᵐ[μ.restrict Ω] fun x ↦ ‖g x‖ₑ := by
    have hgμ : AEMeasurable (fun x ↦ ‖g x‖ₑ) (μ.restrict Ω) := hgm.mono_measure hle
    have h1 := Measure.eq_rnDeriv₀ (μ := variationMeasure μ Ω u) (ν := μ)
      (s := (s.restrict Ω).withDensity fun x ↦ ‖g x‖ₑ)
      (f := (Ω : Set E).indicator fun x ↦ ‖g x‖ₑ) ((aemeasurable_indicator_iff hmΩ).2 hgμ)
      (hs.mono_ac ((withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous) .rfl) (by
        rw [hV, withDensity_indicator hmΩ, Measure.restrict_add, withDensity_add_measure, add_comm])
    filter_upwards [ae_restrict_of_ae (s := (Ω : Set E)) h1, ae_restrict_mem hmΩ] with x hx hxΩ
    rw [← hx, indicator_of_mem hxΩ]
  filter_upwards [hrn, ae_mono hle hpol] with x hx hx'
  rw [ofCLM_acGradient, hx, toReal_eNorm, hx']

end General

/-! ### Gradients with finitely many atoms -/

/-- The integral over a finite set. -/
private theorem setIntegral_finset (σ : Measure ℝ) [IsFiniteMeasure σ] (S : Finset ℝ)
    (G : ℝ → ℝ) : ∫ x in (S : Set ℝ), G x ∂σ = ∑ x ∈ S, σ.real {x} • G x := by
  conv_lhs => rw [← biUnion_of_singleton (S : Set ℝ)]
  refine (integral_biUnion_finset S (fun x _ ↦ measurableSet_singleton x)
    (fun x _ y _ hxy ↦ disjoint_singleton.2 hxy) fun x _ ↦ ?_).trans
      (Finset.sum_congr rfl fun x _ ↦ integral_singleton G x)
  exact integrableOn_singleton eNorm_lt_top.ne (measure_lt_top σ _)

/-- A subfamily of a uniformly integrable family is uniformly integrable. -/
private theorem uniformIntegrable_comp {α β : Type*} [MeasurableSpace α] [NormedAddCommGroup β]
    {ν : Measure α} {f : ℕ → α → β} (hf : UniformIntegrable f 1 ν) (ns : ℕ → ℕ) :
    UniformIntegrable (fun n ↦ f (ns n)) 1 ν := by
  obtain ⟨h2, h3⟩ := hf
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ ↦ bot_le) fun ε ↦ iSup_le fun n ↦ le_iSup (fun i ↦ ⨆ (s : Set α) (_ : ν s ≤ ε),
      eLpNorm (f i) 1 (ν.restrict s)) (ns n), (iSup_le fun n ↦ le_iSup _ (ns n)).trans_lt h3⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens ℝ} {u : ℝ → F}

/-- A family indexed by a finite set with at most `N` elements can be indexed by `Fin N`, if it is
continued by zero at a fixed point `x₀`. -/
private theorem exists_fin_sum_eq {α V : Type*} [Zero V] {J : Finset α} {N : ℕ} (hJ : J.card ≤ N)
    (c : α → V) (x₀ : α) : ∃ (p : Fin N → α) (c' : Fin N → V),
      (∀ i, p i = x₀ ∧ c' i = 0 ∨ p i ∈ J ∧ c' i = c (p i)) ∧
      ∀ G : V → α → ℝ, (∀ x, G 0 x = 0) → ∑ i, G (c' i) (p i) = ∑ x ∈ J, G (c x) x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin N) (by simpa using hJ)
  refine ⟨Function.extend e (↑) fun _ ↦ x₀, Function.extend e (fun x ↦ c x) 0, fun i ↦ ?_,
    fun G hG ↦ ?_⟩
  · by_cases hi : ∃ x, e x = i
    · obtain ⟨x, rfl⟩ := hi
      exact .inr (by simp [e.injective.extend_apply])
    · exact .inl (by simp [Function.extend_apply' _ _ _ hi])
  · rw [← Finset.sum_coe_sort J]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi ↦ ?_) fun x ↦ ?_).symm
    · rw [Function.extend_apply' _ (0 : Fin N → V) _ hi, Pi.zero_apply, hG]
    · simp only [e.injective.extend_apply]

/-- **The gradient of a special function on the line with at most `N` jumps** is a density plus `N`
atoms, of size at most `|Du|(Ω)`. -/
theorem MemSBV.exists_atoms {w : ℝ → F} (hw : MemSBV volume Ω w) {N : ℕ}
    (hN : (jumpSet volume w ∩ Ω).encard ≤ N) {M : ℝ} (hM : 0 ≤ M)
    (hv : variation volume Ω w ≤ ENNReal.ofReal M) :
    ∃ (p : Fin N → ℝ) (c : Fin N → HSHom ℝ F), (∀ i, p i ∈ insert 0 (Ω : Set ℝ)) ∧
      (∀ i, ‖c i‖ ≤ M) ∧ ∀ Φ : 𝓓(Ω, HSHom ℝ F), gradFunctional volume Ω w Φ =
        (∫ x in Ω, ⟪HSHom.ofCLM ℝ F (acGradient volume Ω w x), Φ x⟫) + ∑ i, ⟪c i, Φ (p i)⟫ := by
  obtain ⟨hwB, hc⟩ := memSBV_iff_cantorVariation_eq_zero_real.1 hw
  set J := jumpSet volume w ∩ Ω
  have hJf : J.Finite := finite_of_encard_le_coe hN
  set σ := singularVariation volume Ω w
  have hσV : σ ≤ variationMeasure volume Ω w := singularVariation_le
  have hσt : ∀ A, σ A ≤ ENNReal.ofReal M := fun A ↦
    (hσV A).trans ((measure_mono (subset_univ A)).trans
      ((variationMeasure_univ hwB.locallyIntegrableOn).trans_le hv))
  have hσf : IsFiniteMeasure σ := ⟨(hσt univ).trans_lt ENNReal.ofReal_lt_top⟩
  have hσJ : σ.restrict J = σ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    exact Measure.restrict_eq_zero.1 hc
  set g := gradDensity volume Ω w
  have hcard : hJf.toFinset.card ≤ N := by
    exact_mod_cast (hJf.encard_eq_coe_toFinset_card).symm.trans_le hN
  obtain ⟨p, c, hpc, hsum⟩ := exists_fin_sum_eq hcard (fun x ↦ σ.real {x} • g x) 0
  refine ⟨p, c, fun i ↦ (hpc i).imp (·.1) fun h ↦ (hJf.mem_toFinset.1 h.1).2, fun i ↦ ?_,
    fun Φ ↦ ?_⟩
  · rcases hpc i with ⟨-, h⟩ | ⟨-, h⟩
    · rwa [h, norm_zero]
    · rw [h, norm_smul, Real.norm_of_nonneg measureReal_nonneg]
      by_cases h0 : σ {p i} = 0
      · rwa [measureReal_def, h0, ENNReal.toReal_zero, zero_mul]
      · obtain ⟨_, rfl, hg1⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h0
          (ae_restrict_of_ae (hσV.absolutelyContinuous.ae_le hwB.norm_gradDensity))
        rw [hg1, mul_one]
        exact ENNReal.toReal_le_of_le_ofReal hM (hσt _)
  · rw [gradFunctional_apply hwB.locallyIntegrableOn, hwB.setIntegral_inner_fieldDiv_eq_add,
      neg_neg, hsum (fun c x ↦ ⟪c, Φ x⟫) fun x ↦ inner_zero_left _]
    congr 1
    change ∫ x, ⟪g x, Φ x⟫ ∂σ = _
    conv_lhs => rw [← hσJ, ← hJf.coe_toFinset]
    refine (setIntegral_finset σ hJf.toFinset _).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [real_inner_smul_left, smul_eq_mul]

/-- If the gradient of `u` has a density `g` with respect to the sum of Lebesgue measure and a
finite measure on a finite set `S`, then `u` is a special function, whose jumps are in `S`. -/
private theorem memSBV_of_setIntegral_inner_fieldDiv_eq (hu : MemLp u 1 (volume.restrict Ω))
    {s : Measure ℝ} [IsFiniteMeasure s] {S : Finset ℝ} (hsS : s (S : Set ℝ)ᶜ = 0)
    {g : ℝ → HSHom ℝ F} (hg : IntegrableOn g Ω (volume + s)) (h : ∀ Φ : 𝓓(Ω, HSHom ℝ F),
      ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ = -∫ x in Ω, ⟪g x, Φ x⟫ ∂(volume + s)) :
    MemSBV volume Ω u ∧ jumpSet volume u ∩ Ω ⊆ S ∧
      (fun x ↦ HSHom.ofCLM ℝ F (acGradient volume Ω u x)) =ᵐ[volume.restrict Ω] g := by
  have hloc : LocallyIntegrableOn u Ω volume := locallyIntegrableOn_of_memLp_restrict hu le_rfl
  have hfc : IsFiniteMeasureOnCompacts (volume + s) := ⟨fun K hK ↦ by
    rw [add_apply]
    exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, measure_lt_top s K⟩⟩
  have hs : s ⟂ₘ (volume : Measure ℝ) :=
    ⟨(S : Set ℝ)ᶜ, S.measurableSet.compl, hsS, by
      rw [compl_compl]; exact S.finite_toSet.measure_zero _⟩
  have hV : variationMeasure volume Ω u = ((volume + s).restrict Ω).withDensity fun x ↦ ‖g x‖ₑ :=
    MemBV.variationMeasure_eq_withDensity hloc hg h
  have hac : variationMeasure volume Ω u ≪ volume + s :=
    hV ▸ (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have huB : MemBV volume Ω u := by
    refine ⟨hu, ?_⟩
    rw [← variationMeasure_univ hloc, hV, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hg.2
  refine ⟨memSBV_iff.2 ⟨huB, S, S.measurableSet, ?_, .mk fun A hA hA0 ↦ ?_⟩, fun x hx ↦ ?_,
    huB.ofCLM_acGradient_ae_eq hs hg h⟩
  · refine isSigmaFiniteSet_of_measure_lt_top ?_
    have e : ((finrank ℝ ℝ - 1 : ℕ) : ℝ) = 0 := by simp
    rw [e, ← biUnion_of_singleton (S : Set ℝ)]
    exact (measure_biUnion_finset_le S _).trans_lt (ENNReal.sum_lt_top.2 fun x _ ↦ by simp)
  · rw [Measure.restrict_apply hA]
    refine hac ?_
    rw [add_apply]
    exact add_eq_zero.2 ⟨measure_mono_null inter_subset_left hA0,
      measure_mono_null inter_subset_right hsS⟩
  · by_contra hxS
    refine (huB.mem_jumpSet_iff hx.2).1 hx.1 (hac ?_)
    rw [add_apply, Real.volume_singleton, zero_add]
    exact measure_mono_null (singleton_subset_iff.2 hxS) hsS

/-- **A gradient with a density and finitely many atoms belongs to a special function**, whose jumps
are among the atoms. -/
theorem memSBV_of_gradFunctional_eq (hu : MemLp u 1 (volume.restrict Ω)) {f : ℝ → HSHom ℝ F}
    (hf : IntegrableOn f Ω) {N : ℕ} (p : Fin N → ℝ) (c : Fin N → HSHom ℝ F)
    (h : ∀ Φ : 𝓓(Ω, HSHom ℝ F), gradFunctional volume Ω u Φ =
      (∫ x in Ω, ⟪f x, Φ x⟫) + ∑ i, ⟪c i, Φ (p i)⟫) :
    MemSBV volume Ω u ∧ jumpSet volume u ∩ Ω ⊆ range p ∧
      (fun x ↦ HSHom.ofCLM ℝ F (acGradient volume Ω u x)) =ᵐ[volume.restrict Ω] f := by
  classical
  have hloc : LocallyIntegrableOn u Ω volume :=
    locallyIntegrableOn_of_memLp_restrict hu le_rfl
  set S : Finset ℝ := Finset.univ.image p
  have hSr : (S : Set ℝ) = range p := by simp [S]
  have hS0 : volume (S : Set ℝ) = 0 := S.finite_toSet.measure_zero _
  set s : Measure ℝ := ∑ x ∈ S, Measure.dirac x
  have hsS : s (S : Set ℝ)ᶜ = 0 := by
    rw [sum_apply]
    exact Finset.sum_eq_zero fun x hx ↦ by simpa using hx
  have hsf : IsFiniteMeasure s := ⟨by simp [s]⟩
  set g : ℝ → HSHom ℝ F := fun x ↦ if x ∈ S then ∑ i with p i = x, c i else f x
  have hgS : ∀ x ∈ S, g x = ∑ i with p i = x, c i := fun x hx ↦ ite_eq_left hx
  have hgf : ∀ A : Set ℝ, g =ᵐ[volume.restrict A] f := fun A ↦ by
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS0] with x hx
    exact ite_eq_right hx
  have hgs : ∀ G : ℝ → ℝ, Integrable G s := fun G ↦
    integrable_finsetSum_measure.2 fun x _ ↦ integrable_dirac eNorm_lt_top
  have hgs' : Integrable g s :=
    integrable_finsetSum_measure.2 fun x _ ↦ integrable_dirac eNorm_lt_top
  have hg : IntegrableOn g Ω (volume + s) := by
    rw [IntegrableOn, Measure.restrict_add]
    exact Integrable.add_measure (hf.congr (hgf _).symm) hgs'.restrict
  -- the gradient as a density for `volume + s`
  have hrep : ∀ Φ : 𝓓(Ω, HSHom ℝ F),
      ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ = -∫ x in Ω, ⟪g x, Φ x⟫ ∂(volume + s) := fun Φ ↦ by
    rw [← neg_eq_iff_eq_neg, ← gradFunctional_apply hloc, h Φ]
    obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
    have hi : IntegrableOn (fun x ↦ ⟪f x, Φ x⟫) Ω :=
      integrable_inner_of_norm_le hf Φ.continuous.aestronglyMeasurable (.of_forall hC)
    have e1 : (fun x ↦ ⟪g x, Φ x⟫) =ᵐ[volume.restrict Ω] fun x ↦ ⟪f x, Φ x⟫ := by
      filter_upwards [hgf Ω] with x hx
      rw [hx]
    rw [Measure.restrict_add, integral_add_measure (hi.congr e1.symm) (hgs _).restrict,
      integral_congr_ae e1]
    congr 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (Φ.tsupport_subset h'), inner_zero_right],
      integral_finsetSum_measure fun x _ ↦ integrable_dirac eNorm_lt_top,
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := p)
        (fun i _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [integral_dirac, hgS x hx, sum_inner]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  obtain ⟨h1, h2, h3⟩ := memSBV_of_setIntegral_inner_fieldDiv_eq hu hsS hg hrep
  exact ⟨h1, hSr ▸ h2, h3.trans (hgf _)⟩

/-! ### The closure theorem -/

/-- The closure theorem along a subsequence. -/
private theorem exists_subseq_memSBV (hb : Bornology.IsBounded (Ω : Set ℝ)) {w : ℕ → ℝ → F}
    (hw : ∀ n, MemSBV volume Ω (w n)) (hu : MemLp u 1 (volume.restrict Ω))
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - u) 1 (volume.restrict Ω)) atTop (𝓝 0)) {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ n, variation volume Ω (w n) ≤ ENNReal.ofReal M) {N : ℕ}
    (hN : ∀ n, (jumpSet volume (w n) ∩ Ω).encard ≤ N)
    (hUI : UniformIntegrable (fun n x ↦ HSHom.ofCLM ℝ F (acGradient volume Ω (w n) x)) 1
      (volume.restrict Ω)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ MemSBV volume Ω u ∧ (jumpSet volume u ∩ Ω).encard ≤ N ∧
      TendstoWeakL1 (fun n x ↦ HSHom.ofCLM ℝ F (acGradient volume Ω (w (φ n)) x))
        (fun x ↦ HSHom.ofCLM ℝ F (acGradient volume Ω u x)) (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set ℝ)) :=
    ⟨by simpa using hb.measure_lt_top⟩
  choose p c hp hc hrep using fun n ↦ (hw n).exists_atoms (hN n) hM (hv n)
  obtain ⟨φ₁, f, hφ₁, hf, hweak⟩ := exists_subseq_tendstoWeakL1 hUI
    fun ε hε ↦ ⟨univ, measure_ne_top _ _, fun n ↦ by simp⟩
  -- limits of the atoms
  obtain ⟨R, hR⟩ := (hb.insert 0).subset_closedBall 0
  have hR0 : 0 ≤ R := by simpa using hR (mem_insert 0 _)
  have : FiniteDimensional ℝ (HSHom ℝ F) :=
    (HSHom.ofCLM ℝ F).toLinearEquiv.finiteDimensional
  have : ProperSpace ((Fin N → ℝ) × (Fin N → HSHom ℝ F)) := FiniteDimensional.proper ℝ _
  have hcpt : IsCompact (closedBall (0 : (Fin N → ℝ) × (Fin N → HSHom ℝ F)) (max R M)) :=
    isCompact_closedBall _ _
  have hmem : ∀ n, (p (φ₁ n), c (φ₁ n)) ∈
      closedBall (0 : (Fin N → ℝ) × (Fin N → HSHom ℝ F)) (max R M) := fun n ↦ by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le_max ((pi_norm_le_iff_of_nonneg hR0).2 fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg hM).2 fun i ↦ hc _ i)
    exact mem_closedBall_zero_iff.1 (hR (hp _ i))
  obtain ⟨⟨p₀, c₀⟩, -, φ₂, hφ₂, hpc⟩ := hcpt.tendsto_subseq hmem
  have hp₀ : ∀ i, Tendsto (fun n ↦ p (φ₁ (φ₂ n)) i) atTop (𝓝 (p₀ i)) :=
    tendsto_pi_nhds.1 hpc.fst_nhds
  have hc₀ : ∀ i, Tendsto (fun n ↦ c (φ₁ (φ₂ n)) i) atTop (𝓝 (c₀ i)) :=
    tendsto_pi_nhds.1 hpc.snd_nhds
  have hφ : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  have hweak' := hweak.comp_strictMono hφ₂
  have huloc : LocallyIntegrableOn u Ω volume :=
    locallyIntegrableOn_of_memLp_restrict hu le_rfl
  obtain ⟨h1, h2, h3⟩ := memSBV_of_gradFunctional_eq hu hf p₀ c₀ fun Φ ↦ by
    have hl := (tendsto_gradFunctional (fun n ↦ (hw n).memBV.locallyIntegrableOn) huloc
      (fun K hK _ ↦ tendsto_eLpNorm_restrict_of_subset hlim hK) Φ).comp hφ.tendsto_atTop
    obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
    refine tendsto_nhds_unique hl (Tendsto.congr (fun n ↦ (hrep _ Φ).symm) ?_)
    exact (hweak'.tendsto_integral Φ.continuous.stronglyMeasurable hC).add
      (tendsto_finsetSum Finset.univ fun i _ ↦
        (hc₀ i).inner ((Φ.continuous.tendsto _).comp (hp₀ i)))
  refine ⟨φ₁ ∘ φ₂, hφ, h1, ?_, fun g hg hg1 ↦ ?_⟩
  · refine (encard_le_encard h2).trans ?_
    rw [← image_univ]
    refine (encard_image_le _ _).trans ?_
    simp
  · have e : ∫ x in Ω, ⟪HSHom.ofCLM ℝ F (acGradient volume Ω u x), g x⟫ =
        ∫ x in Ω, ⟪f x, g x⟫ := integral_congr_ae (by
      filter_upwards [h3] with x hx
      rw [hx])
    rw [e]
    exact hweak' g hg hg1

/-- **The closure theorem for `SBV` on the line**: let `Ω ⊆ ℝ` be bounded and open, `wₙ ∈ SBV(Ω; F)`
with bounded variations and at most `N` jumps each, such that the absolutely continuous parts of the
gradients are uniformly integrable. If `wₙ → u` in `L¹(Ω)`, then `u ∈ SBV(Ω; F)` has at most `N`
jumps, and the absolutely continuous parts of the gradients converge weakly in `L¹(Ω)`. -/
theorem memSBV_of_tendsto_real (hb : Bornology.IsBounded (Ω : Set ℝ)) {w : ℕ → ℝ → F}
    (hw : ∀ n, MemSBV volume Ω (w n)) (hu : MemLp u 1 (volume.restrict Ω))
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - u) 1 (volume.restrict Ω)) atTop (𝓝 0)) {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ n, variation volume Ω (w n) ≤ ENNReal.ofReal M) {N : ℕ}
    (hN : ∀ n, (jumpSet volume (w n) ∩ Ω).encard ≤ N)
    (hUI : UniformIntegrable (fun n x ↦ HSHom.ofCLM ℝ F (acGradient volume Ω (w n) x)) 1
      (volume.restrict Ω)) :
    MemSBV volume Ω u ∧ (jumpSet volume u ∩ Ω).encard ≤ N ∧
      TendstoWeakL1 (fun n x ↦ HSHom.ofCLM ℝ F (acGradient volume Ω (w n) x))
        (fun x ↦ HSHom.ofCLM ℝ F (acGradient volume Ω u x)) (volume.restrict Ω) := by
  obtain ⟨-, -, h1, h2, -⟩ := exists_subseq_memSBV hb hw hu hlim hM hv hN hUI
  refine ⟨h1, h2, fun g hg hg1 ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  obtain ⟨φ, -, -, -, h⟩ := exists_subseq_memSBV hb (fun n ↦ hw (ns n)) hu (hlim.comp hns) hM
    (fun n ↦ hv (ns n)) (fun n ↦ hN (ns n)) (uniformIntegrable_comp hUI ns)
  exact ⟨φ, h g hg hg1⟩

end PDEResLib
