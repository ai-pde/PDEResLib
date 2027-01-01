import PDEResLib.Toolkit.FunctionSpaces.BMO.Commutators.CompactSchwartz
import PDEResLib.Toolkit.FunctionSpaces.BMO.VMO.HardyDual
import PDEResLib.Toolkit.MeasureTheory.Lp.LpLimitUniqueness

/-!
# Compact commutators with Riesz transforms

If `b` is in the closure of the continuous functions of compact support in `BMO`, then the
commutator `[b, R_j]` with a Riesz transform is a compact operator on `L²(ℝⁿ)`. This is the
sufficient half of a theorem of Uchiyama, for `p = 2`.

The commutators with test functions are compact by `BMO.isCompactOperator_commL2`, and the general
case follows by approximation from the bound `‖[b, R_j]‖ ≤ C ‖b‖_BMO`.

## Main results

* `BMO.exists_eLpNorm_commutator_sub_le`: `[b, R_j]` depends continuously on `b ∈ BMO`;
* `BMO.exists_isCompactOperator_commutator_riesz`: `[b, R_j]` is compact on `L²` for `b` in the
  closure of `C_c` in `BMO`;
* `BMO.exists_isCompactOperator_commutator_riesz_of_mem_cmo`: the same for the elements of `cmo n`.
-/

open MeasureTheory Set Filter Topology FourierMultiplierL2 SchwartzMap
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace BMO

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "L²" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- The Riesz symbols satisfy `|m(ξ) - m(η)| ≤ 2 |ξ - η| / |ξ|`. -/
theorem norm_rieszSymbol_sub_le (j : Fin n) (ξ η : 𝔼) (hξ : ξ ≠ 0) :
    ‖(rieszSymbol j).m ξ - (rieszSymbol j).m η‖ ≤ 2 * ‖ξ - η‖ / ‖ξ‖ := by
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [rieszSymbol_m, rieszSymbol_m, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, rieszReal, rieszReal,
    le_div_iff₀ hξ0]
  have h1 : |ξ j - η j| ≤ ‖ξ - η‖ := by simpa using PiLp.norm_apply_le (ξ - η) j
  have h2 : |η j / ‖η‖| ≤ 1 := by
    rw [abs_div, abs_norm]
    exact div_le_one_of_le₀ (by simpa using PiLp.norm_apply_le η j) (norm_nonneg _)
  have h3 : |‖ξ‖ - ‖η‖| ≤ ‖ξ - η‖ := abs_norm_sub_norm_le ξ η
  have h4 : (ξ j / ‖ξ‖ - η j / ‖η‖) * ‖ξ‖ = (ξ j - η j) - η j / ‖η‖ * (‖ξ‖ - ‖η‖) := by
    rcases eq_or_ne η 0 with rfl | hη
    · simp [div_mul_cancel₀ _ hξ0.ne']
    · have hη0 : ‖η‖ ≠ 0 := norm_ne_zero_iff.2 hη
      field_simp
      ring
  calc |ξ j / ‖ξ‖ - η j / ‖η‖| * ‖ξ‖ = |(ξ j - η j) - η j / ‖η‖ * (‖ξ‖ - ‖η‖)| := by
        rw [← h4, abs_mul, abs_norm]
    _ ≤ |ξ j - η j| + |η j / ‖η‖| * |‖ξ‖ - ‖η‖| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ ‖ξ - η‖ + 1 * ‖ξ - η‖ := by gcongr
    _ = _ := by ring

/-- **Continuity of the commutator in `b`**, in `L²`: for `gᵢ = bᵢ f`,
`‖[b₁, R_j] f - [b₂, R_j] f‖₂ ≤ C ‖b₁ - b₂‖_BMO ‖f‖₂`. -/
theorem exists_eLpNorm_commutator_sub_le (hn : 0 < n) (j : Fin n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b₁ b₂ : 𝔼 → ℂ, MemBMO b₁ → MemBMO b₂ →
      AEStronglyMeasurable b₁ volume → AEStronglyMeasurable b₂ volume →
      ∀ f g₁ g₂ : L², Integrable f → Integrable g₁ → Integrable g₂ →
      (g₁ =ᵐ[volume] fun x ↦ b₁ x * f x) → (g₂ =ᵐ[volume] fun x ↦ b₂ x * f x) →
        eLpNorm (fun x ↦ (b₁ x * riesz j f x - riesz j g₁ x) -
          (b₂ x * riesz j f x - riesz j g₂ x)) 2 volume ≤ C * seminorm (b₁ - b₂) * ‖f‖ₑ := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_rpow_commutator_riesz_le hn one_lt_two j
  refine ⟨C ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC,
    fun b₁ b₂ hb₁ hb₂ hm₁ hm₂ f g₁ g₂ hf hg₁ hg₂ h₁ h₂ ↦ ?_⟩
  have h3 := h (b₁ - b₂) (hb₁.sub hb₂) (hm₁.sub hm₂) f (g₁ - g₂) hf
    ((hg₁.sub hg₂).congr (Lp.coeFn_sub g₁ g₂).symm) (by
      filter_upwards [Lp.coeFn_sub g₁ g₂, h₁, h₂] with x hx hx1 hx2
      rw [hx, Pi.sub_apply, hx1, hx2, Pi.sub_apply, sub_mul])
  have hsub : riesz j (g₁ - g₂) = riesz j g₁ - riesz j g₂ :=
    map_sub (RieszTransform.rieszCLM j) g₁ g₂
  have h4 : (fun x ↦ (b₁ x * riesz j f x - riesz j g₁ x) - (b₂ x * riesz j f x - riesz j g₂ x))
      =ᵐ[volume] fun x ↦ (b₁ - b₂) x * riesz j f x - riesz j (g₁ - g₂) x := by
    rw [hsub]
    filter_upwards [Lp.coeFn_sub (riesz j g₁) (riesz j g₂)] with x hx
    rw [hx, Pi.sub_apply, Pi.sub_apply]
    ring
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (b₁ - b₂) x * riesz j f x - riesz j (g₁ - g₂) x) volume :=
    ((hm₁.sub hm₂).mul (Lp.aestronglyMeasurable _)).sub (Lp.aestronglyMeasurable _)
  rw [eLpNorm_congr_ae h4, Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul]
  norm_num

/-- Bounded measurable functions are in `BMO`. -/
theorem memBMO_ofSchwartz (φ : 𝓢(𝔼, ℂ)) : MemBMO φ :=
  memBMOOn_of_ae_norm_le φ.continuous.aestronglyMeasurable.restrict
    (ae_of_all _ (ofSchwartz φ).norm_le)

/-- The commutator with a Schwartz function, almost everywhere. -/
theorem commL2_ofSchwartz_ae_eq (φ : 𝓢(𝔼, ℂ)) (j : Fin n) (f : L²) :
    commL2 (ofSchwartz φ) (rieszSymbol j) f =ᵐ[volume]
      fun x ↦ φ x * riesz j f x - riesz j (mulL2 (ofSchwartz φ) f) x := by
  rw [commL2_apply]
  filter_upwards [Lp.coeFn_sub (mulL2 (ofSchwartz φ) (multiplier (rieszSymbol j) f))
    (multiplier (rieszSymbol j) (mulL2 (ofSchwartz φ) f)),
    coeFn_mulL2 (ofSchwartz φ) (multiplier (rieszSymbol j) f)] with x h1 h2
  rw [h1, Pi.sub_apply, h2]
  rfl

/-- The product of an integrable `L²` function with a Schwartz function is integrable. -/
theorem integrable_mulL2_ofSchwartz (φ : 𝓢(𝔼, ℂ)) (f : L²) :
    Integrable (mulL2 (ofSchwartz φ) f : L²) :=
  ((φ.memLp 2 two_ne_zero volume).integrable_mul (Lp.memLp f)).congr
    (coeFn_mulL2 (ofSchwartz φ) f).symm

/-- A continuous function of compact support is uniformly close to Schwartz functions. -/
theorem exists_schwartz_dist_lt {g : 𝔼 → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ : 𝓢(𝔼, ℂ), ∀ x, ‖g x - φ x‖ < ε := by
  obtain ⟨u, hu, hug, hsupp⟩ := hg.exists_contDiff_approx ⊤ (ε := fun _ ↦ ε) continuous_const
    fun _ ↦ hε
  exact ⟨(hgc.mono hsupp).toSchwartzMap hu, fun x ↦ by
    rw [← dist_eq_norm, dist_comm]; exact hug x⟩

/-- A `BMO` limit of continuous functions of compact support is a `BMO` limit of Schwartz
functions. -/
theorem exists_schwartz_seminorm_sub_le {b : 𝔼 → ℂ} (hb : MemBMO b)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ g : 𝔼 → ℂ, Continuous g ∧ HasCompactSupport g ∧
      seminorm (b - g) ≤ ENNReal.ofReal ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓢(𝔼, ℂ), seminorm (b - ⇑φ) ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hg, hgc, hbg⟩ := happ (ε / 2) (by positivity)
  obtain ⟨φ, hφ⟩ := exists_schwartz_dist_lt hg hgc (ε := ε / 4) (by positivity)
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
  have hgB : MemBMO g := memBMOOn_of_ae_norm_le hg.aestronglyMeasurable.restrict (ae_of_all _ hM)
  refine ⟨φ, ?_⟩
  calc seminorm (b - ⇑φ) = seminorm ((b - g) + (g - ⇑φ)) := by rw [sub_add_sub_cancel]
    _ ≤ seminorm (b - g) + seminorm (g - ⇑φ) :=
        seminormOn_add_le (hb.sub hgB).integrableOn (hgB.sub (memBMO_ofSchwartz φ)).integrableOn
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (2 * (ε / 4)) :=
        add_le_add hbg (seminormOn_le_of_ae_norm_le (ae_of_all _ fun x ↦ (hφ x).le))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- For Schwartz functions, `‖[φ, R_j] - [ψ, R_j]‖ ≤ C ‖φ - ψ‖_BMO` as operators on `L²`. -/
theorem exists_eNorm_commL2_sub_le (hn : 0 < n) (j : Fin n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ ψ : 𝓢(𝔼, ℂ), ‖commL2 (ofSchwartz φ) (rieszSymbol j) -
      commL2 (ofSchwartz ψ) (rieszSymbol j)‖ₑ ≤ C * seminorm (⇑φ - ⇑ψ) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_commutator_sub_le hn j
  refine ⟨C, hC, fun φ ψ ↦ ?_⟩
  set Γ := commL2 (ofSchwartz φ) (rieszSymbol j) - commL2 (ofSchwartz ψ) (rieszSymbol j)
  have hS : C * seminorm (⇑φ - ⇑ψ) ≠ ⊤ := ENNReal.mul_ne_top hC
    ((memBMO_ofSchwartz φ).sub (memBMO_ofSchwartz ψ)).seminorm_ne_top
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hS]
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦ ?_
  have hdense : DenseRange fun ψ : 𝓢(𝔼, ℂ) ↦ (ψ.toLp 2 volume : L²) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hdense.induction_on (p := fun f : L² ↦ ‖Γ f‖ ≤ (C * seminorm (⇑φ - ⇑ψ)).toReal * ‖f‖) f
    (isClosed_le (by fun_prop) (by fun_prop)) fun θ ↦ ?_
  set f : L² := θ.toLp 2 volume
  have hf : Integrable f := θ.integrable.congr (θ.coeFn_toLp two_ne_zero volume).symm
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hS, ofReal_norm, ofReal_norm, Lp.eNorm_def]
  refine (eLpNorm_congr_ae ?_).trans_le (h φ ψ (memBMO_ofSchwartz _) (memBMO_ofSchwartz _)
    φ.continuous.aestronglyMeasurable ψ.continuous.aestronglyMeasurable f _ _ hf
    (integrable_mulL2_ofSchwartz _ f) (integrable_mulL2_ofSchwartz _ f) (coeFn_mulL2 _ f)
    (coeFn_mulL2 _ f))
  filter_upwards [Lp.coeFn_sub (commL2 (ofSchwartz φ) (rieszSymbol j) f)
    (commL2 (ofSchwartz ψ) (rieszSymbol j) f), commL2_ofSchwartz_ae_eq φ j f,
    commL2_ofSchwartz_ae_eq ψ j f] with x hx1 hx2 hx3
  rw [sub_apply, hx1, Pi.sub_apply, hx2, hx3]

/-- **Compactness of commutators with Riesz transforms**: if `b ∈ BMO` is a limit in `BMO` of
continuous functions of compact support, then `[b, R_j]` is a compact operator on `L²`. -/
theorem exists_isCompactOperator_commutator_riesz (hn : 0 < n) (j : Fin n) {b : 𝔼 → ℂ}
    (hb : MemBMO b) (hbm : AEStronglyMeasurable b volume)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ g : 𝔼 → ℂ, Continuous g ∧ HasCompactSupport g ∧
      seminorm (b - g) ≤ ENNReal.ofReal ε) :
    ∃ Γ : L² →L[ℂ] L², IsCompactOperator Γ ∧ ∀ f g : L², Integrable f → Integrable g →
      (g =ᵐ[volume] fun x ↦ b x * f x) →
        Γ f =ᵐ[volume] fun x ↦ b x * riesz j f x - riesz j g x := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_commutator_sub_le hn j
  obtain ⟨C', hC', h'⟩ := exists_eNorm_commL2_sub_le hn j
  choose φ hφ using fun k : ℕ ↦ exists_schwartz_seminorm_sub_le hb happ
    (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  set Γ : ℕ → L² →L[ℂ] L² := fun k ↦ commL2 (ofSchwartz (φ k)) (rieszSymbol j)
  have hΓc (k : ℕ) : IsCompactOperator (Γ k) :=
    isCompactOperator_commL2 (φ k) (rieszSymbol j) zero_le_two (norm_rieszSymbol_sub_le j)
  have hlim0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  -- the approximations form a Cauchy sequence
  have hcauchy : CauchySeq Γ := by
    refine EMetric.cauchySeq_iff_le_tendsto_0.2
      ⟨fun N ↦ C' * (ENNReal.ofReal (1 / ((N : ℝ) + 1)) + ENNReal.ofReal (1 / ((N : ℝ) + 1))),
        fun k l N hk hl ↦ ?_, by
          simpa using ENNReal.Tendsto.const_mul (hlim0.add hlim0) (.inr hC')⟩
    rw [eDist_eq_eNorm_sub]
    refine (h' (φ k) (φ l)).trans (mul_le_mul_right ?_ C')
    rw [← sub_sub_sub_cancel_left _ _ b]
    refine (seminormOn_sub_le (hb.sub (memBMO_ofSchwartz _)).integrableOn
      (hb.sub (memBMO_ofSchwartz _)).integrableOn).trans (add_le_add ((hφ l).trans ?_)
        ((hφ k).trans ?_)) <;> gcongr
  obtain ⟨Γ₀, hΓ₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨Γ₀, isCompactOperator_of_tendsto hΓ₀ (.of_forall hΓc), fun f g hf hg hfg ↦ ?_⟩
  -- identification of the limit
  refine LpCauchyLimit.ae_eq_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub two_ne_zero two_ne_zero
    (f := fun k ↦ Γ k f) (μ := volume) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      (((ContinuousLinearMap.apply ℂ L² f).continuous.tendsto Γ₀).comp hΓ₀)) ?_
  have hlim : Tendsto (fun k : ℕ ↦ C * ENNReal.ofReal (1 / ((k : ℝ) + 1)) * ‖f‖ₑ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hlim0 (.inr hC))
      (.inr eNorm_ne_top) (b := ‖f‖ₑ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun k ↦ ?_
  have h2 := h b (φ k) hb (memBMO_ofSchwartz _) hbm (φ k).continuous.aestronglyMeasurable f g
    (mulL2 (ofSchwartz (φ k)) f) hf hg (integrable_mulL2_ofSchwartz _ f) hfg (coeFn_mulL2 _ f)
  refine le_trans (le_of_eq ?_) (h2.trans (by gcongr; exact hφ k))
  rw [← eLpNorm_neg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [commL2_ofSchwartz_ae_eq (φ k) j f] with x hx
  rw [Pi.neg_apply, Pi.sub_apply, hx, neg_sub]

/-- The seminorm of a real function is not changed if it is regarded as a complex function. -/
theorem seminorm_ofReal (f : 𝔼 → ℝ) : seminorm (fun x ↦ (f x : ℂ)) = seminorm f := by
  simp only [seminorm, seminormOn]
  refine iSup_congr fun c ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  simp only [meanOsc]
  rw [show (⨍ y in cube c r, (f y : ℂ)) = ((⨍ y in cube c r, f y : ℝ) : ℂ) from integral_ofReal]
  refine lintegral_congr fun x ↦ ?_
  rw [← Complex.ofReal_sub, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-- A real function in `BMO` is in `BMO` as a complex function. -/
theorem MemBMO.ofReal {f : 𝔼 → ℝ} (hf : MemBMO f) : MemBMO fun x ↦ (f x : ℂ) :=
  ⟨fun c r hr hc ↦ (hf.integrableOn c r hr hc).ofReal, by
    have h := hf.seminormOn_lt_top
    rwa [← seminorm, ← seminorm_ofReal] at h⟩

/-- **Compact commutators**: for `b` in the closure `cmo n` of the continuous functions of compact
support in `BMO`, the commutator `[b, R_j]` is a compact operator on `L²`. -/
theorem exists_isCompactOperator_commutator_riesz_of_mem_cmo (hn : 0 < n) (j : Fin n)
    {b : Space n ℝ} (hb : b ∈ cmo n) :
    ∃ Γ : L² →L[ℂ] L², IsCompactOperator Γ ∧ ∀ f g : L², Integrable f → Integrable g →
      (g =ᵐ[volume] fun x ↦ (b.toFun x : ℂ) * f x) →
        Γ f =ᵐ[volume] fun x ↦ (b.toFun x : ℂ) * riesz j f x - riesz j g x := by
  refine exists_isCompactOperator_commutator_riesz hn j b.memBMO.ofReal
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      b.stronglyMeasurable_toFun.aestronglyMeasurable) fun ε hε ↦ ?_
  obtain ⟨u, ⟨v, hv, hvc, huv⟩, hbu⟩ := Metric.mem_closure_iff.1 hb ε hε
  refine ⟨fun x ↦ (v x : ℂ), Complex.continuous_ofReal.comp hv,
    hvc.comp_left Complex.ofReal_zero, ?_⟩
  have h1 : (fun x ↦ (b.toFun x : ℂ)) - (fun x ↦ (v x : ℂ)) =
      fun x ↦ (((b.toFun - v) x : ℝ) : ℂ) := by
    funext x
    simp
  rw [h1, seminorm_ofReal,
    seminorm_congr_ae ((EventuallyEq.refl _ b.toFun).sub huv.symm)]
  rw [Space.dist_eq] at hbu
  exact (ENNReal.le_ofReal_iff_toReal_le (b.memBMO.sub u.memBMO).seminorm_ne_top hε.le).2 hbu.le

end BMO
