import PDEResLib.Toolkit.FunctionSpaces.BMO.Commutators.CompactSchwartz
import PDEResLib.Toolkit.FunctionSpaces.BMO.Vanishing.HardyDual
import Mathlib.Geometry.Manifold.SmoothApprox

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
  -- approximation by Schwartz functions
  have hφ (k : ℕ) : ∃ φ : 𝓢(𝔼, ℂ), seminorm (b - ⇑φ) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, hg, hgc, hbg⟩ := happ (1 / ((k : ℝ) + 1) / 2) (by positivity)
    obtain ⟨φ, hφ⟩ := exists_schwartz_dist_lt hg hgc (ε := 1 / ((k : ℝ) + 1) / 4) (by positivity)
    refine ⟨φ, ?_⟩
    obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
    have hgB : MemBMO g :=
      memBMOOn_of_ae_norm_le hg.aestronglyMeasurable.restrict (ae_of_all _ hM)
    calc seminorm (b - ⇑φ) = seminorm ((b - g) + (g - ⇑φ)) := by rw [sub_add_sub_cancel]
      _ ≤ seminorm (b - g) + seminorm (g - ⇑φ) :=
          seminormOn_add_le (hb.sub hgB).integrableOn (hgB.sub (memBMO_ofSchwartz φ)).integrableOn
      _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1) / 2) +
            ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1) / 4)) :=
          add_le_add hbg (seminormOn_le_of_ae_norm_le (ae_of_all _ fun x ↦ (hφ x).le))
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  choose φ hφ using hφ
  set Γ : ℕ → L² →L[ℂ] L² := fun k ↦ commL2 (ofSchwartz (φ k)) (rieszSymbol j)
  have hΓc (k : ℕ) : IsCompactOperator (Γ k) :=
    isCompactOperator_commL2 (φ k) (rieszSymbol j) zero_le_two (norm_rieszSymbol_sub_le j)
  set c : ℝ := C.toReal
  -- the approximations form a Cauchy sequence
  have hS (k l : ℕ) : seminorm (⇑(φ k) - ⇑(φ l)) ≤
      ENNReal.ofReal (1 / ((k : ℝ) + 1) + 1 / ((l : ℝ) + 1)) := by
    calc seminorm (⇑(φ k) - ⇑(φ l)) = seminorm ((b - ⇑(φ l)) - (b - ⇑(φ k))) := by
          rw [sub_sub_sub_cancel_left]
      _ ≤ seminorm (b - ⇑(φ l)) + seminorm (b - ⇑(φ k)) :=
          seminormOn_sub_le (hb.sub (memBMO_ofSchwartz _)).integrableOn
            (hb.sub (memBMO_ofSchwartz _)).integrableOn
      _ ≤ _ := by
          rw [add_comm, ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add (hφ k) (hφ l)
  have hop (k l : ℕ) : ‖Γ k - Γ l‖ ≤ c * (1 / ((k : ℝ) + 1) + 1 / ((l : ℝ) + 1)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hdense : DenseRange fun ψ : 𝓢(𝔼, ℂ) ↦ (ψ.toLp 2 volume : L²) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    refine hdense.induction_on (p := fun f : L² ↦ ‖(Γ k - Γ l) f‖ ≤
      c * (1 / ((k : ℝ) + 1) + 1 / ((l : ℝ) + 1)) * ‖f‖) f
      (isClosed_le (by fun_prop) (by fun_prop)) fun ψ ↦ ?_
    set f : L² := ψ.toLp 2 volume
    have hf : Integrable f := ψ.integrable.congr (ψ.coeFn_toLp two_ne_zero volume).symm
    have h1 := h (φ k) (φ l) (memBMO_ofSchwartz _) (memBMO_ofSchwartz _)
      (φ k).continuous.aestronglyMeasurable (φ l).continuous.aestronglyMeasurable f
      (mulL2 (ofSchwartz (φ k)) f) (mulL2 (ofSchwartz (φ l)) f) hf
      (integrable_mulL2_ofSchwartz _ f) (integrable_mulL2_ofSchwartz _ f) (coeFn_mulL2 _ f)
      (coeFn_mulL2 _ f)
    have h2 : ‖(Γ k - Γ l) f‖ₑ ≤ ENNReal.ofReal (c * (1 / ((k : ℝ) + 1) + 1 / ((l : ℝ) + 1)) *
        ‖f‖) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hC, ofReal_norm, Lp.eNorm_def]
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (h1.trans (by gcongr; exact hS k l))
      filter_upwards [Lp.coeFn_sub (Γ k f) (Γ l f), commL2_ofSchwartz_ae_eq (φ k) j f,
        commL2_ofSchwartz_ae_eq (φ l) j f] with x hx1 hx2 hx3
      rw [sub_apply, hx1, Pi.sub_apply, hx2, hx3]
    rw [← ofReal_norm] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have hlim0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy : CauchySeq Γ := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ c * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)))
      (fun k l N hk hl ↦ ?_) (by simpa using (hlim0.add hlim0).const_mul c)
    rw [dist_eq_norm]
    refine (hop k l).trans ?_
    gcongr
  obtain ⟨Γ₀, hΓ₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨Γ₀, isCompactOperator_of_tendsto hΓ₀ (.of_forall hΓc), fun f g hf hg hfg ↦ ?_⟩
  -- identification of the limit
  set w : 𝔼 → ℂ := fun x ↦ b x * riesz j f x - riesz j g x
  have h1 (k : ℕ) : eLpNorm (fun x ↦ Γ k f x - w x) 2 volume ≤
      C * ENNReal.ofReal (1 / ((k : ℝ) + 1)) * ‖f‖ₑ := by
    have h2 := h b (φ k) hb (memBMO_ofSchwartz _) hbm (φ k).continuous.aestronglyMeasurable f g
      (mulL2 (ofSchwartz (φ k)) f) hf hg (integrable_mulL2_ofSchwartz _ f) hfg (coeFn_mulL2 _ f)
    refine le_trans (le_of_eq ?_) (h2.trans (by gcongr; exact hφ k))
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [commL2_ofSchwartz_ae_eq (φ k) j f] with x hx
    rw [Pi.neg_apply, hx, neg_sub]
  have h2 : Tendsto (fun k ↦ eLpNorm (fun x ↦ Γ k f x - w x) 2 volume) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k : ℕ ↦ C * ENNReal.ofReal (1 / ((k : ℝ) + 1)) * ‖f‖ₑ) atTop (𝓝 0) := by
      have h4 := ENNReal.tendsto_ofReal hlim0
      rw [ENNReal.ofReal_zero] at h4
      simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h4 (.inr hC))
        (.inr eNorm_ne_top) (b := ‖f‖ₑ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ bot_le) h1
  have h3 : Tendsto (fun k ↦ eLpNorm (fun x ↦ Γ k f x - Γ₀ f x) 2 volume) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k ↦ Γ k f) atTop (𝓝 (Γ₀ f)) :=
      ((ContinuousLinearMap.apply ℂ L² f).continuous.tendsto Γ₀).comp hΓ₀
    refine (tendsto_iff_edist_tendsto_0.1 h4).congr fun k ↦ ?_
    rw [eDist_eq_eNorm_sub, Lp.eNorm_def]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  have hzero : eLpNorm (fun x ↦ Γ₀ f x - w x) 2 volume = 0 := by
    refine le_antisymm (ge_of_tendsto' (by simpa using h3.add h2) fun k ↦ ?_) bot_le
    calc eLpNorm (fun x ↦ Γ₀ f x - w x) 2 volume
        = eLpNorm ((fun x ↦ Γ k f x - w x) - fun x ↦ Γ k f x - Γ₀ f x) 2 volume := by
          congr 1
          funext x
          simp
      _ ≤ eLpNorm (fun x ↦ Γ k f x - w x) 2 volume +
            eLpNorm (fun x ↦ Γ k f x - Γ₀ f x) 2 volume := eLpNorm_sub_le one_le_two
      _ = _ := add_comm _ _
  have h5 := (eLpNorm_eq_zero_iff two_ne_zero).1 hzero
  filter_upwards [h5] with x hx
  exact sub_eq_zero.1 hx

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
