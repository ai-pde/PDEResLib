import PDEResLib.KineticTheory.Landau.SchwartzContinuity

/-!
# Continuity of the weighted Landau operator `Γ` on Schwartz space

For a Schwartz weight `m` with `m ≠ 0` and `∇m = −κ m v` (e.g. `m = µ^{1/2}` for a centered
Gaussian `µ`), the conjugated Landau operator
`Γ_m(f, g) = m^{−1} Q(m f, m g)`
is a continuous bilinear map `𝓢 × 𝓢 → 𝓢` (`γ ≥ 0`), in the explicit seminorm form: for every
`k, n` there are a finite set `s` of Schwartz seminorm indices and `C ≥ 0` with
`|v|^k |∇ⁿΓ_m(f, g)(v)| ≤ C p_s(f) p_s(g)`.

Conjugating `∇` by `m` (`m^{−1}∂(m h) = ∂h − κ v h`): with `F = m f`, the flux of `Q(F, m g)` is
`m H`, `H = A[F](∇g − κ g v) − g b[F]`, hence (Guo's form)
`Γ_m(f, g) = ∇ · H − κ ⟨v, H⟩` (`gammaWeighted_eq`). The coefficients `A[F] = Φ * F`,
`b[F] = (∇·Φ) * F` grow polynomially, with derivative bounds linear in Schwartz seminorms of `f`
(`norm_iteratedFDeriv_convK_le`), and the weighted Leibniz rule
(`one_add_pow_mul_norm_iteratedFDeriv_bilin_le`) gives the bound (`gammaWeighted_seminorm_le`).
-/

open MeasureTheory Real Filter
open scoped SchwartzMap ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ} {γ : ℝ}

/-! ### The Schwartz maps of Guo's form -/

section Defs

/-- The weighted function `x ↦ m(x) f(x)` as a Schwartz map. -/
def weightS (m f : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, ℝ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) m.hasTemperateGrowth f

/-- `weightS m f x` equals `m x * f x`. -/
theorem weightS_apply (m f : 𝓢(Vel d, ℝ)) (x : Vel d) : weightS m f x = m x * f x := by
  simp [weightS, mul_comm]

/-- The underlying function of `weightS m f` is given pointwise by `fun x => m x * f x`. -/
theorem coe_weightS (m f : 𝓢(Vel d, ℝ)) : ⇑(weightS m f) = fun x => m x * f x :=
  funext (weightS_apply m f)

/-- `x ↦ g(x) x` as a Schwartz map. -/
def velMulS (g : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, Vel d) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (Function.HasTemperateGrowth.id' (E := Vel d)) g

/-- `velMulS g x` equals `g x • x`. -/
theorem velMulS_apply (g : 𝓢(Vel d, ℝ)) (x : Vel d) : velMulS g x = g x • x := rfl

/-- The conjugated gradient `∇g − κ g v`. -/
def conjGradS (κ : ℝ) (g : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, Vel d) := gradS g - κ • velMulS g

/-- `conjGradS κ g x` equals `gradient g x - κ • (g x • x)`. -/
theorem conjGradS_apply (κ : ℝ) (g : 𝓢(Vel d, ℝ)) (x : Vel d) :
    conjGradS κ g x = gradient g x - κ • (g x • x) := rfl

/-- Guo's conjugated flux `H = A[F](∇g − κ g v) − g b[F]` with `F = m f`. -/
def guoFluxS (hγ : 0 ≤ γ) (m : 𝓢(Vel d, ℝ)) (κ : ℝ) (f g : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, Vel d) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℝ (Vel d))
      (hasTemperateGrowth_diffCLM (γ := γ) (by linarith) (weightS m f)) (conjGradS κ g) -
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
      (hasTemperateGrowth_drift hγ (weightS m f)) g

/-- If `0 ≤ γ`, then `guoFluxS hγ m κ f g x` equals `diffCLM γ (weightS m f) x (conjGradS κ g x) -
g x • drift γ (weightS m f) x`. -/
theorem guoFluxS_apply (hγ : 0 ≤ γ) (m : 𝓢(Vel d, ℝ)) (κ : ℝ) (f g : 𝓢(Vel d, ℝ))
    (x : Vel d) : guoFluxS hγ m κ f g x =
      diffCLM γ (weightS m f) x (conjGradS κ g x) - g x • drift γ (weightS m f) x := rfl

end Defs

/-! ### Guo's form of `Γ_m` -/

section Identity

variable {m : 𝓢(Vel d, ℝ)} {κ : ℝ}

/-- `∇(m g) = m (∇g − κ g v)` when `∇m = −κ m v`. -/
theorem gradient_weight_mul (hdm : ∀ v, fderiv ℝ m v = (-(κ * m v)) • innerSL ℝ v)
    (g : 𝓢(Vel d, ℝ)) (x : Vel d) :
    gradient (fun u => m u * g u) x = m x • conjGradS κ g x := by
  rw [conjGradS_apply]
  refine ext_inner_right ℝ fun y => ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply,
    fderiv_fun_mul (m.differentiableAt) (g.differentiableAt), hdm x]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  rw [← InnerProductSpace.toDual_symm_apply (x := y) (y := fderiv ℝ (⇑g) x)]
  rw [gradient]
  ring

/-- **Guo's form**: `m^{−1} Q(m f, m g) = ∇ · H − κ ⟨v, H⟩`, `H = A[m f](∇g − κ g v) − g b[m f]`. -/
theorem gammaWeighted_eq (hγ : 0 ≤ γ) (hm : ∀ v, m v ≠ 0)
    (hdm : ∀ v, fderiv ℝ m v = (-(κ * m v)) • innerSL ℝ v) (f g : 𝓢(Vel d, ℝ)) (v : Vel d) :
    (m v)⁻¹ * collision γ (fun u => m u * f u) (fun u => m u * g u) v =
      velTraceCLM (fderiv ℝ (guoFluxS hγ m κ f g) v) - κ * ⟪v, guoFluxS hγ m κ f g v⟫ := by
  have hflux : (fun x => diffMatrix γ (fun u => m u * f u) x
      (gradient (fun u => m u * g u) x) - (m x * g x) • drift γ (fun u => m u * f u) x) =
      fun x => m x • guoFluxS hγ m κ f g x := by
    funext x
    rw [← coe_weightS, diffMatrix_eq_diffCLM (by linarith), gradient_weight_mul hdm,
      guoFluxS_apply, map_smul, smul_sub, smul_smul, mul_comm (m x) (g x)]
  rw [collision, hflux, divergence, fderiv_fun_smul m.differentiableAt
    (guoFluxS hγ m κ f g).differentiableAt, hdm v]
  have htr : LinearMap.trace ℝ (Vel d)
      (((-(κ * m v)) • innerSL ℝ v).smulRight (guoFluxS hγ m κ f g v) : Vel d →L[ℝ] Vel d) =
      -(κ * m v) * ⟪v, guoFluxS hγ m κ f g v⟫ := by
    have e : ((((-(κ * m v)) • innerSL ℝ v).smulRight (guoFluxS hγ m κ f g v) :
        Vel d →L[ℝ] Vel d) : Vel d →ₗ[ℝ] Vel d) =
        (((-(κ * m v)) • innerSL ℝ v : Vel d →L[ℝ] ℝ) : Vel d →ₗ[ℝ] ℝ).smulRight
          (guoFluxS hγ m κ f g v) := rfl
    rw [e, LinearMap.trace_smulRight]
    simp
  rw [ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul, map_smul,
    htr]
  change (m v)⁻¹ * (m v • velTraceCLM (fderiv ℝ (guoFluxS hγ m κ f g) v) + _) = _
  field_simp [hm v]
  ring

end Identity

/-! ### The seminorm bound -/

section Bound

variable {m : 𝓢(Vel d, ℝ)} {κ : ℝ}

/-- `(1 + |v|)^a |∇ʲ∇g(v)| ≤ ‖grad‖ (1 + |v|)^a |∇ʲ⁺¹g(v)|`. -/
theorem one_add_pow_mul_norm_iteratedFDeriv_gradS_le (g : 𝓢(Vel d, ℝ)) (a j : ℕ) (v : Vel d) :
    (1 + ‖v‖) ^ a * ‖iteratedFDeriv ℝ j (gradS g) v‖ ≤
      ‖gradCLM (d := d)‖ * ((1 + ‖v‖) ^ a * ‖iteratedFDeriv ℝ (j + 1) g v‖) := by
  have e : ⇑(gradS g) = gradCLM ∘ ⇑(SchwartzMap.fderivCLM ℝ (Vel d) ℝ g) := rfl
  have e2 : ⇑(SchwartzMap.fderivCLM ℝ (Vel d) ℝ g) = fderiv ℝ g :=
    funext fun y => SchwartzMap.fderivCLM_apply ℝ g y
  have h1 : ‖iteratedFDeriv ℝ j (gradS g) v‖ ≤ ‖gradCLM (d := d)‖ *
      ‖iteratedFDeriv ℝ (j + 1) g v‖ := by
    rw [e]
    refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
      ((SchwartzMap.fderivCLM ℝ (Vel d) ℝ g).contDiffAt j) le_rfl).trans (le_of_eq ?_)
    rw [e2, norm_iteratedFDeriv_fderiv]
  calc (1 + ‖v‖) ^ a * ‖iteratedFDeriv ℝ j (gradS g) v‖
      ≤ (1 + ‖v‖) ^ a * (‖gradCLM (d := d)‖ * ‖iteratedFDeriv ℝ (j + 1) g v‖) := by gcongr
    _ = _ := by ring

open scoped NestedOperatorNorm in
/-- **Continuity of `Γ_m` on `𝓢 × 𝓢`** (seminorm form): for a Schwartz weight `m ≠ 0` with
`∇m = −κ m v`, `|v|^k |∇ⁿ(m^{−1}Q(m f, m g))(v)| ≤ C p(f) p(g)`, `p = sup_{Iic (M, M)} ‖·‖`. -/
theorem gammaWeighted_seminorm_le (hγ : 0 ≤ γ) (hm : ∀ v, m v ≠ 0)
    (hdm : ∀ v, fderiv ℝ m v = (-(κ * m v)) • innerSL ℝ v) (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ (f g : 𝓢(Vel d, ℝ)) (v : Vel d), ‖v‖ ^ k * ‖iteratedFDeriv ℝ n
      (fun w => (m w)⁻¹ * collision γ (fun u => m u * f u) (fun u => m u * g u) w) v‖ ≤
      C * (s.sup (schwartzSeminormFamily ℝ (Vel d) ℝ)) f *
        (s.sup (schwartzSeminormFamily ℝ (Vel d) ℝ)) g := by
  obtain ⟨ki, Ci, hCi, hid⟩ :=
    (Function.HasTemperateGrowth.id' (E := Vel d)).norm_iteratedFDeriv_le_uniform (n + 1)
  obtain ⟨km, Cm, hCm, hmb⟩ := m.hasTemperateGrowth.norm_iteratedFDeriv_le_uniform (n + 1)
  obtain ⟨NA, hNA⟩ : ∃ N, N = ⌈γ + 2⌉₊ + d + 1 := ⟨_, rfl⟩
  obtain ⟨NB, hNB⟩ : ∃ N, N = ⌈γ + 1⌉₊ + d + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ki + k := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, NA + NB + km + ki + K + n + 2 ≤ M := ⟨_, le_rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (Finset.Iic (M, M)).sup (schwartzSeminormFamily ℝ (Vel d) ℝ) :=
    ⟨_, rfl⟩
  have hp0 : ∀ f, 0 ≤ p f := fun f => apply_nonneg _ _
  have hdec : ∀ (f : 𝓢(Vel d, ℝ)) (a b : ℕ), a ≤ M → b ≤ M → ∀ x : Vel d,
      (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b f x‖ ≤ 2 ^ M * p f := fun f a b ha hb x =>
    hp ▸ SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, M)) ha hb f x
  have h2 : ∀ (c x : ℝ) (i : ℕ), i ≤ n + 1 → 0 ≤ c → 0 ≤ x → c * 2 ^ i * x ≤ c * 2 ^ (n + 1) * x :=
    fun c x i hi hc hx => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hc) hx
  -- the weighted function `F = m f`
  obtain ⟨cF, hcF, hF⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ (f : 𝓢(Vel d, ℝ)) (a : ℕ), km + a ≤ M →
      ∀ i ≤ n + 1, ∀ x : Vel d, (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ i (weightS m f) x‖ ≤
        c * p f := by
    refine ⟨‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ (n + 1) * (Cm * 2 ^ M), by positivity,
      fun f a ha i hi x => ?_⟩
    have h := one_add_pow_mul_norm_iteratedFDeriv_bilin_le (ContinuousLinearMap.mul ℝ ℝ)
      (f.smooth ⊤) m.hasTemperateGrowth.1 (m := i) (N := km) (k := a) hCm
      (fun j hj v => hmb j (by omega) v) (fun j hj v => hdec f _ _ ha (by omega) v) x
    rw [weightS, SchwartzMap.bilinLeftCLM_apply]
    refine h.trans ?_
    have := hp0 f
    calc _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ (n + 1) * (Cm * (2 ^ M * p f)) :=
          h2 _ _ i hi (by positivity) (by positivity)
      _ = _ := by ring
  -- the coefficients `A[F]`, `b[F]`
  obtain ⟨cA, hcA, hA⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ (f : 𝓢(Vel d, ℝ)), ∀ i ≤ n + 1, ∀ v : Vel d,
      ‖iteratedFDeriv ℝ i (diffCLM γ (weightS m f)) v‖ ≤ c * p f * (1 + ‖v‖) ^ NA := by
    have hI0 : 0 ≤ convConst d := convConst_nonneg
    refine ⟨‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d →L[ℝ] Vel d)‖ * cF * 2 * convConst d,
      by positivity, fun f i hi v => ?_⟩
    have h := norm_iteratedFDeriv_convK_le (continuous_kernelCLM (γ := γ) (by linarith))
      (norm_kernelCLM_le (γ := γ) (by linarith)) i (ContinuousLinearMap.lsmul ℝ ℝ)
      (weightS m f) (S := cF * p f) (fun x => hF f _ (by omega) i hi x) v
    rw [hNA]
    exact h.trans (le_of_eq (by ring))
  obtain ⟨cB, hcB, hB⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ (f : 𝓢(Vel d, ℝ)), ∀ i ≤ n + 1, ∀ v : Vel d,
      ‖iteratedFDeriv ℝ i (drift γ (weightS m f)) v‖ ≤ c * p f * (1 + ‖v‖) ^ NB := by
    have hI0 : 0 ≤ convConst d := convConst_nonneg
    refine ⟨‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * cF * |(d : ℝ) - 1| * convConst d,
      by positivity, fun f i hi v => ?_⟩
    rw [show drift γ (weightS m f) = convK (kernelDiv γ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (weightS m f) from funext (drift_eq_convK _)]
    have h := norm_iteratedFDeriv_convK_le (continuous_kernelDiv hγ) (norm_kernelDiv_le_pow hγ) i
      (ContinuousLinearMap.lsmul ℝ ℝ) (weightS m f) (S := cF * p f)
      (fun x => hF f _ (by omega) i hi x) v
    rw [hNB]
    exact h.trans (le_of_eq (by ring))
  -- the conjugated gradient `W = ∇g − κ g v`
  obtain ⟨cW, hcW, hW⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ (g : 𝓢(Vel d, ℝ)), ∀ j ≤ n + 1, ∀ v : Vel d,
      (1 + ‖v‖) ^ (NA + K) * ‖iteratedFDeriv ℝ j (conjGradS κ g) v‖ ≤ c * p g := by
    refine ⟨‖gradCLM (d := d)‖ * 2 ^ M +
      |κ| * (‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * 2 ^ (n + 1) * (Ci * 2 ^ M)),
      by positivity, fun g j hj v => ?_⟩
    have e : ⇑(conjGradS κ g) = ⇑(gradS g) - κ • ⇑(velMulS g) := rfl
    rw [e, iteratedFDeriv_sub_apply ((gradS g).contDiffAt _)
      (show ContDiffAt ℝ j (κ • ⇑(velMulS g)) v from ((velMulS g).contDiffAt _).const_smul κ),
      iteratedFDeriv_const_smul_apply
      ((velMulS g).contDiffAt _)]
    have hg1 := (one_add_pow_mul_norm_iteratedFDeriv_gradS_le g (NA + K) j v).trans
      (mul_le_mul_of_nonneg_left (hdec g _ _ (by omega) (by omega) v) (by positivity))
    have hg2 := one_add_pow_mul_norm_iteratedFDeriv_bilin_le
      (ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)) (g.smooth ⊤)
      (Function.HasTemperateGrowth.id' (E := Vel d)).1 (m := j) (N := ki) (k := NA + K) hCi
      (fun i hi v => hid i (by omega) v) (fun i hi v => hdec g _ _ (by omega) (by omega) v) v
    have hv : 0 ≤ (1 + ‖v‖) ^ (NA + K) := by positivity
    have hpg := hp0 g
    have e2 : ⇑(velMulS g) = fun x => ContinuousLinearMap.lsmul ℝ ℝ (g x) x := rfl
    rw [← e2] at hg2
    calc (1 + ‖v‖) ^ (NA + K) * ‖iteratedFDeriv ℝ j (gradS g) v -
          κ • iteratedFDeriv ℝ j (velMulS g) v‖
        ≤ (1 + ‖v‖) ^ (NA + K) * ‖iteratedFDeriv ℝ j (gradS g) v‖ +
          |κ| * ((1 + ‖v‖) ^ (NA + K) * ‖iteratedFDeriv ℝ j (velMulS g) v‖) := by
          rw [← Real.norm_eq_abs, mul_left_comm, ← norm_smul, ← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hv
      _ ≤ ‖gradCLM (d := d)‖ * (2 ^ M * p g) + |κ| *
          (‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * 2 ^ (n + 1) * (Ci * (2 ^ M * p g))) := by
          exact add_le_add hg1 (mul_le_mul_of_nonneg_left
            (hg2.trans (h2 _ _ j hj (by positivity) (by positivity))) (abs_nonneg κ))
      _ = _ := by ring
  -- the flux `H`
  obtain ⟨cH, hcH, hH⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ (f g : 𝓢(Vel d, ℝ)), ∀ j ≤ n + 1, ∀ v : Vel d,
      (1 + ‖v‖) ^ K * ‖iteratedFDeriv ℝ j (guoFluxS hγ m κ f g) v‖ ≤ c * (p f * p g) := by
    refine ⟨‖ContinuousLinearMap.apply ℝ (Vel d) (E' := Vel d)‖ * 2 ^ (n + 1) * (cA * cW) +
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * 2 ^ (n + 1) * (cB * 2 ^ M),
      by positivity, fun f g j hj v => ?_⟩
    have hpf := hp0 f
    have hpg := hp0 g
    obtain ⟨T1, hT1⟩ : ∃ T : 𝓢(Vel d, Vel d), T = SchwartzMap.bilinLeftCLM
        (ContinuousLinearMap.apply ℝ (Vel d))
        (hasTemperateGrowth_diffCLM (γ := γ) (by linarith) (weightS m f)) (conjGradS κ g) :=
      ⟨_, rfl⟩
    obtain ⟨T2, hT2⟩ : ∃ T : 𝓢(Vel d, Vel d), T = SchwartzMap.bilinLeftCLM
        (ContinuousLinearMap.lsmul ℝ ℝ) (hasTemperateGrowth_drift hγ (weightS m f)) g :=
      ⟨_, rfl⟩
    have e : ⇑(guoFluxS hγ m κ f g) = ⇑T1 - ⇑T2 := by rw [hT1, hT2]; rfl
    rw [e, iteratedFDeriv_sub_apply (T1.contDiffAt _) (T2.contDiffAt _)]
    have hT1b : (1 + ‖v‖) ^ K * ‖iteratedFDeriv ℝ j T1 v‖ ≤
        ‖ContinuousLinearMap.apply ℝ (Vel d) (E' := Vel d)‖ * 2 ^ j *
          (cA * p f * (cW * p g)) := by
      rw [hT1, SchwartzMap.bilinLeftCLM_apply]
      exact one_add_pow_mul_norm_iteratedFDeriv_bilin_le _ ((conjGradS κ g).smooth ⊤)
        (hasTemperateGrowth_diffCLM (γ := γ) (by linarith) (weightS m f)).1 (by positivity)
        (fun i hi v => hA f i (by omega) v) (fun i hi v => hW g i (by omega) v) v
    have hT2b : (1 + ‖v‖) ^ K * ‖iteratedFDeriv ℝ j T2 v‖ ≤
        ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * 2 ^ j * (cB * p f * (2 ^ M * p g)) := by
      rw [hT2, SchwartzMap.bilinLeftCLM_apply]
      exact one_add_pow_mul_norm_iteratedFDeriv_bilin_le _ (g.smooth ⊤)
        (hasTemperateGrowth_drift hγ (weightS m f)).1 (by positivity)
        (fun i hi v => hB f i (by omega) v)
        (fun i hi v => hdec g _ _ (by omega) (by omega) v) v
    calc (1 + ‖v‖) ^ K * ‖iteratedFDeriv ℝ j T1 v - iteratedFDeriv ℝ j T2 v‖
        ≤ (1 + ‖v‖) ^ K * ‖iteratedFDeriv ℝ j T1 v‖ +
          (1 + ‖v‖) ^ K * ‖iteratedFDeriv ℝ j T2 v‖ := by
          rw [← mul_add]; gcongr; exact norm_sub_le _ _
      _ ≤ ‖ContinuousLinearMap.apply ℝ (Vel d) (E' := Vel d)‖ * 2 ^ (n + 1) *
            (cA * p f * (cW * p g)) +
          ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * 2 ^ (n + 1) *
            (cB * p f * (2 ^ M * p g)) := by
          exact add_le_add (hT1b.trans (h2 _ _ j hj (by positivity) (by positivity)))
            (hT2b.trans (h2 _ _ j hj (by positivity) (by positivity)))
      _ = _ := by ring
  -- Guo's form `Γ = tr ∇H − κ ⟨H, v⟩`
  refine ⟨Finset.Iic (M, M), ‖velTraceCLM (d := d)‖ * cH +
    |κ| * (‖innerSL ℝ (E := Vel d)‖ * 2 ^ n * (Ci * cH)), by positivity, fun f g v => ?_⟩
  rw [← hp]
  have hpf := hp0 f
  have hpg := hp0 g
  obtain ⟨H, hHdef⟩ : ∃ H : 𝓢(Vel d, Vel d), H = guoFluxS hγ m κ f g := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : 𝓢(Vel d, ℝ), D = SchwartzMap.postcompCLM (𝕜 := ℝ) velTraceCLM
      (SchwartzMap.fderivCLM ℝ (Vel d) (Vel d) H) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : 𝓢(Vel d, ℝ), I = SchwartzMap.bilinLeftCLM (innerSL ℝ)
      (Function.HasTemperateGrowth.id' (E := Vel d)) H := ⟨_, rfl⟩
  have eΓ : (fun w => (m w)⁻¹ * collision γ (fun u => m u * f u) (fun u => m u * g u) w) =
      ⇑D - κ • ⇑I := by
    funext w
    rw [gammaWeighted_eq hγ hm hdm, hD, hI, ← hHdef]
    simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.fderivCLM_apply,
      SchwartzMap.bilinLeftCLM_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [real_inner_comm]
    rfl
  rw [eΓ, iteratedFDeriv_sub_apply (D.contDiffAt _)
      (show ContDiffAt ℝ n (κ • ⇑I) v from (I.contDiffAt _).const_smul κ),
    iteratedFDeriv_const_smul_apply (I.contDiffAt _)]
  have hDb : ‖iteratedFDeriv ℝ n D v‖ ≤ ‖velTraceCLM (d := d)‖ *
      ‖iteratedFDeriv ℝ (n + 1) H v‖ := by
    have e : ⇑D = velTraceCLM ∘ ⇑(SchwartzMap.fderivCLM ℝ (Vel d) (Vel d) H) := by
      rw [hD]; rfl
    rw [e]
    refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
      ((SchwartzMap.fderivCLM ℝ (Vel d) (Vel d) H).contDiffAt n) le_rfl).trans (le_of_eq ?_)
    have e2 : ⇑(SchwartzMap.fderivCLM ℝ (Vel d) (Vel d) H) = fderiv ℝ H :=
      funext fun y => SchwartzMap.fderivCLM_apply ℝ _ y
    rw [e2, norm_iteratedFDeriv_fderiv]
  have hIb : (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ n I v‖ ≤
      ‖innerSL ℝ (E := Vel d)‖ * 2 ^ n * (Ci * (cH * (p f * p g))) := by
    rw [hI, SchwartzMap.bilinLeftCLM_apply]
    exact one_add_pow_mul_norm_iteratedFDeriv_bilin_le _ (H.smooth ⊤)
      (Function.HasTemperateGrowth.id' (E := Vel d)).1 hCi
      (fun i hi v => hid i (by omega) v)
      (fun i hi v => hK ▸ hHdef ▸ hH f g i (by omega) v) v
  have hHb := hHdef ▸ hH f g (n + 1) le_rfl v
  have hvk : ‖v‖ ^ k ≤ (1 + ‖v‖) ^ k := pow_le_pow_left₀ (norm_nonneg v) (by linarith) k
  have hkK : (1 + ‖v‖) ^ k ≤ (1 + ‖v‖) ^ K :=
    pow_le_pow_right₀ (by linarith [norm_nonneg v]) (by omega)
  calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n D v - κ • iteratedFDeriv ℝ n I v‖
      ≤ (1 + ‖v‖) ^ k * (‖iteratedFDeriv ℝ n D v‖ + |κ| * ‖iteratedFDeriv ℝ n I v‖) := by
        refine mul_le_mul hvk ?_ (norm_nonneg _) (by positivity)
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖velTraceCLM (d := d)‖ * ((1 + ‖v‖) ^ K * ‖iteratedFDeriv ℝ (n + 1) H v‖) +
        |κ| * ((1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ n I v‖) := by
        have hD' : (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ n D v‖ ≤
            ‖velTraceCLM (d := d)‖ * ((1 + ‖v‖) ^ K * ‖iteratedFDeriv ℝ (n + 1) H v‖) :=
          calc _ ≤ (1 + ‖v‖) ^ K * (‖velTraceCLM (d := d)‖ * ‖iteratedFDeriv ℝ (n + 1) H v‖) :=
                mul_le_mul hkK hDb (by positivity) (by positivity)
            _ = _ := by ring
        rw [mul_add, mul_left_comm _ |κ|]
        exact add_le_add hD' le_rfl
    _ ≤ ‖velTraceCLM (d := d)‖ * (cH * (p f * p g)) +
        |κ| * (‖innerSL ℝ (E := Vel d)‖ * 2 ^ n * (Ci * (cH * (p f * p g)))) := by
        gcongr
    _ = _ := by ring

end Bound

end KineticTheory.Landau

end
