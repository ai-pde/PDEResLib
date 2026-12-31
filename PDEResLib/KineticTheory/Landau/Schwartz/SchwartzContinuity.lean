import PDEResLib.KineticTheory.Landau.Schwartz.Conservation

/-!
# Continuity of the Landau operator on Schwartz space

For `γ ≥ 0`, the Landau operator `Q(f, g) = ∇ · (A[f]∇g − g b[f])` (`collision`) is a continuous
bilinear map `𝓢 × 𝓢 → 𝓢`, in the explicit seminorm form: for every `k, n` there are a finite set
`s` of Schwartz seminorm indices and `C ≥ 0` with
`|v|^k |∇ⁿQ(f, g)(v)| ≤ C p_s(f) p_s(g)`, `p_s = sup_{i ∈ s} ‖·‖_i`.

## Main statements

* `norm_iteratedFDeriv_convK_le`: the explicit form of `convK_contDiff_bound` — the `n`-th
  derivative of the convolution `K * f` of a polynomially bounded kernel `K` (degree `k`) with a
  Schwartz function `f` is bounded by `‖B‖ S C I_d (1 + |v|)^{k+d+1}` whenever
  `(1 + |x|)^{k+d+1} |∇ⁿf(x)| ≤ S`;
* `one_add_pow_mul_norm_iteratedFDeriv_bilin_le`: Leibniz bound for `B(h, a)` with `a` of
  polynomial growth and `h` decaying;
* `collision_schwartz_seminorm_le`: the seminorm bound for `Q` on `𝓢 × 𝓢`.
-/

open MeasureTheory Real Filter
open scoped SchwartzMap ContDiff

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-! ### Explicit derivative bounds for the convolution `convK` -/

section ConvBound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Vel d → E} {C : ℝ} {k : ℕ}

/-- The constant `I_d = ∫ (1 + |w|)^{−(d+1)} dw` of the convolution bounds. -/
def convConst (d : ℕ) : ℝ := ∫ w : Vel d, (1 + ‖w‖) ^ (-((d : ℝ) + 1))

/-- `convConst d` is nonnegative. -/
theorem convConst_nonneg : 0 ≤ convConst d :=
  integral_nonneg fun w ↦ by positivity

/-- **Explicit derivative bound for `K * f`**: if `(1 + |x|)^{k+d+1}|∇ⁿf(x)| ≤ S`, then
`|∇ⁿ(K * f)(v)| ≤ ‖B‖ S C I_d (1 + |v|)^{k+d+1}` (`convK_contDiff_bound` with the constant). -/
theorem norm_iteratedFDeriv_convK_le (hKc : Continuous K) (hK : ∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k)
    (n : ℕ) : ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : F →L[ℝ] E →L[ℝ] G) (f : 𝓢(Vel d, F)) {S : ℝ},
    (∀ x, (1 + ‖x‖) ^ (k + d + 1) * ‖iteratedFDeriv ℝ n f x‖ ≤ S) → ∀ v,
    ‖iteratedFDeriv ℝ n (convK K B f) v‖ ≤
      ‖B‖ * S * C * convConst d * (1 + ‖v‖) ^ (k + d + 1) := by
  have hC0 : 0 ≤ C := by
    have := hK 0; have h2 := norm_nonneg (K 0)
    simp only [norm_zero, add_zero, one_pow, mul_one] at this; linarith
  induction n with
  | zero =>
    intro F G _ _ _ _ B f S hS v
    simp only [norm_iteratedFDeriv_zero] at hS ⊢
    unfold convK
    refine (norm_integral_le_of_norm_le
      (integrable_one_add_norm_neg.const_mul (‖B‖ * S * C * (1 + ‖v‖) ^ (k + d + 1)))
      (Eventually.of_forall fun w ↦
        norm_conv_integrand_le hK B (norm_nonneg B) B.le_opNorm₂ hS v w)).trans (le_of_eq ?_)
    rw [integral_const_mul, convConst]; ring
  | succ n ih =>
    intro F G _ _ _ _ B f S hS v
    have hS0 : 0 ≤ S := le_trans (by positivity) (hS 0)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_convK hKc hK B f]
    have hS' : ∀ x, (1 + ‖x‖) ^ (k + d + 1) *
        ‖iteratedFDeriv ℝ n (SchwartzMap.fderivCLM ℝ (Vel d) F f) x‖ ≤ S := fun x ↦ by
      have e : ⇑(SchwartzMap.fderivCLM ℝ (Vel d) F f) = fderiv ℝ f :=
        funext fun y ↦ SchwartzMap.fderivCLM_apply ℝ f y
      rw [e, norm_iteratedFDeriv_fderiv]; exact hS x
    refine (ih (B.precompL (Vel d)) _ hS' v).trans ?_
    have := convConst_nonneg (d := d)
    gcongr
    exact ContinuousLinearMap.norm_precompL_le (Eₗ := Vel d) B

end ConvBound

/-! ### A weighted Leibniz bound -/

/-- **Weighted Leibniz bound.** If `|∇ⁱa(v)| ≤ α(1 + |v|)^N` and
`(1 + |v|)^{N+k}|∇ʲh(v)| ≤ β` for `i, j ≤ m`, then
`(1 + |v|)^k |∇ᵐ B(h, a)(v)| ≤ ‖B‖ 2ᵐ αβ`. -/
theorem one_add_pow_mul_norm_iteratedFDeriv_bilin_le {E F G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) {h : Vel d → E} {a : Vel d → F}
    (hh : ContDiff ℝ ∞ h) (ha : ContDiff ℝ ∞ a) {m N k : ℕ} {α β : ℝ} (hα : 0 ≤ α)
    (hA : ∀ i ≤ m, ∀ v, ‖iteratedFDeriv ℝ i a v‖ ≤ α * (1 + ‖v‖) ^ N)
    (hH : ∀ j ≤ m, ∀ v, (1 + ‖v‖) ^ (N + k) * ‖iteratedFDeriv ℝ j h v‖ ≤ β) (v : Vel d) :
    (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ m (fun x ↦ B (h x) (a x)) v‖ ≤ ‖B‖ * 2 ^ m * (α * β) := by
  have hb := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear (𝕜 := ℝ) (D := Vel d) B hh
    ha v (n := m) (by exact_mod_cast le_top)
  have hv : 0 ≤ (1 + ‖v‖) ^ k := by positivity
  have hterm : ∀ i ∈ Finset.range (m + 1), (1 + ‖v‖) ^ k * ((m.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i h v‖ * ‖iteratedFDeriv ℝ (m - i) a v‖) ≤ (m.choose i : ℝ) * (α * β) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hA (m - i) (Nat.sub_le m i) v
    have h2 := hH i hi' v
    have hc : (0 : ℝ) ≤ m.choose i := by positivity
    calc (1 + ‖v‖) ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i h v‖ *
          ‖iteratedFDeriv ℝ (m - i) a v‖)
        ≤ (1 + ‖v‖) ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i h v‖ *
          (α * (1 + ‖v‖) ^ N)) := by gcongr
      _ = (m.choose i : ℝ) * (α * ((1 + ‖v‖) ^ (N + k) * ‖iteratedFDeriv ℝ i h v‖)) := by
          rw [pow_add]; ring
      _ ≤ (m.choose i : ℝ) * (α * β) := by gcongr
  calc (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ m (fun x ↦ B (h x) (a x)) v‖
      ≤ (1 + ‖v‖) ^ k * (‖B‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i h v‖ * ‖iteratedFDeriv ℝ (m - i) a v‖) :=
        mul_le_mul_of_nonneg_left hb hv
    _ = ‖B‖ * ∑ i ∈ Finset.range (m + 1), (1 + ‖v‖) ^ k * ((m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i h v‖ * ‖iteratedFDeriv ℝ (m - i) a v‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (α * β) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg B)
    _ = ‖B‖ * 2 ^ m * (α * β) := by
        rw [← Finset.sum_mul, mul_assoc]
        congr 2
        exact_mod_cast Nat.sum_range_choose m

/-! ### The seminorm bound for `Q` -/

section Collision

variable {γ : ℝ}

namespace NestedOperatorNorm

-- Make the standard operator norm instances available for the nested evaluation map.
/-- The operator norm on the linear maps of velocity space. -/
scoped instance {d : ℕ} : SeminormedAddCommGroup (Vel d →L[ℝ] Vel d) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

/-- The operator norm on the linear maps defined on matrices. -/
scoped instance {d : ℕ} : SeminormedAddCommGroup ((Vel d →L[ℝ] Vel d) →L[ℝ] Vel d) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

/-- The normed space structure for the operator norm on the linear maps defined on matrices. -/
scoped instance {d : ℕ} : NormedSpace ℝ ((Vel d →L[ℝ] Vel d) →L[ℝ] Vel d) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

end NestedOperatorNorm

open scoped NestedOperatorNorm in
/-- **Continuity of the Landau operator on `𝓢 × 𝓢`** (seminorm form). With
`Q(f, g) = tr ∇(A[f]∇g − g b[f])`, the derivative bounds of `A[f]`, `b[f]` in terms of Schwartz
seminorms of `f` (`norm_iteratedFDeriv_convK_le`) and the weighted Leibniz rule
(`one_add_pow_mul_norm_iteratedFDeriv_bilin_le`) give
`|v|^k |∇ⁿQ(f, g)(v)| ≤ C p(f) p(g)`, `p = sup_{Iic (M, M)} ‖·‖`. -/
theorem collision_schwartz_seminorm_le (hγ : 0 ≤ γ) (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ (f g : 𝓢(Vel d, ℝ)) (v : Vel d), ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (collision γ f g) v‖ ≤
      C * (s.sup (schwartzSeminormFamily ℝ (Vel d) ℝ)) f *
        (s.sup (schwartzSeminormFamily ℝ (Vel d) ℝ)) g := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ⌈γ + 2⌉₊ + ⌈γ + 1⌉₊ + 2 * d + k + n + 4 ≤ M := ⟨_, le_rfl⟩
  have hI0 : 0 ≤ convConst d := convConst_nonneg
  refine ⟨Finset.Iic (M, M), ‖velTraceCLM (d := d)‖ *
      (‖ContinuousLinearMap.apply ℝ (Vel d) (E' := Vel d)‖ * 2 ^ (n + 1) *
        ((‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d →L[ℝ] Vel d)‖ * 2 ^ M * 2 * convConst d) *
          (‖gradCLM (d := d)‖ * 2 ^ M)) +
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * 2 ^ (n + 1) *
        ((‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * 2 ^ M * |(d : ℝ) - 1| * convConst d) *
          2 ^ M)), by positivity, fun f g v ↦ ?_⟩
  obtain ⟨Pf, hPf⟩ : ∃ P, (Finset.Iic (M, M)).sup (schwartzSeminormFamily ℝ (Vel d) ℝ) f = P :=
    ⟨_, rfl⟩
  obtain ⟨Pg, hPg⟩ : ∃ P, (Finset.Iic (M, M)).sup (schwartzSeminormFamily ℝ (Vel d) ℝ) g = P :=
    ⟨_, rfl⟩
  rw [hPf, hPg]
  have hPf0 : 0 ≤ Pf := hPf ▸ apply_nonneg _ _
  have hPg0 : 0 ≤ Pg := hPg ▸ apply_nonneg _ _
  -- Schwartz decay in terms of `Pf`, `Pg`
  have hdf : ∀ a b : ℕ, a ≤ M → b ≤ M → ∀ x : Vel d,
      (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b f x‖ ≤ 2 ^ M * Pf := fun a b ha hb x ↦
    hPf ▸ SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, M)) ha hb f x
  have hdg : ∀ a b : ℕ, a ≤ M → b ≤ M → ∀ x : Vel d,
      (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b g x‖ ≤ 2 ^ M * Pg := fun a b ha hb x ↦
    hPg ▸ SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, M)) ha hb g x
  -- the coefficient bounds
  have hA : ∀ i ≤ n + 1, ∀ v : Vel d, ‖iteratedFDeriv ℝ i (diffCLM γ f) v‖ ≤
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d →L[ℝ] Vel d)‖ * (2 ^ M * Pf) * 2 *
        convConst d * (1 + ‖v‖) ^ (⌈γ + 2⌉₊ + d + 1) := fun i hi v ↦
    norm_iteratedFDeriv_convK_le (continuous_kernelCLM (γ := γ) (by linarith))
      (norm_kernelCLM_le (γ := γ) (by linarith)) i (ContinuousLinearMap.lsmul ℝ ℝ) f
      (S := 2 ^ M * Pf) (fun x ↦ hdf _ _ (by omega) (by omega) x) v
  have hb : ∀ i ≤ n + 1, ∀ v : Vel d, ‖iteratedFDeriv ℝ i (drift γ f) v‖ ≤
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * (2 ^ M * Pf) * |(d : ℝ) - 1| *
        convConst d * (1 + ‖v‖) ^ (⌈γ + 1⌉₊ + d + 1) := by
    intro i hi v
    rw [show drift γ f = convK (kernelDiv γ) (ContinuousLinearMap.lsmul ℝ ℝ) f from
      funext (drift_eq_convK f)]
    exact norm_iteratedFDeriv_convK_le (continuous_kernelDiv hγ) (norm_kernelDiv_le_pow hγ) i
      (ContinuousLinearMap.lsmul ℝ ℝ) f (S := 2 ^ M * Pf)
      (fun x ↦ hdf _ _ (by omega) (by omega) x) v
  -- the bounds on `∇g` and `g`
  have hG : ∀ j ≤ n + 1, ∀ v : Vel d,
      (1 + ‖v‖) ^ (⌈γ + 2⌉₊ + d + 1 + k) * ‖iteratedFDeriv ℝ j (gradS g) v‖ ≤
        ‖gradCLM (d := d)‖ * (2 ^ M * Pg) := by
    intro j hj v
    have e : ⇑(gradS g) = gradCLM ∘ ⇑(SchwartzMap.fderivCLM ℝ (Vel d) ℝ g) := rfl
    have e2 : ⇑(SchwartzMap.fderivCLM ℝ (Vel d) ℝ g) = fderiv ℝ g :=
      funext fun y ↦ SchwartzMap.fderivCLM_apply ℝ g y
    have h1 : ‖iteratedFDeriv ℝ j (gradS g) v‖ ≤ ‖gradCLM (d := d)‖ *
        ‖iteratedFDeriv ℝ (j + 1) g v‖ := by
      rw [e]
      refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
        ((SchwartzMap.fderivCLM ℝ (Vel d) ℝ g).contDiffAt j) le_rfl).trans (le_of_eq ?_)
      rw [e2, norm_iteratedFDeriv_fderiv]
    have h2 := hdg (⌈γ + 2⌉₊ + d + 1 + k) (j + 1) (by omega) (by omega) v
    calc (1 + ‖v‖) ^ (⌈γ + 2⌉₊ + d + 1 + k) * ‖iteratedFDeriv ℝ j (gradS g) v‖
        ≤ (1 + ‖v‖) ^ (⌈γ + 2⌉₊ + d + 1 + k) *
          (‖gradCLM (d := d)‖ * ‖iteratedFDeriv ℝ (j + 1) g v‖) := by gcongr
      _ = ‖gradCLM (d := d)‖ *
          ((1 + ‖v‖) ^ (⌈γ + 2⌉₊ + d + 1 + k) * ‖iteratedFDeriv ℝ (j + 1) g v‖) := by ring
      _ ≤ _ := by gcongr
  have hg : ∀ j ≤ n + 1, ∀ v : Vel d,
      (1 + ‖v‖) ^ (⌈γ + 1⌉₊ + d + 1 + k) * ‖iteratedFDeriv ℝ j g v‖ ≤ 2 ^ M * Pg :=
    fun j hj v ↦ hdg _ _ (by omega) (by omega) v
  -- `Q(f, g) = tr ∘ ∇(flux)`
  have hQ : collision γ (⇑f) (⇑g) =
      velTraceCLM ∘ ⇑(SchwartzMap.fderivCLM ℝ (Vel d) (Vel d) (fluxS hγ f g)) :=
    funext fun x ↦ (collisionS_apply hγ f g x).symm
  obtain ⟨T1, hT1⟩ : ∃ T : 𝓢(Vel d, Vel d), T = SchwartzMap.bilinLeftCLM
      (ContinuousLinearMap.apply ℝ (Vel d)) (hasTemperateGrowth_diffCLM (γ := γ) (by linarith) f)
      (gradS g) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T : 𝓢(Vel d, Vel d), T = SchwartzMap.bilinLeftCLM
      (ContinuousLinearMap.lsmul ℝ ℝ) (hasTemperateGrowth_drift hγ f) g := ⟨_, rfl⟩
  have hflux : ⇑(fluxS hγ f g) = ⇑T1 - ⇑T2 := by
    funext x; simp [hT1, hT2, fluxS]
  have hD : ‖iteratedFDeriv ℝ n (collision γ f g) v‖ ≤ ‖velTraceCLM (d := d)‖ *
      (‖iteratedFDeriv ℝ (n + 1) T1 v‖ + ‖iteratedFDeriv ℝ (n + 1) T2 v‖) := by
    rw [hQ]
    refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
      ((SchwartzMap.fderivCLM ℝ (Vel d) (Vel d) (fluxS hγ f g)).contDiffAt n) le_rfl).trans ?_
    have e2 : ⇑(SchwartzMap.fderivCLM ℝ (Vel d) (Vel d) (fluxS hγ f g)) =
        fderiv ℝ (fluxS hγ f g) :=
      funext fun y ↦ SchwartzMap.fderivCLM_apply ℝ _ y
    rw [e2, norm_iteratedFDeriv_fderiv, hflux,
      iteratedFDeriv_sub_apply (T1.contDiffAt _) (T2.contDiffAt _)]
    gcongr
    exact norm_sub_le _ _
  have hT1b : (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) T1 v‖ ≤
      ‖ContinuousLinearMap.apply ℝ (Vel d) (E' := Vel d)‖ * 2 ^ (n + 1) *
        ((‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d →L[ℝ] Vel d)‖ * (2 ^ M * Pf) * 2 *
          convConst d) *
          (‖gradCLM (d := d)‖ * (2 ^ M * Pg))) := by
    rw [hT1, SchwartzMap.bilinLeftCLM_apply]
    exact one_add_pow_mul_norm_iteratedFDeriv_bilin_le _ ((gradS g).smooth ⊤)
      (hasTemperateGrowth_diffCLM (γ := γ) (by linarith) f).1 (by positivity) hA hG v
  have hT2b : (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) T2 v‖ ≤
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * 2 ^ (n + 1) *
        ((‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * (2 ^ M * Pf) * |(d : ℝ) - 1| *
          convConst d) * (2 ^ M * Pg)) := by
    rw [hT2, SchwartzMap.bilinLeftCLM_apply]
    exact one_add_pow_mul_norm_iteratedFDeriv_bilin_le _ (g.smooth ⊤)
      (hasTemperateGrowth_drift hγ f).1 (by positivity) hb hg v
  have hvk : ‖v‖ ^ k ≤ (1 + ‖v‖) ^ k := pow_le_pow_left₀ (norm_nonneg v) (by linarith) k
  calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (collision γ f g) v‖
      ≤ (1 + ‖v‖) ^ k * (‖velTraceCLM (d := d)‖ *
          (‖iteratedFDeriv ℝ (n + 1) T1 v‖ + ‖iteratedFDeriv ℝ (n + 1) T2 v‖)) :=
        mul_le_mul hvk hD (norm_nonneg _) (by positivity)
    _ = ‖velTraceCLM (d := d)‖ * ((1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) T1 v‖ +
          (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) T2 v‖) := by ring
    _ ≤ ‖velTraceCLM (d := d)‖ * (‖ContinuousLinearMap.apply ℝ (Vel d) (E' := Vel d)‖ *
          2 ^ (n + 1) * ((‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d →L[ℝ] Vel d)‖ *
            (2 ^ M * Pf) * 2 *
            convConst d) * (‖gradCLM (d := d)‖ * (2 ^ M * Pg))) +
          ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * 2 ^ (n + 1) *
            ((‖ContinuousLinearMap.lsmul ℝ ℝ (E := Vel d)‖ * (2 ^ M * Pf) * |(d : ℝ) - 1| *
              convConst d) * (2 ^ M * Pg))) := by gcongr
    _ = _ := by ring

end Collision

end KineticTheory.Landau

end
