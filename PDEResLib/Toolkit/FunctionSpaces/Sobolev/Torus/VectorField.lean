import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Multiplier

/-!
# Vector fields in `Hˢ(𝕋ᵈ; ℂᵈ)`

## Main definitions

* `TorusSobolev.VectorField d s = Hˢ(𝕋ᵈ)ᵈ` (the `L²`-product `PiLp 2`), with components
  `component i`, coefficients `coeff u i k = ûᵢ(k)`, and the componentwise operators `map`,
  `inclusion`, `bessel`, `proj`, `projSmooth`, `partialDeriv`, `laplacian`; besides its complex
  Hilbert structure it carries the real one `⟪u, v⟫_ℝ = Re ⟪u, v⟫_ℂ`;
* `VectorField.divergence u = Σⱼ ∂ⱼ uⱼ`;
* `VectorField.IsReal u` (`ûᵢ(−k) = conj ûᵢ(k)`: real-valued fields) and `VectorField.IsDivFree u`
  (`Σⱼ kⱼ ûⱼ(k) = 0`);
* `VectorField.solenoidal d s` — the real subspace `Hˢ_σ` of real divergence-free fields.

## Main statements

* `sum_norm_partialDeriv_sq`: `Σⱼ ‖∂ⱼu‖²_{H^{s−1}} = 4π²(‖u‖²_{Hˢ} − ‖u‖²_{H^{s−1}})`;
* `tendsto_projSmooth_inclusion` — smoothing truncations `Hᵗ → Hˢ` recover elements of `Hˢ`;
* `isDivFree_iff_divergence_eq_zero`; the stability of `IsReal` and `IsDivFree` under `inclusion`,
  `bessel`, `proj`, `partialDeriv`, `laplacian`;
* `isClosed_solenoidal`; separability of `Hˢ(𝕋ᵈ)` and of `Hˢ(𝕋ᵈ; ℂᵈ)`.

The duality `H^{s−1} × H^{s+1} → ℂ` and the real Hilbert space `Solenoidal d s = Hˢ_σ` are in
`Core/Torus/Solenoidal.lean`.
-/

noncomputable section

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PDEResLib

namespace TorusSobolev

variable {d : Type*} [Fintype d]

/-! ### The space -/

variable (d) in
/-- Vector fields with components in `Hˢ(𝕋ᵈ)`, with the `ℓ²`-sum of the component norms. -/
def VectorField (s : ℝ) : Type _ := PiLp 2 (fun _ : d ↦ TorusSobolev d s)

namespace VectorField

variable {s t r : ℝ}

/-- The norm of `Hˢ(𝕋ᵈ; ℂᵈ)`: the `ℓ²`-sum of the component norms. -/
instance instNormedAddCommGroup : NormedAddCommGroup (VectorField d s) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 _))

/-- The complex Hilbert structure `⟪u, v⟫ = Σᵢ ⟪uᵢ, vᵢ⟫_{Hˢ}`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (VectorField d s) :=
  inferInstanceAs (InnerProductSpace ℂ (PiLp 2 _))

/-- `Hˢ(𝕋ᵈ; ℂᵈ)` is complete. -/
instance instCompleteSpace : CompleteSpace (VectorField d s) :=
  inferInstanceAs (CompleteSpace (PiLp 2 _))

/-- The real Hilbert structure `⟪u, v⟫_ℝ = Re ⟪u, v⟫_ℂ`. -/
instance instInnerProductSpaceReal : InnerProductSpace ℝ (VectorField d s) :=
  InnerProductSpace.complexToReal

/-- The `i`-th component. -/
def component (i : d) : VectorField d s →L[ℂ] TorusSobolev d s :=
  PiLp.proj (𝕜 := ℂ) 2 (fun _ : d ↦ TorusSobolev d s) i

/-- The vector field with components `f i`. -/
def ofComponents (f : d → TorusSobolev d s) : VectorField d s := WithLp.toLp 2 f

/-- The components of `ofComponents f` are `f`. -/
@[simp] theorem component_ofComponents (f : d → TorusSobolev d s) (i : d) :
    component i (ofComponents f) = f i := rfl

/-- A vector field is `ofComponents` of its components. -/
theorem ofComponents_component (u : VectorField d s) :
    ofComponents (fun i ↦ component i u) = u := rfl

/-- A vector field is determined by its components. -/
@[ext] theorem ext {u v : VectorField d s} (h : ∀ i, component i u = component i v) : u = v :=
  PiLp.ext (p := 2) (α := fun _ : d ↦ TorusSobolev d s) h

/-- `‖u‖² = Σᵢ ‖uᵢ‖²`. -/
theorem norm_sq_eq (u : VectorField d s) : ‖u‖ ^ 2 = ∑ i, ‖component i u‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : d ↦ TorusSobolev d s) u

/-- `‖uᵢ‖ ≤ ‖u‖`. -/
theorem norm_component_le (u : VectorField d s) (i : d) : ‖component i u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le (p := 2) (β := fun _ : d ↦ TorusSobolev d s) u i

/-- `⟪u, v⟫ = Σᵢ ⟪uᵢ, vᵢ⟫`. -/
theorem inner_eq (u v : VectorField d s) : ⟪u, v⟫_ℂ = ∑ i, ⟪component i u, component i v⟫_ℂ :=
  PiLp.inner_apply (𝕜 := ℂ) (f := fun _ : d ↦ TorusSobolev d s) u v

/-- The real inner product is the real part of the complex one. -/
theorem real_inner_eq (u v : VectorField d s) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re :=
  rfl

/-! ### Fourier coefficients -/

/-- The Fourier coefficients `ûᵢ(k)`. -/
def coeff (u : VectorField d s) (i : d) (k : d → ℤ) : ℂ := TorusSobolev.coeff (component i u) k

/-- A vector field is determined by its Fourier coefficients. -/
theorem ext_coeff {u v : VectorField d s} (h : ∀ i k, coeff u i k = coeff v i k) : u = v :=
  ext fun i ↦ TorusSobolev.ext fun k ↦ h i k

/-- The coefficients are additive. -/
@[simp] theorem coeff_add (u v : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (u + v) i k = coeff u i k + coeff v i k := by
  simp only [coeff, map_add, TorusSobolev.coeff_add]

/-- The coefficients commute with subtraction. -/
@[simp] theorem coeff_sub (u v : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (u - v) i k = coeff u i k - coeff v i k := by
  simp only [coeff, map_sub, TorusSobolev.coeff_sub]

/-- The coefficients commute with negation. -/
@[simp] theorem coeff_neg (u : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (-u) i k = -coeff u i k := by
  simp only [coeff, map_neg, TorusSobolev.coeff_neg]

/-- The coefficients of `0` vanish. -/
@[simp] theorem coeff_zero (i : d) (k : d → ℤ) : coeff (0 : VectorField d s) i k = 0 := by
  simp only [coeff, map_zero, TorusSobolev.coeff_zero]

/-- The coefficients are `ℂ`-linear. -/
@[simp] theorem coeff_smul (c : ℂ) (u : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (c • u) i k = c * coeff u i k := by
  simp only [coeff, map_smul, TorusSobolev.coeff_smul]

/-- The coefficients are `ℝ`-linear. -/
@[simp] theorem coeff_smul_real (c : ℝ) (u : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (c • u) i k = c * coeff u i k :=
  coeff_smul (c : ℂ) u i k

/-- `‖u‖²_{Hˢ} = Σᵢ Σₖ ⟨k⟩^{2s} |ûᵢ(k)|²`. -/
theorem norm_sq_eq_tsum (u : VectorField d s) :
    ‖u‖ ^ 2 = ∑ i, ∑' k, bracket k ^ (2 * s) * ‖coeff u i k‖ ^ 2 := by
  rw [norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ TorusSobolev.norm_sq_eq _

/-- `⟪u, v⟫_{Hˢ} = Σᵢ Σₖ ⟨k⟩^{2s} conj(ûᵢ(k)) v̂ᵢ(k)`. -/
theorem inner_eq_tsum (u v : VectorField d s) :
    ⟪u, v⟫_ℂ = ∑ i, ∑' k,
      ((bracket k ^ (2 * s) : ℝ) : ℂ) * (conj (coeff u i k) * coeff v i k) := by
  rw [inner_eq]
  exact Finset.sum_congr rfl fun i _ ↦ TorusSobolev.inner_eq _ _

/-- The coefficient `u ↦ ûᵢ(k)` is continuous. -/
theorem continuous_coeff (i : d) (k : d → ℤ) :
    Continuous fun u : VectorField d s ↦ coeff u i k :=
  (TorusSobolev.coeffCLM (s := s) k).continuous.comp (component (d := d) (s := s) i).continuous

/-- The coefficient `u ↦ ûᵢ(k)` as a continuous linear functional. -/
def coeffCLM (i : d) (k : d → ℤ) : VectorField d s →L[ℂ] ℂ :=
  (TorusSobolev.coeffCLM k).comp (component i)

/-- `coeffCLM i k u = ûᵢ(k)`. -/
@[simp] theorem coeffCLM_apply (i : d) (k : d → ℤ) (u : VectorField d s) :
    coeffCLM i k u = coeff u i k := rfl

/-- The coefficients of a finite sum. -/
theorem coeff_sum {ι : Type*} (S : Finset ι) (f : ι → VectorField d s) (i : d) (k : d → ℤ) :
    coeff (∑ n ∈ S, f n) i k = ∑ n ∈ S, coeff (f n) i k := by
  simp only [← coeffCLM_apply, map_sum]

/-! ### Componentwise operators -/

/-- The componentwise action of a scalar operator `A : Hˢ → Hᵗ`. -/
def map (A : TorusSobolev d s →L[ℂ] TorusSobolev d t) : VectorField d s →L[ℂ] VectorField d t :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : d ↦ TorusSobolev d t)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ A.comp (component i))

/-- The components of `map A u` are `A uᵢ`. -/
@[simp] theorem component_map (A : TorusSobolev d s →L[ℂ] TorusSobolev d t) (u : VectorField d s)
    (i : d) : component i (map A u) = A (component i u) := rfl

/-- The coefficients of `map A u` are those of `A uᵢ`. -/
theorem coeff_map (A : TorusSobolev d s →L[ℂ] TorusSobolev d t) (u : VectorField d s) (i : d)
    (k : d → ℤ) : coeff (map A u) i k = TorusSobolev.coeff (A (component i u)) k := rfl

/-- If `0 ≤ C` and `∀ x, ‖A x‖ ≤ C * ‖x‖`, then the norm of `map A u` is bounded above by `C *
‖u‖`. -/
private theorem norm_map_le_of (A : TorusSobolev d s →L[ℂ] TorusSobolev d t) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C * ‖x‖) (u : VectorField d s) : ‖map A u‖ ≤ C * ‖u‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, norm_sq_eq, norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [component_map, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA _) 2

/-- `‖map A u‖ ≤ ‖A‖ ‖u‖`. -/
theorem norm_map_le (A : TorusSobolev d s →L[ℂ] TorusSobolev d t) (u : VectorField d s) :
    ‖map A u‖ ≤ ‖A‖ * ‖u‖ :=
  norm_map_le_of A (norm_nonneg _) (fun x ↦ A.le_opNorm x) u

/-- The inclusion `Hˢ ⊂ Hᵗ`, `t ≤ s`, componentwise. -/
def inclusion (h : t ≤ s) : VectorField d s →L[ℂ] VectorField d t :=
  map (TorusSobolev.inclusion h)

/-- The inclusion keeps the Fourier coefficients. -/
@[simp] theorem coeff_inclusion (h : t ≤ s) (u : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (inclusion h u) i k = coeff u i k :=
  TorusSobolev.coeff_inclusion h _ k

/-- `‖u‖_{Hᵗ} ≤ ‖u‖_{Hˢ}` for `t ≤ s`. -/
theorem norm_inclusion_le (h : t ≤ s) (u : VectorField d s) : ‖inclusion h u‖ ≤ ‖u‖ :=
  (norm_map_le_of _ zero_le_one
    (fun x ↦ (TorusSobolev.norm_inclusion_le h x).trans_eq (one_mul _).symm) u).trans_eq
    (one_mul _)

/-- The inclusion `Hˢ ⊂ Hᵗ` is injective. -/
theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (d := d) h) := by
  intro u v huv
  refine ext_coeff fun i k ↦ ?_
  rw [← coeff_inclusion h u, ← coeff_inclusion h v, huv]

/-- Inclusions compose. -/
@[simp] theorem inclusion_inclusion (h₁ : t ≤ s) (h₂ : r ≤ t) (u : VectorField d s) :
    inclusion h₂ (inclusion h₁ u) = inclusion (h₂.trans h₁) u :=
  ext_coeff fun i k ↦ by simp only [coeff_inclusion]

/-- The Bessel potential `Λʳ` (symbol `⟨k⟩ʳ`), componentwise: `Hˢ → H^{s−r}`. -/
def bessel (r : ℝ) : VectorField d s →L[ℂ] VectorField d (s - r) := map (TorusSobolev.bessel r)

/-- `(Λʳ u)^ᵢ(k) = ⟨k⟩ʳ ûᵢ(k)`. -/
@[simp] theorem coeff_bessel (r : ℝ) (u : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (bessel r u) i k = ((bracket k ^ r : ℝ) : ℂ) * coeff u i k :=
  TorusSobolev.coeff_bessel r _ k

/-- `Λʳ : Hˢ → H^{s−r}` is an isometry. -/
theorem norm_bessel (r : ℝ) (u : VectorField d s) : ‖bessel r u‖ = ‖u‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq, norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [bessel, component_map, TorusSobolev.norm_bessel]

/-- The Fourier truncation `P_N`, componentwise. -/
def proj (N : ℕ) : VectorField d s →L[ℂ] VectorField d s := map (TorusSobolev.proj N)

/-- `(P_N u)^ᵢ(k) = 1_{|k|² ≤ N²} ûᵢ(k)`. -/
@[simp] theorem coeff_proj (N : ℕ) (u : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (proj N u) i k = projSymbol N k * coeff u i k :=
  TorusSobolev.coeff_proj N _ k

/-- `P_N u → u` in `Hˢ`. -/
theorem tendsto_proj (u : VectorField d s) : Tendsto (fun N ↦ proj N u) atTop (𝓝 u) := by
  have h : Tendsto (fun N ↦ fun i ↦ TorusSobolev.proj N (component i u)) atTop
      (𝓝 fun i ↦ component i u) :=
    tendsto_pi_nhds.2 fun i ↦ TorusSobolev.tendsto_proj _
  exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : d ↦ TorusSobolev d s)).symm.continuous.tendsto
    _).comp h

/-- `P_N u` has finitely many modes, hence lies in every `Hᵗ`, `t ≥ s`. -/
theorem exists_proj_eq_inclusion (N : ℕ) (u : VectorField d s) (h : s ≤ t) :
    ∃ w : VectorField d t, inclusion h w = proj N u :=
  ⟨map (TorusSobolev.projSmooth N h) u, ext_coeff fun i k ↦ by
    rw [coeff_inclusion, coeff_map, TorusSobolev.coeff_projSmooth, coeff_proj]; rfl⟩

/-- `P_N` as a smoothing map `Hᵗ → Hˢ` (`t ≤ s`), componentwise. -/
def projSmooth (N : ℕ) (h : t ≤ s) : VectorField d t →L[ℂ] VectorField d s :=
  map (TorusSobolev.projSmooth N h)

/-- `(P_N u)^ᵢ(k) = 1_{|k|² ≤ N²} ûᵢ(k)`, for `P_N : Hᵗ → Hˢ`. -/
@[simp] theorem coeff_projSmooth (N : ℕ) (h : t ≤ s) (u : VectorField d t) (i : d) (k : d → ℤ) :
    coeff (projSmooth N h u) i k = projSymbol N k * coeff u i k :=
  TorusSobolev.coeff_projSmooth N h _ k

/-- For `y ∈ Hˢ`, the smoothed truncations of `y ∈ Hᵗ` (`t ≤ s`) converge to `y` in `Hˢ`. -/
theorem tendsto_projSmooth_inclusion (h : t ≤ s) (y : VectorField d s) :
    Tendsto (fun N ↦ projSmooth N h (inclusion h y)) atTop (𝓝 y) := by
  have e : (fun N ↦ projSmooth N h (inclusion h y)) = fun N ↦ proj N y := funext fun N ↦
    ext_coeff fun i k ↦ by rw [coeff_projSmooth, coeff_inclusion, coeff_proj]
  rw [e]
  exact tendsto_proj y

/-! ### Derivatives and the Laplacian -/

/-- The derivative `∂ⱼ`, componentwise: `Hˢ → H^{s−1}`. -/
def partialDeriv (j : d) : VectorField d s →L[ℂ] VectorField d (s - 1) :=
  map (TorusSobolev.partialDeriv j)

/-- `(∂ⱼ u)^ᵢ(k) = 2πi kⱼ ûᵢ(k)`. -/
@[simp] theorem coeff_partialDeriv (j : d) (u : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (partialDeriv j u) i k = 2 * Real.pi * Complex.I * (k j : ℂ) * coeff u i k :=
  TorusSobolev.coeff_partialDeriv j _ k

/-- The Laplacian `Δ`, componentwise: `Hˢ → H^{s−2}`. -/
def laplacian : VectorField d s →L[ℂ] VectorField d (s - 2) := map TorusSobolev.laplacian

/-- `(Δu)^ᵢ(k) = −4π²|k|² ûᵢ(k)`. -/
@[simp] theorem coeff_laplacian (u : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (laplacian u) i k = -((4 * Real.pi ^ 2 * normSq k : ℝ) : ℂ) * coeff u i k :=
  TorusSobolev.coeff_laplacian _ k

/-- `Σⱼ ‖∂ⱼu‖²_{H^{s−1}} = 4π² (‖u‖²_{Hˢ} − ‖u‖²_{H^{s−1}})`. -/
theorem sum_norm_partialDeriv_sq (u : VectorField d s) :
    ∑ j, ‖partialDeriv j u‖ ^ 2 = 4 * Real.pi ^ 2 *
      (‖u‖ ^ 2 - ‖(inclusion (t := s - 1) (by linarith) u : VectorField d (s - 1))‖ ^ 2) := by
  have hb : ∀ k : d → ℤ, bracket k ^ (2 * s) = bracket k ^ (2 * (s - 1)) * (1 + normSq k) := by
    intro k
    rw [← bracket_sq, ← Real.rpow_natCast, ← Real.rpow_add (bracket_pos k)]
    push_cast; ring_nf
  have hn : ∀ (j i : d) (k : d → ℤ), ‖coeff (partialDeriv j u) i k‖ ^ 2 =
      4 * Real.pi ^ 2 * (k j : ℝ) ^ 2 * ‖coeff u i k‖ ^ 2 := by
    intro j i k
    rw [coeff_partialDeriv, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Complex.norm_intCast, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_two]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]; ring
  have hS : ∀ j i, Summable fun k ↦
      bracket k ^ (2 * (s - 1)) * ‖coeff (partialDeriv j u) i k‖ ^ 2 :=
    fun j i ↦ TorusSobolev.summable_norm_sq (component i (partialDeriv j u))
  calc ∑ j, ‖partialDeriv j u‖ ^ 2
      = ∑ i, ∑' k, ∑ j, bracket k ^ (2 * (s - 1)) * ‖coeff (partialDeriv j u) i k‖ ^ 2 := by
        simp_rw [norm_sq_eq_tsum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Summable.tsum_finsetSum fun j _ ↦ hS j i).symm
    _ = ∑ i, ∑' k, 4 * Real.pi ^ 2 * (bracket k ^ (2 * s) * ‖coeff u i k‖ ^ 2 -
          bracket k ^ (2 * (s - 1)) * ‖coeff u i k‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun k ↦ ?_
        simp_rw [hn, hb, normSq]
        rw [show ∑ j, bracket k ^ (2 * (s - 1)) *
              (4 * Real.pi ^ 2 * (k j : ℝ) ^ 2 * ‖coeff u i k‖ ^ 2)
            = bracket k ^ (2 * (s - 1)) * 4 * Real.pi ^ 2 * ‖coeff u i k‖ ^ 2 *
              ∑ j, (k j : ℝ) ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
        ring
    _ = _ := by
        rw [norm_sq_eq_tsum u, norm_sq_eq_tsum (inclusion _ u), ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [coeff_inclusion]
        have h2 := TorusSobolev.summable_norm_sq
          (component i (inclusion (t := s - 1) (by linarith) u))
        change Summable fun k ↦ _ * ‖coeff (inclusion _ u) i k‖ ^ 2 at h2
        simp_rw [coeff_inclusion] at h2
        have h1 : Summable fun k ↦ bracket k ^ (2 * s) * ‖coeff u i k‖ ^ 2 :=
          TorusSobolev.summable_norm_sq (component i u)
        rw [tsum_mul_left, Summable.tsum_sub h1 h2]

/-! ### Divergence, real and divergence-free fields -/

/-- The divergence `div u = Σⱼ ∂ⱼ uⱼ : Hˢ(𝕋ᵈ; ℂᵈ) → H^{s−1}(𝕋ᵈ)`. -/
def divergence : VectorField d s →L[ℂ] TorusSobolev d (s - 1) :=
  ∑ j, (TorusSobolev.partialDeriv j).comp (component j)

/-- `(div u)^(k) = Σⱼ 2πi kⱼ ûⱼ(k)`. -/
@[simp] theorem coeff_divergence (u : VectorField d s) (k : d → ℤ) :
    TorusSobolev.coeff (divergence u) k =
      ∑ j, 2 * Real.pi * Complex.I * (k j : ℂ) * coeff u j k := by
  rw [← TorusSobolev.coeffCLM_apply, divergence, _root_.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ TorusSobolev.coeff_partialDeriv j _ k

/-- `projSymbol N (-k)` equals `projSymbol N k`. -/
private theorem projSymbol_neg (N : ℕ) (k : d → ℤ) : projSymbol N (-k) = projSymbol N k := by
  simp only [projSymbol, normSq_neg]

/-- The complex conjugate of `projSymbol N k` equals `projSymbol (d := d) N k`. -/
private theorem conj_projSymbol (N : ℕ) (k : d → ℤ) :
    conj (projSymbol N k) = projSymbol (d := d) N k := by
  unfold projSymbol; split_ifs <;> simp

/-- `u` is real-valued: `ûᵢ(−k) = conj ûᵢ(k)`. -/
def IsReal (u : VectorField d s) : Prop := ∀ i k, coeff u i (-k) = conj (coeff u i k)

/-- `u` is divergence-free: `Σⱼ kⱼ ûⱼ(k) = 0`. -/
def IsDivFree (u : VectorField d s) : Prop := ∀ k : d → ℤ, ∑ j, (k j : ℂ) * coeff u j k = 0

/-- `u` is divergence-free iff `div u = 0`. -/
theorem isDivFree_iff_divergence_eq_zero (u : VectorField d s) :
    IsDivFree u ↔ divergence u = 0 := by
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have key : ∀ k, TorusSobolev.coeff (divergence u) k =
      2 * Real.pi * Complex.I * ∑ j, (k j : ℂ) * coeff u j k := by
    intro k
    rw [coeff_divergence, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · intro h
    exact TorusSobolev.ext fun k ↦ by rw [key, h k, mul_zero, TorusSobolev.coeff_zero]
  · intro h k
    have := key k
    rw [h, TorusSobolev.coeff_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hc

/-- A coefficientwise multiplier by `c(k)` preserves `IsDivFree`. -/
private theorem isDivFree_of_coeff_eq {u : VectorField d s} {v : VectorField d t}
    (c : (d → ℤ) → ℂ) (hv : ∀ i k, coeff v i k = c k * coeff u i k) (hu : IsDivFree u) :
    IsDivFree v := by
  intro k
  simp only [hv]
  calc ∑ j, (k j : ℂ) * (c k * coeff u j k) = c k * ∑ j, (k j : ℂ) * coeff u j k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by rw [hu k, mul_zero]

/-- Real fields stay real under the inclusion. -/
theorem IsReal.inclusion {h : t ≤ s} {u : VectorField d s} (hu : IsReal u) :
    IsReal (inclusion h u) := by
  intro i k; simp only [coeff_inclusion]; exact hu i k

/-- Divergence-free fields stay divergence-free under the inclusion. -/
theorem IsDivFree.inclusion {h : t ≤ s} {u : VectorField d s} (hu : IsDivFree u) :
    IsDivFree (inclusion h u) := by
  intro k; simp only [coeff_inclusion]; exact hu k

/-- `Λʳ` preserves real fields. -/
theorem IsReal.bessel (r : ℝ) {u : VectorField d s} (hu : IsReal u) : IsReal (bessel r u) := by
  intro i k; simp only [coeff_bessel, bracket_neg, hu i k, map_mul, Complex.conj_ofReal]

/-- `Λʳ` preserves divergence-free fields. -/
theorem IsDivFree.bessel (r : ℝ) {u : VectorField d s} (hu : IsDivFree u) :
    IsDivFree (bessel r u) :=
  isDivFree_of_coeff_eq _ (fun i k ↦ coeff_bessel r u i k) hu

/-- `P_N` preserves real fields. -/
theorem IsReal.proj (N : ℕ) {u : VectorField d s} (hu : IsReal u) : IsReal (proj N u) := by
  intro i k; simp only [coeff_proj, projSymbol_neg, hu i k, map_mul, conj_projSymbol]

/-- `P_N` preserves divergence-free fields. -/
theorem IsDivFree.proj (N : ℕ) {u : VectorField d s} (hu : IsDivFree u) :
    IsDivFree (proj N u) :=
  isDivFree_of_coeff_eq _ (fun i k ↦ coeff_proj N u i k) hu

/-- `∂ⱼ` preserves real fields. -/
theorem IsReal.partialDeriv (j : d) {u : VectorField d s} (hu : IsReal u) :
    IsReal (partialDeriv j u) := by
  intro i k
  simp only [coeff_partialDeriv, hu i k, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Pi.neg_apply, Int.cast_neg, map_intCast, map_ofNat]
  ring

/-- `∂ⱼ` preserves divergence-free fields. -/
theorem IsDivFree.partialDeriv (j : d) {u : VectorField d s} (hu : IsDivFree u) :
    IsDivFree (partialDeriv j u) :=
  isDivFree_of_coeff_eq _ (fun i k ↦ coeff_partialDeriv j u i k) hu

/-- `Δ` preserves real fields. -/
theorem IsReal.laplacian {u : VectorField d s} (hu : IsReal u) : IsReal (laplacian u) := by
  intro i k
  simp only [coeff_laplacian, normSq_neg, hu i k, map_mul, map_neg, Complex.conj_ofReal]

/-- `Δ` preserves divergence-free fields. -/
theorem IsDivFree.laplacian {u : VectorField d s} (hu : IsDivFree u) :
    IsDivFree (laplacian u) :=
  isDivFree_of_coeff_eq _ (fun i k ↦ coeff_laplacian u i k) hu

variable (d s) in
/-- The real subspace `Hˢ_σ` of real divergence-free fields. -/
def solenoidal : Submodule ℝ (VectorField d s) where
  carrier := {u | IsReal u ∧ IsDivFree u}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨fun i k ↦ ?_, fun k ↦ ?_⟩
    · simp only [coeff_add, hu i k, hv i k, map_add]
    · simp only [coeff_add, mul_add, Finset.sum_add_distrib, hu' k, hv' k, add_zero]
  zero_mem' := ⟨fun i k ↦ by simp, fun k ↦ by simp⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    refine ⟨fun i k ↦ ?_, isDivFree_of_coeff_eq _ (fun i k ↦ coeff_smul_real c u i k) hu'⟩
    simp only [coeff_smul_real, hu i k, map_mul, Complex.conj_ofReal]

/-- `u ∈ Hˢ_σ` iff `u` is real and divergence-free. -/
theorem mem_solenoidal {u : VectorField d s} : u ∈ solenoidal d s ↔ IsReal u ∧ IsDivFree u :=
  Iff.rfl

/-- `Hˢ_σ` is closed. -/
theorem isClosed_solenoidal : IsClosed (solenoidal d s : Set (VectorField d s)) := by
  have e : (solenoidal d s : Set (VectorField d s)) =
      (⋂ i, ⋂ k, {u | coeff u i (-k) = conj (coeff u i k)}) ∩
        ⋂ k, {u | ∑ j, (k j : ℂ) * coeff u j k = 0} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ isClosed_eq
    (continuous_coeff _ _) (Complex.continuous_conj.comp (continuous_coeff _ _)))
    (isClosed_iInter fun k ↦ isClosed_eq
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_coeff _ _))
      continuous_const)

/-- `Hˢ(𝕋ᵈ; ℂᵈ)` is separable. -/
instance instSeparableSpace : TopologicalSpace.SeparableSpace (VectorField d s) :=
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : d ↦ TorusSobolev d s)).symm
  e.surjective.denseRange.separableSpace e.continuous

end VectorField

end TorusSobolev

end PDEResLib
