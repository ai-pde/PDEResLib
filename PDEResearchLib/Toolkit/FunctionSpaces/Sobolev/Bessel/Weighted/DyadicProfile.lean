import PDEResearchLib.Toolkit.Calculus.Series.ENNRealSquareSums
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.DyadicPartition

/-!
# The dyadic profile of the weighted Sobolev spaces `H^m_ℓ`

Let `χ : Besov.Cutoff E` be a dyadic cutoff and `θ_j = χ.block j` its blocks, used as a smooth
partition of unity **in the space variable** `v`
(`Sobolev/Bessel/Weighted/DyadicPartition.lean`): `θ_0` lives on `‖v‖ < 2` and `θ_j` on
`2^{j-1} < ‖v‖ < 2^{j+1}`. This is the decomposition `P_{-1} = ψ`, `P_k = ϕ(2^{-k} ·)` of
L.-B. He, *Sharp bounds for Boltzmann and Landau collision operators* (Ann. Sci. ÉNS 2018),
(1.33), with He's `P_k` our `θ_{k+1}`. For the polynomially weighted Sobolev spaces
`H^m_ℓ = {f : ⟨v⟩^ℓ f ∈ H^m}` (`WeightedBesselPotentialSpace E F m ℓ 2`, `F` a complex Hilbert
space) this file proves **He's Theorem 5.1 for all real `m, ℓ`**:

  `∑_j 2^{2jℓ} ‖θ_j u‖²_{H^m} ≈ ‖u‖²_{H^m_ℓ}`,

and He's estimate (2.16) for the truncations to small `‖v‖`, `U_N u = ∑_{j ≤ N} θ_j u`.

## Main definitions

* `WeightedBesselPotentialSpace.dyadicBlock χ F m ℓ j : H^m_ℓ →L[ℂ] H^m`, `u ↦ θ_j u`.

## Main results

* `WeightedBesselPotentialSpace.exists_summable_and_tsum_sq_norm_dyadicBlock_le` and
  `WeightedBesselPotentialSpace.exists_sq_norm_le_tsum_sq_norm_dyadicBlock` (He, Theorem 5.1):
  the two inequalities of the dyadic profile, the series being summable.
* `WeightedBesselPotentialSpace.exists_norm_dyadicBlock_le`: `‖θ_j u‖_{H^m} ≤ C 2^{-jℓ} ‖u‖_{H^m_ℓ}`
  uniformly in `j`.
* `WeightedBesselPotentialSpace.exists_norm_sum_dyadicBlock_le` (He, (2.16)):
  `‖∑_{j ≤ N} θ_j u‖_{H^a} ≤ C 2^{N (-w)⁺} ‖u‖_{H^a_w}`, uniformly in `N`.
* On Schwartz functions: the upper bound `exists_tsum_weight_mul_enorm_ofSchwartz_smulLeftCLM_
  blockSchwartz_sq_le`, the lower bound `exists_enorm_ofSchwartz_sq_le_tsum_weight_mul_enorm_sq`,
  the `H^m`–`H^{-m}` duality `enorm_integral_inner_le` and its dyadic decomposition
  `enorm_integral_inner_le_tsum`.

## Proof

He's proof uses the weighted pseudo-differential commutator estimate of his Lemma 5.3; it is not
needed here.

* **Upper bound.** With `h = ⟨v⟩^ℓ f`, `θ_j f = ∑_{i ∈ window j} (θ_j ⟨v⟩^{-ℓ}) (θ_i h)`, and the
  multipliers `θ_j ⟨v⟩^{-ℓ}` are bounded on `H^m` by `C 2^{-jℓ}` uniformly in `j`
  (`DyadicPartition.lean`); this reduces the bound to `ℓ = 0`. For `ℓ = 0`,
  `J^m (θ_j g) = θ_j J^m g + [J^m, θ_j] g`, where `∑_j ‖θ_j J^m g‖²_{L²} ≲ ‖J^m g‖²_{L²}` (the `L²`
  profile) and `‖[J^m, θ_j] g‖_{L²} ≲ 2^{-j} ‖g‖_{H^{m-1}}`
  (`Sobolev/Bessel/Products/MultiplicationCommutator.lean`).
* **Lower bound, by duality, for every real `m`** (He iterates for `m ≥ 0` and uses duality for
  `m < 0`). The dual element `g = ⟨v⟩^ℓ J^{2m} ⟨v⟩^ℓ f` has `‖g‖_{H^{-m}_{-ℓ}} = ‖f‖_{H^m_ℓ}` and
  `∫ ⟪f, g⟫ = ‖f‖²_{H^m_ℓ}`; since `∑_j θ_j = 1` and `θ_j ∑_{i ∈ window j} θ_i = θ_j`,
  `|∫ ⟪f, g⟫| ≤ ∑_j ‖θ_j f‖_{H^m} ∑_{i ∈ window j} ‖θ_i g‖_{H^{-m}}`, and Cauchy–Schwarz with the
  upper bound in `H^{-m}_{-ℓ}` gives the claim.
* **Extension** from Schwartz functions to `H^m_ℓ` by density: finite partial sums are continuous
  (upper bound); for the lower bound, `‖θ_j f‖ ≤ ‖θ_j u‖ + ‖θ_j (f - u)‖` and the upper bound for
  `f - u`.
* **(2.16)** follows from the lower bound in `H^a = H^a_0` applied to `U_N u`, the identity
  `θ_i U_N u = ∑_{j ≤ N, j ∈ window i} θ_i θ_j u` (blocks with `|i - j| ≥ 2` have disjoint
  supports), and the upper bound in `H^a_w`, with `1 ≤ 2^{N (-w)⁺} 2^{jw}` for `j ≤ N`.
-/

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap InnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (χ : Besov.Cutoff E)

open Besov.Cutoff (weight window)

/-! ### Preliminaries on Schwartz functions -/

section Preliminaries

omit [MeasurableSpace E] [BorelSpace E] in
/-- `⟨v⟩^ℓ · θ_j ⟨v⟩^{-ℓ} = θ_j`. -/
theorem bracketWeight_mul_besselBlockSchwartz_neg (ℓ : ℝ) (j : ℕ) :
    (bracketWeight ℓ : E → ℂ) * χ.besselBlockSchwartz (-ℓ) j = χ.blockSchwartz j := by
  funext v
  rw [Pi.mul_apply, Besov.Cutoff.besselBlockSchwartz_apply, Besov.Cutoff.blockSchwartz_apply,
    bracketWeight, mul_left_comm, ← Complex.ofReal_mul, one_add_norm_sq_rpow_mul_rpow,
    show ℓ / 2 + -ℓ / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, mul_one]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable [CompleteSpace F]

/-- `‖f‖_{H^s} = ‖J^s f‖_{L²}` for a Schwartz function `f`. -/
theorem BesselPotentialSpace.enorm_ofSchwartz_eq_eLpNorm (s : ℝ) (f : 𝓢(E, F)) :
    ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F s 2)‖ₑ =
      eLpNorm (SchwartzMap.fourierMultiplierCLM F (bracketWeight s) f : E → F) 2 volume := by
  rw [BesselPotentialSpace.enorm_def, BesselPotentialSpace.besselLp_ofSchwartz, Lp.enorm_def]
  exact eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ 2 volume)

/-- `‖f‖_{H^0} = ‖f‖_{L²}` for a Schwartz function `f`. -/
theorem BesselPotentialSpace.enorm_ofSchwartz_zero (f : 𝓢(E, F)) :
    ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F 0 2)‖ₑ =
      eLpNorm (f : E → F) 2 volume := by
  rw [BesselPotentialSpace.enorm_ofSchwartz_eq_eLpNorm, bracketWeight_zero,
    SchwartzMap.fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply]

end Preliminaries

/-! ### The dyadic pieces `θ_j u` -/

namespace WeightedBesselPotentialSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {m ℓ : ℝ}

/-- `θ_j u ∈ H^m` for `u ∈ H^m_ℓ`: `θ_j u = (θ_j ⟨v⟩^{-ℓ}) (⟨v⟩^ℓ u)`. -/
theorem memSobolev_smulLeftCLM_blockSchwartz (j : ℕ) (u : WeightedBesselPotentialSpace E F m ℓ 2) :
    MemSobolev m 2 (smulLeftCLM F (χ.blockSchwartz j : E → ℂ) u.toDistribution) := by
  have h := BesselPotentialSpace.memSobolev_smulLeftCLM_schwartz (χ.besselBlockSchwartz (-ℓ) j)
    (toBessel u).memSobolev
  rwa [toDistribution_toBessel, smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_bracketWeight ℓ)
    (χ.besselBlockSchwartz (-ℓ) j).hasTemperateGrowth,
    bracketWeight_mul_besselBlockSchwartz_neg] at h

variable (F m ℓ) in
/-- The **dyadic piece** `u ↦ θ_j u` of `u ∈ H^m_ℓ`, with values in the unweighted `H^m`, where
`θ_j = χ.block j` is read as a function of the space variable `v` (He's `P_j`). -/
def dyadicBlock (j : ℕ) :
    WeightedBesselPotentialSpace E F m ℓ 2 →L[ℂ] BesselPotentialSpace E F m 2 :=
  LinearMap.mkContinuous
    { toFun := fun u => BesselPotentialSpace.ofMemSobolev
        (memSobolev_smulLeftCLM_blockSchwartz χ j u)
      map_add' := fun u v => BesselPotentialSpace.ext <| by simp
      map_smul' := fun c u => BesselPotentialSpace.ext <| by simp }
    (2 ^ (|m| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (|m| / 2) *
      ‖𝓕 (χ.besselBlockSchwartz (-ℓ) j : E → ℂ) ζ‖) fun u => by
    have h := BesselPotentialSpace.norm_ofMemSobolev_smulLeftCLM_schwartz_le
      (χ.besselBlockSchwartz (-ℓ) j) (toBessel u).memSobolev
    have e : (BesselPotentialSpace.ofMemSobolev (toBessel u).memSobolev :
        BesselPotentialSpace E F m 2) = toBessel u := BesselPotentialSpace.ext rfl
    rw [e, ← norm_def] at h
    refine le_of_eq_of_le (congrArg norm (BesselPotentialSpace.ext ?_)) h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, BesselPotentialSpace.toDistribution_ofMemSobolev,
      toDistribution_toBessel]
    rw [smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_bracketWeight ℓ)
      (χ.besselBlockSchwartz (-ℓ) j).hasTemperateGrowth, bracketWeight_mul_besselBlockSchwartz_neg]

/-- As a tempered distribution, `θ_j u` is the product `θ_j · u`. -/
@[simp]
theorem toDistribution_dyadicBlock (j : ℕ) (u : WeightedBesselPotentialSpace E F m ℓ 2) :
    (dyadicBlock χ F m ℓ j u).toDistribution =
      smulLeftCLM F (χ.blockSchwartz j : E → ℂ) u.toDistribution :=
  rfl

/-- On Schwartz functions, `θ_j f` is the Schwartz product. -/
theorem dyadicBlock_ofSchwartz (j : ℕ) (f : 𝓢(E, F)) :
    dyadicBlock χ F m ℓ j (ofSchwartz f) =
      BesselPotentialSpace.ofSchwartz (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) :=
  BesselPotentialSpace.ext <| by
    rw [toDistribution_dyadicBlock, toDistribution_ofSchwartz,
      BesselPotentialSpace.toDistribution_ofSchwartz,
      smulLeftCLM_coe_schwartz (χ.blockSchwartz j).hasTemperateGrowth]

/-- `θ_j u = (θ_j ⟨v⟩^{-ℓ}) (⟨v⟩^ℓ u)` as elements of `H^m`. -/
theorem dyadicBlock_eq_ofMemSobolev (j : ℕ)
    (u : WeightedBesselPotentialSpace E F m ℓ 2) :
    dyadicBlock χ F m ℓ j u = BesselPotentialSpace.ofMemSobolev
      (BesselPotentialSpace.memSobolev_smulLeftCLM_schwartz (χ.besselBlockSchwartz (-ℓ) j)
        (toBessel u).memSobolev) :=
  BesselPotentialSpace.ext <| by
    rw [toDistribution_dyadicBlock, BesselPotentialSpace.toDistribution_ofMemSobolev,
      toDistribution_toBessel, smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_bracketWeight ℓ)
      (χ.besselBlockSchwartz (-ℓ) j).hasTemperateGrowth, bracketWeight_mul_besselBlockSchwartz_neg]

/-- **The dyadic pieces are uniformly bounded** (He 2018, Lemma 5.2 for `2^{jℓ} θ_j ⟨v⟩^{-ℓ}`):
`‖θ_j u‖_{H^m} ≤ C 2^{-jℓ} ‖u‖_{H^m_ℓ}`, with `C` independent of `j`. -/
theorem exists_norm_dyadicBlock_le (m ℓ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : ℕ) (u : WeightedBesselPotentialSpace E F m ℓ 2),
      ‖dyadicBlock χ F m ℓ j u‖ ≤ C * (2 : ℝ) ^ (-ℓ * j) * ‖u‖ := by
  obtain ⟨C, hC, hCb⟩ :=
    exists_norm_ofMemSobolev_smulLeftCLM_besselBlockSchwartz_le χ (F := F) (-ℓ) m
  refine ⟨C, hC, fun j u => ?_⟩
  have e : (BesselPotentialSpace.ofMemSobolev (toBessel u).memSobolev :
      BesselPotentialSpace E F m 2) = toBessel u := BesselPotentialSpace.ext rfl
  have h := hCb j (toBessel u).memSobolev
  rwa [e, ← norm_def, ← dyadicBlock_eq_ofMemSobolev] at h

end WeightedBesselPotentialSpace

/-! ### The upper bound for `ℓ = 0` on Schwartz functions -/

section UpperZero

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Dyadic profile of `H^m`, upper bound, on Schwartz functions** (He 2018, Theorem 5.1 with
`ℓ = 0`): `∑_j ‖θ_j g‖²_{H^m} ≤ C ‖g‖²_{H^m}`. From `J^m (θ_j g) = θ_j J^m g + [J^m, θ_j] g`, the
weighted `L²` profile of `J^m g` and the dyadic commutator bound `≲ 2^{−j} ‖g‖_{H^{m−1}}`. -/
theorem exists_tsum_enorm_ofSchwartz_smulLeftCLM_blockSchwartz_sq_le (m : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : 𝓢(E, F),
      ∑' j, ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) g) :
          BesselPotentialSpace E F m 2)‖ₑ ^ 2 ≤
        C * ‖(BesselPotentialSpace.ofSchwartz g : BesselPotentialSpace E F m 2)‖ₑ ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_tsum_weight_mul_eLpNorm_block_smul_sq_le χ (F := F) 0
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_enorm_ofSchwartz_besselPotentialCommutator_blockSchwartz_le (F := F) χ m 0
  refine ⟨2 * (C₁ + C₂ ^ 2 * 2), by finiteness, fun g => ?_⟩
  set G := SchwartzMap.fourierMultiplierCLM F (bracketWeight m) g
  set N := ‖(BesselPotentialSpace.ofSchwartz g : BesselPotentialSpace E F m 2)‖ₑ
  set a : ℕ → ℝ≥0∞ := fun j => eLpNorm (fun v => χ.block j v • G v) 2 volume
  have hN : eLpNorm (G : E → F) 2 volume = N :=
    (BesselPotentialSpace.enorm_ofSchwartz_eq_eLpNorm m g).symm
  have hlow : ‖(BesselPotentialSpace.ofSchwartz g : BesselPotentialSpace E F (0 + m - 1) 2)‖ₑ ≤ N :=
    BesselPotentialSpace.enorm_le_enorm_of_le (by linarith) _ _ (by
      rw [BesselPotentialSpace.toDistribution_ofSchwartz,
        BesselPotentialSpace.toDistribution_ofSchwartz])
  have hj : ∀ j, ‖(BesselPotentialSpace.ofSchwartz
      (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) g) :
      BesselPotentialSpace E F m 2)‖ₑ ≤ a j + C₂ * ((2 : ℝ≥0∞) ^ j)⁻¹ * N := fun j => by
    have hθ := (χ.blockSchwartz j).hasTemperateGrowth
    have e : SchwartzMap.fourierMultiplierCLM F (bracketWeight m)
        (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) g) =
        SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) G +
          besselPotentialCommutator F m (χ.blockSchwartz j) g := by
      rw [besselPotentialCommutator_apply]
      abel
    rw [BesselPotentialSpace.enorm_ofSchwartz_eq_eLpNorm, e]
    change eLpNorm (⇑(SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) G) +
      ⇑(besselPotentialCommutator F m (χ.blockSchwartz j) g)) 2 volume ≤ _
    refine (eLpNorm_add_le
      (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) G).continuous.aestronglyMeasurable
      (besselPotentialCommutator F m (χ.blockSchwartz j) g).continuous.aestronglyMeasurable
      one_le_two).trans (add_le_add (le_of_eq ?_) ?_)
    · refine congrArg (eLpNorm · 2 volume) (funext fun v => ?_)
      rw [SchwartzMap.smulLeftCLM_apply_apply hθ, Besov.Cutoff.blockSchwartz_apply,
        Complex.coe_smul]
    · rw [← BesselPotentialSpace.enorm_ofSchwartz_zero]
      exact (h₂ j g).trans (by gcongr)
  have hw : ∀ j, weight 0 j = 1 := fun j => by simp [weight]
  have hsum₁ : ∑' j, a j ^ 2 ≤ C₁ * N ^ 2 := by
    have h := h₁ G (SchwartzMap.continuous _).aestronglyMeasurable
    simp only [hw, one_mul, Real.rpow_zero, one_smul] at h
    rwa [hN] at h
  calc ∑' j, ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) g) :
          BesselPotentialSpace E F m 2)‖ₑ ^ 2
      ≤ ∑' j, 2 * (a j ^ 2 + C₂ ^ 2 * N ^ 2 * (((2 : ℝ≥0∞) ^ j)⁻¹) ^ 2) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        refine (pow_le_pow_left₀ bot_le (hj j) 2).trans ((ENNReal.add_sq_le_two_mul _ _).trans ?_)
        rw [mul_pow, mul_pow, mul_right_comm]
    _ = 2 * (∑' j, a j ^ 2 + C₂ ^ 2 * N ^ 2 * ∑' j : ℕ, (((2 : ℝ≥0∞) ^ j)⁻¹) ^ 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ 2 * (C₁ * N ^ 2 + C₂ ^ 2 * N ^ 2 * 2) := by
        gcongr
        exact ENNReal.tsum_inv_two_pow_sq_le
    _ = 2 * (C₁ + C₂ ^ 2 * 2) * N ^ 2 := by ring

end UpperZero

/-! ### The upper bound on Schwartz functions -/

section Upper

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- On Schwartz functions, `θ_j f = ∑_{i ∈ window j} (θ_j ⟨v⟩^{-ℓ}) (θ_i ⟨v⟩^ℓ f)`. -/
theorem smulLeftCLM_blockSchwartz_eq_sum_window [NormedSpace ℂ F] (ℓ : ℝ) (j : ℕ)
    (f : 𝓢(E, F)) :
    SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f =
      ∑ i ∈ window j, SchwartzMap.smulLeftCLM F (χ.besselBlockSchwartz (-ℓ) j : E → ℂ)
        (SchwartzMap.smulLeftCLM F (χ.blockSchwartz i : E → ℂ)
          (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f)) := by
  have hθ : ∀ i ∈ window j, (χ.blockSchwartz i : E → ℂ).HasTemperateGrowth :=
    fun i _ => (χ.blockSchwartz i).hasTemperateGrowth
  rw [← map_sum, ← sum_apply, ← SchwartzMap.smulLeftCLM_sum hθ]
  ext v
  rw [SchwartzMap.smulLeftCLM_apply_apply (χ.blockSchwartz j).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (χ.besselBlockSchwartz (-ℓ) j).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.sum hθ),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight ℓ), smul_smul,
    smul_smul]
  congr 1
  have h1 := congrFun (bracketWeight_mul_besselBlockSchwartz_neg χ ℓ j) v
  have h2 := χ.block_mul_sum_window χ j v
  simp only [Pi.mul_apply, Besov.Cutoff.blockSchwartz_apply] at h1 ⊢
  calc (χ.block j v : ℂ) = ((χ.block j v * ∑ i ∈ window j, χ.block i v : ℝ) : ℂ) := by rw [h2]
    _ = _ := by
        push_cast
        rw [← h1]
        ring

/-- **Dyadic profile of `H^m_ℓ`, upper bound, on Schwartz functions** (He 2018, Theorem 5.1):
`∑_j 2^{2jℓ} ‖θ_j f‖²_{H^m} ≤ C ‖f‖²_{H^m_ℓ}`, all real `m, ℓ`. With `h = ⟨v⟩^ℓ f`,
`θ_j f = ∑_{i ∈ window j} (θ_j ⟨v⟩^{-ℓ}) (θ_i h)`; the multipliers `θ_j ⟨v⟩^{-ℓ}` are bounded on
`H^m` by `C 2^{-jℓ}` uniformly in `j`, which reduces the claim to the case `ℓ = 0`. -/
theorem exists_tsum_weight_mul_enorm_ofSchwartz_smulLeftCLM_blockSchwartz_sq_le (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      ∑' j, (weight ℓ j * ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) :
          BesselPotentialSpace E F m 2)‖ₑ) ^ 2 ≤
        C * ‖(WeightedBesselPotentialSpace.ofSchwartz f :
          WeightedBesselPotentialSpace E F m ℓ 2)‖ₑ ^ 2 := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_tsum_enorm_ofSchwartz_smulLeftCLM_blockSchwartz_sq_le χ (F := F) m
  obtain ⟨K, hK0, hK⟩ := exists_norm_ofSchwartz_smulLeftCLM_besselBlockSchwartz_le χ (F := F) (-ℓ) m
  refine ⟨ENNReal.ofReal K ^ 2 * 9 * C₀, by finiteness, fun f => ?_⟩
  set h := SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f
  set b : ℕ → ℝ≥0∞ := fun i => ‖(BesselPotentialSpace.ofSchwartz
    (SchwartzMap.smulLeftCLM F (χ.blockSchwartz i : E → ℂ) h) : BesselPotentialSpace E F m 2)‖ₑ
  have hf : ‖(WeightedBesselPotentialSpace.ofSchwartz f :
      WeightedBesselPotentialSpace E F m ℓ 2)‖ₑ =
      ‖(BesselPotentialSpace.ofSchwartz h : BesselPotentialSpace E F m 2)‖ₑ := by
    rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → 𝓢(E, F)),
      (BesselPotentialSpace.ofSchwartz (∑ i ∈ s, g i) : BesselPotentialSpace E F m 2) =
        ∑ i ∈ s, BesselPotentialSpace.ofSchwartz (g i) := fun s g => by
    have := map_sum (BesselPotentialSpace.ofSchwartzCLM E F m 2) g s
    simp only [BesselPotentialSpace.ofSchwartzCLM_apply] at this
    exact this
  have hj : ∀ j, weight ℓ j * ‖(BesselPotentialSpace.ofSchwartz
      (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) :
      BesselPotentialSpace E F m 2)‖ₑ ≤ ENNReal.ofReal K * ∑ i ∈ window j, b i := fun j => by
    rw [smulLeftCLM_blockSchwartz_eq_sum_window χ ℓ j f, hsum]
    calc weight ℓ j * ‖∑ i ∈ window j, (BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.besselBlockSchwartz (-ℓ) j : E → ℂ)
            (SchwartzMap.smulLeftCLM F (χ.blockSchwartz i : E → ℂ) h)) :
            BesselPotentialSpace E F m 2)‖ₑ
        ≤ weight ℓ j * ∑ i ∈ window j, ENNReal.ofReal K * weight (-ℓ) j * b i := by
          gcongr
          refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have hi := ENNReal.ofReal_le_ofReal (hK j (SchwartzMap.smulLeftCLM F
            (χ.blockSchwartz i : E → ℂ) h))
          rwa [ofReal_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ofReal_norm] at hi
      _ = ENNReal.ofReal K * ∑ i ∈ window j, b i := by
          rw [← Finset.mul_sum, mul_comm (ENNReal.ofReal K), ← mul_assoc, ← mul_assoc,
            Besov.Cutoff.weight_mul_weight_neg, one_mul]
  calc ∑' j, (weight ℓ j * ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) :
          BesselPotentialSpace E F m 2)‖ₑ) ^ 2
      ≤ ∑' j, (ENNReal.ofReal K * ∑ i ∈ window j, b i) ^ 2 :=
        ENNReal.tsum_le_tsum fun j => pow_le_pow_left₀ zero_le (hj j) 2
    _ = ENNReal.ofReal K ^ 2 * ∑' j, (∑ i ∈ window j, b i) ^ 2 := by
        simp_rw [mul_pow]
        exact ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal K ^ 2 * (9 * (C₀ * ‖(BesselPotentialSpace.ofSchwartz h :
          BesselPotentialSpace E F m 2)‖ₑ ^ 2)) := by
        gcongr
        exact (Besov.tsum_sum_window_sq_le b).trans (by gcongr; exact h₀ h)
    _ = _ := by rw [hf]; ring

end Upper

/-! ### The lower bound on Schwartz functions, by duality -/

section Lower

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The pointwise inner product of two Schwartz functions is integrable. -/
theorem integrable_inner_schwartz (f g : 𝓢(E, F)) : Integrable (fun x => ⟪f x, g x⟫_ℂ) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (f.toLp 2) (g.toLp 2)).congr ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg]

/-- `‖f‖_{H^s_ℓ} = ‖f‖_{H^s}` for `ℓ = 0` and a Schwartz function `f`. -/
theorem WeightedBesselPotentialSpace.norm_ofSchwartz_of_eq_zero {s ℓ : ℝ} (hℓ : ℓ = 0)
    (f : 𝓢(E, F)) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz f : WeightedBesselPotentialSpace E F s ℓ 2)‖ =
      ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F s 2)‖ := by
  subst hℓ
  rw [WeightedBesselPotentialSpace.norm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    bracketWeight_zero, SchwartzMap.smulLeftCLM_const, one_smul, ContinuousLinearMap.id_apply]

/-- **The `H^m`–`H^{-m}` duality on Schwartz functions**:
`|∫ ⟪φ, ψ⟫| ≤ ‖φ‖_{H^m} ‖ψ‖_{H^{-m}}`. -/
theorem enorm_integral_inner_le (m : ℝ) (φ ψ : 𝓢(E, F)) :
    ‖∫ x, ⟪φ x, ψ x⟫_ℂ‖ₑ ≤
      ‖(BesselPotentialSpace.ofSchwartz φ : BesselPotentialSpace E F m 2)‖ₑ *
        ‖(BesselPotentialSpace.ofSchwartz ψ : BesselPotentialSpace E F (-m) 2)‖ₑ := by
  have h := WeightedBesselPotentialSpace.norm_dualPairing_le
    (WeightedBesselPotentialSpace.ofSchwartz φ : WeightedBesselPotentialSpace E F m 0 2)
    (WeightedBesselPotentialSpace.ofSchwartz ψ)
  rw [WeightedBesselPotentialSpace.dualPairing_ofSchwartz,
    WeightedBesselPotentialSpace.norm_ofSchwartz_of_eq_zero rfl,
    WeightedBesselPotentialSpace.norm_ofSchwartz_of_eq_zero neg_zero] at h
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The dual element** of a Schwartz function `f ∈ H^m_ℓ`: `g = ⟨v⟩^ℓ J^{2m} ⟨v⟩^ℓ f` has
`‖g‖_{H^{-m}_{-ℓ}} = ‖f‖_{H^m_ℓ}` and `∫ ⟪f, g⟫ = ‖f‖²_{H^m_ℓ}`. -/
theorem exists_schwartz_integral_inner_eq (m ℓ : ℝ) (f : 𝓢(E, F)) : ∃ g : 𝓢(E, F),
    ‖(WeightedBesselPotentialSpace.ofSchwartz g : WeightedBesselPotentialSpace E F (-m) (-ℓ) 2)‖
      = ‖(WeightedBesselPotentialSpace.ofSchwartz f : WeightedBesselPotentialSpace E F m ℓ 2)‖ ∧
    ∫ x, ⟪f x, g x⟫_ℂ =
      ((‖(WeightedBesselPotentialSpace.ofSchwartz f :
        WeightedBesselPotentialSpace E F m ℓ 2)‖ ^ 2 : ℝ) : ℂ) := by
  set g := SchwartzMap.smulLeftCLM F (bracketWeight ℓ) (SchwartzMap.fourierMultiplierCLM F
    (bracketWeight (2 * m)) (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f))
  have hb : BesselPotentialSpace.besselLp (WeightedBesselPotentialSpace.toBessel
      (WeightedBesselPotentialSpace.ofSchwartz g : WeightedBesselPotentialSpace E F (-m) (-ℓ) 2)) =
      BesselPotentialSpace.besselLp (WeightedBesselPotentialSpace.toBessel
        (WeightedBesselPotentialSpace.ofSchwartz f : WeightedBesselPotentialSpace E F m ℓ 2)) := by
    rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz,
      WeightedBesselPotentialSpace.toBessel_ofSchwartz, BesselPotentialSpace.besselLp_ofSchwartz,
      BesselPotentialSpace.besselLp_ofSchwartz, ← bracketWeight_def, ← bracketWeight_def]
    congr 1
    rw [SchwartzMap.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_bracketWeight _)
      (hasTemperateGrowth_bracketWeight _), bracketWeight_mul_bracketWeight, neg_add_cancel,
      bracketWeight_zero, SchwartzMap.smulLeftCLM_const, one_smul, ContinuousLinearMap.id_apply,
      SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (hasTemperateGrowth_bracketWeight _) (hasTemperateGrowth_bracketWeight _),
      bracketWeight_mul_bracketWeight, show -m + 2 * m = m by ring]
  refine ⟨g, ?_, ?_⟩
  · rw [WeightedBesselPotentialSpace.norm_eq_norm_besselLp,
      WeightedBesselPotentialSpace.norm_eq_norm_besselLp, hb]
  · rw [← WeightedBesselPotentialSpace.dualPairing_ofSchwartz (m := m) (ℓ := ℓ),
      WeightedBesselPotentialSpace.dualPairing, hb, inner_self_eq_norm_sq_to_K,
      ← WeightedBesselPotentialSpace.norm_eq_norm_besselLp]
    push_cast
    rfl

/-- **Dyadic decomposition of the pairing**: for Schwartz `f, g`,
`|∫ ⟪f, g⟫| ≤ ∑_j ‖θ_j f‖_{H^m} ∑_{i ∈ window j} ‖θ_i g‖_{H^{-m}}`, from
`⟪f, g⟫ = ∑_j θ_j ⟪f, g⟫ = ∑_j ∑_{i ∈ window j} ⟪θ_j f, θ_i g⟫` (the blocks are real). -/
theorem enorm_integral_inner_le_tsum (m : ℝ) (f g : 𝓢(E, F)) :
    ‖∫ x, ⟪f x, g x⟫_ℂ‖ₑ ≤ ∑' j, ‖(BesselPotentialSpace.ofSchwartz
        (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) :
        BesselPotentialSpace E F m 2)‖ₑ * ∑ i ∈ window j, ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.blockSchwartz i : E → ℂ) g) :
          BesselPotentialSpace E F (-m) 2)‖ₑ := by
  set P : E → ℂ := fun x => ⟪f x, g x⟫_ℂ with hP_def
  set G : ℕ → E → ℂ := fun j x => (χ.block j x : ℂ) * P x with hG_def
  have hP := integrable_inner_schwartz f g
  have hθ : ∀ j, Continuous fun x => (χ.block j x : ℂ) := fun j =>
    Complex.continuous_ofReal.comp (χ.contDiff_block j).continuous
  have hmeas : ∀ j, AEStronglyMeasurable (G j) := fun j =>
    (hθ j).aestronglyMeasurable.mul hP.aestronglyMeasurable
  have hpt : ∀ x, P x = ∑' j, G j x := fun x => by
    simp only [hG_def]
    rw [tsum_mul_right, ← Complex.ofReal_tsum, χ.tsum_block_eq_one, Complex.ofReal_one, one_mul]
  have hfin : ∑' j, ∫⁻ x, ‖G j x‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun j => (hmeas j).enorm]
    simp only [hG_def, enorm_mul, ENNReal.tsum_mul_right]
    refine ne_top_of_le_ne_top ?_
      (lintegral_mono fun x => mul_le_mul_left (χ.tsum_enorm_block_le x) _)
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact ENNReal.mul_ne_top (by finiteness) hP.2.ne
  have hj : ∀ j, ∫ x, G j x = ∑ i ∈ window j,
      ∫ x, ⟪SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f x,
        SchwartzMap.smulLeftCLM F (χ.blockSchwartz i : E → ℂ) g x⟫_ℂ :=
    fun j => by
    rw [← integral_finsetSum _ fun i _ => integrable_inner_schwartz _ _]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hG_def, hP_def,
      SchwartzMap.smulLeftCLM_apply_apply (χ.blockSchwartz _).hasTemperateGrowth,
      Besov.Cutoff.blockSchwartz_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have h2 := χ.block_mul_sum_window χ j x
    calc (χ.block j x : ℂ) * ⟪f x, g x⟫_ℂ =
        ((χ.block j x * ∑ i ∈ window j, χ.block i x : ℝ) : ℂ) * ⟪f x, g x⟫_ℂ := by rw [h2]
      _ = _ := by
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  calc ‖∫ x, P x‖ₑ = ‖∑' j, ∫ x, G j x‖ₑ := by
        rw [← integral_tsum hmeas hfin]
        exact congrArg _ (integral_congr_ae (ae_of_all _ hpt))
    _ ≤ ∑' j, ‖∫ x, G j x‖ₑ := enorm_tsum_le_tsum_enorm
    _ ≤ _ := ENNReal.tsum_le_tsum fun j => by
        rw [hj, Finset.mul_sum]
        exact (enorm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => enorm_integral_inner_le m _ _)

/-- **Dyadic profile of `H^m_ℓ`, lower bound, on Schwartz functions** (He 2018, Theorem 5.1):
`‖f‖²_{H^m_ℓ} ≤ C ∑_j 2^{2jℓ} ‖θ_j f‖²_{H^m}`, all real `m, ℓ`. By duality: with the dual element
`g` of `f` (`exists_schwartz_integral_inner_eq`), `‖f‖² = ∫ ⟪f, g⟫`, which the dyadic decomposition
of the pairing, Cauchy–Schwarz and the upper bound in `H^{-m}_{-ℓ}` bound by
`(∑_j 2^{2jℓ} ‖θ_j f‖²_{H^m})^{1/2} C ‖g‖_{H^{-m}_{-ℓ}}`, with `‖g‖_{H^{-m}_{-ℓ}} = ‖f‖_{H^m_ℓ}`. -/
theorem exists_enorm_ofSchwartz_sq_le_tsum_weight_mul_enorm_sq (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      ‖(WeightedBesselPotentialSpace.ofSchwartz f :
          WeightedBesselPotentialSpace E F m ℓ 2)‖ₑ ^ 2 ≤
        C * ∑' j, (weight ℓ j * ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) :
          BesselPotentialSpace E F m 2)‖ₑ) ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_tsum_weight_mul_enorm_ofSchwartz_smulLeftCLM_blockSchwartz_sq_le χ (F := F) (-m) (-ℓ)
  set c := ENNReal.ofReal ((2 : ℝ) ^ |ℓ|)
  refine ⟨c ^ 2 * 9 * C₁, by finiteness, fun f => ?_⟩
  obtain ⟨g, hgn, hgi⟩ := exists_schwartz_integral_inner_eq m ℓ f
  set x := ‖(WeightedBesselPotentialSpace.ofSchwartz f :
    WeightedBesselPotentialSpace E F m ℓ 2)‖ₑ
  set a : ℕ → ℝ≥0∞ := fun j => ‖(BesselPotentialSpace.ofSchwartz
    (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) : BesselPotentialSpace E F m 2)‖ₑ
  set b : ℕ → ℝ≥0∞ := fun i => ‖(BesselPotentialSpace.ofSchwartz
    (SchwartzMap.smulLeftCLM F (χ.blockSchwartz i : E → ℂ) g) : BesselPotentialSpace E F (-m) 2)‖ₑ
  set A := ∑' j, (weight ℓ j * a j) ^ 2
  have hx2 : x ^ 2 = ‖∫ x, ⟪f x, g x⟫_ℂ‖ₑ := by
    rw [hgi, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hgx : ‖(WeightedBesselPotentialSpace.ofSchwartz g :
      WeightedBesselPotentialSpace E F (-m) (-ℓ) 2)‖ₑ = x := by
    rw [← ofReal_norm, hgn, ofReal_norm]
  have hB : ∑' j, (weight (-ℓ) j * ∑ i ∈ window j, b i) ^ 2 ≤ c ^ 2 * 9 * C₁ * x ^ 2 := by
    calc ∑' j, (weight (-ℓ) j * ∑ i ∈ window j, b i) ^ 2
        ≤ ∑' j, (c * ∑ i ∈ window j, weight (-ℓ) i * b i) ^ 2 := by
          refine ENNReal.tsum_le_tsum fun j => pow_le_pow_left₀ zero_le ?_ 2
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← mul_assoc]
          gcongr
          have h := Besov.Cutoff.weight_le_of_mem_window (s := -ℓ) hi
          rwa [abs_neg] at h
      _ = c ^ 2 * ∑' j, (∑ i ∈ window j, weight (-ℓ) i * b i) ^ 2 := by
          simp_rw [mul_pow]
          exact ENNReal.tsum_mul_left
      _ ≤ c ^ 2 * (9 * (C₁ * x ^ 2)) := by
          gcongr
          refine (Besov.tsum_sum_window_sq_le _).trans ?_
          gcongr
          rw [← hgx]
          exact h₁ g
      _ = c ^ 2 * 9 * C₁ * x ^ 2 := by ring
  have key : x ^ 2 ≤ ∑' j, (weight ℓ j * a j) * (weight (-ℓ) j * ∑ i ∈ window j, b i) := by
    rw [hx2]
    refine (enorm_integral_inner_le_tsum χ m f g).trans (le_of_eq (tsum_congr fun j => ?_))
    rw [mul_mul_mul_comm, Besov.Cutoff.weight_mul_weight_neg, one_mul]
  have h4 : x ^ 2 * x ^ 2 ≤ c ^ 2 * 9 * C₁ * A * x ^ 2 := by
    calc x ^ 2 * x ^ 2 = (x ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑' j, (weight ℓ j * a j) * (weight (-ℓ) j * ∑ i ∈ window j, b i)) ^ 2 :=
          pow_le_pow_left₀ zero_le key 2
      _ ≤ A * ∑' j, (weight (-ℓ) j * ∑ i ∈ window j, b i) ^ 2 := ENNReal.tsum_mul_sq_le _ _
      _ ≤ A * (c ^ 2 * 9 * C₁ * x ^ 2) := by gcongr
      _ = c ^ 2 * 9 * C₁ * A * x ^ 2 := by ring
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx]
    simp
  exact (ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 hx) (ENNReal.pow_ne_top enorm_ne_top)).1 h4

end Lower

/-! ### The dyadic profile of `H^m_ℓ` (He's Theorem 5.1) -/

namespace WeightedBesselPotentialSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `(2^{jℓ} ‖x‖)²` in `ℝ≥0∞`. -/
theorem ofReal_two_rpow_mul_norm_sq {X : Type*} [SeminormedAddCommGroup X] (ℓ : ℝ) (j : ℕ)
    (x : X) : ENNReal.ofReal (((2 : ℝ) ^ (ℓ * j) * ‖x‖) ^ 2) = (weight ℓ j * ‖x‖ₑ) ^ 2 := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm]
  rfl

/-- **Dyadic profile of `H^m_ℓ`, upper bound** (He 2018, Theorem 5.1), all real `m, ℓ`:
`∑_j 2^{2jℓ} ‖θ_j u‖²_{H^m} ≤ C ‖u‖²_{H^m_ℓ}` for every `u ∈ H^m_ℓ`, the series being summable;
`θ_j = χ.block j` are the dyadic blocks of a cutoff `χ` read in the space variable. -/
theorem exists_summable_and_tsum_sq_norm_dyadicBlock_le (m ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeightedBesselPotentialSpace E F m ℓ 2,
      Summable (fun j : ℕ => ((2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j u‖) ^ 2) ∧
        ∑' j : ℕ, ((2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j u‖) ^ 2 ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hCb⟩ :=
    exists_tsum_weight_mul_enorm_ofSchwartz_smulLeftCLM_blockSchwartz_sq_le χ (F := F) m ℓ
  have hN : ∀ (N : ℕ) (u : WeightedBesselPotentialSpace E F m ℓ 2),
      ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j u‖) ^ 2 ≤
        C.toReal * ‖u‖ ^ 2 := by
    intro N u
    refine (denseRange_ofSchwartz (E := E) (F := F) (m := m) (ℓ := ℓ) (p := 2)
      ENNReal.ofNat_ne_top).induction_on u (isClosed_le (continuous_finsetSum _ fun j _ =>
        (continuous_const.mul (dyadicBlock χ F m ℓ j).continuous.norm).pow 2)
        (continuous_const.mul (continuous_norm.pow 2))) fun f => ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    simp_rw [dyadicBlock_ofSchwartz, ofReal_two_rpow_mul_norm_sq]
    calc ∑ j ∈ Finset.range N, (weight ℓ j * ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) :
          BesselPotentialSpace E F m 2)‖ₑ) ^ 2
        ≤ ∑' j, (weight ℓ j * ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) :
          BesselPotentialSpace E F m 2)‖ₑ) ^ 2 := ENNReal.sum_le_tsum _
      _ ≤ C * ‖(ofSchwartz f : WeightedBesselPotentialSpace E F m ℓ 2)‖ₑ ^ 2 := hCb f
      _ = ENNReal.ofReal (C.toReal * ‖(ofSchwartz f : WeightedBesselPotentialSpace E F m ℓ 2)‖ ^ 2)
          := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC,
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact ⟨C.toReal, ENNReal.toReal_nonneg, fun u =>
    ⟨summable_of_sum_range_le (fun j => by positivity) fun N => hN N u,
      Real.tsum_le_of_sum_range_le (fun j => by positivity) fun N => hN N u⟩⟩

/-- **Dyadic profile of `H^m_ℓ`, lower bound** (He 2018, Theorem 5.1), all real `m, ℓ`:
`‖u‖²_{H^m_ℓ} ≤ C ∑_j 2^{2jℓ} ‖θ_j u‖²_{H^m}` for every `u ∈ H^m_ℓ`. -/
theorem exists_sq_norm_le_tsum_sq_norm_dyadicBlock (m ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeightedBesselPotentialSpace E F m ℓ 2,
      ‖u‖ ^ 2 ≤ C * ∑' j : ℕ, ((2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j u‖) ^ 2 := by
  obtain ⟨CL, hCL, hCLb⟩ := exists_enorm_ofSchwartz_sq_le_tsum_weight_mul_enorm_sq χ (F := F) m ℓ
  obtain ⟨CU, hCU, hCUb⟩ := exists_summable_and_tsum_sq_norm_dyadicBlock_le χ (F := F) m ℓ
  set S : WeightedBesselPotentialSpace E F m ℓ 2 → ℕ → ℝ :=
    fun u j => ((2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j u‖) ^ 2
  have hSch : ∀ f : 𝓢(E, F), ‖(ofSchwartz f : WeightedBesselPotentialSpace E F m ℓ 2)‖ ^ 2 ≤
      CL.toReal * ∑' j, S (ofSchwartz f) j := fun f => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by have := (hCUb (ofSchwartz f)).2; positivity),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCL,
      ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hCUb _).1,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [ofReal_two_rpow_mul_norm_sq, dyadicBlock_ofSchwartz]
    exact hCLb f
  have hsplit : ∀ (u : WeightedBesselPotentialSpace E F m ℓ 2) (f : 𝓢(E, F)),
      ∑' j, S (ofSchwartz f) j ≤ 2 * ∑' j, S u j + 2 * (CU * ‖ofSchwartz f - u‖ ^ 2) := by
    intro u f
    have h1 := hCUb u
    have h2 := hCUb (ofSchwartz f - u)
    calc ∑' j, S (ofSchwartz f) j ≤ ∑' j, (2 * S u j + 2 * S (ofSchwartz f - u) j) := by
          refine (hCUb _).1.tsum_le_tsum (fun j => ?_) ((h1.1.mul_left 2).add (h2.1.mul_left 2))
          have e : ofSchwartz f = u + (ofSchwartz f - u) := (add_sub_cancel _ _).symm
          have hle : ‖dyadicBlock χ F m ℓ j (ofSchwartz f)‖ ≤
              ‖dyadicBlock χ F m ℓ j u‖ + ‖dyadicBlock χ F m ℓ j (ofSchwartz f - u)‖ := by
            conv_lhs => rw [e, map_add]
            exact norm_add_le _ _
          simp only [S]
          calc ((2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j (ofSchwartz f)‖) ^ 2
              ≤ ((2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j u‖ +
                  (2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j (ofSchwartz f - u)‖) ^ 2 := by
                rw [← mul_add]
                gcongr
            _ ≤ _ := by
                have := add_sq_le (a := (2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j u‖)
                  (b := (2 : ℝ) ^ (ℓ * j) * ‖dyadicBlock χ F m ℓ j (ofSchwartz f - u)‖)
                linarith
      _ = 2 * ∑' j, S u j + 2 * ∑' j, S (ofSchwartz f - u) j := by
          rw [(h1.1.mul_left 2).tsum_add (h2.1.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ ≤ 2 * ∑' j, S u j + 2 * (CU * ‖ofSchwartz f - u‖ ^ 2) := by
          gcongr
          exact h2.2
  refine ⟨2 * CL.toReal, by positivity, fun u => ?_⟩
  obtain ⟨x, hx, hxu⟩ := mem_closure_iff_seq_limit.1
    ((denseRange_ofSchwartz (E := E) (F := F) (m := m) (ℓ := ℓ) (p := 2)
      ENNReal.ofNat_ne_top) u)
  choose f hf using hx
  have hlim1 : Filter.Tendsto (fun n => ‖x n‖ ^ 2) Filter.atTop (nhds (‖u‖ ^ 2)) :=
    hxu.norm.pow 2
  have hlim2 : Filter.Tendsto (fun n => CL.toReal * (2 * ∑' j, S u j +
      2 * (CU * ‖x n - u‖ ^ 2))) Filter.atTop
      (nhds (CL.toReal * (2 * ∑' j, S u j + 2 * (CU * 0 ^ 2)))) := by
    refine Filter.Tendsto.const_mul _ (tendsto_const_nhds.add (Filter.Tendsto.const_mul _
      (Filter.Tendsto.const_mul _ (Filter.Tendsto.pow ?_ 2))))
    exact tendsto_iff_norm_sub_tendsto_zero.1 hxu
  have h := le_of_tendsto_of_tendsto' hlim1 hlim2 fun n => by
    rw [← hf n]
    exact (hSch (f n)).trans (mul_le_mul_of_nonneg_left (hsplit u (f n)) ENNReal.toReal_nonneg)
  simpa [S, mul_add, mul_assoc, mul_left_comm] using h

/-! ### Truncations to small `‖v‖` (He's (2.16)) -/

/-- **Truncations to small `‖v‖`** (He 2018, (2.16)), all real `a, w`: the truncation
`U_N u = ∑_{j ≤ N} θ_j u` satisfies `‖U_N u‖_{H^a} ≤ C 2^{N (-w)⁺} ‖u‖_{H^a_w}`, uniformly in `N`.
Proof: the lower bound of the dyadic profile of `H^a = H^a_0` for `U_N u`, the identity
`θ_i U_N u = ∑_{j ≤ N, j ∈ window i} θ_i θ_j u`, and the upper bound of the profile of `H^a_w`. -/
theorem exists_norm_sum_dyadicBlock_le (a w : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (u : WeightedBesselPotentialSpace E F a w 2),
      ‖∑ j ∈ Finset.range (N + 1), dyadicBlock χ F a w j u‖ ≤
        C * (2 : ℝ) ^ (max (-w) 0 * N) * ‖u‖ := by
  classical
  obtain ⟨CL, hCL, hCLb⟩ := exists_sq_norm_le_tsum_sq_norm_dyadicBlock χ (F := F) a 0
  obtain ⟨CU₀, -, hCU0⟩ := exists_summable_and_tsum_sq_norm_dyadicBlock_le χ (F := F) a 0
  obtain ⟨CU, hCU, hCUb⟩ := exists_summable_and_tsum_sq_norm_dyadicBlock_le χ (F := F) a w
  obtain ⟨K, hK, hKb⟩ := exists_norm_dyadicBlock_le χ (F := F) a 0
  refine ⟨3 * K * Real.sqrt (CL * CU), by positivity, fun N u => ?_⟩
  set p := max (-w) 0
  set R := Finset.range (N + 1)
  set y := ∑ j ∈ R, dyadicBlock χ F a w j u
  set v₀ : WeightedBesselPotentialSpace E F a 0 2 := ofBessel y
  have hv₀ : ‖v₀‖ = ‖y‖ := by
    have h := (toBesselₗᵢ E F a 0 2).symm.norm_map y
    rwa [toBesselₗᵢ_symm_apply] at h
  have hzero : ∀ i j, j ∉ window i →
      dyadicBlock χ F a 0 i (ofBessel (dyadicBlock χ F a w j u)) = 0 := fun i j hij => by
    refine BesselPotentialSpace.ext ?_
    rw [toDistribution_dyadicBlock, toDistribution_ofBessel, toDistribution_dyadicBlock,
      smulLeftCLM_smulLeftCLM_apply (χ.blockSchwartz j).hasTemperateGrowth
        (hasTemperateGrowth_bracketWeight _),
      smulLeftCLM_smulLeftCLM_apply ((χ.blockSchwartz j).hasTemperateGrowth.mul
        (hasTemperateGrowth_bracketWeight _)) (χ.blockSchwartz i).hasTemperateGrowth]
    have e : (χ.blockSchwartz j : E → ℂ) * bracketWeight (-0) * (χ.blockSchwartz i : E → ℂ) =
        fun _ => 0 := funext fun v => by
      simp only [Pi.mul_apply, neg_zero, bracketWeight_zero, mul_one,
        Besov.Cutoff.blockSchwartz_apply]
      rw [← Complex.ofReal_mul, mul_comm, χ.block_mul_block_eq_zero_of_notMem_window hij v,
        Complex.ofReal_zero]
    rw [e, smulLeftCLM_const, zero_smul, BesselPotentialSpace.toDistribution_zero]
  set c : ℕ → ℝ≥0∞ := fun j => if j ∈ R then ‖dyadicBlock χ F a w j u‖ₑ else 0
  have hθ : ∀ i, ‖dyadicBlock χ F a 0 i v₀‖ₑ ≤ ENNReal.ofReal K * ∑ j ∈ window i, c j := by
    intro i
    have hsum : dyadicBlock χ F a 0 i v₀ =
        ∑ j ∈ R, dyadicBlock χ F a 0 i (ofBessel (dyadicBlock χ F a w j u)) := by
      simp only [v₀, y, ← toBesselₗᵢ_symm_apply, map_sum]
    rw [hsum]
    refine (enorm_sum_le _ _).trans ?_
    calc ∑ j ∈ R, ‖dyadicBlock χ F a 0 i (ofBessel (dyadicBlock χ F a w j u))‖ₑ
        ≤ ∑ j ∈ R, if j ∈ window i then
            ENNReal.ofReal K * ‖dyadicBlock χ F a w j u‖ₑ else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · have h := hKb i (ofBessel (dyadicBlock χ F a w j u))
            rw [neg_zero, zero_mul, Real.rpow_zero, mul_one, ← toBesselₗᵢ_symm_apply,
              LinearIsometryEquiv.norm_map] at h
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK]
            exact ENNReal.ofReal_le_ofReal h
          · rw [hzero i j hj, enorm_zero]
      _ = ENNReal.ofReal K * ∑ j ∈ window i, c j := by
          rw [Finset.sum_ite_mem, Finset.mul_sum, Finset.inter_comm, ← Finset.sum_ite_mem]
          exact Finset.sum_congr rfl fun j _ => by simp only [c]; split_ifs <;> simp
  have hc : ∀ j, c j ≤ ENNReal.ofReal ((2 : ℝ) ^ (p * N)) *
      (weight w j * ‖dyadicBlock χ F a w j u‖ₑ) := fun j => by
    simp only [c]
    split_ifs with hj
    · rw [← mul_assoc]
      refine le_mul_of_one_le_left zero_le ?_
      rw [weight, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two ?_)
      have hjN : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rcases le_total 0 w with hw | hw
      · have : p = 0 := max_eq_right (by linarith)
        rw [this]
        positivity
      · have : p = -w := max_eq_left (by linarith)
        rw [this]
        nlinarith
    · exact zero_le
  have hL := hCLb v₀
  rw [← ENNReal.ofReal_le_ofReal_iff (by have := (hCU0 v₀).2; positivity),
    ENNReal.ofReal_mul hCL, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hCU0 v₀).1,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ofReal_norm, hv₀] at hL
  simp_rw [ofReal_two_rpow_mul_norm_sq] at hL
  have hU := (hCUb u).2
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hCUb u).1] at hU
  simp_rw [ofReal_two_rpow_mul_norm_sq] at hU
  have hfin : ENNReal.ofReal (‖y‖ ^ 2) ≤
      ENNReal.ofReal ((3 * K * Real.sqrt (CL * CU) * (2 : ℝ) ^ (p * N) * ‖u‖) ^ 2) := by
    calc ENNReal.ofReal (‖y‖ ^ 2)
        = ENNReal.ofReal ‖y‖ ^ 2 := ENNReal.ofReal_pow (norm_nonneg _) 2
      _ ≤ ENNReal.ofReal CL * ∑' i, (weight 0 i * ‖dyadicBlock χ F a 0 i v₀‖ₑ) ^ 2 := hL
      _ ≤ ENNReal.ofReal CL * ∑' i, (ENNReal.ofReal K * ∑ j ∈ window i, c j) ^ 2 := by
          refine mul_le_mul_right (ENNReal.tsum_le_tsum fun i =>
            pow_le_pow_left₀ zero_le ?_ 2) _
          simp only [Besov.Cutoff.weight, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          exact hθ i
      _ = ENNReal.ofReal CL * (ENNReal.ofReal K ^ 2 * ∑' i, (∑ j ∈ window i, c j) ^ 2) := by
          simp_rw [mul_pow]
          rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal CL * (ENNReal.ofReal K ^ 2 * (9 * ∑' j, c j ^ 2)) := by
          gcongr
          exact Besov.tsum_sum_window_sq_le c
      _ ≤ ENNReal.ofReal CL * (ENNReal.ofReal K ^ 2 * (9 * (ENNReal.ofReal ((2 : ℝ) ^ (p * N)) ^ 2
            * ENNReal.ofReal (CU * ‖u‖ ^ 2)))) := by
          gcongr
          refine (ENNReal.tsum_le_tsum fun j => pow_le_pow_left₀ zero_le (hc j) 2).trans ?_
          simp_rw [mul_pow (ENNReal.ofReal _)]
          rw [ENNReal.tsum_mul_left]
          gcongr
      _ = ENNReal.ofReal (CL * (K ^ 2 * (9 * (((2 : ℝ) ^ (p * N)) ^ 2 * (CU * ‖u‖ ^ 2))))) := by
          rw [ENNReal.ofReal_mul hCL, ENNReal.ofReal_mul (sq_nonneg K),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_mul (sq_nonneg _),
            ENNReal.ofReal_pow hK, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 ^ (p * N)),
            ENNReal.ofReal_ofNat]
      _ = _ := by
          congr 1
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hfin

end WeightedBesselPotentialSpace

end PDEResLib
