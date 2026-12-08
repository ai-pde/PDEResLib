import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.UnitCubeBound
import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.Profile
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# Pointwise decay of phase-regular functions (weighted Sobolev embedding in phase space)

Let `g : ℝ³ × ℝ³ → ℝ` be smooth with `⟨X⟩^{w(α)/2} ⟨V⟩^{m/2} ∂^α_X ∂^β_V g ∈ L²(ℝ⁶)` for all
`α, β, m` (the class `IsPhaseRegular η` of `Spaces.lean`, with `w(α) = η + 2|α|`). Then

* `slice_decay` — for every `X`, `sup_V |V|ᵏ |∇ⁿ_V g(X, V)| < ∞` (each slice is Schwartz);
* `locUnif_bound` — for every `X₀, r, m, α, β`,
  `sup_{|X − X₀| < r, V} ⟨V⟩ᵐ |∂^α_X ∂^β_V g(X, V)| < ∞` (locally uniform in `X`).

The proof is the elementary unit-cube bound of
`Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/UnitCubeBound.lean`
(`|u(x)| ≲ Σ_T ‖∂_T u‖_{L²(x + [0,1]⁶)}`) in the coordinates `ℝ^{Fin 3 ⊕ Fin 3} ≅ ℝ³ × ℝ³`,
applied to `u = ∂^α_X ∂^β_V g` with the weight `⟨V⟩ᵐ` (comparable on unit cubes); on the cube,
`⟨X⟩^{w}` is bounded below. Mixed derivatives are iterated derivatives `D^k G (e_{s₁}, …, e_{sₖ})`
along coordinate directions, commuted by the symmetry of iterated derivatives
(`PDEResLib.iteratedFDeriv_comp_perm_of_contDiff`).

This file does not import `Spaces.lean`. The coordinate partials are represented abstractly: a
family `P α β` with `P α β X V = ∇^{|α|+|β|} g(X, V)(dirList α β)` (`hP`), where `dirList α β`
is the list of directions of `∂^α_X ∂^β_V` — definitionally the list `PhaseCalc.lst α β` of
`Spaces.lean`. There, `P = fun α β => pdXV α β g`, `hP` follows from `pdXV_eq`, `ddL_eq` and
`rfl`, and `hL2` is the second conjunct of `IsPhaseRegular η g`:

    theorem IsPhaseRegular.slice_decay ... :=
      PhaseEmbedding.slice_decay (P := fun α β => pdXV α β g) hg.1
        (fun α β X V => by rw [PhaseCalc.pdXV_eq hg.1, PhaseCalc.ddL_eq hg.1]; rfl) hg.2 X k n
-/

open MeasureTheory Set Finset Function
open PDEResLib (bracket bracket_le_four_mul bracket_pos continuous_bracket exists_le_bracket_rpow
  norm_le_bracket)
open scoped ENNReal ContDiff

noncomputable section


namespace KineticTheory.Implosion.PhaseEmbedding


/-! ### Coordinates of phase space -/

/-- The direction `eᵢ` in `X`. -/
def eX (i : Fin 3) : Vel 3 × Vel 3 := (EuclideanSpace.single i 1, 0)

/-- The direction `eᵢ` in `V`. -/
def eV (i : Fin 3) : Vel 3 × Vel 3 := (0, EuclideanSpace.single i 1)

/-- The list of directions of `∂^α_X ∂^β_V` (the same as `PhaseCalc.lst` of `Spaces.lean`). -/
def dirList (α β : Fin 3 → ℕ) : List (Vel 3 × Vel 3) :=
  List.replicate (α 0) (eX 0) ++ List.replicate (α 1) (eX 1) ++ List.replicate (α 2) (eX 2) ++
    List.replicate (β 0) (eV 0) ++ List.replicate (β 1) (eV 1) ++ List.replicate (β 2) (eV 2)

/-- Coordinate indices of `ℝ³ × ℝ³`. -/
abbrev Idx := Fin 3 ⊕ Fin 3

/-- Count indices with decidable equality (the derived `BEq` of `Sum` has no `LawfulBEq`). -/
local instance (priority := high) idxBEq : BEq Idx := instBEqOfDecidableEq

/-- `dirList` in indices. -/
def idxList (α β : Fin 3 → ℕ) : List Idx :=
  List.replicate (α 0) (.inl 0) ++ List.replicate (α 1) (.inl 1) ++
    List.replicate (α 2) (.inl 2) ++ List.replicate (β 0) (.inr 0) ++
    List.replicate (β 1) (.inr 1) ++ List.replicate (β 2) (.inr 2)

/-- Every list of indices is a permutation of a sorted one. -/
theorem perm_idxList (l : List Idx) :
    l.Perm (idxList (fun i => l.count (.inl i)) (fun i => l.count (.inr i))) := by
  rw [List.perm_iff_count]
  intro a
  rcases a with i | i <;> fin_cases i <;> simp [idxList, List.count_replicate]

/-- The coordinate map `ℝ^{Fin 3 ⊕ Fin 3} → ℝ³ × ℝ³` (linear part). -/
def phiLin : (Idx → ℝ) →ₗ[ℝ] Vel 3 × Vel 3 where
  toFun z := (WithLp.toLp 2 fun i => z (.inl i), WithLp.toLp 2 fun i => z (.inr i))
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

/-- The coordinate map `ℝ^{Fin 3 ⊕ Fin 3} → ℝ³ × ℝ³`. -/
def phi : (Idx → ℝ) →L[ℝ] Vel 3 × Vel 3 := LinearMap.toContinuousLinearMap phiLin

/-- `phi z` equals `(WithLp.toLp 2 fun i => z (.inl i), WithLp.toLp 2 fun i => z (.inr i))`. -/
theorem phi_apply (z : Idx → ℝ) :
    phi z = (WithLp.toLp 2 fun i => z (.inl i), WithLp.toLp 2 fun i => z (.inr i)) := rfl

/-- `phi` pushes `volume` forward to `volume`. -/
theorem measurePreserving_phi : MeasurePreserving phi volume volume := by
  have e : (phi : (Idx → ℝ) → Vel 3 × Vel 3) =
      Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘ MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ :=
    rfl
  rw [e]
  exact ((PiLp.volume_preserving_toLp (Fin 3)).prod (PiLp.volume_preserving_toLp (Fin 3))).comp
    (volume_measurePreserving_sumPiEquivProdPi _)

/-- The coordinate directions. -/
def ed (k : Idx) : Vel 3 × Vel 3 := phi (Pi.single k 1)

/-- `ed (.inl i)` equals `eX i`. -/
theorem ed_inl (i : Fin 3) : ed (.inl i) = eX i := by
  refine Prod.ext ?_ ?_ <;> ext j <;> simp [ed, phi_apply, eX, Pi.single_apply]

/-- `ed (.inr i)` equals `eV i`. -/
theorem ed_inr (i : Fin 3) : ed (.inr i) = eV i := by
  refine Prod.ext ?_ ?_ <;> ext j <;> simp [ed, phi_apply, eV, Pi.single_apply]

/-- `dirList α β` equals `(idxList α β).map ed`. -/
theorem dirList_eq (α β : Fin 3 → ℕ) : dirList α β = (idxList α β).map ed := by
  simp [dirList, idxList, List.map_append, List.map_replicate, ed_inl, ed_inr]

/-! ### The Japanese bracket -/

/-! ### Unit cubes in phase space -/

/-- If `∀ i, |a i - b i| ≤ 1`, then the norm of `a - b` is bounded above by `2`. -/
theorem norm_sub_le_two {a b : Vel 3} (h : ∀ i, |a i - b i| ≤ 1) : ‖a - b‖ ≤ 2 := by
  have hs : ∀ i, ‖(a - b) i‖ ^ 2 ≤ 1 := fun i => by
    rw [PiLp.sub_apply, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (h i)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  rw [Fin.sum_univ_three]; linarith [hs 0, hs 1, hs 2]

/-- If `y ∈ Icc z (z + 1)`, then the absolute value of `y k - z k` is bounded above by `1`. -/
theorem abs_sub_le_one_of_mem {z y : Idx → ℝ} (hy : y ∈ Icc z (z + 1)) (k : Idx) :
    |y k - z k| ≤ 1 := by
  have h1 : z k ≤ y k := hy.1 k
  have h2 : y k ≤ z k + 1 := hy.2 k
  rw [abs_le]; constructor <;> linarith

/-- If `y ∈ Icc z (z + 1)`, then the norm of `(phi y).1 - (phi z).1` is bounded above by `2`. -/
theorem norm_fst_sub_le {z y : Idx → ℝ} (hy : y ∈ Icc z (z + 1)) :
    ‖(phi y).1 - (phi z).1‖ ≤ 2 :=
  norm_sub_le_two fun i => by simpa [phi_apply] using abs_sub_le_one_of_mem hy (.inl i)

/-- If `y ∈ Icc z (z + 1)`, then the norm of `(phi y).2 - (phi z).2` is bounded above by `2`. -/
theorem norm_snd_sub_le {z y : Idx → ℝ} (hy : y ∈ Icc z (z + 1)) :
    ‖(phi y).2 - (phi z).2‖ ≤ 2 :=
  norm_sub_le_two fun i => by simpa [phi_apply] using abs_sub_le_one_of_mem hy (.inr i)

/-- The coordinates of `(X, V)`. -/
def coords (X V : Vel 3) : Idx → ℝ := Sum.elim (fun i => X i) (fun i => V i)

/-- `phi (coords X V)` equals `(X, V)`. -/
theorem phi_coords (X V : Vel 3) : phi (coords X V) = (X, V) := by
  refine Prod.ext ?_ ?_ <;> ext i <;> simp [phi_apply, coords]

/-! ### Coordinate derivatives as iterated derivatives -/

section CoordDeriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative along the tuple of indices `idxList α β` is the derivative along the list of
directions `dirList α β`. -/
theorem iteratedFDeriv_idxList_get (G : Vel 3 × Vel 3 → F) (α β : Fin 3 → ℕ)
    (x : Vel 3 × Vel 3) :
    iteratedFDeriv ℝ (idxList α β).length G x (fun j => ed ((idxList α β).get j)) =
      iteratedFDeriv ℝ (dirList α β).length G x (fun k => (dirList α β).get k) := by
  set l := idxList α β
  have hl : List.ofFn (fun j => ed (l.get j)) = l.map ed := by
    conv_rhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]; rfl
  rw [dirList_eq, ← hl, PDEResLib.iteratedFDeriv_ofFn_get]

/-- The mixed derivative `∂_T` (in the coordinates of `ℝ^{Fin 3 ⊕ Fin 3}`) of
`y ↦ Dᵏ G(φ y)(e_{s₁}, …, e_{sₖ})` is `D^{|T|+k} G(φ y)` along the directions of `T` (listed by
`T.equivFin`) followed by those of `s`. -/
theorem iteratedFDeriv_comp_phi_single {G : Vel 3 × Vel 3 → F} (hG : ContDiff ℝ ∞ G) {k : ℕ}
    (s : Fin k → Idx) (T : Finset Idx) (y : Idx → ℝ) :
    iteratedFDeriv ℝ T.card (fun y => iteratedFDeriv ℝ k G (phi y) (fun j => ed (s j))) y
        (fun j => Pi.single (T.equivFin.symm j : Idx) (1 : ℝ)) =
      iteratedFDeriv ℝ (T.card + k) G (phi y)
        (fun j => ed (Fin.append (fun j => (T.equivFin.symm j : Idx)) s j)) := by
  have hu := PDEResLib.contDiff_iteratedFDeriv_apply hG k fun j => ed (s j)
  have e : (fun y => iteratedFDeriv ℝ k G (phi y) (fun j => ed (s j))) =
      (fun q => iteratedFDeriv ℝ k G q (fun j => ed (s j))) ∘ phi := rfl
  rw [e, phi.iteratedFDeriv_comp_right hu y (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    PDEResLib.iteratedFDeriv_iteratedFDeriv_apply (hG.contDiffAt.of_le (mod_cast le_top))]
  congr 1
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [ed]

end CoordDeriv

/-! ### The weighted bound for all mixed derivatives -/

section Core

variable {G : Vel 3 × Vel 3 → ℝ}

/-- **Pointwise bound, locally uniform in `X`**, for the derivatives `Dᵏ G (e_{s₁}, …, e_{sₖ})` of
`G` along any tuple `s` of coordinate directions, given weighted `L²` bounds of all such
derivatives (with any `X`-weight exponent `p`). -/
theorem iteratedFDeriv_bound (hG : ContDiff ℝ ∞ G)
    (hall : ∀ (k : ℕ) (s : Fin k → Idx) (m : ℕ), ∃ p : ℝ,
      ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ p * bracket V ^ m *
        iteratedFDeriv ℝ k G (X, V) (fun j => ed (s j)) ^ 2) < ⊤)
    {k : ℕ} (s : Fin k → Idx) (X₀ : Vel 3) (r : ℝ) (m : ℕ) :
    ∃ C, ∀ X ∈ Metric.ball X₀ r, ∀ V,
      bracket V ^ m * |iteratedFDeriv ℝ k G (X, V) (fun j => ed (s j))| ≤ C := by
  set u := fun q => iteratedFDeriv ℝ k G q (fun j => ed (s j)) with hu_def
  have hu : ContDiff ℝ ∞ u := PDEResLib.contDiff_iteratedFDeriv_apply hG k _
  set v : (Idx → ℝ) → ℝ := fun y => u (phi y) with hv_def
  have hv : ContDiff ℝ ∞ v := hu.comp phi.contDiff
  -- the mixed derivative `∂_T v` as an iterated derivative of `G`
  set sT : ∀ T : Finset Idx, Fin (T.card + k) → Idx := fun T =>
    Fin.append (fun j => (T.equivFin.symm j : Idx)) s
  have hpdS : ∀ (T : Finset Idx) y,
      iteratedFDeriv ℝ T.card v y (fun j => Pi.single (T.equivFin.symm j : Idx) (1 : ℝ)) =
        iteratedFDeriv ℝ (T.card + k) G (phi y) (fun j => ed (sT T j)) :=
    fun T y => iteratedFDeriv_comp_phi_single hG s T y
  set W : (Idx → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (bracket (phi y).2 ^ m) with hW_def
  have hWm : Measurable W :=
    ((continuous_bracket.comp (continuous_snd.comp phi.continuous)).pow
      m).measurable.ennreal_ofReal
  -- the integral bound on each cube
  have hT : ∀ T : Finset Idx, ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ z : Idx → ℝ, (phi z).1 ∈ Metric.ball X₀ r →
      ∫⁻ y in Icc z (z + 1), (W y * ‖iteratedFDeriv ℝ T.card v y
        (fun j => Pi.single (T.equivFin.symm j : Idx) (1 : ℝ))‖ₑ) ^ 2 ≤ B := by
    intro T
    obtain ⟨p, hp⟩ := hall (T.card + k) (sT T) (2 * m)
    obtain ⟨c, hc, hcY⟩ := exists_le_bracket_rpow (E := Vel 3) p (‖X₀‖ + r + 2)
    set D := fun q => iteratedFDeriv ℝ (T.card + k) G q (fun j => ed (sT T j))
    set F : Vel 3 × Vel 3 → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (bracket q.1 ^ p * bracket q.2 ^ (2 * m) * D q ^ 2) with hF_def
    have hFm : Measurable F := by
      refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
      have hD : Continuous D := (PDEResLib.contDiff_iteratedFDeriv_apply hG _ _).continuous
      have h1 : Continuous fun q : Vel 3 × Vel 3 => bracket q.1 ^ p :=
        (continuous_bracket.comp continuous_fst).rpow_const fun q =>
          Or.inl (bracket_pos _).ne'
      exact (h1.mul ((continuous_bracket.comp continuous_snd).pow _)).mul (hD.pow 2)
    refine ⟨ENNReal.ofReal c⁻¹ * ∫⁻ X, ∫⁻ V, F (X, V),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp, fun z hz => ?_⟩
    calc ∫⁻ y in Icc z (z + 1), (W y * ‖iteratedFDeriv ℝ T.card v y
          (fun j => Pi.single (T.equivFin.symm j : Idx) (1 : ℝ))‖ₑ) ^ 2
        ≤ ∫⁻ y in Icc z (z + 1), ENNReal.ofReal c⁻¹ * F (phi y) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
          have hY : ‖(phi y).1‖ ≤ ‖X₀‖ + r + 2 := by
            have h1 := norm_fst_sub_le hy
            have h2 : ‖(phi z).1 - X₀‖ < r := by rw [← dist_eq_norm]; exact hz
            have h3 := norm_sub_le_norm_sub_add_norm_sub (phi y).1 (phi z).1 X₀
            have h4 := norm_sub_norm_le (phi y).1 X₀
            linarith
          have h1 : 1 ≤ c⁻¹ * bracket (phi y).1 ^ p := by
            rw [le_inv_mul_iff₀ hc, mul_one]; exact hcY _ hY
          have ha := pow_nonneg (bracket_pos (phi y).2).le m
          rw [hW_def, hpdS, hF_def, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul ha,
            ← ENNReal.ofReal_pow (mul_nonneg ha (abs_nonneg _)),
            ← ENNReal.ofReal_mul (inv_pos.2 hc).le]
          refine ENNReal.ofReal_le_ofReal ?_
          set a := bracket (phi y).2
          set d := D (phi y)
          calc (a ^ m * |d|) ^ 2 = 1 * (a ^ (2 * m) * d ^ 2) := by
                rw [mul_pow, sq_abs, ← pow_mul, mul_comm m 2, one_mul]
            _ ≤ (c⁻¹ * bracket (phi y).1 ^ p) * (a ^ (2 * m) * d ^ 2) :=
                mul_le_mul_of_nonneg_right h1
                  (mul_nonneg (pow_nonneg (bracket_pos _).le _) (sq_nonneg _))
            _ = _ := by ring
      _ ≤ ∫⁻ y, ENNReal.ofReal c⁻¹ * F (phi y) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ q, F q := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            measurePreserving_phi.lintegral_comp hFm]
      _ = _ := by rw [Measure.volume_eq_prod, lintegral_prod _ hFm.aemeasurable]
  choose B hB using hT
  refine ⟨(ENNReal.ofReal (4 ^ m) * ∑ T : Finset Idx, B T ^ (1 / 2 : ℝ)).toReal, ?_⟩
  intro X hX V
  have hfin : ENNReal.ofReal (4 ^ m) * ∑ T : Finset Idx, B T ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun T _ =>
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hB T).1.ne)).ne
  set z := coords X V
  have hz : phi z = (X, V) := phi_coords X V
  have hK : ∀ y ∈ Icc z (z + 1), W z ≤ ENNReal.ofReal (4 ^ m) * W y := by
    intro y hy
    rw [hW_def, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (bracket_pos _).le (bracket_le_four_mul (norm_snd_sub_le hy)) m
  have key := PDEResLib.mul_enorm_le_sum_sqrt_setLIntegral_Icc_iteratedFDeriv hv hWm z hK
  have hz1 : (phi z).1 ∈ Metric.ball X₀ r := by rw [hz]; exact hX
  have key2 : W z * ‖v z‖ₑ ≤ ENNReal.ofReal (4 ^ m) * ∑ T : Finset Idx, B T ^ (1 / 2 : ℝ) := by
    refine key.trans ?_
    gcongr with T
    exact (hB T).2 z hz1
  rw [hW_def, hv_def] at key2
  simp only [hz] at key2
  rw [Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_mul (pow_nonneg (bracket_pos V).le m)] at key2
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 key2

end Core

/-! ### Phase-regular functions -/

section Main

variable {g : Vel 3 → Vel 3 → ℝ} {P : (Fin 3 → ℕ) → (Fin 3 → ℕ) → Vel 3 → Vel 3 → ℝ}
  {w : (Fin 3 → ℕ) → ℝ}

/-- The derivative of `g` along a tuple `s` of coordinate directions is the coordinate derivative
`∂^α_X ∂^β_V g`, with `α`, `β` the multiplicities of the directions in `s` (they commute). -/
theorem iteratedFDeriv_ed_eq (hg : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => g p.1 p.2))
    (hP : ∀ α β X V, P α β X V = iteratedFDeriv ℝ (dirList α β).length
      (fun p : Vel 3 × Vel 3 => g p.1 p.2) (X, V) (fun k => (dirList α β).get k))
    {k : ℕ} (s : Fin k → Idx) (X V : Vel 3) :
    iteratedFDeriv ℝ k (fun p : Vel 3 × Vel 3 => g p.1 p.2) (X, V) (fun j => ed (s j)) =
      P (fun i => (List.ofFn s).count (.inl i)) (fun i => (List.ofFn s).count (.inr i)) X V := by
  rw [hP, ← PDEResLib.iteratedFDeriv_ofFn_get, dirList_eq]
  have e : List.ofFn (fun j => ed (s j)) = (List.ofFn s).map ed := by
    rw [List.map_ofFn]; rfl
  rw [e]
  exact PDEResLib.iteratedFDeriv_get_eq_of_perm (hg.contDiffAt.of_le (mod_cast le_top))
    ((perm_idxList (List.ofFn s)).map ed)

/-- The weighted `L²` hypothesis for the sorted derivatives `∂^α_X ∂^β_V` gives it for the
derivatives along any tuple of coordinate directions (they commute). -/
theorem weightedL2_all (hg : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => g p.1 p.2))
    (hP : ∀ α β X V, P α β X V = iteratedFDeriv ℝ (dirList α β).length
      (fun p : Vel 3 × Vel 3 => g p.1 p.2) (X, V) (fun k => (dirList α β).get k))
    (hL2 : ∀ α β (m : ℕ),
      ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ w α * bracket V ^ m * P α β X V ^ 2) < ⊤)
    (k : ℕ) (s : Fin k → Idx) (m : ℕ) :
    ∃ p : ℝ, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ p * bracket V ^ m *
      iteratedFDeriv ℝ k (fun p : Vel 3 × Vel 3 => g p.1 p.2) (X, V) (fun j => ed (s j)) ^ 2) <
        ⊤ := by
  refine ⟨w (fun i => (List.ofFn s).count (.inl i)), ?_⟩
  simp_rw [iteratedFDeriv_ed_eq hg hP s]
  exact hL2 _ _ m

/-- **Locally uniform weighted decay** of `∂^α_X ∂^β_V g`: for every `X₀, r, m, α, β`,
`sup_{|X − X₀| < r, V ∈ ℝ³} ⟨V⟩ᵐ |∂^α_X ∂^β_V g(X, V)| < ∞`. -/
theorem locUnif_bound (hg : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => g p.1 p.2))
    (hP : ∀ α β X V, P α β X V = iteratedFDeriv ℝ (dirList α β).length
      (fun p : Vel 3 × Vel 3 => g p.1 p.2) (X, V) (fun k => (dirList α β).get k))
    (hL2 : ∀ α β (m : ℕ),
      ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ w α * bracket V ^ m * P α β X V ^ 2) < ⊤)
    (X₀ : Vel 3) (r : ℝ) (m : ℕ) (α β : Fin 3 → ℕ) :
    ∃ C, ∀ X ∈ Metric.ball X₀ r, ∀ V, bracket V ^ m * |P α β X V| ≤ C := by
  set l := idxList α β
  obtain ⟨C, hC⟩ := iteratedFDeriv_bound hg (weightedL2_all hg hP hL2) (fun j => l.get j) X₀ r m
  refine ⟨C, fun X hX V => ?_⟩
  have h := hC X hX V
  have e : iteratedFDeriv ℝ l.length (fun p : Vel 3 × Vel 3 => g p.1 p.2) (X, V)
      (fun j => ed (l.get j)) = P α β X V := by
    rw [hP, iteratedFDeriv_idxList_get]
  rwa [e] at h

/-- **Slice decay**: for every `X`, `sup_V |V|ᵏ |∇ⁿ_V g(X, V)| < ∞`. -/
theorem slice_decay (hg : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => g p.1 p.2))
    (hP : ∀ α β X V, P α β X V = iteratedFDeriv ℝ (dirList α β).length
      (fun p : Vel 3 × Vel 3 => g p.1 p.2) (X, V) (fun k => (dirList α β).get k))
    (hL2 : ∀ α β (m : ℕ),
      ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ w α * bracket V ^ m * P α β X V ^ 2) < ⊤)
    (X : Vel 3) (k n : ℕ) :
    ∃ C, ∀ V, ‖V‖ ^ k * ‖iteratedFDeriv ℝ n (g X) V‖ ≤ C := by
  have hall := weightedL2_all hg hP hL2
  set G : Vel 3 × Vel 3 → ℝ := fun p => g p.1 p.2 with hG_def
  have hcoord : ∀ (i : Fin n → Fin 3) (V : Vel 3),
      iteratedFDeriv ℝ n (g X) V (fun k => EuclideanSpace.single (i k) 1) =
        iteratedFDeriv ℝ n G (X, V) (fun k => ed (Sum.inr (i k))) := by
    intro i V
    have e : g X = (fun x => G ((X, 0) + x)) ∘ ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3) := by
      funext V; simp [hG_def]
    have hG' : ContDiff ℝ ∞ (fun x => G ((X, 0) + x)) := hg.comp (contDiff_const.add contDiff_id)
    rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hG' V (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    simp [ed_inr, eV]
  choose C hC using fun i : Fin n → Fin 3 =>
    iteratedFDeriv_bound hg (hall) (fun k => (Sum.inr (i k) : Idx)) X 1 k
  refine ⟨∑ i, C i, fun V => ?_⟩
  calc ‖V‖ ^ k * ‖iteratedFDeriv ℝ n (g X) V‖
      ≤ bracket V ^ k * ∑ i : Fin n → Fin 3,
          ‖iteratedFDeriv ℝ n (g X) V fun k => EuclideanSpace.single (i k) 1‖ :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket V) k)
          (ContinuousMultilinearMap.norm_le_sum_norm_apply_single _) (norm_nonneg _)
          (pow_nonneg (bracket_pos V).le _)
    _ = ∑ i : Fin n → Fin 3,
          bracket V ^ k * |iteratedFDeriv ℝ n G (X, V) (fun k => ed (Sum.inr (i k)))| := by
        rw [Finset.mul_sum]; simp_rw [hcoord, Real.norm_eq_abs]
    _ ≤ ∑ i, C i := Finset.sum_le_sum fun i _ => hC i X (Metric.mem_ball_self one_pos) V

end Main

end KineticTheory.Implosion.PhaseEmbedding
