import PDEResLib.EllipticRegularity.Elliptic.Energy.Boundedness

/-!
# Oscillation decay and Hölder continuity for abstract De Giorgi classes

In an energy setting `E` (`Elliptic/Energy/Setting.lean`):

* `measureToPointwise_dgClass` — **De Giorgi's second lemma**: the De Giorgi classes satisfy the
  measure-to-pointwise estimate in the three-radius form (`MeasureToPointwiseBall`): if
  `u ∈ DG(B(z, r), γ)`, `u ≤ 1` in `B(z, r)` and `u ≤ 0` on a fraction `μ₀` of `B(z, r/2)`, then
  `u ≤ 1 − θ` in `B(z, r/4)`.
  On the levels `k_j = 1 − 2⁻ʲ`, the isoperimetric inequality of `E` on `B_{r/2}`, Hölder and the
  Caccioppoli inequality from `B_{r/2}` to `B_r` (where `(u − k_j)₊ ≤ 2⁻ʲ`) give
  `|B_{r/2} ∩ {u ≥ k_{j+1}}| ≤ K |B_{r/2}|^{1/p} |B_{r/2} ∩ {k_j < u < k_{j+1}}|^{1 − 1/p}`
  (`exists_measure_level_le`); the sets `{k_j < u < k_{j+1}}` are disjoint, so
  `|B_{r/2} ∩ {u ≥ k_N}|` is a small fraction of `|B_{r/2}|` for large `N`, and local boundedness
  (`ae_le_add_of_memDGPlus`) from `B_{r/2}` to `B_{r/4}` at the level `k_N` lowers the supremum.
* `exists_holder_dgClass` — **Hölder continuity** (De Giorgi's theorem for De Giorgi classes), from
  the dilation-free `exists_holder_ballFamily`.

Both are special cases of theorems for the classes with a source term of size `K r^β`:
`measureToPointwise_dgClassSource`, where the source term is assumed to be small (it needs only one
of the two inequalities, `measureToPointwise_dgPlusClassSource`), and
`exists_holder_dgClassSource`, where `M` is replaced by `M + K R^β`.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-! ### Numerical helpers -/

/-- **Hölder on a set**: `∫ g ≤ (∫ gᵖ)^{1/p} μ(univ)^{1 − 1/p}` for `g ≥ 0`, `p > 1`. -/
theorem lintegral_le_rpow_mul_measure {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 1 < p) {g : α → ℝ} (hg : AEMeasurable g μ) (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤
      (∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ) ^ (1 / p) * μ Set.univ ^ (1 - 1 / p) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hp)
    (f := fun x ↦ ENNReal.ofReal (g x)) (g := 1) hg.ennreal_ofReal aemeasurable_const
  have hq : 1 / Real.conjExponent p = 1 - 1 / p := by
    rw [Real.conjExponent]; field_simp
  simp only [Pi.mul_apply, Pi.one_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    hq] at h
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (hg0 _) (by linarith : (0 : ℝ) ≤ p)] at h
  exact h

/-- The De Giorgi levels `k_j = 1 − 2⁻ʲ`. -/
def dgLevel (j : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ j

/-- The De Giorgi truncation levels are nonnegative. -/
theorem dgLevel_nonneg (j : ℕ) : 0 ≤ dgLevel j :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

/-- The increment from level `j` to level `j + 1` is `(1 / 2 : ℝ) ^ (j + 1)`. -/
theorem dgLevel_succ_sub (j : ℕ) : dgLevel (j + 1) - dgLevel j = (1 / 2 : ℝ) ^ (j + 1) := by
  simp only [dgLevel, pow_succ]; ring

/-- The De Giorgi truncation levels increase with the iteration index. -/
theorem dgLevel_mono {i j : ℕ} (h : i ≤ j) : dgLevel i ≤ dgLevel j :=
  sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) 1

/-- **Summing the level steps**: if `x ≤ K a_jˢ` for all `j < N` and `∑_{j<N} a_j ≤ ω`, then
`N x^{1/s} ≤ K^{1/s} ω`. -/
theorem natCast_mul_rpow_le_of_forall_lt {x K ω : ℝ≥0∞} {a : ℕ → ℝ≥0∞} {s : ℝ} (hs : 0 < s)
    {N : ℕ} (h : ∀ j < N, x ≤ K * a j ^ s) (ha : ∑ j ∈ Finset.range N, a j ≤ ω) :
    N * x ^ (1 / s) ≤ K ^ (1 / s) * ω := by
  calc (N : ℝ≥0∞) * x ^ (1 / s) = ∑ _j ∈ Finset.range N, x ^ (1 / s) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range N, K ^ (1 / s) * a j := Finset.sum_le_sum fun j hj ↦ by
        calc x ^ (1 / s) ≤ (K * a j ^ s) ^ (1 / s) :=
              ENNReal.rpow_le_rpow (h j (Finset.mem_range.mp hj)) (by positivity)
          _ = K ^ (1 / s) * a j := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hs.ne', ENNReal.rpow_one]
    _ = K ^ (1 / s) * ∑ j ∈ Finset.range N, a j := (Finset.mul_sum _ _ _).symm
    _ ≤ K ^ (1 / s) * ω := mul_le_mul' le_rfl ha

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (E : EnergySetting X μ)

/-! ### De Giorgi's second lemma -/

/-- **One step of De Giorgi's second lemma**: for `(u, g) ∈ DG⁺(B(z, r), γ)` with a source term of
size `H r^β ≤ 2⁻ʲ`, `u ≤ 1` on `B_r = B(z, r)` and `u ≤ 0` on a fraction `μ₀` of `B_{r/2}`, the
isoperimetric inequality on `B_{r/2}` at the levels `k_j < k_{j+1}`, Hölder and the Caccioppoli
inequality from `B_{r/2}` to `B_r` give
`|B_{r/2} ∩ {u ≥ k_{j+1}}| ≤ K |B_{r/2}|^{1/p} |B_{r/2} ∩ {k_j < u < k_{j+1}}|^{1−1/p}`. -/
theorem exists_measure_level_le {γ μ₀ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ H β τ : ℝ, 0 ≤ H → τ ≤ 1 →
      ∀ z r, 0 < r → ∀ u g, (u, g) ∈ E.adm z r → MemDGPlusSource E γ H β τ z r u g →
      (∀ᵐ y ∂μ.restrict (E.ball z r), u y ≤ 1) →
      ENNReal.ofReal μ₀ * μ (E.ball z (r / 2)) ≤ μ {y | y ∈ E.ball z (r / 2) ∧ u y ≤ 0} →
      ∀ j : ℕ, H * r ^ β ≤ (1 / 2 : ℝ) ^ j →
        μ {y | y ∈ E.ball z (r / 2) ∧ dgLevel (j + 1) ≤ u y} ≤
        ENNReal.ofReal K * μ (E.ball z (r / 2)) ^ (1 / E.p) *
          μ (E.ball z (r / 2) ∩ {y | dgLevel j < u y ∧ u y < dgLevel (j + 1)}) ^ (1 - 1 / E.p) := by
  have hp1 := E.one_lt_p
  have hp0 : 0 < E.p := by linarith
  set p := E.p
  set a := 1 - 1 / E.nu
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by linarith [E.one_le_nu])).mpr E.one_le_nu)
  set Ci := max E.isoConst 0
  set D₁ := max E.doublingConst 0
  have hCi : 0 ≤ Ci := le_max_right _ _
  have hD₁ : 0 ≤ D₁ := le_max_right _ _
  set K := 2 * Ci * ((γ + 1) * D₁) ^ (1 / p) * μ₀ ^ (-a) with hK
  refine ⟨K, by positivity, fun H β τ hH0 hτ1 z r hr u g hadm hDG hu1 hZ j hHj ↦ ?_⟩
  have hr2 : 0 < r / 2 := by positivity
  set B := E.ball z (r / 2)
  have hBr : B ⊆ E.ball z r := E.ball_mono z (by linarith)
  have hB0 : μ B ≠ 0 := (E.measure_ball_pos z _ hr2).ne'
  have hBt : μ B ≠ ⊤ := (E.measure_ball_lt_top z _).ne
  set s := 1 - 1 / p
  set A := B ∩ {y | dgLevel j < u y ∧ u y < dgLevel (j + 1)}
  set Ej := {y | y ∈ B ∧ dgLevel (j + 1) ≤ u y}
  set Zj := {y | y ∈ B ∧ u y ≤ dgLevel j}
  have hZj : ENNReal.ofReal μ₀ * μ B ≤ μ Zj :=
    hZ.trans (measure_mono fun y hy ↦ ⟨hy.1, le_trans hy.2 (dgLevel_nonneg j)⟩)
  have hZj0 : μ Zj ≠ 0 := (lt_of_lt_of_le (ENNReal.mul_pos (by simpa using hμ₀) hB0) hZj).ne'
  -- the isoperimetric inequality on `B_{r/2}`
  have hadmB : (u, g) ∈ E.adm z (r / 2) := E.adm_restrict z r z _ hr2 hBr hadm
  have hiso := E.isoperimetric z (r / 2) hr2 (u, g) hadmB (dgLevel j) (dgLevel (j + 1))
    (by linarith [dgLevel_succ_sub j, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 1)]) hZj0
  dsimp only at hiso
  rw [dgLevel_succ_sub] at hiso
  -- Hölder on `A`
  have hg0 := E.snd_nonneg z r (u, g) hadm
  have hgm : AEMeasurable g (μ.restrict A) := (E.aemeasurable_snd z r (u, g) hadm).mono_measure
    (Measure.restrict_mono (Set.inter_subset_left.trans hBr) le_rfl)
  have hH := lintegral_le_rpow_mul_measure hp1 hgm hg0
  rw [Measure.restrict_apply_univ] at hH
  -- Caccioppoli from `B_{r/2}` to `B_r`, with `(u − k_j)₊ ≤ 2⁻ʲ` on `B_r` and doubling
  have hdoub : μ (E.ball z r) ≤ ENNReal.ofReal D₁ * μ B := by
    calc μ (E.ball z r) = μ (E.ball z (2 * (r / 2))) := by rw [mul_div_cancel₀ _ two_ne_zero]
      _ ≤ ENNReal.ofReal E.doublingConst * μ B := E.measure_ball_two_mul_le z _ hr2
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
  have hC : ∫⁻ y in A, ENNReal.ofReal (g y ^ p) ∂μ ≤
      ENNReal.ofReal ((((1 / 2 : ℝ) ^ j * (r / 2)⁻¹) ^ p * ((γ + 1) * D₁))) * μ B := by
    calc ∫⁻ y in A, ENNReal.ofReal (g y ^ p) ∂μ
        ≤ ∫⁻ y in B ∩ {y | dgLevel j < u y}, ENNReal.ofReal (g y ^ p) ∂μ :=
          lintegral_mono_set fun y hy ↦ ⟨hy.1, hy.2.1⟩
      _ ≤ ENNReal.ofReal (γ * (r - r / 2) ^ (-p)) *
            ∫⁻ y in E.ball z r, ENNReal.ofReal (max (u y - dgLevel j) 0 ^ p) ∂μ +
            ENNReal.ofReal ((H * r ^ β / r) ^ p) * (μ (E.ball z r) *
              (μ (E.ball z r ∩ {y | dgLevel j < u y}) / μ (E.ball z r)) ^ (1 - τ)) :=
          hDG z r subset_rfl (r / 2) hr2 (by linarith) (dgLevel j)
      _ ≤ ENNReal.ofReal (γ * (r / 2) ^ (-p)) *
            ∫⁻ _ in E.ball z r, ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ p) ∂μ +
          ENNReal.ofReal ((r / 2) ^ (-p)) *
            ∫⁻ _ in E.ball z r, ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ p) ∂μ := by
          rw [show r - r / 2 = r / 2 by ring]
          refine add_le_add (mul_le_mul' le_rfl (lintegral_mono_ae (hu1.mono fun y hy ↦
            ENNReal.ofReal_le_ofReal ?_))) ?_
          · refine Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ (by positivity)) hp0.le
            simp only [dgLevel]; linarith
          -- the source term
          rw [setLIntegral_const, ← mul_assoc, ← mul_assoc (ENNReal.ofReal ((r / 2) ^ (-p))),
            ← ENNReal.ofReal_mul (by positivity)]
          refine (mul_le_of_le_one_right' ?_).trans
            (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
          swap
          · rw [Real.rpow_neg hr2.le, ← Real.inv_rpow hr2.le, ← Real.mul_rpow (by positivity)
              (by positivity)]
            refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
            calc H * r ^ β / r ≤ (1 / 2 : ℝ) ^ j / r := by gcongr
              _ ≤ (r / 2)⁻¹ * (1 / 2 : ℝ) ^ j := by
                  rw [inv_div, div_mul_eq_mul_div]
                  gcongr
                  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j]
          · refine ENNReal.rpow_le_one (ENNReal.div_le_of_le_mul ?_) (by linarith)
            rw [one_mul]
            exact measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal ((γ + 1) * (r / 2) ^ (-p)) *
            ∫⁻ _ in E.ball z r, ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ p) ∂μ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
      _ ≤ ENNReal.ofReal ((γ + 1) * (r / 2) ^ (-p)) *
            (ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ p) * (ENNReal.ofReal D₁ * μ B)) := by
          rw [setLIntegral_const]; gcongr
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hr2.le,
            ← Real.rpow_neg hr2.le]
          ring
  have hCp : (∫⁻ y in A, ENNReal.ofReal (g y ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ j * (r / 2)⁻¹ * ((γ + 1) * D₁) ^ (1 / p)) * μ B ^ (1 / p) := by
    refine (ENNReal.rpow_le_rpow hC (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), one_div p,
      Real.rpow_rpow_inv (by positivity) hp0.ne']
  -- combine, and divide by `2^{−(j+1)} μ₀^a |B_{r/2}|^a`
  set X₀ := ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) * ENNReal.ofReal (μ₀ ^ a) * μ B ^ a with hX₀
  have hX0 : X₀ ≠ 0 := by
    have h1 : ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) ≠ 0 := by simp
    have h2 : ENNReal.ofReal (μ₀ ^ a) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hμ₀ a)).ne'
    exact mul_ne_zero (mul_ne_zero h1 h2) (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBt).ne'
  have hXt : X₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg ha hBt)
  have hreal : Ci * (r / 2) * ((1 / 2 : ℝ) ^ j * (r / 2)⁻¹ * ((γ + 1) * D₁) ^ (1 / p)) =
      (1 / 2 : ℝ) ^ (j + 1) * μ₀ ^ a * K := by
    rw [hK, Real.rpow_neg hμ₀.le, pow_succ]
    have : 0 < μ₀ ^ a := Real.rpow_pos_of_pos hμ₀ a
    field_simp
  refine (ENNReal.mul_le_mul_iff_right hX0 hXt).mp ?_
  calc X₀ * μ Ej
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) * μ Ej * (ENNReal.ofReal μ₀ * μ B) ^ a := by
        rw [hX₀, ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.ofReal_rpow_of_nonneg hμ₀.le ha]; ring
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) * μ Ej * μ Zj ^ a := by
        gcongr
    _ ≤ ENNReal.ofReal (Ci * (r / 2)) * μ B ^ a *
          ((∫⁻ y in A, ENNReal.ofReal (g y ^ p) ∂μ) ^ (1 / p) * μ A ^ s) :=
        hiso.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hr2.le)) le_rfl) hH)
    _ ≤ ENNReal.ofReal (Ci * (r / 2)) * μ B ^ a *
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ j * (r / 2)⁻¹ * ((γ + 1) * D₁) ^ (1 / p)) * μ B ^ (1 / p) *
            μ A ^ s) := by
        gcongr
    _ = ENNReal.ofReal (Ci * (r / 2) * ((1 / 2 : ℝ) ^ j * (r / 2)⁻¹ * ((γ + 1) * D₁) ^ (1 / p))) *
          (μ B ^ a * μ B ^ (1 / p) * μ A ^ s) := by
        rw [ENNReal.ofReal_mul (p := Ci * (r / 2)) (by positivity)]; ring
    _ = X₀ * (ENNReal.ofReal K * μ B ^ (1 / p) * μ A ^ s) := by
        rw [hreal, hX₀, ENNReal.ofReal_mul (p := (1 / 2 : ℝ) ^ (j + 1) * μ₀ ^ a) (by positivity),
          ENNReal.ofReal_mul (p := (1 / 2 : ℝ) ^ (j + 1)) (by positivity)]
        ring

/-- **De Giorgi's second lemma with a source term**, for the one-sided class: the
measure-to-pointwise estimate holds on the balls `B(z, r)` where the source term satisfies
`K r^β ≤ h₀`. -/
theorem measureToPointwise_dgPlusClassSource {γ μ₀ τ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτν : τ < E.p / E.nu) :
    ∃ θ h₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < h₀ ∧ ∀ β : ℝ, 0 ≤ β →
      MeasureToPointwiseBall E.toBallFamily
        (smallSourceClass (fun K ↦ dgPlusClassSource E γ K β τ) β h₀) μ₀ θ := by
  obtain ⟨Cb, hCb, hBd⟩ := ae_le_add_of_memDGPlusSource E hγ hτ hτ1 hτν
  obtain ⟨K, hK, hstep⟩ := exists_measure_level_le E hγ hμ₀
  have hp1 := E.one_lt_p
  have hp0 : 0 < E.p := by linarith
  set p := E.p
  set s := 1 - 1 / p
  have hs : 0 < s := by
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp1
    linarith
  set δ := (4 * Cb) ^ (-p)
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ (1 / s) / δ ^ (1 / s))
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast (Nat.cast_pos.mp this).ne'
  set h₀ := min ((1 / 2 : ℝ) ^ N) ((1 / 2 : ℝ) ^ N * (4 * Cb)⁻¹) with hh₀
  refine ⟨(1 / 2) ^ (N + 1), h₀, by positivity, pow_le_one₀ (by norm_num) (by norm_num),
    by positivity, fun β hβ z r hr u ⟨H, hH, hHr, g, hadm, h₁⟩ hu1 hμ ↦ ?_⟩
  have hr2 : 0 < r / 2 := by positivity
  set B := E.ball z (r / 2)
  have hBr : B ⊆ E.ball z r := E.ball_mono z (by linarith)
  have hB0 : μ B ≠ 0 := (E.measure_ball_pos z _ hr2).ne'
  have hBt : μ B ≠ ⊤ := (E.measure_ball_lt_top z _).ne
  have hum : AEMeasurable u (μ.restrict B) := (E.aemeasurable_fst z r (u, g) hadm).mono_measure
    (Measure.restrict_mono hBr le_rfl)
  -- `|B_{r/2} ∩ {u ≥ k_N}| ≤ δ |B_{r/2}|`
  set T : ℕ → Set X := fun j ↦ {y | dgLevel j < u y ∧ u y < dgLevel (j + 1)}
  have hT : ∀ j, NullMeasurableSet (T j) (μ.restrict B) := fun j ↦
    (nullMeasurableSet_lt aemeasurable_const hum).inter
      (nullMeasurableSet_lt hum aemeasurable_const)
  have hsum : ∑ j ∈ Finset.range N, μ (B ∩ T j) ≤ μ B := by
    have e : ∀ j, μ (B ∩ T j) = μ.restrict B (T j) := fun j ↦ by
      rw [Measure.restrict_apply₀ (hT j), Set.inter_comm]
    simp only [e]
    rw [← measure_biUnion_finset₀ ?_ fun j _ ↦ hT j]
    · exact (measure_mono (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ B)
    · intro i _ j _ hij
      refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun y hi hj ↦ ?_)
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [hi.2, hj.1, dgLevel_mono (Nat.succ_le_of_lt h)]
      · linarith [hi.1, hj.2, dgLevel_mono (Nat.succ_le_of_lt h)]
  set En := {y | y ∈ B ∧ dgLevel N ≤ u y}
  have hEN := natCast_mul_rpow_le_of_forall_lt hs (x := μ En)
    (K := ENNReal.ofReal K * μ B ^ (1 / p))
    (fun j hj ↦ (measure_mono (show En ⊆ {y | y ∈ B ∧ dgLevel (j + 1) ≤ u y} from fun y hy ↦
      ⟨hy.1, (dgLevel_mono (Nat.succ_le_of_lt hj)).trans hy.2⟩)).trans
      (hstep H β τ hH hτ1 z r hr u g hadm h₁ hu1 hμ j (hHr.trans ((min_le_left _ _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le))))) hsum
  have hE : μ En ≤ ENNReal.ofReal δ * μ B := by
    have hpow : (ENNReal.ofReal K * μ B ^ (1 / p)) ^ (1 / s) * μ B =
        ENNReal.ofReal (K ^ (1 / s)) * μ B ^ (1 / s) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg hK
        (by positivity), ← ENNReal.rpow_mul, mul_assoc]
      congr 1
      calc μ B ^ (1 / p * (1 / s)) * μ B = μ B ^ (1 / p * (1 / s)) * μ B ^ (1 : ℝ) := by
            rw [ENNReal.rpow_one]
        _ = μ B ^ (1 / p * (1 / s) + 1) := (ENNReal.rpow_add _ _ hB0 hBt).symm
        _ = μ B ^ (1 / s) := by
            have hs' : s ≠ 0 := hs.ne'
            have hps : p * s = p - 1 := by simp only [s]; field_simp
            congr 1
            field_simp
            linarith
    have hNK : ENNReal.ofReal (K ^ (1 / s)) * μ B ^ (1 / s) ≤
        N * (ENNReal.ofReal δ * μ B) ^ (1 / s) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hδ.le (by positivity), ← mul_assoc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [div_lt_iff₀ (by positivity)] at hN
      exact hN.le
    have := (ENNReal.mul_le_mul_iff_right hN0 (ENNReal.natCast_ne_top N)).mp
      (hEN.trans (hpow.trans_le hNK))
    exact (ENNReal.rpow_le_rpow_iff (by positivity)).mp this
  -- `⨍_{B_{r/2}} (u − k_N)₊ᵖ ≤ 2^{−Np} δ`
  have hS : NullMeasurableSet {y | dgLevel N < u y} (μ.restrict B) :=
    nullMeasurableSet_lt aemeasurable_const hum
  have hint : ∫⁻ y in B, ENNReal.ofReal (max (u y - dgLevel N) 0 ^ p) ∂μ ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ N) ^ p) * (ENNReal.ofReal δ * μ B) := by
    calc ∫⁻ y in B, ENNReal.ofReal (max (u y - dgLevel N) 0 ^ p) ∂μ
        ≤ ∫⁻ y in B, {y | dgLevel N < u y}.indicator
            (fun _ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ N) ^ p)) y ∂μ := by
          refine lintegral_mono_ae ((ae_restrict_of_ae_restrict_of_subset hBr hu1).mono
            fun y hy ↦ ?_)
          by_cases h : dgLevel N < u y
          · rw [Set.indicator_of_mem (show y ∈ {y | dgLevel N < u y} from h)]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
              (max_le ?_ (by positivity)) hp0.le)
            simp only [dgLevel]; linarith
          · rw [max_eq_right (by linarith), Real.zero_rpow hp0.ne', ENNReal.ofReal_zero]
            exact zero_le
      _ = ENNReal.ofReal (((1 / 2 : ℝ) ^ N) ^ p) * μ ({y | dgLevel N < u y} ∩ B) := by
          rw [lintegral_indicator_const₀ hS, Measure.restrict_apply₀ hS]
      _ ≤ _ := mul_le_mul' le_rfl ((measure_mono fun y (hy : y ∈ {y | dgLevel N < u y} ∩ B) ↦
          (⟨hy.2, le_of_lt hy.1⟩ : y ∈ En)).trans hE)
  have havg : (⨍⁻ y in B, ENNReal.ofReal (max (u y - dgLevel N) 0 ^ p) ∂μ) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ N) ^ p * δ) := by
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul (hint.trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hroot : ((⨍⁻ y in B, ENNReal.ofReal (max (u y - dgLevel N) 0 ^ p) ∂μ) ^ (1 / p)).toReal
      ≤ (1 / 2 : ℝ) ^ N * (4 * Cb)⁻¹ := by
    refine (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ENNReal.ofReal_ne_top) (ENNReal.rpow_le_rpow havg (by positivity))).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.toReal_ofReal (by positivity), Real.mul_rpow (by positivity) hδ.le, one_div p,
      Real.rpow_rpow_inv (by positivity) hp0.ne', ← Real.rpow_mul (by positivity),
      neg_mul, mul_inv_cancel₀ hp0.ne', Real.rpow_neg_one]
  -- local boundedness from `B_{r/2}` to `B_{r/4}` at the level `k_N`
  have hadmB : (u, g) ∈ E.adm z (r / 2) := E.adm_restrict z r z _ hr2 hBr hadm
  have hBd' := hBd H β hH hβ z (r / 2) hr2 u g hadmB (h₁.mono hBr) (dgLevel N)
  have hHr2 : H * (r / 2) ^ β ≤ (1 / 2 : ℝ) ^ N * (4 * Cb)⁻¹ := by
    refine le_trans ?_ (hHr.trans (min_le_right _ _))
    gcongr
    linarith
  rw [show r / 2 / 2 = r / 4 by ring] at hBd'
  filter_upwards [hBd'] with y hy
  calc u y ≤ dgLevel N + Cb * (((⨍⁻ y' in B,
        ENNReal.ofReal (max (u y' - dgLevel N) 0 ^ p) ∂μ) ^ (1 / p)).toReal +
          H * (r / 2) ^ β) := hy
    _ ≤ dgLevel N + Cb * ((1 / 2 : ℝ) ^ N * (4 * Cb)⁻¹ + (1 / 2 : ℝ) ^ N * (4 * Cb)⁻¹) := by
        gcongr
    _ = 1 - (1 / 2) ^ (N + 1) := by
        simp only [dgLevel, pow_succ]; field_simp; ring

/-- **De Giorgi's second lemma with a source term**: the measure-to-pointwise estimate holds on the
balls `B(z, r)` where the source term satisfies `K r^β ≤ h₀`. -/
theorem measureToPointwise_dgClassSource {γ μ₀ τ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτν : τ < E.p / E.nu) :
    ∃ θ h₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < h₀ ∧ ∀ β : ℝ, 0 ≤ β →
      MeasureToPointwiseBall E.toBallFamily
        (smallSourceClass (fun K ↦ dgClassSource E γ K β τ) β h₀) μ₀ θ := by
  obtain ⟨θ, h₀, hθ, hθ1, hh₀, h⟩ := measureToPointwise_dgPlusClassSource E hγ hμ₀ hτ hτ1 hτν
  exact ⟨θ, h₀, hθ, hθ1, hh₀, fun β hβ z r hr u ⟨K, hK, hKr, hu⟩ ↦
    h β hβ z r hr u ⟨K, hK, hKr, dgClassSource_subset_dgPlusClassSource hu⟩⟩

/-- **De Giorgi's second lemma**: De Giorgi classes satisfy the measure-to-pointwise estimate. -/
theorem measureToPointwise_dgClass {γ μ₀ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ MeasureToPointwiseBall E.toBallFamily (dgClass E γ) μ₀ θ := by
  obtain ⟨θ, h₀, hθ, hθ1, hh₀, h⟩ := measureToPointwise_dgClassSource E hγ hμ₀ le_rfl zero_le_one
    (div_pos (by linarith [E.one_lt_p]) (by linarith [E.one_le_nu]))
  exact ⟨θ, hθ, hθ1, fun z r hr u hu ↦ h 0 le_rfl z r hr u
    ⟨0, le_rfl, by simpa using hh₀.le, dgClassSource_zero.ge hu⟩⟩

/-! ### Hölder continuity -/

/-- De Giorgi classes with a source term form a ball class with a source term. -/
theorem isBallClassSource_dgClassSource (γ β τ : ℝ) :
    IsBallClassSource E.toBallFamily (fun K ↦ dgClassSource E γ K β τ) where
  restrict _ _ _ _ _ hr' hsub _ := dgClassSource_restrict hr' hsub
  affine _ _ _ hK _ hu _ b ha := dgClassSource_affine hK hu ha b
  neg _ _ _ _ := dgClassSource_neg

/-- **Hölder continuity for De Giorgi classes with a source term**: for `u` in the class on
`B(x, R)` with `|u| ≤ M` there, `u` is within `C (r/R)^α (M + K R^β)` of a constant on every
`B(z, r)`, `z ∈ B(x, R/2)`, `r ≤ R/2`. -/
theorem exists_holder_dgClassSource {γ β τ : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτν : τ < E.p / E.nu) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ K, 0 ≤ K → ∀ x R, 0 < R → ∀ u ∈ dgClassSource E γ K β τ x R,
      ∀ M : ℝ, (∀ᵐ y ∂μ.restrict (E.ball x R), |u y| ≤ M) →
      ∀ z ∈ E.ball x (R / 2), ∀ r, 0 < r → r ≤ R / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (E.ball z r), |u y - c| ≤ C * (r / R) ^ α * (M + K * R ^ β) := by
  obtain ⟨θ, h₀, hθ, hθ1, hh₀, hMP⟩ :=
    measureToPointwise_dgClassSource E hγ (μ₀ := 1 / 2) one_half_pos hτ hτ1 hτν
  exact exists_holder_region_source E.toBallFamily (isBallClassSource_dgClassSource E γ β τ)
    (I := fun z r ↦ E.ball z (r / 2)) le_rfl hθ hθ1 hβ hh₀ (hMP β hβ.le)

/-- **Hölder continuity for De Giorgi classes**: for `u ∈ DG(B(x, R), γ)` with `|u| ≤ M` in
`B(x, R)`, `u` is within `C (r/R)^α M` of a constant on every `B(z, r)`, `z ∈ B(x, R/2)`,
`r ≤ R/2`. -/
theorem exists_holder_dgClass {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ x R, 0 < R → ∀ u ∈ dgClass E γ x R, ∀ M : ℝ,
      (∀ᵐ y ∂μ.restrict (E.ball x R), |u y| ≤ M) →
      ∀ z ∈ E.ball x (R / 2), ∀ r, 0 < r → r ≤ R / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (E.ball z r), |u y - c| ≤ C * (r / R) ^ α * M := by
  obtain ⟨θ, hθ, hθ1, hMP⟩ := measureToPointwise_dgClass E hγ (μ₀ := 1 / 2) one_half_pos
  exact exists_holder_ballFamily E.toBallFamily (isBallClass_dgClass E γ) le_rfl hθ hθ1 hMP

end EllipticRegularity
