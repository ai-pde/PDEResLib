import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2Step

/-!
# Theorem 2, helpers: the moving-frame iteration (§7)

* `reframe_reframe` — frames compose: `Θ(ρσ, Y(σ) + ρy)` for `Θ(s, y) = θ(t₀ + rs, X(s) + ry)` is
  `θ(t₀ + rρσ, X(ρσ) + rY(σ) + rρy)`;
* `ext_reframe_bounds` — bounds for `θ*` on `Q*_{1/16}` give bounds for the new frame on `Q*₁`;
* `trace_bounds` — bounds for `Θ*` on `Q*₁` give the same bounds for `Θ` a.e. on `B₁`
  (boundary values of the Poisson extension in `L²`);
* `thm2_iteration` — **the iteration**: for every base point `(t₀, x₀) ∈ [−1/2, 0] × B_{1/2}` and
  every `k`, there are a frame `X` with `X(0) = x₀`, `|X(s) − x₀| ≤ k rₖ Λ |s|`, and a level `A`
  with `A ≤ θ(t₀ + rₖ s, ·) ≤ A + 2Mγᵏ` a.e. on `X(s) + B_{rₖ}` for `s ∈ (−1, 0]`, `rₖ = ρᵏ/8`.
-/

open MeasureTheory PDEResLib Set Filter Topology
open scoped ENNReal

open PDEResLib.Laplace (poissonExtension tendsto_poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### Frames -/

/-- Frames compose. -/
theorem reframe_reframe (t₀ r ρ : ℝ) (X Y : ℝ → E) (θ : ℝ → E → ℝ) :
    reframe 0 ρ Y (reframe t₀ r X θ) =
      reframe t₀ (r * ρ) (fun σ => X (ρ * σ) + r • Y σ) θ := by
  funext σ y
  simp only [reframe, zero_add, smul_add, smul_smul, add_assoc]
  congr 1; ring

theorem ext_reframe (ρ : ℝ) (hρ : 0 < ρ) (Y : ℝ → E) (Θ : ℝ → E → ℝ) (σ : ℝ) (q : P) :
    ext (reframe 0 ρ Y Θ) (σ, q) = ext Θ (ρ * σ, affP (Y σ) ρ q) := by
  simp only [ext]
  rw [show reframe 0 ρ Y Θ σ = fun y => Θ (ρ * σ) (Y σ + ρ • y) by funext y; simp [reframe]]
  exact poissonExt_comp_affine hρ _ _ q

/-- **Nesting of the cylinders**: bounds on `Q*_{1/16}` give bounds on `Q*₁` of the new frame. -/
theorem ext_reframe_bounds {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) {Y : ℝ → E}
    (hY : ∀ σ, ‖Y σ‖ ≤ 1 / 32) {Θ : ℝ → E → ℝ} {A B : ℝ}
    (h : ∀ q ∈ cylStar (N := N) (1 / 16), A ≤ ext Θ q ∧ ext Θ q ≤ B) :
    ∀ q ∈ cylStar (N := N) 1, A ≤ ext (reframe 0 ρ Y Θ) q ∧ ext (reframe 0 ρ Y Θ) q ≤ B := by
  rintro ⟨σ, q⟩ ⟨⟨hσ1, hσ2⟩, ⟨hx, hz⟩, hH⟩
  rw [ext_reframe ρ hρ]
  have hz0 : 0 < (WithLp.ofLp q).2 := hH
  refine h _ ⟨⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [ofLp_affP, mem_cube_zero_iff]
    intro i
    have h1 := (mem_cube_zero_iff.1 hx) i
    have h2 := abs_apply_le_norm (Y σ) i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |Y σ i + ρ * (WithLp.ofLp q).1 i| ≤ |Y σ i| + |ρ * (WithLp.ofLp q).1 i| := abs_add_le _ _
      _ = |Y σ i| + ρ * |(WithLp.ofLp q).1 i| := by rw [abs_mul, abs_of_pos hρ]
      _ < 1 / 16 := by nlinarith [hY σ]
  · rw [ofLp_affP]
    simp only
    rw [abs_of_pos (by positivity)]
    rw [abs_of_pos hz0] at hz
    nlinarith
  · show 0 < (WithLp.ofLp (affP (Y σ) ρ q)).2
    rw [ofLp_affP]; positivity

/-- **Boundary values**: bounds for `Θ*` on `Q*₁` hold for `Θ` a.e. on `B₁`. -/
theorem trace_bounds {Θ : ℝ → E → ℝ} (hL : ∀ s, MemLp (Θ s) 2) {A B : ℝ}
    (h : ∀ q ∈ cylStar (N := N) 1, A ≤ ext Θ q ∧ ext Θ q ≤ B) :
    ∀ s ∈ Ioc (-1 : ℝ) 0, ∀ᵐ y ∂(volume.restrict (BMO.cube (0 : E) 1)), A ≤ Θ s y ∧ Θ s y ≤ B := by
  intro s hs
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set z : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hz
  have hz0 : ∀ n, 0 < z n := fun n => by positivity
  have hz1 : ∀ n, z n < 1 := fun n => by
    rw [hz, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hzt : Tendsto z atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hz0 n⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp [hz]; ring
  have hT := (tendsto_poissonExtension (hL s) (by norm_num)).comp hzt
  set F : ℕ → E → ℝ := fun n x => poissonExtension (Θ s) (WithLp.toLp 2 (x, z n)) with hF
  have hFm : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    (continuous_poissonExt_slice (hL s) (z n)).aestronglyMeasurable
  have hM := tendstoInMeasure_of_tendsto_eLpNorm (f := F) (g := Θ s) (by norm_num) hFm (hL s).1 hT
  obtain ⟨ns, -, hns⟩ := hM.exists_seq_tendsto_ae
  rw [ae_restrict_iff' (BMO.measurableSet_cube _ _)]
  filter_upwards [hns] with y hy hyc
  have hmem : ∀ n, F n y ∈ Icc A B := fun n => by
    have := h (s, WithLp.toLp 2 (y, z n)) ⟨hs, ⟨hyc, by
      show |z n| < 1
      rw [abs_of_pos (hz0 n)]; exact hz1 n⟩, hz0 n⟩
    exact this
  exact isClosed_Icc.mem_of_tendsto hy (Eventually.of_forall fun n => hmem (ns n))

/-- A.e. statements on `B₁` transfer to `c + r B₁`. -/
theorem ae_cube_affine {r : ℝ} (hr : 0 < r) (c : E) {p : E → Prop}
    (h : ∀ᵐ y ∂(volume.restrict (BMO.cube (0 : E) 1)), p (c + r • y)) :
    ∀ᵐ x ∂(volume.restrict (BMO.cube c r)), p x := by
  rw [ae_restrict_iff' (BMO.measurableSet_cube _ _)] at h ⊢
  have h' := ae_comp_affine (inv_pos.2 hr).ne' (-(r⁻¹ • c)) h
  filter_upwards [h'] with x hx hxc
  have e : c + r • (-(r⁻¹ • c) + r⁻¹ • x) = x := by
    rw [smul_add, smul_neg, smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne']; abel
  rw [e] at hx
  refine hx ?_
  have : c + r • (-(r⁻¹ • c) + r⁻¹ • x) ∈ BMO.cube (c + r • (0 : E)) (r * 1) := by
    rw [e, smul_zero, add_zero, mul_one]; exact hxc
  exact (affine_mem_cube_iff hr c 0 1 _).1 this

/-- Coordinatewise inclusion of cubes. -/
theorem cube_subset_cube_zero' {c : E} {s S : ℝ} (h : ∀ i, |c i| + s ≤ S) :
    BMO.cube c s ⊆ BMO.cube 0 S := fun x hx => by
  rw [mem_cube_zero_iff]
  intro i
  have h1 : |x i - c i| < s := hx i
  calc |x i| = |c i + (x i - c i)| := by ring_nf
    _ ≤ |c i| + |x i - c i| := abs_add_le _ _
    _ < |c i| + s := by linarith
    _ ≤ S := h i

theorem primitive_zero (x₀ : E) (a : ℝ) : primitive x₀ a (fun _ => (0 : E)) = fun _ => x₀ := by
  funext s; simp [primitive]

/-! ### The initial frame -/

/-- **Step 1**: the rescaling `θ(t₀ + s/8, x₀ + y/8)` around a point of `[−1/2, 0] × B_{1/2}` is
`Good`. -/
theorem good_init {K : ℝ} (hK : 0 < K) (hJN : JNMean N K) {θ : ℝ → E → ℝ} {v : ℝ → E → E}
    {M Cv C₀ : ℝ} (hCv : 0 ≤ Cv) (hC₀ : (1 + 2 * K) * Cv ≤ C₀)
    (hθm : Measurable (Function.uncurry θ)) (hθ2 : ∀ t, MemLp (θ t) 2)
    (hθb : ∀ t, ∀ᵐ x, |θ t x| ≤ M) (hvm : Measurable (Function.uncurry v))
    (hv : ∀ t, BMO.MemBMOOn (BMO.cube 0 1) (v t) ∧
      BMO.seminormOn (BMO.cube 0 1) (v t) + ‖⨍ x in BMO.cube 0 1, v t x‖ₑ ≤ ENNReal.ofReal Cv)
    (hd : LocalEnergyDrift θ v (-1) 0 1) (hd' : LocalEnergyDrift (fun t x => -θ t x) v (-1) 0 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-1 / 2 : ℝ) 0) {x₀ : E} (hx₀ : ∀ i, |x₀ i| < 1 / 2) :
    ∃ V : ℝ → E → E, Good (reframe t₀ (1 / 8) (fun _ => x₀) θ) V M Cv C₀ := by
  set r : ℝ := 1 / 8 with hr
  have hr0 : 0 < r := by norm_num
  set m : ℝ → E := fun _ => 0
  have hX : primitive x₀ (-1) m = fun _ => x₀ := primitive_zero x₀ (-1)
  have hcube : BMO.cube x₀ (r * 3) ⊆ BMO.cube 0 1 :=
    cube_subset_cube_zero' fun i => by rw [hr]; linarith [hx₀ i]
  have hv1 : ∀ t, ∫⁻ x in BMO.cube 0 1, ‖v t x‖ₑ ≤ ENNReal.ofReal (2 ^ N * Cv) := fun t => by
    refine (lintegral_cube_enorm_le one_pos).trans ?_
    rw [BMO.volume_cube _ zero_le_one, mul_one, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (hv t).2
  have hV : ∀ s, reframeDrift t₀ r (fun _ => x₀) m v s = fun y => v (t₀ + r * s) (x₀ + r • y) :=
    fun s => by funext y; simp [reframeDrift, m]
  have hΘ : ∀ s, reframe t₀ r (fun _ => x₀) θ s = fun y => θ (t₀ + r * s) (x₀ + r • y) :=
    fun s => rfl
  have hbox : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ i, |primitive x₀ (-1) m s i| + r * (3 + 1) ≤ 1 :=
    fun s _ i => by rw [hX, hr]; linarith [hx₀ i]
  have hmK : ∀ s, ‖m s‖ ≤ 0 := fun s => by simp [m]
  have hm0 : ∀ s, s ∉ Icc (-1 : ℝ) 0 → m s = 0 := fun _ _ => rfl
  have ha : (-1 : ℝ) ≤ t₀ + r * -1 := by rw [hr]; linarith [ht₀.1]
  have hb : t₀ + r * 0 ≤ 0 := by linarith [ht₀.2]
  have hR : r * (3 + 1) ≤ 1 := by rw [hr]; norm_num
  have hdr := localEnergyDrift_reframe hd hθm hθb hvm hv1 (t₀ := t₀) (m := m) hr0 (by norm_num)
    ha hb hR measurable_const hmK hm0 x₀ hbox
  have hdr' := localEnergyDrift_reframe hd' (by exact hθm.neg)
    (fun t => (hθb t).mono fun x hx => by rwa [abs_neg]) hvm hv1 (t₀ := t₀) (m := m) hr0
    (by norm_num) ha hb hR measurable_const hmK hm0 x₀ hbox
  rw [hX] at hdr hdr'
  refine ⟨reframeDrift t₀ r (fun _ => x₀) m v, measurable_reframe measurable_const hθm,
    fun s => ?_, fun s => ?_, measurable_reframeDrift measurable_const measurable_const hvm, ?_,
    fun s hs => ?_, hdr, hdr'⟩
  · rw [hΘ]; exact memLp_comp_affine hr0 x₀ (hθ2 _)
  · rw [hΘ]; exact ae_comp_affine hr0.ne' x₀ (hθb _)
  · refine ⟨(r ^ N)⁻¹ * (2 ^ N * Cv), fun s => ?_⟩
    rw [hV, setLIntegral_cube_affine hr0 x₀ 0 3 (fun x => ‖v (t₀ + r * s) x‖ₑ), smul_zero, add_zero,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    gcongr
    exact (lintegral_mono_set hcube).trans (hv1 _)
  · obtain ⟨h1, h2⟩ := hv (t₀ + r * s)
    have hsem : BMO.seminormOn (BMO.cube 0 1) (v (t₀ + r * s)) ≤ ENNReal.ofReal Cv :=
      le_trans le_self_add h2
    have hmean : ‖⨍ x in BMO.cube 0 1, v (t₀ + r * s) x‖ₑ ≤ ENNReal.ofReal Cv :=
      le_trans le_add_self h2
    rw [hV]
    refine ⟨memBMOOn_cube_affine hr0 x₀ hcube h1,
      (seminormOn_cube_affine_le hr0 x₀ hcube _).trans hsem, ?_⟩
    rw [setAverage_cube_affine hr0 x₀ 0 two_pos, smul_zero, add_zero]
    have hQ : BMO.cube x₀ (r * 2) ⊆ BMO.cube 0 1 := (BMO.cube_mono x₀ (by norm_num)).trans hcube
    have hj := hJN (v (t₀ + r * s)) 0 x₀ 1 (r * 2) one_pos (by positivity) hQ h1
    have e : √(1 / (r * 2)) = 2 := by
      rw [hr, show (1 : ℝ) / (1 / 8 * 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e] at hj
    have j1 := norm_le_of_enorm_le (by positivity) hCv (hj.trans (mul_le_mul' le_rfl hsem))
    have j2 : ‖⨍ x in BMO.cube 0 1, v (t₀ + r * s) x‖ ≤ Cv := by
      rw [← ofReal_norm_eq_enorm] at hmean; exact (ENNReal.ofReal_le_ofReal_iff hCv).1 hmean
    rw [← ofReal_norm_eq_enorm]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hC₀)
    calc ‖⨍ x in BMO.cube x₀ (r * 2), v (t₀ + r * s) x‖
        ≤ ‖(⨍ x in BMO.cube x₀ (r * 2), v (t₀ + r * s) x) - ⨍ x in BMO.cube 0 1, v (t₀ + r * s) x‖ +
          ‖⨍ x in BMO.cube 0 1, v (t₀ + r * s) x‖ := norm_le_add_norm_sub' _ _
      _ ≤ K * 2 * Cv + Cv := add_le_add j1 j2
      _ = (1 + 2 * K) * Cv := by ring

/-! ### The iteration -/

/-- The state of the iteration at step `k` (scale `rₖ = ρᵏ/8`, oscillation `2Mγᵏ`). -/
def IterState (θ : ℝ → E → ℝ) (M Cv C₀ ρ Λ γ t₀ : ℝ) (x₀ : E) (k : ℕ) : Prop :=
  ∃ (X : ℝ → E) (V : ℝ → E → E) (A : ℝ), Continuous X ∧
    (∀ s ∈ Icc (-1 : ℝ) 0, ‖X s - x₀‖ ≤ k * (1 / 8 * ρ ^ k) * Λ * |s|) ∧
    Good (reframe t₀ (1 / 8 * ρ ^ k) X θ) V M Cv C₀ ∧
    ∀ q ∈ cylStar (N := N) 1, A ≤ ext (reframe t₀ (1 / 8 * ρ ^ k) X θ) q ∧
      ext (reframe t₀ (1 / 8 * ρ ^ k) X θ) q ≤ A + 2 * M * γ ^ k

/-- The oscillation step for `Good` pairs (from `osc_step`). -/
def OscProp (N : ℕ) (Φ lam : ℝ) : Prop :=
  ∀ θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
    Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → LocalEnergy Φ θ (-1) 0 1 →
    LocalEnergy Φ (fun t x => -θ t x) (-1) 0 1 →
    ∀ A B : ℝ, A < B → (∀ q ∈ cylStar (N := N) 1, A ≤ ext θ q ∧ ext θ q ≤ B) →
    ∃ A' B' : ℝ, B' - A' ≤ (1 - lam / 4) * (B - A) ∧
      ∀ q ∈ cylStar (N := N) (1 / 16), A' ≤ ext θ q ∧ ext θ q ≤ B'

/-- **Step 2**: one more step of the iteration. -/
theorem iterState_succ {K : ℝ} (hK : 0 < K) (hJN : JNMean N K) {θ : ℝ → E → ℝ}
    {M Cv C₀ ρ Φ lam t₀ : ℝ} {x₀ : E} (hM : 0 < M) (hCv : 0 ≤ Cv) (hC₀ : 0 ≤ C₀) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 32) (hnest : ρ * (C₀ + K * √(1 / ρ) * Cv) ≤ 1 / 32)
    (hmean : 2 * (K * √((2 * ρ + ρ * (C₀ + K * √(1 / ρ) * Cv)) / (2 * ρ)) * Cv) ≤ C₀)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hΦ : ∀ {Θ : ℝ → E → ℝ} {V : ℝ → E → E} {M : ℝ}, Good Θ V M Cv C₀ →
      LocalEnergy Φ Θ (-1) 0 1 ∧ LocalEnergy Φ (fun s y => -Θ s y) (-1) 0 1)
    (hosc : OscProp N Φ lam) {k : ℕ}
    (h : IterState θ M Cv C₀ ρ (C₀ + K * √(1 / ρ) * Cv) (1 - lam / 4) t₀ x₀ k) :
    IterState θ M Cv C₀ ρ (C₀ + K * √(1 / ρ) * Cv) (1 - lam / 4) t₀ x₀ (k + 1) := by
  set Λ := C₀ + K * √(1 / ρ) * Cv with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set γ := 1 - lam / 4 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  obtain ⟨X, V, A, hXc, hXb, hG, hext⟩ := h
  set r := 1 / 8 * ρ ^ k with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨hE, hE'⟩ := hΦ hG
  obtain ⟨A', B', hw, hb⟩ := hosc _ hG.meas hG.memLp hE hE' A (A + 2 * M * γ ^ k)
    (by have : 0 < 2 * M * γ ^ k := by positivity
        linarith) hext
  obtain ⟨Y, hYc, -, hYs, hYb, V', hG'⟩ := good_step hK hJN hCv hC₀ hρ hρ1 hnest hmean hG
  have hrr : 1 / 8 * ρ ^ (k + 1) = r * ρ := by rw [hr, pow_succ]; ring
  refine ⟨fun σ => X (ρ * σ) + r • Y σ, V', A', ?_, fun σ hσ => ?_, ?_, ?_⟩
  · exact (hXc.comp (continuous_const.mul continuous_id)).add (hYc.const_smul r)
  · have hρσ : ρ * σ ∈ Icc (-1 : ℝ) 0 := ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
    have h1 := hXb _ hρσ
    have h2 := hYs σ hσ
    rw [abs_mul, abs_of_pos hρ] at h1
    calc ‖X (ρ * σ) + r • Y σ - x₀‖ ≤ ‖X (ρ * σ) - x₀‖ + ‖r • Y σ‖ := by
          rw [show X (ρ * σ) + r • Y σ - x₀ = (X (ρ * σ) - x₀) + r • Y σ by abel]
          exact norm_add_le _ _
      _ ≤ k * r * Λ * (ρ * |σ|) + r * (ρ * Λ * |σ|) := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hr0.le)
      _ = ((k + 1 : ℕ) : ℝ) * (1 / 8 * ρ ^ (k + 1)) * Λ * |σ| := by
          rw [hrr]; push_cast; ring
  · rw [hrr, ← reframe_reframe]; exact hG'
  · rw [hrr, ← reframe_reframe]
    intro q hq
    obtain ⟨h1, h2⟩ := ext_reframe_bounds hρ hρ1 (fun σ => (hYb σ).trans hnest) hb q hq
    refine ⟨h1, h2.trans ?_⟩
    have e : A + 2 * M * γ ^ k - A = 2 * M * γ ^ k := by ring
    rw [e, ← hγ] at hw
    have : B' ≤ A' + γ * (2 * M * γ ^ k) := by linarith
    calc B' ≤ A' + γ * (2 * M * γ ^ k) := this
      _ = A' + 2 * M * γ ^ (k + 1) := by ring

/-- The arithmetic of the constants: `ρ = a²`, `C₀ = A/a`, `a = 1/(32(A + K Cv + 1))`. -/
theorem thm2_constants {K Cv : ℝ} (hK : 0 < K) (hCv : 0 ≤ Cv) :
    ∃ ρ C₀ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 32 ∧ 0 ≤ C₀ ∧ (1 + 2 * K) * Cv ≤ C₀ ∧
      ρ * (C₀ + K * √(1 / ρ) * Cv) ≤ 1 / 32 ∧
      2 * (K * √((2 * ρ + ρ * (C₀ + K * √(1 / ρ) * Cv)) / (2 * ρ)) * Cv) ≤ C₀ := by
  set D := 2 * K ^ 2 * Cv ^ 2 with hD
  set A := D + K * Cv + 2 + (1 + 2 * K) * Cv with hA
  have hD0 : 0 ≤ D := by positivity
  have hKC : 0 ≤ K * Cv := by positivity
  have hA2 : 2 ≤ A := by rw [hA]; nlinarith
  set a := 1 / (32 * (A + K * Cv + 1)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 32 := by
    rw [ha]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have haA : a * (A + K * Cv + 1) = 1 / 32 := by rw [ha]; field_simp
  have hsq : √(a ^ 2) = a := Real.sqrt_sq ha0.le
  have hsqi : √(1 / a ^ 2) = 1 / a := by
    rw [show (1 : ℝ) / a ^ 2 = (1 / a) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨a ^ 2, A / a, by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · nlinarith
  · rw [le_div_iff₀ ha0]
    have : (1 + 2 * K) * Cv ≤ A := by rw [hA]; nlinarith
    nlinarith
  · rw [hsqi]
    have e : a ^ 2 * (A / a + K * (1 / a) * Cv) = a * (A + K * Cv) := by field_simp
    rw [e]; nlinarith
  · rw [hsqi]
    set Λ := A / a + K * (1 / a) * Cv with hΛ
    have e : (2 * a ^ 2 + a ^ 2 * Λ) / (2 * a ^ 2) = 1 + Λ / 2 := by field_simp
    rw [e]
    have hx : 0 ≤ 1 + Λ / 2 := by positivity
    have hC : 0 ≤ A / a := by positivity
    rw [show 2 * (K * √(1 + Λ / 2) * Cv) = √((2 * K * Cv) ^ 2 * (1 + Λ / 2)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring]
    rw [Real.sqrt_le_left hC]
    -- `4K²Cv²(1 + Λ/2) ≤ (A/a)²`
    have hΛe : Λ = (A + K * Cv) / a := by rw [hΛ]; field_simp
    rw [hΛe, div_pow, le_div_iff₀ (by positivity)]
    have h1 : (2 * K * Cv) ^ 2 * (1 + (A + K * Cv) / a / 2) * a ^ 2 =
        2 * D * a ^ 2 + D * (A + K * Cv) * a := by
      rw [hD]; field_simp
    rw [h1]
    have ha1' : a ≤ 1 := by linarith
    have h2 : 2 * D * a ^ 2 + D * (A + K * Cv) * a ≤ 2 * D + D * (A + K * Cv) := by
      have : a ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left ha1' (by positivity : 0 ≤ D * (A + K * Cv))]
    have h3 : D * (A + K * Cv + 2) ≤ A ^ 2 := by
      have hAD : D ≤ A := by rw [hA]; nlinarith
      have : D + K * Cv + 2 ≤ A := by rw [hA]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ A),
        mul_le_mul_of_nonneg_right hAD (by linarith : (0 : ℝ) ≤ K * Cv + 2)]
    calc 2 * D * a ^ 2 + D * (A + K * Cv) * a ≤ 2 * D + D * (A + K * Cv) := h2
      _ = D * (A + K * Cv + 2) := by ring
      _ ≤ A ^ 2 := h3

variable (N) in
/-- **The moving-frame iteration** (§7, Steps 1–2). -/
theorem thm2_iteration (hN : 2 ≤ N) (Cv : ℝ) :
    ∃ ρ γ Λ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 32 ∧ 0 < γ ∧ γ < 1 ∧ 0 ≤ Λ ∧
      ∀ (θ : ℝ → E → ℝ) (v : ℝ → E → E) (M : ℝ), 0 < M →
      Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → (∀ t, ∀ᵐ x, |θ t x| ≤ M) →
      Measurable (Function.uncurry v) →
      (∀ t, BMO.MemBMOOn (BMO.cube 0 1) (v t) ∧
        BMO.seminormOn (BMO.cube 0 1) (v t) + ‖⨍ x in BMO.cube 0 1, v t x‖ₑ ≤ ENNReal.ofReal Cv) →
      LocalEnergyDrift θ v (-1) 0 1 → LocalEnergyDrift (fun t x => -θ t x) v (-1) 0 1 →
      ∀ t₀ ∈ Icc (-1 / 2 : ℝ) 0, ∀ x₀ : E, (∀ i, |x₀ i| < 1 / 2) → ∀ k : ℕ,
      ∃ (X : ℝ → E) (A : ℝ),
        (∀ s ∈ Icc (-1 : ℝ) 0, ‖X s - x₀‖ ≤ k * (1 / 8 * ρ ^ k) * Λ * |s|) ∧
        ∀ s ∈ Ioc (-1 : ℝ) 0, ∀ᵐ x ∂(volume.restrict (BMO.cube (X s) (1 / 8 * ρ ^ k))),
          A ≤ θ (t₀ + 1 / 8 * ρ ^ k * s) x ∧ θ (t₀ + 1 / 8 * ρ ^ k * s) x ≤ A + 2 * M * γ ^ k := by
  obtain ⟨K, hK, hJN⟩ := enorm_setAverage_sub_le_sqrt (N := N) (by omega)
  set Cv' := max Cv 0 with hCv'
  have hCv0 : 0 ≤ Cv' := le_max_right _ _
  obtain ⟨ρ, C₀, hρ, hρ1, hC₀, hinit, hnest, hmean⟩ := thm2_constants hK hCv0
  obtain ⟨Φ, -, hΦ⟩ := good_localEnergy (N := N) hN hCv0 hC₀
  obtain ⟨lam, hlam, hlam1, hosc⟩ := osc_step N hN Φ
  refine ⟨ρ, 1 - lam / 4, C₀ + K * √(1 / ρ) * Cv', hρ, hρ1, by linarith, by linarith,
    by positivity, ?_⟩
  intro θ v M hM hθm hθ2 hθb hvm hv hd hd' t₀ ht₀ x₀ hx₀
  have hv' : ∀ t, BMO.MemBMOOn (BMO.cube 0 1) (v t) ∧
      BMO.seminormOn (BMO.cube 0 1) (v t) + ‖⨍ x in BMO.cube 0 1, v t x‖ₑ ≤ ENNReal.ofReal Cv' :=
    fun t => ⟨(hv t).1, (hv t).2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  -- the iteration states
  have hstate : ∀ k : ℕ, IterState θ M Cv' C₀ ρ (C₀ + K * √(1 / ρ) * Cv') (1 - lam / 4) t₀ x₀ k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨V, hG⟩ := good_init hK hJN hCv0 hinit hθm hθ2 hθb hvm hv' hd hd' ht₀ hx₀
      refine ⟨fun _ => x₀, V, -M, continuous_const, fun s _ => by simp, ?_, ?_⟩
      · simpa using hG
      · intro q hq
        have hq2 : q.2 ∈ upperHalfSpace E := hq.2.2
        have hGs := hG.meas.comp (measurable_const.prodMk measurable_id (f := fun _ : E => q.1))
        have h := abs_poissonExt_le_of_ae (Θ := reframe t₀ (1 / 8) (fun _ => x₀) θ q.1)
          hGs (hG.bdd q.1) hq2
        simp only [pow_zero, mul_one]
        rw [abs_le] at h
        refine ⟨?_, ?_⟩ <;> simp only [ext] <;> linarith [h.1, h.2]
    | succ k ih =>
      exact iterState_succ hK hJN hM hCv0 hC₀ hρ hρ1 hnest hmean hlam hlam1 hΦ hosc ih
  intro k
  obtain ⟨X, V, A, -, hXb, hG, hext⟩ := hstate k
  refine ⟨X, A, hXb, fun s hs => ?_⟩
  have h := trace_bounds hG.memLp hext s hs
  exact ae_cube_affine (by positivity) (X s) h

end CaffarelliVasseur2010
