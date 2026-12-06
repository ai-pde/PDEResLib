import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscBarrier

/-!
# Boundary behaviour of the Poisson extension and comparison on boxes

For `θ ∈ L²(ℝᴺ)` and `Θ = poissonExtension θ`:

* `poissonKernel_le_of_le_norm` — `P_z(w) ≤ c_N z / ρ^{N+1}` for `|w| ≥ ρ`;
* `poissonExt_le_of_ae_le_ball` — **local boundary maximum principle**: if `θ ≤ M` a.e. on
  `B(x₀, r)`, then `Θ(x, z) ≤ M + K z` for `|x − x₀| < r/2` (`K` depends on `r`, `M`, `‖θ‖₂`);
* `eventually_poissonExt_le` — the same as `limsup_{(x,z) → (x₀,0)} Θ ≤ M`;
* `poissonExt_le_sub_boxBarrier` — **comparison on a box**: if `Θ ≤ M` on the box
  `[−a, a]ᴺ × (0, h]` and `θ ≤ M − μ` a.e. on `(−a, a)ᴺ`, then `Θ ≤ M − μ β` in the box, `β` the
  box barrier. This is the paper's `b₁`/`b₃` argument.
-/

open MeasureTheory Filter Topology PDEResLib InnerProductSpace

open PDEResLib.Laplace (exists_halfSpacePoissonKernel_le_mul_of_le_norm halfSpacePoissonConst
  halfSpacePoissonConst_pos halfSpacePoissonKernel halfSpacePoissonKernel_le
  halfSpacePoissonKernel_nonneg harmonicOnNhd_poissonExtension integrable_halfSpacePoissonKernel
  integrable_halfSpacePoissonKernel_sub_mul integral_halfSpacePoissonKernel poissonExtension
  poissonExtension_nonneg poissonExtension_sub poissonExtension_toLp upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- Kernel tail: `P_z(w) ≤ c_N z / ρ^{N+1}` for `|w| ≥ ρ > 0`. -/
theorem poissonKernel_le_of_le_norm {z ρ : ℝ} (hz : 0 < z) (hρ : 0 < ρ) {w : E} (hw : ρ ≤ ‖w‖) :
    halfSpacePoissonKernel E z w ≤ halfSpacePoissonConst N * z / ρ ^ (N + 1) := by
  rw [halfSpacePoissonKernel, finrank_euclideanSpace_fin]
  have h1 : (ρ ^ 2) ^ ((N + 1 : ℝ) / 2) = ρ ^ (N + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ρ, ← Real.rpow_mul hρ.le]; push_cast; ring_nf
  have h2 : (ρ ^ 2) ^ ((N + 1 : ℝ) / 2) ≤ (‖w‖ ^ 2 + z ^ 2) ^ ((N + 1 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  rw [← h1]
  exact div_le_div_of_nonneg_left (mul_nonneg (halfSpacePoissonConst_pos N).le hz.le) (by
      positivity) h2

/-- **Local boundary bound**: if `θ ≤ M` a.e. on `B(x₀, r)`, then for `|x − x₀| < r/2`,
`Θ(x, z) ≤ M + z (|M| + 1/2) I + z c_N (2/r)^{N+1} ‖θ‖₂² / 2`, with `I` from the kernel tail. -/
theorem exists_poissonExt_le_of_ae_le_ball {θ : E → ℝ} (hθ : MemLp θ 2) {x₀ : E} {r M : ℝ}
    (hr : 0 < r) (hM : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)), θ y ≤ M) :
    ∃ K : ℝ, ∀ x z, dist x x₀ < r / 2 → 0 < z → poissonExtension θ (pt x z) ≤ M + K * z := by
  obtain ⟨B, hB, hPB⟩ := exists_halfSpacePoissonKernel_le_mul_of_le_norm («E» := E) (half_pos hr)
  set S := ∫ y, θ y ^ 2
  set I := ∫ y, |B y|
  set Kρ := halfSpacePoissonConst N / (r / 2) ^ (N + 1)
  have hS0 : 0 ≤ S := integral_nonneg fun y => sq_nonneg _
  have hKρ : 0 ≤ Kρ := div_nonneg (halfSpacePoissonConst_pos N).le (by positivity)
  refine ⟨(|M| + 1 / 2) * I + Kρ * S / 2, fun x z hx hz => ?_⟩
  set U := Metric.ball x₀ r
  have hUm : MeasurableSet U := Metric.isOpen_ball.measurableSet
  set k : E → ℝ := fun y => halfSpacePoissonKernel E z (x - y)
  have hk0 : ∀ y, 0 ≤ k y := fun y => halfSpacePoissonKernel_nonneg hz.le _
  have hkint : Integrable k := (integrable_halfSpacePoissonKernel hz).comp_sub_left x
  have hk1 : ∫ y, k y = 1 := by
    simp only [k]; rw [integral_sub_left_eq_self (halfSpacePoissonKernel E z) volume x,
      integral_halfSpacePoissonKernel hz]
  have hfar : ∀ y ∉ U, r / 2 ≤ ‖x - y‖ := by
    intro y hy
    have : r ≤ dist y x₀ := not_lt.1 hy
    have h1 := dist_triangle y x x₀
    have h2 : dist y x = ‖x - y‖ := by rw [dist_comm, dist_eq_norm]
    linarith
  have hkfar : ∀ y ∉ U, k y ≤ Kρ * z := fun y hy => by
    have := poissonKernel_le_of_le_norm hz (half_pos hr) (hfar y hy)
    simp only [k, Kρ]; rw [div_mul_eq_mul_div]; exact this
  set T := ∫ y in Uᶜ, k y
  have hT0 : 0 ≤ T := setIntegral_nonneg hUm.compl fun y _ => hk0 y
  have hBint : Integrable fun y => z * |B (x - y)| := (hB.abs.comp_sub_left x).const_mul z
  have hTI : T ≤ z * I := by
    calc T ≤ ∫ y in Uᶜ, z * |B (x - y)| :=
          setIntegral_mono_on hkint.integrableOn hBint.integrableOn hUm.compl fun y hy =>
            (hPB z hz _ (hfar y hy)).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hz.le)
      _ ≤ ∫ y, z * |B (x - y)| :=
          setIntegral_le_integral hBint (Eventually.of_forall fun y => by positivity)
      _ = z * I := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun y => |B y|) volume x]
  have hkU : ∫ y in U, k y = 1 - T := by
    rw [← hk1, ← integral_add_compl hUm hkint]; ring
  -- integrability
  have hkθ : Integrable fun y => k y * θ y := integrable_halfSpacePoissonKernel_sub_mul hθ hz x
  have hkθ2 : Integrable fun y => k y * θ y ^ 2 :=
    hθ.integrable_sq.bdd_mul hkint.aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_of_nonneg (hk0 y)).le.trans
          (halfSpacePoissonKernel_le hz _))
  have hkM : Integrable fun y => k y * M := hkint.mul_const M
  have hkq : Integrable fun y => k y * ((1 + θ y ^ 2) / 2) := by
    have : (fun y => k y * ((1 + θ y ^ 2) / 2)) = fun y => k y / 2 + k y * θ y ^ 2 / 2 := by
      funext y; ring
    rw [this]; exact (hkint.div_const 2).add (hkθ2.div_const 2)
  have hθS : Integrable fun y => Kρ * z * θ y ^ 2 := hθ.integrable_sq.const_mul _
  -- the near part
  have hnear : ∫ y in U, k y * θ y ≤ M * (1 - T) := by
    calc ∫ y in U, k y * θ y ≤ ∫ y in U, k y * M := by
          refine setIntegral_mono_ae_restrict hkθ.integrableOn hkM.integrableOn ?_
          filter_upwards [hM] with y hy
          exact mul_le_mul_of_nonneg_left hy (hk0 y)
      _ = M * (1 - T) := by rw [integral_mul_const, hkU, mul_comm]
  -- the far part, with `θ ≤ (1 + θ²)/2`
  have hfar2 : ∫ y in Uᶜ, k y * θ y ≤ T / 2 + Kρ * z * S / 2 := by
    calc ∫ y in Uᶜ, k y * θ y ≤ ∫ y in Uᶜ, k y * ((1 + θ y ^ 2) / 2) :=
          setIntegral_mono_on hkθ.integrableOn hkq.integrableOn hUm.compl fun y _ =>
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ y - 1)]) (hk0 y)
      _ = T / 2 + (∫ y in Uᶜ, k y * θ y ^ 2) / 2 := by
          rw [show (fun y => k y * ((1 + θ y ^ 2) / 2)) = fun y => k y / 2 + k y * θ y ^ 2 / 2 from
            funext fun y => by ring, integral_add (hkint.div_const 2).integrableOn
            (hkθ2.div_const 2).integrableOn, integral_div, integral_div]
      _ ≤ T / 2 + Kρ * z * S / 2 := by
          have h1 : ∫ y in Uᶜ, k y * θ y ^ 2 ≤ ∫ y in Uᶜ, Kρ * z * θ y ^ 2 :=
            setIntegral_mono_on hkθ2.integrableOn hθS.integrableOn hUm.compl fun y hy =>
              mul_le_mul_of_nonneg_right (hkfar y hy) (sq_nonneg _)
          have h2 : ∫ y in Uᶜ, Kρ * z * θ y ^ 2 ≤ Kρ * z * S := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hθ.integrable_sq (Eventually.of_forall fun y => sq_nonneg _))
              (by positivity)
          linarith
  have hsplit : poissonExtension θ (pt x z) = (∫ y in U, k y * θ y) + ∫ y in Uᶜ, k y * θ y := by
    show poissonExtension θ (WithLp.toLp 2 (x, z)) = _
    rw [poissonExtension_toLp hz, integral_add_compl hUm hkθ]
  rw [hsplit]
  have hMT : M * (1 - T) ≤ M + |M| * T := by nlinarith [neg_abs_le M, hT0]
  have hTI' : |M| * T ≤ |M| * (z * I) := mul_le_mul_of_nonneg_left hTI (abs_nonneg M)
  have hTI2 : T / 2 ≤ z * I / 2 := by linarith
  have : M + ((|M| + 1 / 2) * I + Kρ * S / 2) * z = M + |M| * (z * I) + z * I / 2 + Kρ * z * S / 2 := by
    ring
  rw [this]
  linarith

/-- **`limsup_{p → (x₀, 0)} Θ(p) ≤ M`** when `θ ≤ M` a.e. near `x₀`. -/
theorem eventually_poissonExt_le {θ : E → ℝ} (hθ : MemLp θ 2) {x₀ : E} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)), θ y ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[upperHalfSpace E] (pt x₀ 0), poissonExtension θ p ≤ M + ε := by
  obtain ⟨K, hK⟩ := exists_poissonExt_le_of_ae_le_ball hθ hr hM
  set δ := ε / (|K| + 1)
  have hδ : 0 < δ := by positivity
  have hc1 : Continuous fun p : P => (WithLp.ofLp p).1 := by fun_prop
  have hc2 : Continuous fun p : P => (WithLp.ofLp p).2 := by fun_prop
  have h1 : ∀ᶠ p in 𝓝 (pt x₀ 0), dist (WithLp.ofLp p).1 x₀ < r / 2 :=
    (hc1.tendsto (pt x₀ 0)).eventually (Metric.ball_mem_nhds x₀ (half_pos hr))
  have h2 : ∀ᶠ p in 𝓝 (pt x₀ 0), (WithLp.ofLp p).2 < δ :=
    (hc2.tendsto (pt x₀ 0)).eventually (Iio_mem_nhds (by simpa [pt] using hδ))
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with p hp1 hp2 hp3
  have hz : 0 < (WithLp.ofLp p).2 := hp3
  have := hK _ _ hp1 hz
  rw [show pt (WithLp.ofLp p).1 (WithLp.ofLp p).2 = p from rfl] at this
  have hKz : K * (WithLp.ofLp p).2 ≤ ε := by
    calc K * (WithLp.ofLp p).2 ≤ |K| * (WithLp.ofLp p).2 :=
          mul_le_mul_of_nonneg_right (le_abs_self K) hz.le
      _ ≤ (|K| + 1) * δ := by nlinarith [abs_nonneg K]
      _ = ε := by simp only [δ]; field_simp
  linarith

/-- The open box `(−a, a)ᴺ × (0, h)`. -/
def openBox (N : ℕ) (a h : ℝ) : Set (WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)) :=
  {p | (WithLp.ofLp p).1 ∈ BMO.cube 0 a ∧ 0 < (WithLp.ofLp p).2 ∧ (WithLp.ofLp p).2 < h}

theorem isOpen_openBox (a h : ℝ) : IsOpen (openBox N a h) := by
  have hc1 : Continuous fun p : P => (WithLp.ofLp p).1 := by fun_prop
  have hc2 : Continuous fun p : P => (WithLp.ofLp p).2 := by fun_prop
  exact ((BMO.isOpen_cube 0 a).preimage hc1).inter
    ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))

theorem openBox_subset_upperHalfSpace (a h : ℝ) : openBox N a h ⊆ upperHalfSpace E :=
  fun _ hp => hp.2.1

theorem mem_cube_zero_iff {a : ℝ} {x : E} : x ∈ BMO.cube 0 a ↔ ∀ i, |x i| < a := by
  simp [BMO.cube]

/-- The closure of the open box lies in the closed box. -/
theorem closure_openBox_subset (a h : ℝ) :
    closure (openBox N a h) ⊆
      {p | (∀ i, |(WithLp.ofLp p).1 i| ≤ a) ∧ 0 ≤ (WithLp.ofLp p).2 ∧ (WithLp.ofLp p).2 ≤ h} := by
  refine closure_minimal (fun p hp => ⟨fun i => (mem_cube_zero_iff.1 hp.1 i).le, hp.2.1.le,
    hp.2.2.le⟩) ?_
  have hc2 : Continuous fun p : P => (WithLp.ofLp p).2 := by fun_prop
  refine IsClosed.inter ?_ ((isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const))
  have : {p : P | ∀ i, |(WithLp.ofLp p).1 i| ≤ a} = ⋂ i, {p : P | |(WithLp.ofLp p).1 i| ≤ a} := by
    ext; simp
  show IsClosed {p : P | ∀ i, |(WithLp.ofLp p).1 i| ≤ a}
  rw [this]
  exact isClosed_iInter fun i => isClosed_le
    (by fun_prop : Continuous fun p : P => |(WithLp.ofLp p).1 i|) continuous_const

theorem isBounded_openBox (a h : ℝ) : Bornology.IsBounded (openBox N a h) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√(N * a ^ 2 + h ^ 2), fun p hp => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖(WithLp.ofLp p).1‖ ^ 2 ≤ N * a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖(WithLp.ofLp p).1 i‖ ^ 2 ≤ ∑ _i : Fin N, a ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (mem_cube_zero_iff.1 hp.1 i).le 2
      _ = N * a ^ 2 := by simp
  have h2 : ‖(WithLp.ofLp p).2‖ ^ 2 ≤ h ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [hp.2.1, hp.2.2]
  rw [← Real.sqrt_sq (norm_nonneg p), WithLp.prod_norm_sq_eq_of_L2]
  exact Real.sqrt_le_sqrt (add_le_add h1 h2)

/-- **Comparison on a box** (the paper's `b₁`, `b₃` arguments): if `Θ ≤ M` on the closed box
minus its bottom, and `θ ≤ M − μ` a.e. on `(−a, a)ᴺ`, then `Θ ≤ M − μ β` in the open box. -/
theorem poissonExt_le_sub_boxBarrier (hN : 0 < N) {θ : E → ℝ} (hθ : MemLp θ 2) {a h M μ : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hμ : 0 ≤ μ)
    (hle : ∀ p : P, (∀ i, |(WithLp.ofLp p).1 i| ≤ a) → 0 < (WithLp.ofLp p).2 →
      (WithLp.ofLp p).2 ≤ h → poissonExtension θ p ≤ M)
    (htr : ∀ᵐ x ∂(volume.restrict (BMO.cube 0 a)), θ x ≤ M - μ) :
    ∀ p ∈ openBox N a h, poissonExtension θ p ≤ M - μ * boxBarrier N a h p := by
  set U := openBox N a h
  set w : P → ℝ := poissonExtension θ + (fun _ => -M) + μ • boxBarrier N a h with hw
  have hwU : InnerProductSpace.HarmonicOnNhd w U := fun p hp =>
    ((harmonicOnNhd_poissonExtension hθ p (openBox_subset_upperHalfSpace a h hp)).add
      (harmonicAt_const _)).add (harmonicAt_boxBarrier a h p).const_smul
  have hwv : ∀ p, w p = poissonExtension θ p - M + μ * boxBarrier N a h p := fun p => by
    simp [hw, sub_eq_add_neg]
  have hU_le : ∀ p ∈ U, poissonExtension θ p ≤ M := fun p hp =>
    hle p (fun i => (mem_cube_zero_iff.1 hp.1 i).le) hp.2.1 hp.2.2.le
  have hβU : ∀ p ∈ U, boxBarrier N a h p ≤ 1 := fun p hp =>
    (boxBarrier_mem_Icc hN ha hh (fun i => (mem_cube_zero_iff.1 hp.1 i).le) hp.2.1.le
      hp.2.2.le).2
  have key := le_zero_of_harmonicOnNhd_of_limsup (isOpen_openBox a h) (isBounded_openBox a h) hwU
    (fun y hy ε hε => ?_)
  · intro p hp; have := key p hp; rw [hwv] at this; linarith
  have hyK := closure_openBox_subset a h (frontier_subset_closure hy)
  have hyU : y ∉ U := by
    rw [(isOpen_openBox a h).frontier_eq] at hy; exact hy.2
  by_cases hβ : boxBarrier N a h y = 0
  · -- the barrier vanishes at `y`: use `Θ ≤ M` and the continuity of `β`
    have hcont := (continuous_boxBarrier (N := N) a h).continuousAt (x := y)
    have hev : ∀ᶠ x in 𝓝 y, μ * boxBarrier N a h x < ε := by
      have : Filter.Tendsto (fun x => μ * boxBarrier N a h x) (𝓝 y) (𝓝 0) := by
        simpa [hβ] using (hcont.const_mul μ).tendsto
      exact this.eventually (gt_mem_nhds hε)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x hx hxU
    rw [hwv]; linarith [hU_le x hxU]
  · -- otherwise `y = (x₀, 0)` with `x₀` in the open cube
    have hx : ∀ i, |(WithLp.ofLp y).1 i| < a := by
      intro i
      refine lt_of_le_of_ne (hyK.1 i) fun heq => hβ ?_
      exact boxBarrier_eq_zero_of_abs_eq ha heq
    have hzh : (WithLp.ofLp y).2 < h :=
      lt_of_le_of_ne hyK.2.2 fun heq => hβ (boxBarrier_eq_zero_of_top heq)
    have hz0 : (WithLp.ofLp y).2 = 0 := by
      by_contra hne
      exact hyU ⟨mem_cube_zero_iff.2 hx, lt_of_le_of_ne hyK.2.1 (Ne.symm hne), hzh⟩
    have hyx : y = pt (WithLp.ofLp y).1 0 := by
      rw [← hz0]; rfl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (BMO.isOpen_cube (0 : E) a) _
      (mem_cube_zero_iff.2 hx)
    have htr' : ∀ᵐ x ∂(volume.restrict (Metric.ball (WithLp.ofLp y).1 r)), θ x ≤ M - μ :=
      ae_restrict_of_ae_restrict_of_subset hball htr
    have hev := eventually_poissonExt_le hθ hr htr' hε
    rw [← hyx] at hev
    filter_upwards [nhdsWithin_mono _ (openBox_subset_upperHalfSpace a h) hev,
      self_mem_nhdsWithin] with x hx hxU
    have := hβU x hxU
    rw [hwv]; nlinarith

/-! ### Comparison with a Poisson integral plus a barrier -/

/-- The frontier of the open box: lateral or top faces (`z > 0`), the open bottom, or the bottom
edges `z = 0`, `|xᵢ| = a`. -/
theorem frontier_openBox_cases {a h : ℝ} {y : P} (hy : y ∈ frontier (openBox N a h)) :
    0 < (WithLp.ofLp y).2 ∨
      ((WithLp.ofLp y).2 = 0 ∧ (WithLp.ofLp y).1 ∈ BMO.cube 0 a) ∨
      ((WithLp.ofLp y).2 = 0 ∧ (∀ i, |(WithLp.ofLp y).1 i| ≤ a) ∧
        ∃ i, |(WithLp.ofLp y).1 i| = a) := by
  have hyK := closure_openBox_subset a h (frontier_subset_closure hy)
  rcases lt_or_eq_of_le hyK.2.1 with hz | hz
  · exact Or.inl hz
  right
  by_cases hx : (WithLp.ofLp y).1 ∈ BMO.cube 0 a
  · exact Or.inl ⟨hz.symm, hx⟩
  · refine Or.inr ⟨hz.symm, hyK.1, ?_⟩
    rw [mem_cube_zero_iff] at hx; push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, le_antisymm (hyK.1 i) hi⟩

/-- **Comparison on a box with a Poisson integral and a barrier** (the paper's Steps 4–5 of
Lemma 6): let `V` be harmonic with `θ* ≤ V` on the lateral and top faces, `V ≥ κ` on the bottom,
`V ≥ M` on the bottom edges where `θ* ≤ M` in the box. If `θ ≤ g + κ` a.e. on the bottom
`(−ρ, ρ)ᴺ` (`g ≥ 0`), then `θ* ≤ g* + V` in the box. The constant `κ` makes it apply to affine
images `a θ + c` (`κ = −c`), which are not in `L²`. -/
theorem poissonExt_le_add_of_box {θ g : E → ℝ} (hθ : MemLp θ 2) (hg : MemLp g 2)
    (hg0 : ∀ x, 0 ≤ g x) {ρ δ M κ : ℝ} {V : P → ℝ} (hVh : ∀ p, InnerProductSpace.HarmonicAt V p)
    (hside : ∀ p ∈ frontier (openBox N ρ δ), 0 < (WithLp.ofLp p).2 → poissonExtension θ p ≤ V p)
    (hM : ∀ p ∈ openBox N ρ δ, poissonExtension θ p ≤ M)
    (hedge : ∀ x : E, (∀ i, |x i| ≤ ρ) → (∃ i, |x i| = ρ) → M ≤ V (pt x 0))
    (hbot : ∀ x ∈ BMO.cube (0 : E) ρ, κ ≤ V (pt x 0))
    (htr : ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) ρ)), θ x ≤ g x + κ) :
    ∀ p ∈ openBox N ρ δ, poissonExtension θ p ≤ poissonExtension g p + V p := by
  set U := openBox N ρ δ
  set w : P → ℝ := poissonExtension θ - poissonExtension g - V
  have hwU : InnerProductSpace.HarmonicOnNhd w U := fun p hp =>
    ((harmonicOnNhd_poissonExtension hθ p (openBox_subset_upperHalfSpace ρ δ hp)).sub
      (harmonicOnNhd_poissonExtension hg p (openBox_subset_upperHalfSpace ρ δ hp))).sub (hVh p)
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun p => (hVh p).1.continuousAt
  have key := le_zero_of_harmonicOnNhd_of_limsup (isOpen_openBox ρ δ) (isBounded_openBox ρ δ)
    hwU (fun y hy ε hε => ?_)
  · intro p hp; have := key p hp; simp only [w, Pi.sub_apply] at this; linarith
  rcases frontier_openBox_cases hy with hz | ⟨hz, hx⟩ | ⟨hz, hx, i, hi⟩
  · -- lateral and top faces: `θ* − V` is continuous at `y`
    have hc : ContinuousAt (fun p => poissonExtension θ p - V p) y :=
      (harmonicOnNhd_poissonExtension hθ y hz).1.continuousAt.sub hVc.continuousAt
    have hev : ∀ᶠ x in 𝓝 y, poissonExtension θ x - V x < ε :=
      hc.eventually (gt_mem_nhds (by linarith [hside y hy hz]))
    filter_upwards [nhdsWithin_le_nhds hev] with x hx
    have := poissonExtension_nonneg hg0 x
    simp only [w, Pi.sub_apply]; linarith
  · -- open bottom: `(θ − g)* ≤ ε/2` and `V ≥ −ε/2` near `y`
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (BMO.isOpen_cube (0 : E) ρ) _ hx
    have htr' : ∀ᵐ x ∂(volume.restrict (Metric.ball (WithLp.ofLp y).1 r)), θ x - g x ≤ κ :=
      (ae_restrict_of_ae_restrict_of_subset hball htr).mono fun x hx => by linarith
    have hyx : y = pt (WithLp.ofLp y).1 0 := by rw [← hz]; rfl
    have hev := eventually_poissonExt_le (hθ.sub hg) hr htr' (half_pos hε)
    rw [← hyx] at hev
    have hV : ∀ᶠ x in 𝓝 y, κ - ε / 2 < V x := by
      have h0 : κ ≤ V y := by rw [hyx]; exact hbot _ hx
      exact hVc.continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [nhdsWithin_mono _ (openBox_subset_upperHalfSpace ρ δ) hev,
      nhdsWithin_le_nhds hV] with x hx1 hx2
    have := poissonExtension_sub hθ hg x
    simp only [w, Pi.sub_apply]
    have h' : poissonExtension (fun x => θ x - g x) x ≤ κ + ε / 2 := hx1
    linarith
  · -- bottom edges: `θ* ≤ M ≤ V(y)` and `V` is continuous
    have hyx : y = pt (WithLp.ofLp y).1 0 := by rw [← hz]; rfl
    have hMV : M ≤ V y := by rw [hyx]; exact hedge _ hx ⟨i, hi⟩
    have hV : ∀ᶠ x in 𝓝 y, M - ε < V x := hVc.continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with x hx1 hx2
    have := poissonExtension_nonneg hg0 x
    have := hM x hx2
    simp only [w, Pi.sub_apply]; linarith

end CaffarelliVasseur2010
