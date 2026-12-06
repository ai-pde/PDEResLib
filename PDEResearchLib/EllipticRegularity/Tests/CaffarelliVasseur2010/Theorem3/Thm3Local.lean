import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Theorem2

/-!
# Theorem 3, helpers: local Hölder representatives from Theorem 2

`thm3_local`: for a solution `θ` with drift `u` satisfying, for times `t ≥ t₀/2`, `|θ(t)| ≤ M₁`,
`‖u(t)‖_{BMO} ≤ B` and `∫_Q |u(t)| ≤ L` on cubes of side `≤ 2t₀`, and the localized energy
inequalities at every centre and scale (`hLED`), Theorem 2 applied to
`θ(τ + rs, x₀ + ry)`, `r = t₀/2`, gives at every `(τ, x₀)`, `τ ≥ t₀`, a Hölder function `G` on
`[τ − r/2, τ] × (x₀ + B_{r/2})` equal to `θ` a.e. at each time, with constants independent of
`(τ, x₀)`. The mean of `u` over `x₀ + B_r` is bounded by `L / |B_r|`, which is the mean bound
Theorem 2 requires.
-/

open MeasureTheory PDEResLib Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A.e. statements on `B_ρ` transfer to `c + r B_ρ`. -/
theorem ae_cube_affine' {r : ℝ} (hr : 0 < r) (c : E) (ρ : ℝ) {p : E → Prop}
    (h : ∀ᵐ y ∂(volume.restrict (BMO.cube (0 : E) ρ)), p (c + r • y)) :
    ∀ᵐ x ∂(volume.restrict (BMO.cube c (r * ρ))), p x := by
  rw [ae_restrict_iff' (BMO.measurableSet_cube _ _)] at h ⊢
  have h' := ae_comp_affine (inv_pos.2 hr).ne' (-(r⁻¹ • c)) h
  filter_upwards [h'] with x hx hxc
  have e : c + r • (-(r⁻¹ • c) + r⁻¹ • x) = x := by
    rw [smul_add, smul_neg, smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne']; abel
  rw [e] at hx
  refine hx ?_
  have : c + r • (-(r⁻¹ • c) + r⁻¹ • x) ∈ BMO.cube (c + r • (0 : E)) (r * ρ) := by
    rw [e, smul_zero, add_zero]; exact hxc
  exact (affine_mem_cube_iff hr c 0 ρ _).1 this

/-- Distances under `(t, x) ↦ ((t − τ)/r, (x − x₀)/r)`. -/
theorem dist_rescale {r : ℝ} (hr : 0 < r) (τ : ℝ) (x₀ : E) (p q : ℝ × E) :
    dist ((p.1 - τ) / r, r⁻¹ • (p.2 - x₀)) ((q.1 - τ) / r, r⁻¹ • (q.2 - x₀)) = dist p q / r := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_eq_norm, dist_eq_norm]
  have h1 : (p.1 - τ) / r - (q.1 - τ) / r = (p.1 - q.1) / r := by ring
  have h2 : r⁻¹ • (p.2 - x₀) - r⁻¹ • (q.2 - x₀) = r⁻¹ • (p.2 - q.2) := by
    rw [← smul_sub]; congr 1; abel
  rw [h1, h2, abs_div, abs_of_pos hr, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le,
    inv_mul_eq_div, max_div_div_right hr.le]

/-- `u ∈ BMO(Q)` from a bound on the global seminorm and integrability on `Q`. -/
theorem memBMOOn_cube_of_bounds {f : E → E} (hf : AEStronglyMeasurable f volume) {B : ℝ}
    (hB : BMO.seminorm f ≤ ENNReal.ofReal B) {c : E} {ρ : ℝ}
    (hL : ∫⁻ x in BMO.cube c ρ, ‖f x‖ₑ < ⊤) : BMO.MemBMOOn (BMO.cube c ρ) f where
  integrableOn c' r _ hQ := ⟨hf.restrict, (hasFiniteIntegral_iff_enorm).2
    ((lintegral_mono_set hQ).trans_lt hL)⟩
  seminormOn_lt_top := ((BMO.seminormOn_mono (subset_univ _)).trans hB).trans_lt
    ENNReal.ofReal_lt_top

variable (N) in
/-- **Local Hölder representatives** (Theorem 2 after rescaling). -/
theorem thm3_local (hN : 2 ≤ N) {t₀ M₁ B L : ℝ} (ht₀ : 0 < t₀) (hM₁ : 0 ≤ M₁) (hB : 0 ≤ B)
    (hL : 0 ≤ L) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (θ : ℝ → E → ℝ) (u : ℝ → E → E),
      Measurable (Function.uncurry θ) → Measurable (Function.uncurry u) →
      (∀ t, MemLp (θ t) 2) →
      (∀ t, t₀ / 2 ≤ t → ∀ᵐ x, |θ t x| ≤ M₁) →
      (∀ t, t₀ / 2 ≤ t → BMO.seminorm (u t) ≤ ENNReal.ofReal B) →
      (∀ t, t₀ / 2 ≤ t → ∀ (c : E) (ρ : ℝ), ρ ≤ t₀ →
        ∫⁻ x in BMO.cube c ρ, ‖u t x‖ₑ ≤ ENNReal.ofReal L) →
      (∀ (x₀ : E) (a b R : ℝ), 0 < a → a < b → 0 < R →
        LocalEnergyDrift (fun t x => θ t (x₀ + x)) (fun t x => u t (x₀ + x)) a b R ∧
        LocalEnergyDrift (fun t x => -θ t (x₀ + x)) (fun t x => u t (x₀ + x)) a b R) →
      ∀ τ, t₀ ≤ τ → ∀ x₀ : E, ∃ G : ℝ × E → ℝ,
        (∀ p ∈ Icc (τ - t₀ / 4) τ ×ˢ BMO.cube x₀ (t₀ / 4),
          ∀ q ∈ Icc (τ - t₀ / 4) τ ×ˢ BMO.cube x₀ (t₀ / 4),
            |G p - G q| ≤ C * M₁ * (dist p q / (t₀ / 2)) ^ α) ∧
        ∀ t ∈ Icc (τ - t₀ / 4) τ, ∀ᵐ x ∂(volume.restrict (BMO.cube x₀ (t₀ / 4))),
          θ t x = G (t, x) := by
  set Cv := B + L / t₀ ^ N with hCv
  obtain ⟨α, C, hα, hC, h2⟩ := theorem2 N hN Cv
  refine ⟨α, C, hα, hC, fun θ u hθm hum hθ2 hθb hub huL hLED τ hτ x₀ => ?_⟩
  set r := t₀ / 2 with hr
  have hr0 : 0 < r := by positivity
  have h2r : 2 * r = t₀ := by rw [hr]; ring
  set Θ := reframe τ r (fun _ => x₀) θ with hΘ
  set V := reframeDrift τ r (fun _ => x₀) (fun _ => (0 : E)) u with hV
  have hΘs : ∀ s, Θ s = fun y => θ (τ + r * s) (x₀ + r • y) := fun s => rfl
  have hVs : ∀ s, V s = fun y => u (τ + r * s) (x₀ + r • y) := fun s => by
    funext y; simp [hV, reframeDrift]
  have hum' : ∀ t, AEStronglyMeasurable (u t) volume := fun t =>
    (hum.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  -- the hypotheses of Theorem 2
  have hΘm : Measurable (Function.uncurry Θ) := measurable_reframe measurable_const hθm
  have hVm : Measurable (Function.uncurry V) :=
    measurable_reframeDrift measurable_const measurable_const hum
  have hΘ2 : ∀ s, MemLp (Θ s) 2 := fun s => by
    rw [hΘs]; exact memLp_comp_affine hr0 x₀ (hθ2 _)
  have hΘb : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ᵐ y, |Θ s y| ≤ M₁ := fun s hs => by
    rw [hΘs]; exact ae_comp_affine hr0.ne' x₀ (hθb _ (by nlinarith [hs.1]))
  have hVb : ∀ s ∈ Ioc (-1 : ℝ) 0, BMO.MemBMOOn (BMO.cube 0 1) (V s) ∧
      BMO.seminormOn (BMO.cube 0 1) (V s) + ‖⨍ x in BMO.cube 0 1, V s x‖ₑ ≤
        ENNReal.ofReal Cv := fun s hs => by
    set t := τ + r * s
    have ht : t₀ / 2 ≤ t := by simp only [t]; nlinarith [hs.1]
    have hc : BMO.cube x₀ (r * 1) = BMO.cube (x₀ + r • (0 : E)) (r * 1) := by simp
    have hL1 : ∫⁻ x in BMO.cube x₀ (r * 1), ‖u t x‖ₑ ≤ ENNReal.ofReal L :=
      huL t ht x₀ _ (by rw [mul_one]; linarith)
    have hBMO : BMO.MemBMOOn (BMO.cube x₀ (r * 1)) (u t) :=
      memBMOOn_cube_of_bounds (hum' t) (hub t ht) (hL1.trans_lt ENNReal.ofReal_lt_top)
    rw [hVs]
    refine ⟨memBMOOn_cube_affine hr0 x₀ subset_rfl hBMO, ?_⟩
    have hsem := (seminormOn_cube_affine_le hr0 x₀ (subset_univ (BMO.cube x₀ (r * 1)))
      (u t)).trans (hub t ht)
    have hmean : ‖⨍ y in BMO.cube 0 1, u t (x₀ + r • y)‖ₑ ≤ ENNReal.ofReal (L / t₀ ^ N) := by
      rw [setAverage_cube_affine hr0 x₀ 0 one_pos, ← hc]
      have hvol : volume (BMO.cube x₀ (r * 1)) = ENNReal.ofReal (t₀ ^ N) := by
        rw [BMO.volume_cube _ (by positivity), mul_one, h2r]
      calc ‖⨍ y in BMO.cube x₀ (r * 1), u t y‖ₑ
          ≤ (volume (BMO.cube x₀ (r * 1)))⁻¹ * ∫⁻ y in BMO.cube x₀ (r * 1), ‖u t y‖ₑ :=
            enorm_setAverage_le_setLAverage _
        _ ≤ (volume (BMO.cube x₀ (r * 1)))⁻¹ * ENNReal.ofReal L := by gcongr
        _ = ENNReal.ofReal (L / t₀ ^ N) := by
            rw [hvol, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul
              (by positivity), mul_comm, div_eq_mul_inv]
    rw [hCv, ENNReal.ofReal_add hB (by positivity)]
    exact add_le_add hsem hmean
  -- the energy inequalities, from `hLED` by rescaling
  have hdrift : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      LocalEnergyDrift (fun s y => σ * Θ s y) V (-1) 0 1 := by
    intro σ hσ
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have h0 : LocalEnergyDrift (fun t x => σ * θ t (x₀ + x)) (fun t x => u t (x₀ + x))
        (τ - r) τ (2 * r) := by
      obtain ⟨h1, h1'⟩ := hLED x₀ (τ - r) τ (2 * r) (by linarith) (by linarith) (by positivity)
      rcases hσ with rfl | rfl
      · simpa using h1
      · simpa using h1'
    set I := Ioc (τ - r) τ
    obtain ⟨θc, hθc⟩ : ∃ f, f = cutTime I fun t x => σ * θ t (x₀ + x) := ⟨_, rfl⟩
    obtain ⟨uc, huc⟩ : ∃ f, f = cutTime I fun t x => u t (x₀ + x) := ⟨_, rfl⟩
    have hc := h0.congr (θ' := θc) (v' := uc) (fun t ht => by rw [hθc]; exact cutTime_of_mem _ ht)
      (fun t ht => by rw [huc]; exact cutTime_of_mem _ ht)
    have hθcm : Measurable (Function.uncurry θc) := hθc ▸ measurable_cutTime measurableSet_Ioc
      (measurable_const.mul (hθm.comp (measurable_fst.prodMk
        (measurable_const.add measurable_snd))))
    have hucm : Measurable (Function.uncurry uc) := huc ▸ measurable_cutTime measurableSet_Ioc
      (hum.comp (measurable_fst.prodMk (measurable_const.add measurable_snd)))
    have hθcb : ∀ t, ∀ᵐ x, |θc t x| ≤ M₁ := fun t => by
      by_cases ht : t ∈ I
      · rw [hθc, cutTime_of_mem _ ht]
        have := ae_comp_affine one_pos.ne' x₀ (hθb t (by linarith [ht.1]))
        refine this.mono fun x hx => ?_
        rw [one_smul] at hx
        simp only [abs_mul, hσ1, one_mul]; exact hx
      · rw [hθc, cutTime_of_notMem _ ht]; exact ae_of_all _ fun x => by simp [hM₁]
    have hucL : ∀ t, ∫⁻ x in BMO.cube 0 (2 * r), ‖uc t x‖ₑ ≤ ENNReal.ofReal L := fun t => by
      by_cases ht : t ∈ I
      · rw [huc, cutTime_of_mem _ ht]
        have e := setLIntegral_cube_affine one_pos x₀ 0 (2 * r) (fun x => ‖u t x‖ₑ)
        simp only [one_smul, smul_zero, add_zero, one_mul, one_pow, ENNReal.ofReal_one, inv_one]
          at e
        rw [e]
        exact huL t (by linarith [ht.1]) x₀ _ (by linarith)
      · rw [huc, cutTime_of_notMem _ ht]; simp
    have hbox : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ i, |primitive (0 : E) (-1) (fun _ => (0 : E)) s i| +
        r * (1 + 1) ≤ 2 * r := fun s _ i => by
      rw [primitive_zero]; simp only [PiLp.zero_apply, abs_zero, zero_add]; linarith
    have hr := localEnergyDrift_reframe hc hθcm hθcb hucm hucL (t₀ := τ) (a' := -1) (b' := 0)
      (R' := 1) (m := fun _ => (0 : E)) hr0 (by norm_num) (by linarith) (by linarith)
      (by linarith) measurable_const (K := 0) (fun _ => by simp) (fun _ _ => rfl) 0 hbox
    rw [primitive_zero] at hr
    refine hr.congr (fun s hs => ?_) (fun s hs => ?_)
    · have hI : τ + r * s ∈ I := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      funext y
      simp only [reframe, hθc, cutTime_of_mem _ hI, hΘs, zero_add]
    · have hI : τ + r * s ∈ I := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      funext y
      simp only [reframeDrift, huc, cutTime_of_mem _ hI, hV, zero_add]
  have hd : LocalEnergyDrift Θ V (-1) 0 1 := by simpa using hdrift 1 (Or.inl rfl)
  have hd' : LocalEnergyDrift (fun s y => -Θ s y) V (-1) 0 1 := by
    simpa using hdrift (-1) (Or.inr rfl)
  obtain ⟨g, hg, hae⟩ := h2 Θ V M₁ hΘm hVm hΘ2 hΘb hVb hd hd'
  -- the local representative
  refine ⟨fun p => g ((p.1 - τ) / r, r⁻¹ • (p.2 - x₀)), fun p hp q hq => ?_, fun t ht => ?_⟩
  · have hmem : ∀ p ∈ Icc (τ - t₀ / 4) τ ×ˢ BMO.cube x₀ (t₀ / 4),
        ((p.1 - τ) / r, r⁻¹ • (p.2 - x₀)) ∈ Icc (-1 / 2 : ℝ) 0 ×ˢ BMO.cube (0 : E) (1 / 2) := by
      rintro p ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hr0]; rw [hr] at *; linarith
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le
      · have : x₀ + r • (r⁻¹ • (p.2 - x₀)) ∈ BMO.cube (x₀ + r • (0 : E)) (r * (1 / 2)) := by
          rw [smul_inv_smul₀ hr0.ne', smul_zero, add_zero, add_sub_cancel,
            show r * (1 / 2) = t₀ / 4 by rw [hr]; ring]
          exact h3
        exact (affine_mem_cube_iff hr0 x₀ 0 _ _).1 this
    have := hg _ (hmem p hp) _ (hmem q hq)
    rwa [dist_rescale hr0] at this
  · set s := (t - τ) / r
    have hs : s ∈ Icc (-1 / 2 : ℝ) 0 := by
      refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hr0.le⟩
      rw [le_div_iff₀ hr0]; rw [hr]; linarith [ht.1]
    have hts : τ + r * s = t := by simp only [s]; field_simp; ring
    have h := hae s hs
    rw [show t₀ / 4 = r * (1 / 2) by rw [hr]; ring]
    refine ae_cube_affine' hr0 x₀ (1 / 2) (h.mono fun y hy => ?_)
    have hy' : θ t (x₀ + r • y) = g (s, y) := by rw [← hts]; exact hy
    have e : ((t - τ) / r, r⁻¹ • (x₀ + r • y - x₀)) = (s, y) := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hr0.ne']
    show θ t (x₀ + r • y) = g ((t - τ) / r, r⁻¹ • (x₀ + r • y - x₀))
    rw [e, hy']

end CaffarelliVasseur2010
