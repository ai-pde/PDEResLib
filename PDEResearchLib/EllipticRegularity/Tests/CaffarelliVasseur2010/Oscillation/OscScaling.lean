import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscPoisson
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Scaling of the extended problem

The parabolic dilation `θ_r(t, x) = θ(t/r, x/r)` (`rescale r θ`):

* `poissonExt_comp_smul` — **scale invariance of the extension**: `(θ(·/r))* = θ*(·/r)`;
* `ext_rescale` — `(θ_r)*(t, p) = θ*(t/r, p/r)`;
* `LocalEnergy.rescale` — inequality (9) for `θ` on `(a, b] × box R` gives (9) for `θ_r` on
  `(ra, rb] × box (rR)`, `r ≥ 1`, with `Φ` replaced by `r max(Φ, 0)` (the boundary term
  `∫∫ |∇η|² θ²` has one power of `r` less than the others);
* `LocalEnergy.mono` — (9) restricts to smaller cylinders and larger `Φ`;
* `volume_cylStar_dil`, `lintegral_cylStar_dil`, `lintegral_cyl_dil`, `ae_cube_of_ae_cube_dil` —
  change of variables on the cylinders `Q*_r = r Q*_1`, `Q_r = r Q_1`.
-/

open MeasureTheory Filter Topology PDEResLib
open scoped Pointwise

open PDEResLib.Laplace (isOpen_lt_snd measurable_poissonExtension_uncurry poissonExtension
  poissonExtension_comp_smul upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- The parabolic rescaling `θ_r(t, x) = θ(t/r, x/r)`. -/
def rescale (r : ℝ) (θ : ℝ → E → ℝ) : ℝ → E → ℝ := fun t x => θ (r⁻¹ * t) (r⁻¹ • x)

/-! ### Haar measure scaling -/

/-- `∫⁻ f(r x) dμ = |r|^{−d} ∫⁻ f dμ` for an additive Haar measure. -/
theorem lintegral_comp_smul_addHaar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (μ : Measure F)
    [μ.IsAddHaarMeasure] (f : F → ENNReal) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, f (r • x) ∂μ = ENNReal.ofReal (|r ^ Module.finrank ℝ F|⁻¹) * ∫⁻ x, f x ∂μ := by
  have h := lintegral_map_equiv (μ := μ) f (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv
  have he : ⇑(Homeomorph.smulOfNeZero r hr).toMeasurableEquiv = fun x : F => r • x := by
    funext x; simp
  rw [he, Measure.map_addHaar_smul μ hr, lintegral_smul_measure, abs_inv] at h
  rw [← h, smul_eq_mul]

/-- `∫⁻_{r S} f(q/r) dμ = rᵈ ∫⁻_S f dμ` (`r > 0`, `S` measurable). -/
theorem setLIntegral_smul_comp_inv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (μ : Measure F)
    [μ.IsAddHaarMeasure] (f : F → ENNReal) {r : ℝ} (hr : 0 < r) {S : Set F}
    (hS : MeasurableSet S) :
    ∫⁻ q in r • S, f (r⁻¹ • q) ∂μ = ENNReal.ofReal (r ^ Module.finrank ℝ F) * ∫⁻ q in S, f q ∂μ := by
  have hS' : MeasurableSet (r • S) := hS.const_smul₀ r
  rw [← lintegral_indicator hS', ← lintegral_indicator hS]
  have hind : (r • S).indicator (fun q => f (r⁻¹ • q)) = fun q => S.indicator f (r⁻¹ • q) := by
    funext q
    by_cases hq : q ∈ r • S
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem
        ((Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' S q).1 hq)]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem
        (fun h => hq ((Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' S q).2 h))]
  rw [hind, lintegral_comp_smul_addHaar μ _ (inv_ne_zero hr.ne'), inv_pow, abs_inv, inv_inv,
    abs_of_pos (by positivity)]

/-- A statement holding a.e. at `x/r` holds a.e. -/
theorem ae_of_ae_comp_inv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) {p : F → Prop} (h : ∀ᵐ x ∂μ, p (r⁻¹ • x)) :
    ∀ᵐ y ∂μ, p y := by
  rw [ae_iff] at h ⊢
  have he : {x | ¬p (r⁻¹ • x)} = r • {y | ¬p y} := by
    ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']; rfl
  rw [he, Measure.addHaar_smul] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (by simp [hr.ne'])
  · exact h

/-- The volume of `ℝ × (ℝᴺ × ℝ)` is an additive Haar measure of dimension `N + 2`. -/
theorem finrank_timeP : Module.finrank ℝ (ℝ × P) = N + 2 := by
  rw [Module.finrank_prod, Module.finrank_self,
    (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin,
    Module.finrank_self]
  ring

theorem finrank_timeE : Module.finrank ℝ (ℝ × E) = N + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; ring

instance instIsAddHaarTimeP : (volume : Measure (ℝ × P)).IsAddHaarMeasure := by
  show (Measure.prod volume volume).IsAddHaarMeasure; infer_instance

instance instIsAddHaarTimeE : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
  show (Measure.prod volume volume).IsAddHaarMeasure; infer_instance

/-! ### Cylinders -/

/-- `|r⁻¹ s| < ρ ↔ |s| < r ρ`. -/
theorem abs_inv_mul_lt_iff {r ρ s : ℝ} (hr : 0 < r) : |r⁻¹ * s| < ρ ↔ |s| < r * ρ := by
  rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr]

theorem inv_smul_mem_cube_iff {r ρ : ℝ} (hr : 0 < r) {x : E} :
    r⁻¹ • x ∈ BMO.cube (0 : E) ρ ↔ x ∈ BMO.cube (0 : E) (r * ρ) := by
  simp only [mem_cube_zero_iff, PiLp.smul_apply, smul_eq_mul, abs_inv_mul_lt_iff hr]

theorem smul_cylStar {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    r • cylStar (N := N) ρ = cylStar (r * ρ) := by
  ext ⟨t, p⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [cylStar, box, upperHalfSpace, Set.mem_prod, Set.mem_inter_iff, Set.mem_setOf_eq,
    Prod.smul_mk, smul_eq_mul, Set.mem_Ioc, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
    inv_smul_mem_cube_iff hr, abs_inv_mul_lt_iff hr, lt_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr,
    mul_neg, mul_zero]

theorem smul_cyl {r : ℝ} (hr : 0 < r) (ρ : ℝ) : r • cyl (N := N) ρ = cyl (r * ρ) := by
  ext ⟨t, x⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [cyl, Set.mem_prod, Prod.smul_mk, smul_eq_mul, Set.mem_Ioc, inv_smul_mem_cube_iff hr,
    lt_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr, mul_neg, mul_zero]

theorem inv_smul_mem_cylStar {r ρ : ℝ} (hr : 0 < r) {q : ℝ × P} (hq : q ∈ cylStar (N := N) (r * ρ)) :
    r⁻¹ • q ∈ cylStar (N := N) ρ := by
  rw [← smul_cylStar hr] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  rwa [inv_smul_smul₀ hr.ne']

theorem cylStar_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : cylStar (N := N) ρ ⊆ cylStar ρ' := by
  rintro ⟨t, p⟩ ⟨⟨ht1, ht2⟩, ⟨hx, hz⟩, hp⟩
  exact ⟨⟨by linarith, ht2⟩, ⟨BMO.cube_mono 0 h hx, by linarith⟩, hp⟩

theorem isOpen_box (ρ : ℝ) : IsOpen (box (N := N) ρ) := by
  have hc1 : Continuous fun p : P => (WithLp.ofLp p).1 := by fun_prop
  have hc2 : Continuous fun p : P => |(WithLp.ofLp p).2| := by fun_prop
  exact ((BMO.isOpen_cube 0 ρ).preimage hc1).inter (isOpen_lt hc2 continuous_const)

theorem measurableSet_cylStar (ρ : ℝ) : MeasurableSet (cylStar (N := N) ρ) :=
  measurableSet_Ioc.prod ((isOpen_box ρ).measurableSet.inter (isOpen_lt_snd 0).measurableSet)

theorem measurableSet_cyl (ρ : ℝ) : MeasurableSet (cyl (N := N) ρ) :=
  measurableSet_Ioc.prod (BMO.measurableSet_cube 0 ρ)

/-- `|Q*_{rρ} ∩ {F(q/r)}| = r^{N+2} |Q*_ρ ∩ {F}|`. -/
theorem volume_cylStar_comp_smul {r : ℝ} (hr : 0 < r) (ρ : ℝ) (F : ℝ × P → Prop) :
    volume {q | q ∈ cylStar (N := N) (r * ρ) ∧ F (r⁻¹ • q)} =
      ENNReal.ofReal (r ^ (N + 2)) * volume {q | q ∈ cylStar (N := N) ρ ∧ F q} := by
  have he : {q | q ∈ cylStar (N := N) (r * ρ) ∧ F (r⁻¹ • q)} = r • {q | q ∈ cylStar (N := N) ρ ∧ F q} := by
    ext q
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', ← smul_cylStar hr]
    simp only [Set.mem_setOf_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  rw [he, Measure.addHaar_smul, finrank_timeP, abs_of_pos (by positivity)]

/-- `∫⁻_{Q*_{rρ}} f(q/r) = r^{N+2} ∫⁻_{Q*_ρ} f`. -/
theorem lintegral_cylStar_comp_smul {r : ℝ} (hr : 0 < r) (ρ : ℝ) (f : ℝ × P → ENNReal) :
    ∫⁻ q in cylStar (N := N) (r * ρ), f (r⁻¹ • q) =
      ENNReal.ofReal (r ^ (N + 2)) * ∫⁻ q in cylStar (N := N) ρ, f q := by
  rw [← smul_cylStar hr, setLIntegral_smul_comp_inv_smul volume f hr (measurableSet_cylStar ρ),
    finrank_timeP]

/-- `∫⁻_{Q_{rρ}} f(q/r) = r^{N+1} ∫⁻_{Q_ρ} f`. -/
theorem lintegral_cyl_comp_smul {r : ℝ} (hr : 0 < r) (ρ : ℝ) (f : ℝ × E → ENNReal) :
    ∫⁻ q in cyl (N := N) (r * ρ), f (r⁻¹ • q) =
      ENNReal.ofReal (r ^ (N + 1)) * ∫⁻ q in cyl (N := N) ρ, f q := by
  rw [← smul_cyl hr, setLIntegral_smul_comp_inv_smul volume f hr (measurableSet_cyl ρ),
    finrank_timeE]

/-- An a.e. statement on `B_{rρ}` about `g(x/r)` is an a.e. statement on `B_ρ` about `g`. -/
theorem ae_cube_of_ae_cube_comp_smul {r : ℝ} (hr : 0 < r) (ρ : ℝ) {g : E → Prop}
    (h : ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) (r * ρ))), g (r⁻¹ • x)) :
    ∀ᵐ y ∂(volume.restrict (BMO.cube (0 : E) ρ)), g y := by
  rw [ae_restrict_iff' (BMO.measurableSet_cube 0 ρ)]
  rw [ae_restrict_iff' (BMO.measurableSet_cube 0 _)] at h
  refine ae_of_ae_comp_inv_smul volume hr (p := fun y => y ∈ BMO.cube (0 : E) ρ → g y) ?_
  exact h.mono fun x hx hxc => hx ((inv_smul_mem_cube_iff hr).1 hxc)

theorem volume_cylStar_lt_top (ρ : ℝ) : volume (cylStar (N := N) ρ) < ⊤ := by
  refine Bornology.IsBounded.measure_lt_top (Metric.isBounded_Ioc _ _ |>.prod ?_)
  refine (isBounded_openBox (N := N) ρ ρ).subset fun p hp => ⟨hp.1.1, hp.2, ?_⟩
  exact (le_abs_self _).trans_lt hp.1.2

/-! ### The rescaled solution -/

theorem measurable_rescale {r : ℝ} {θ : ℝ → E → ℝ} (hθ : Measurable (Function.uncurry θ)) :
    Measurable (Function.uncurry (rescale r θ)) :=
  hθ.comp (measurable_const_smul (r⁻¹))

theorem memLp_rescale {r : ℝ} (hr : r ≠ 0) {θ : ℝ → E → ℝ} (hθ : ∀ t, MemLp (θ t) 2) (t : ℝ) :
    MemLp (rescale r θ t) 2 := by
  have hm : Measure.map (fun x : E => r⁻¹ • x) volume =
      ENNReal.ofReal (|((r⁻¹) ^ Module.finrank ℝ E)⁻¹|) • volume :=
    Measure.map_addHaar_smul volume (inv_ne_zero hr)
  have h : MemLp (θ (r⁻¹ * t)) 2 (Measure.map (fun x : E => r⁻¹ • x) volume) := by
    rw [hm]; exact (hθ _).smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map (measurable_const_smul _).aemeasurable

/-- **Scale invariance of the harmonic extension**: `(θ(·/r))*(p) = θ*(p/r)`. -/
theorem poissonExt_comp_smul {r : ℝ} (hr : 0 < r) {θ : E → ℝ} (p : P) :
    poissonExtension (fun x => θ (r⁻¹ • x)) p = poissonExtension θ (r⁻¹ • p) :=
  poissonExtension_comp_smul θ (inv_pos.2 hr) (WithLp.ofLp p).1 (WithLp.ofLp p).2

theorem ext_rescale {r : ℝ} (hr : 0 < r) (θ : ℝ → E → ℝ) (q : ℝ × P) :
    ext (rescale r θ) q = ext θ (r⁻¹ • q) :=
  poissonExt_comp_smul hr q.2

theorem uncurry_rescale (r : ℝ) (θ : ℝ → E → ℝ) (q : ℝ × E) :
    Function.uncurry (rescale r θ) q = Function.uncurry θ (r⁻¹ • q) := rfl

/-- The extension `(t, p) ↦ θ*(t, p)` is jointly measurable. -/
theorem measurable_ext {θ : ℝ → E → ℝ} (hθ : Measurable (Function.uncurry θ)) :
    Measurable (ext θ) :=
  measurable_poissonExtension_uncurry hθ

/-! ### Change of variables in the integrals of (9) -/

theorem lintegral_E_comp_inv_smul {r : ℝ} (hr : 0 < r) (f : E → ENNReal) :
    ∫⁻ x, f (r⁻¹ • x) = ENNReal.ofReal (r ^ N) * ∫⁻ x, f x := by
  rw [lintegral_comp_smul_addHaar volume f (inv_ne_zero hr.ne'), finrank_euclideanSpace_fin,
    inv_pow, abs_inv, inv_inv, abs_of_pos (by positivity)]

theorem lintegral_H_comp_inv_smul {r : ℝ} (hr : 0 < r) (f : P → ENNReal) :
    ∫⁻ p in upperHalfSpace E, f (r⁻¹ • p) =
      ENNReal.ofReal (r ^ (N + 1)) * ∫⁻ p in upperHalfSpace E, f p := by
  have hH : r • upperHalfSpace E = upperHalfSpace E := by
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp only [upperHalfSpace, Set.mem_setOf_eq, WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul]
    exact ⟨fun h => by nlinarith [inv_pos.2 hr], fun h => by positivity⟩
  have hfin : Module.finrank ℝ P = N + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self]
  conv_lhs => rw [← hH]
  rw [setLIntegral_smul_comp_inv_smul volume f hr (S := upperHalfSpace E)
    (isOpen_lt_snd 0).measurableSet, hfin]

theorem lintegral_Ioc_comp_inv_mul {r : ℝ} (hr : 0 < r) (f : ℝ → ENNReal) (t₁ t₂ : ℝ) :
    ∫⁻ t in Set.Ioc t₁ t₂, f (r⁻¹ * t) =
      ENNReal.ofReal r * ∫⁻ t in Set.Ioc (r⁻¹ * t₁) (r⁻¹ * t₂), f t := by
  have hI : r • Set.Ioc (r⁻¹ * t₁) (r⁻¹ * t₂) = Set.Ioc t₁ t₂ := by
    ext t
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp only [Set.mem_Ioc, smul_eq_mul]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith [mul_inv_cancel₀ hr.ne', inv_pos.2 hr],
        by nlinarith [mul_inv_cancel₀ hr.ne', inv_pos.2 hr]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith [inv_pos.2 hr], by nlinarith [inv_pos.2 hr]⟩
  have h := setLIntegral_smul_comp_inv_smul (volume : Measure ℝ) f hr
    (measurableSet_Ioc (a := r⁻¹ * t₁) (b := r⁻¹ * t₂))
  rw [hI, Module.finrank_self, pow_one] at h
  simpa only [smul_eq_mul] using h

/-- `|∇(η(c·) (Θ(c·) − k)₊)|²(p) = c² |∇(η (Θ − k)₊)|²(c p)`. -/
theorem truncGradSq_comp_smul (c : ℝ) (η Θ : P → ℝ) (k : ℝ) (p : P) :
    truncGradSq (fun p => η (c • p)) (fun p => Θ (c • p)) k p =
      c ^ 2 * truncGradSq η Θ k (c • p) := by
  simp only [truncGradSq]
  rw [show (fun p => η (c • p)) = (η <| c • ·) from rfl,
    show (fun p => Θ (c • p)) = (Θ <| c • ·) from rfl, fderiv_comp_smul, fderiv_comp_smul,
    smul_comm _ c, smul_comm _ c, ← smul_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- `|∇(η(c·))|² (Θ(c·) − k)₊²(p) = c² |∇η|² (Θ − k)₊²(c p)`. -/
theorem cutoffGradSq_comp_smul (c : ℝ) (η Θ : P → ℝ) (k : ℝ) (p : P) :
    cutoffGradSq (fun p => η (c • p)) (fun p => Θ (c • p)) k p =
      c ^ 2 * cutoffGradSq η Θ k (c • p) := by
  simp only [cutoffGradSq]
  rw [show (fun p => η (c • p)) = (η <| c • ·) from rfl, fderiv_comp_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

/-! ### Inequality (9) under restriction and rescaling -/

/-- (9) on `(a, b] × box R` implies (9) on a smaller cylinder, with a larger constant. -/
theorem LocalEnergy.mono {Φ Φ' a b a' b' R R' : ℝ} {θ : ℝ → E → ℝ} (h : LocalEnergy Φ θ a b R)
    (hΦ : Φ ≤ Φ') (ha : a ≤ a') (hb : b' ≤ b) (hR : R' ≤ R) : LocalEnergy Φ' θ a' b' R' := by
  intro k η hη
  have hbox : box (N := N) R' ⊆ box R := fun p hp =>
    ⟨BMO.cube_mono 0 hR hp.1, hp.2.trans_le hR⟩
  have h1 := h k η ⟨hη.1, hη.2.1, hη.2.2.trans hbox⟩
  refine (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo ha hb) h1).mono
    fun t₁ ht t₂ h12 h2 => (ht t₂ h12 (h2.trans hb)).trans ?_
  gcongr

/-- **Rescaling (9)**: for `r ≥ 1`, (9) for `θ` on `(a, b] × box R` gives (9) for `θ_r` on
`(ra, rb] × box (rR)` with the constant `r max(Φ, 0)`. -/
theorem LocalEnergy.rescale {Φ a b R r : ℝ} (hr : 1 ≤ r) {θ : ℝ → E → ℝ}
    (h : LocalEnergy Φ θ a b R) :
    LocalEnergy (r * max Φ 0) (rescale r θ) (r * a) (r * b) (r * R) := by
  have hr0 : 0 < r := by linarith
  have hri : 0 < r⁻¹ := inv_pos.2 hr0
  intro k η' hη'
  obtain ⟨η, rfl⟩ : ∃ η : P → ℝ, η' = fun p => η (r⁻¹ • p) :=
    ⟨fun p => η' (r • p), funext fun p => by simp only [smul_inv_smul₀ hr0.ne']⟩
  -- the unscaled cutoff
  have hη : IsBoxCutoff R η := by
    have he : η = fun p => (fun p => η (r⁻¹ • p)) (r • p) := funext fun p => by
      simp only [inv_smul_smul₀ hr0.ne']
    refine ⟨?_, ?_, ?_⟩
    · rw [he]; exact hη'.1.comp (contDiff_id.const_smul r)
    · rw [he]; exact hη'.2.1.comp_smul hr0.ne'
    · intro p hp
      rw [he] at hp
      have hp' := hη'.2.2 (tsupport_comp_subset_preimage _ (continuous_const_smul r) hp)
      obtain ⟨hx, hz⟩ := hp'
      simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hz
      refine ⟨?_, ?_⟩
      · have := (inv_smul_mem_cube_iff hr0).2 hx
        rwa [inv_smul_smul₀ hr0.ne'] at this
      · rw [abs_mul, abs_of_pos hr0] at hz
        exact lt_of_mul_lt_mul_left hz hr0.le
  have hE := h k η hη
  rw [ae_restrict_iff' measurableSet_Ioo] at hE ⊢
  have hE' := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hr0.ne')).ae hE
  refine hE'.mono fun t₁' ht ht₁' t₂' h12 h2 => ?_
  simp only [smul_eq_mul] at ht
  have ht₁ : r⁻¹ * t₁' ∈ Set.Ioo a b := by
    obtain ⟨h1, h2⟩ := ht₁'
    exact ⟨by rw [lt_inv_mul_iff₀ hr0]; exact h1, by rw [inv_mul_lt_iff₀ hr0]; exact h2⟩
  have key := ht ht₁ (r⁻¹ * t₂') (mul_lt_mul_of_pos_left h12 hri)
    (by rw [inv_mul_le_iff₀ hr0]; exact h2)
  -- change of variables in the four integrals
  have hP : ∀ t, poissonExtension (CaffarelliVasseur2010.rescale r θ t)
      = fun p => poissonExtension (θ (r⁻¹ * t)) (r⁻¹ • p) :=
    fun t => funext fun p => poissonExt_comp_smul hr0 p
  have hpt : ∀ x : E, r⁻¹ • pt x 0 = pt (r⁻¹ • x) 0 := fun x => by
    rw [pt, pt, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  have eB : ∀ s, ∫⁻ x, ENNReal.ofReal ((fun p => η (r⁻¹ • p)) (pt x 0) ^ 2 *
      max (CaffarelliVasseur2010.rescale r θ s x - k) 0 ^ 2) = ENNReal.ofReal (r ^ N) *
      ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ (r⁻¹ * s) x - k) 0 ^ 2) := by
    intro s
    simp only [CaffarelliVasseur2010.rescale, hpt]
    exact lintegral_E_comp_inv_smul hr0
      (fun y => ENNReal.ofReal (η (pt y 0) ^ 2 * max (θ (r⁻¹ * s) y - k) 0 ^ 2))
  have eG : ∫⁻ t in Set.Ioc t₁' t₂', ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (truncGradSq (fun p => η (r⁻¹ • p)) (poissonExtension
          (CaffarelliVasseur2010.rescale r θ t)) k p) =
      ENNReal.ofReal (r ^ N) * ∫⁻ t in Set.Ioc (r⁻¹ * t₁') (r⁻¹ * t₂'),
        ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (poissonExtension (θ t)) k p) := by
    have inner : ∀ t, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq (fun p => η (r⁻¹ • p)) (poissonExtension
            (CaffarelliVasseur2010.rescale r θ t)) k p) =
        ENNReal.ofReal ((r⁻¹) ^ 2 * r ^ (N + 1)) * ∫⁻ p in upperHalfSpace E,
          ENNReal.ofReal (truncGradSq η (poissonExtension (θ (r⁻¹ * t))) k p) := by
      intro t
      rw [hP t]
      simp_rw [truncGradSq_comp_smul, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_H_comp_inv_smul hr0
        (fun p => ENNReal.ofReal (truncGradSq η (poissonExtension (θ (r⁻¹ * t))) k p)), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [inner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_comp_inv_mul hr0
      (fun s => ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq η (poissonExtension (θ s)) k p)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp; ring
  have eC2 : ∫⁻ t in Set.Ioc t₁' t₂', ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (cutoffGradSq (fun p => η (r⁻¹ • p)) (poissonExtension
          (CaffarelliVasseur2010.rescale r θ t)) k p) =
      ENNReal.ofReal (r ^ N) * ∫⁻ t in Set.Ioc (r⁻¹ * t₁') (r⁻¹ * t₂'),
        ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ t)) k p) := by
    have inner : ∀ t, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (fun p => η (r⁻¹ • p)) (poissonExtension
            (CaffarelliVasseur2010.rescale r θ t)) k p) =
        ENNReal.ofReal ((r⁻¹) ^ 2 * r ^ (N + 1)) * ∫⁻ p in upperHalfSpace E,
          ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ (r⁻¹ * t))) k p) := by
      intro t
      rw [hP t]
      simp_rw [cutoffGradSq_comp_smul, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_H_comp_inv_smul hr0
        (fun p => ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ (r⁻¹ * t))) k p)),
            ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [inner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_comp_inv_mul hr0
      (fun s => ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ s)) k p)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp; ring
  have eC1 : ∫⁻ t in Set.Ioc t₁' t₂', ∫⁻ x,
      ENNReal.ofReal (‖fderiv ℝ (fun p => η (r⁻¹ • p)) (pt x 0)‖ ^ 2 *
        max (CaffarelliVasseur2010.rescale r θ t x - k) 0 ^ 2) =
      ENNReal.ofReal ((r⁻¹) ^ 2 * r ^ N * r) * ∫⁻ t in Set.Ioc (r⁻¹ * t₁') (r⁻¹ * t₂'),
        ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ t x - k) 0 ^ 2) := by
    have inner : ∀ t, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (fun p => η (r⁻¹ • p)) (pt x 0)‖ ^ 2 *
        max (CaffarelliVasseur2010.rescale r θ t x - k) 0 ^ 2) = ENNReal.ofReal ((r⁻¹) ^ 2 * r ^ N) *
        ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ (r⁻¹ * t) x - k) 0 ^ 2) := by
      intro t
      have hd : ∀ x : E, ‖fderiv ℝ (fun p => η (r⁻¹ • p)) (pt x 0)‖ ^ 2 =
          (r⁻¹) ^ 2 * ‖fderiv ℝ η (pt (r⁻¹ • x) 0)‖ ^ 2 := fun x => by
        rw [show (fun p => η (r⁻¹ • p)) = (η <| r⁻¹ • ·) from rfl, fderiv_comp_smul, norm_smul,
          mul_pow, Real.norm_eq_abs, sq_abs, hpt]
      simp_rw [hd, mul_assoc, ENNReal.ofReal_mul (sq_nonneg r⁻¹)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [CaffarelliVasseur2010.rescale]
      rw [lintegral_E_comp_inv_smul hr0
        (fun y => ENNReal.ofReal (‖fderiv ℝ η (pt y 0)‖ ^ 2 * max (θ (r⁻¹ * t) y - k) 0 ^ 2)),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [inner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_comp_inv_mul hr0
      (fun s => ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ s x - k) 0 ^ 2)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [eG, eB, eB, eC1, eC2]
  -- the arithmetic
  have hAX : ENNReal.ofReal (r ^ N) =
      ENNReal.ofReal r * ENNReal.ofReal ((r⁻¹) ^ 2 * r ^ N * r) := by
    rw [← ENNReal.ofReal_mul hr0.le]; congr 1; field_simp
  set A := ENNReal.ofReal (r ^ N)
  set X := ENNReal.ofReal ((r⁻¹) ^ 2 * r ^ N * r)
  have hΦr : ENNReal.ofReal (r * max Φ 0) = ENNReal.ofReal r * ENNReal.ofReal Φ := by
    rw [ENNReal.ofReal_mul hr0.le]
    congr 1
    rcases le_total Φ 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  have h1r : 1 ≤ ENNReal.ofReal r := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  set G := ∫⁻ t in Set.Ioc (r⁻¹ * t₁') (r⁻¹ * t₂'),
    ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (poissonExtension (θ t)) k p)
  set C1 := ∫⁻ t in Set.Ioc (r⁻¹ * t₁') (r⁻¹ * t₂'),
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ t x - k) 0 ^ 2)
  set C2 := ∫⁻ t in Set.Ioc (r⁻¹ * t₁') (r⁻¹ * t₂'),
    ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ t)) k p)
  set B₁ := ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ (r⁻¹ * t₁') x - k) 0 ^ 2)
  set B₂ := ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ (r⁻¹ * t₂') x - k) 0 ^ 2)
  calc A * G + A * B₂ = A * (G + B₂) := by ring
    _ ≤ A * (B₁ + ENNReal.ofReal Φ * (C1 + C2)) := by gcongr
    _ = A * B₁ + ENNReal.ofReal Φ * (ENNReal.ofReal r * (X * C1) + A * C2) := by
        rw [hAX]; ring
    _ ≤ A * B₁ + ENNReal.ofReal Φ * (ENNReal.ofReal r * (X * C1) + ENNReal.ofReal r * (A * C2)) := by
        have h3 : A * C2 ≤ ENNReal.ofReal r * (A * C2) := le_mul_of_one_le_left zero_le h1r
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) zero_le)
    _ = A * B₁ + ENNReal.ofReal (r * max Φ 0) * (X * C1 + A * C2) := by
        rw [hΦr]; ring

end CaffarelliVasseur2010
