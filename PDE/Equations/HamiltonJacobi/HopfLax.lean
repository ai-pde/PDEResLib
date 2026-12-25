import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex duality and the Hopf–Lax formula (Evans, Chapter 3.3)

This file collects the convex-analysis toolkit behind the Hopf–Lax formula for the
Hamilton–Jacobi equation `u_t + H(Du) = 0`, `u(·,0) = g`, on a finite-dimensional real inner
product space `E` (in applications `E = EuclideanSpace ℝ (Fin n)`).

* `Superlinear L` : `L v / ‖v‖ → +∞` as `‖v‖ → ∞`, phrased as: for every `C` there is `R` with
  `C ‖v‖ ≤ L v` whenever `‖v‖ ≥ R` (Evans (3.3.1)).
* `legendre L p = sup_v (p·v − L v)` : the Legendre transform (convex conjugate) `L*`.
  For continuous superlinear `L` the supremum is finite and attained
  (`legendre_isGreatest`), the Fenchel–Young inequality `p·v ≤ L v + L* p` holds
  (`inner_le_add_legendre`), and `L*` is convex (`legendre_convexOn`).
* `subdifferential H p = {v | ∀ r, H p + v·(r − p) ≤ H r}` : the subdifferential `∂H(p)`.
  `v ∈ ∂H(p)` iff `p` attains the supremum defining `H*(v)` (`mem_subdifferential_iff_isGreatest`),
  iff `p·v = H p + H* v` when `H*(v)` is finite (`mem_subdifferential_iff_inner_eq`).
  Subgradients of finite convex functions exist (`ConvexOn.exists_mem_subdifferential`, via the
  geometric Hahn–Banach theorem applied to the strict epigraph), which gives the biconjugation
  formula `H** = H` for convex superlinear `H` (`legendre_legendre`) and the duality
  `v ∈ ∂H(p) ↔ p ∈ ∂H*(v)` (`mem_subdifferential_legendre_iff`).
* For differentiable `H`, the gradient is the unique subgradient
  (`ConvexOn.gradient_mem_subdifferential`, `eq_gradient_of_mem_subdifferential`).
* `hopfLax L g x t = inf_y { t L((x − y)/t) + g y }` : the Hopf–Lax functional.  For convex
  superlinear `L` and Lipschitz `g` the infimum is attained (`hopfLax_isLeast`); a minimiser `y`
  satisfies `Dg(y) ∈ ∂L((x − y)/t)`, equivalently `(x − y)/t ∈ ∂H(Dg(y))`
  (`hopfLax_minimizer_mem_subdifferential`, `hopfLax_minimizer_mem_subdifferential_legendre`);
  and the `L∞`-contraction `|u¹(x,t) − u²(x,t)| ≤ sup |g¹ − g²|` holds
  (`abs_hopfLax_sub_le`).
* Bridges to the textbook spellings: `legendre_eq_sSup_inner_left` (`H*(v) = sup_p {p·v − H p}`
  with the inner product in Evans' order) and `eq_hopfLax_of_isLeast` (a value at which the
  Hopf–Lax infimum is attained, i.e. "`u(x,t) = min_y {…}`", equals `hopfLax L g x t`).
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace HamiltonJacobi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Superlinear growth -/

/-- `L` is superlinear: `L v / ‖v‖ → +∞` as `‖v‖ → ∞`, i.e. for every slope `C` there is a
radius `R` such that `C ‖v‖ ≤ L v` whenever `‖v‖ ≥ R`. -/
def Superlinear (L : E → ℝ) : Prop := ∀ C : ℝ, ∃ R : ℝ, ∀ v : E, R ≤ ‖v‖ → C * ‖v‖ ≤ L v

omit [InnerProductSpace ℝ E] in
theorem Superlinear.add {L₁ L₂ : E → ℝ} (h₁ : Superlinear L₁) (h₂ : Superlinear L₂) :
    Superlinear (fun v => L₁ v + L₂ v) := by
  intro C
  obtain ⟨R₁, hR₁⟩ := h₁ C
  obtain ⟨R₂, hR₂⟩ := h₂ 0
  refine ⟨max R₁ R₂, fun v hv => ?_⟩
  have := hR₁ v (le_trans (le_max_left _ _) hv)
  have := hR₂ v (le_trans (le_max_right _ _) hv)
  simp only at *; linarith

/-- A convex function which is finite on the whole space is continuous. -/
theorem _root_.ConvexOn.continuous_of_univ [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : ConvexOn ℝ univ H) : Continuous H := by
  have := hH.continuousOn_interior
  rw [interior_univ] at this
  exact continuousOn_univ.mp this

/-- A continuous superlinear function attains its minimum over `E`. -/
theorem Superlinear.exists_forall_le [FiniteDimensional ℝ E] {F : E → ℝ} (hF : Continuous F)
    (hs : Superlinear F) : ∃ v₀ : E, ∀ v, F v₀ ≤ F v := by
  obtain ⟨R, hR⟩ := hs 1
  set ρ : ℝ := max (max R (F 0)) 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hRρ : R ≤ ρ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hF0ρ : F 0 ≤ ρ := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨v₀, hv₀mem, hv₀⟩ := (isCompact_closedBall (0 : E) ρ).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hρ0⟩ hF.continuousOn
  refine ⟨v₀, fun v => ?_⟩
  by_cases hv : v ∈ Metric.closedBall (0 : E) ρ
  · exact hv₀ hv
  · have hv' : ρ < ‖v‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hv; exact lt_of_not_ge hv
    have h1 := hR v (le_trans hRρ hv'.le)
    have h2 : F v₀ ≤ F 0 := hv₀ (Metric.mem_closedBall_self hρ0)
    linarith

/-! ### The Legendre transform -/

/-- The Legendre transform (convex conjugate) `L*(p) = sup_v (p·v − L v)`. -/
noncomputable def legendre (L : E → ℝ) (p : E) : ℝ := sSup (range fun v => ⟪p, v⟫ - L v)

/-- For continuous superlinear `L` the function `v ↦ p·v − L v` attains its supremum. -/
theorem Superlinear.exists_isGreatest [FiniteDimensional ℝ E] {L : E → ℝ} (hL : Continuous L)
    (hs : Superlinear L) (p : E) :
    ∃ v₀ : E, IsGreatest (range fun v => ⟪p, v⟫ - L v) (⟪p, v₀⟫ - L v₀) := by
  have hcont : Continuous fun v => L v - ⟪p, v⟫ :=
    hL.sub (continuous_const.inner continuous_id)
  have hsup : Superlinear fun v => L v - ⟪p, v⟫ := by
    intro C
    obtain ⟨R, hR⟩ := hs (C + ‖p‖)
    refine ⟨R, fun v hv => ?_⟩
    have h1 := hR v hv
    have h2 : ⟪p, v⟫ ≤ ‖p‖ * ‖v‖ := real_inner_le_norm p v
    simp only; nlinarith
  obtain ⟨v₀, hv₀⟩ := hsup.exists_forall_le hcont
  refine ⟨v₀, ⟨v₀, rfl⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  have := hv₀ v
  linarith

theorem Superlinear.bddAbove_range [FiniteDimensional ℝ E] {L : E → ℝ} (hL : Continuous L)
    (hs : Superlinear L) (p : E) : BddAbove (range fun v => ⟪p, v⟫ - L v) :=
  let ⟨_, h⟩ := hs.exists_isGreatest hL p
  h.bddAbove

/-- For continuous superlinear `L`, `L*(p)` is the (attained) maximum of `v ↦ p·v − L v`. -/
theorem legendre_isGreatest [FiniteDimensional ℝ E] {L : E → ℝ} (hL : Continuous L)
    (hs : Superlinear L) (p : E) :
    IsGreatest (range fun v => ⟪p, v⟫ - L v) (legendre L p) := by
  obtain ⟨v₀, hv₀⟩ := hs.exists_isGreatest hL p
  have : legendre L p = ⟪p, v₀⟫ - L v₀ := hv₀.csSup_eq
  rw [this]; exact hv₀

/-- **Fenchel–Young inequality** (finite-supremum form): `p·v − L v ≤ L*(p)`. -/
theorem sub_le_legendre {L : E → ℝ} {p : E} (hb : BddAbove (range fun v => ⟪p, v⟫ - L v))
    (v : E) : ⟪p, v⟫ - L v ≤ legendre L p :=
  le_csSup hb ⟨v, rfl⟩

/-- **Fenchel–Young inequality**: `p·v ≤ L v + L*(p)` for continuous superlinear `L`. -/
theorem inner_le_add_legendre [FiniteDimensional ℝ E] {L : E → ℝ} (hL : Continuous L)
    (hs : Superlinear L) (p v : E) : ⟪p, v⟫ ≤ L v + legendre L p := by
  have := sub_le_legendre (hs.bddAbove_range hL p) v
  linarith

/-- The Legendre transform is convex (as a pointwise supremum of affine functions). -/
theorem legendre_convexOn {L : E → ℝ} (hb : ∀ p, BddAbove (range fun v => ⟪p, v⟫ - L v)) :
    ConvexOn ℝ univ (legendre L) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb' hab => ?_⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨v, rfl⟩
  have h1 := sub_le_legendre (hb p) v
  have h2 := sub_le_legendre (hb q) v
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  calc a * ⟪p, v⟫ + b * ⟪q, v⟫ - L v
      = a * (⟪p, v⟫ - L v) + b * (⟪q, v⟫ - L v) := by
        linear_combination (L v) * hab
    _ ≤ a * legendre L p + b * legendre L q := by
        gcongr

/-! ### Subdifferentials -/

/-- The subdifferential `∂H(p) = {v | H r ≥ H p + v·(r − p) for all r}`. -/
def subdifferential (H : E → ℝ) (p : E) : Set E := {v | ∀ r, H p + ⟪v, r - p⟫ ≤ H r}

theorem mem_subdifferential_iff {H : E → ℝ} {p v : E} :
    v ∈ subdifferential H p ↔ ∀ r, H p + ⟪v, r - p⟫ ≤ H r := Iff.rfl

/-- `v ∈ ∂H(p)` iff `p` attains the supremum defining `H*(v) = sup_r (v·r − H r)`. -/
theorem mem_subdifferential_iff_isGreatest {H : E → ℝ} {p v : E} :
    v ∈ subdifferential H p ↔ IsGreatest (range fun r => ⟪v, r⟫ - H r) (⟪v, p⟫ - H p) := by
  constructor
  · intro h
    refine ⟨⟨p, rfl⟩, ?_⟩
    rintro _ ⟨r, rfl⟩
    have := h r
    rw [inner_sub_right] at this
    linarith
  · rintro ⟨_, h⟩ r
    have := h ⟨r, rfl⟩
    rw [inner_sub_right]
    linarith

/-- `v ∈ ∂H(p)` iff `p·v = H p + H*(v)`, provided `H*(v) < ∞`. -/
theorem mem_subdifferential_iff_inner_eq {H : E → ℝ} {p v : E}
    (hb : BddAbove (range fun r => ⟪v, r⟫ - H r)) :
    v ∈ subdifferential H p ↔ ⟪p, v⟫ = H p + legendre H v := by
  rw [mem_subdifferential_iff_isGreatest, real_inner_comm v p]
  constructor
  · intro h
    have := h.csSup_eq
    unfold legendre; linarith
  · intro h
    refine ⟨⟨p, rfl⟩, ?_⟩
    rintro _ ⟨r, rfl⟩
    have := sub_le_legendre hb r
    linarith

/-- If `q ∈ ∂L(v)` then `L*(q) = q·v − L v`. -/
theorem legendre_eq_of_mem_subdifferential {L : E → ℝ} {v q : E} (h : q ∈ subdifferential L v) :
    legendre L q = ⟪q, v⟫ - L v :=
  (mem_subdifferential_iff_isGreatest.mp h).csSup_eq

/-- Easy half of the subdifferential duality: `q ∈ ∂L(v)` implies `v ∈ ∂L*(q)`, provided `L*` is
finite everywhere. -/
theorem mem_subdifferential_legendre_of_mem_subdifferential {L : E → ℝ}
    (hb : ∀ p, BddAbove (range fun v => ⟪p, v⟫ - L v)) {v q : E}
    (h : q ∈ subdifferential L v) : v ∈ subdifferential (legendre L) q := by
  intro r
  rw [legendre_eq_of_mem_subdifferential h]
  have := sub_le_legendre (hb r) v
  rw [real_inner_comm v r] at this
  rw [inner_sub_right, real_inner_comm v q]
  linarith


/-! ### Existence of subgradients and biconjugation -/

/-- **Existence of subgradients.** A finite convex function on a finite-dimensional space has a
nonempty subdifferential at every point (geometric Hahn–Banach applied to the strict epigraph). -/
theorem _root_.ConvexOn.exists_mem_subdifferential [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : ConvexOn ℝ univ H) (p : E) : ∃ v, v ∈ subdifferential H p := by
  have hcont : Continuous H := hH.continuous_of_univ
  set S : Set (E × ℝ) := {q | H q.1 < q.2} with hS
  have hSconv : Convex ℝ S := by
    rw [convex_iff_forall_pos]
    rintro ⟨r₁, t₁⟩ h₁ ⟨r₂, t₂⟩ h₂ a b ha hb hab
    simp only [hS, mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have := hH.2 (mem_univ r₁) (mem_univ r₂) ha.le hb.le hab
    simp only [smul_eq_mul] at this
    calc H (a • r₁ + b • r₂) ≤ a * H r₁ + b * H r₂ := this
      _ < a * t₁ + b * t₂ := by nlinarith
  have hSopen : IsOpen S := by
    have : S = (fun q : E × ℝ => q.2 - H q.1) ⁻¹' Ioi 0 := by
      ext q; simp [hS, sub_pos]
    rw [this]
    exact isOpen_Ioi.preimage (continuous_snd.sub (hcont.comp continuous_fst))
  have hpS : ((p, H p) : E × ℝ) ∉ S := by simp [hS]
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSconv hSopen hpS
  set b : ℝ := f (0, 1) with hb
  set a : E := (InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
    with ha
  have hfa : ∀ (r : E) (t : ℝ), f (r, t) = ⟪a, r⟫ + t * b := by
    intro r t
    have : ((r, t) : E × ℝ) = ContinuousLinearMap.inl ℝ E ℝ r + t • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul, ha, InnerProductSpace.toDual_symm_apply]
    rfl
  have hb_neg : b < 0 := by
    have := hf (p, H p + 1) (by simp [hS])
    rw [hfa, hfa] at this
    linarith
  have hnb : 0 < -b := by linarith
  refine ⟨(-b)⁻¹ • a, fun r => ?_⟩
  have key : ⟪a, r - p⟫ ≤ (-b) * (H r - H p) := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := hf (r, H r + ε / (-b)) (by simp [hS]; positivity)
    rw [hfa, hfa] at this
    have hε' : ε / (-b) * b = -ε := by field_simp; rw [div_self hb_neg.ne]
    rw [inner_sub_right]
    nlinarith
  rw [inner_smul_left, RCLike.conj_to_real]
  have : (-b)⁻¹ * ⟪a, r - p⟫ ≤ H r - H p := by
    rw [inv_mul_le_iff₀ hnb]; exact key
  linarith

/-- **Biconjugation** `H** = H` for a convex superlinear function `H`. -/
theorem legendre_legendre [FiniteDimensional ℝ E] {H : E → ℝ} (hH : ConvexOn ℝ univ H)
    (hs : Superlinear H) : legendre (legendre H) = H := by
  funext p
  have hcont := hH.continuous_of_univ
  have hb : ∀ v, BddAbove (range fun r => ⟪v, r⟫ - H r) := hs.bddAbove_range hcont
  have hup : ∀ w, ⟪p, w⟫ - legendre H w ≤ H p := by
    intro w
    have := sub_le_legendre (hb w) p
    rw [real_inner_comm p w] at this
    linarith
  obtain ⟨v, hv⟩ := hH.exists_mem_subdifferential p
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨w, rfl⟩
    exact hup w
  · have h1 : legendre H v = ⟪v, p⟫ - H p := legendre_eq_of_mem_subdifferential hv
    have hbb : BddAbove (range fun w => ⟪p, w⟫ - legendre H w) := by
      refine ⟨H p, ?_⟩; rintro _ ⟨w, rfl⟩; exact hup w
    have h2 : ⟪p, v⟫ - legendre H v ≤ legendre (legendre H) p := le_csSup hbb ⟨v, rfl⟩
    rw [h1, real_inner_comm p v] at h2
    linarith

/-- `p ∈ ∂H*(v)` iff `p·v = H p + H*(v)`, for convex superlinear `H`. -/
theorem mem_subdifferential_legendre_iff_inner_eq [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : ConvexOn ℝ univ H) (hs : Superlinear H) (p v : E) :
    p ∈ subdifferential (legendre H) v ↔ ⟪p, v⟫ = H p + legendre H v := by
  have hcont := hH.continuous_of_univ
  have hb : ∀ v, BddAbove (range fun r => ⟪v, r⟫ - H r) := hs.bddAbove_range hcont
  constructor
  · intro h
    have h1 := legendre_eq_of_mem_subdifferential h
    rw [legendre_legendre hH hs] at h1
    linarith
  · intro h w
    have := sub_le_legendre (hb w) p
    rw [real_inner_comm p w] at this
    rw [inner_sub_right]
    linarith

/-- **Subdifferential duality**: `v ∈ ∂H(p) ↔ p ∈ ∂H*(v)` for convex superlinear `H`. -/
theorem mem_subdifferential_iff_mem_subdifferential_legendre [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : ConvexOn ℝ univ H) (hs : Superlinear H) (p v : E) :
    v ∈ subdifferential H p ↔ p ∈ subdifferential (legendre H) v := by
  rw [mem_subdifferential_legendre_iff_inner_eq hH hs,
    mem_subdifferential_iff_inner_eq (hs.bddAbove_range hH.continuous_of_univ v)]

/-! ### Gradients and subgradients -/

omit [InnerProductSpace ℝ E] in
/-- One-dimensional comparison lemma: if `ψ'(0) = m` and every right secant slope over `(0, 1]`
is at least `c`, then `c ≤ m`. -/
theorem le_of_hasDerivAt_of_le_slope {ψ : ℝ → ℝ} {m c : ℝ} (h : HasDerivAt ψ m 0)
    (hc : ∀ s, 0 < s → s ≤ 1 → c ≤ slope ψ 0 s) : c ≤ m := by
  have ht : Tendsto (slope ψ 0) (𝓝[>] 0) (𝓝 m) :=
    (hasDerivAt_iff_tendsto_slope.mp h).mono_left
      (nhdsWithin_mono _ (fun s (hs : (0 : ℝ) < s) => hs.ne'))
  exact ge_of_tendsto ht (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one)
    fun s hs => hc s hs.1 hs.2)

/-- The inverse Riesz map `(toDual ℝ E).symm` as a genuinely `ℝ`-linear continuous map
(over `ℝ` the conjugation in `toDual` is trivial). -/
noncomputable def toDualSymmCLM [CompleteSpace E] : StrongDual ℝ E →L[ℝ] E where
  toFun := (InnerProductSpace.toDual ℝ E).symm
  map_add' := fun a b => map_add _ a b
  map_smul' := fun c ℓ => by
    rw [LinearIsometryEquiv.map_smulₛₗ]; rfl
  cont := (InnerProductSpace.toDual ℝ E).symm.continuous

@[simp] theorem toDualSymmCLM_apply [CompleteSpace E] (ℓ : StrongDual ℝ E) :
    toDualSymmCLM ℓ = (InnerProductSpace.toDual ℝ E).symm ℓ := rfl

/-- If `fderiv ℝ u` has derivative `A` at `y`, then the gradient `∇u = (toDual)⁻¹ ∘ fderiv ℝ u`
has derivative `(toDual)⁻¹ ∘ A` at `y`. -/
theorem hasFDerivAt_gradient [CompleteSpace E] {u : E → ℝ} {y : E} {A : E →L[ℝ] E →L[ℝ] ℝ}
    (hA : HasFDerivAt (fderiv ℝ u) A y) :
    HasFDerivAt (gradient u) (toDualSymmCLM.comp A) y := by
  have h := toDualSymmCLM.hasFDerivAt.comp y hA
  exact h

/-- The derivative of `s ↦ φ (y + s • d)` at `0` is `⟪q, d⟫` when `φ` has gradient `q` at `y`. -/
theorem hasDerivAt_comp_line [CompleteSpace E] {φ : E → ℝ} {y q : E} (hφ : HasGradientAt φ q y) (d : E) :
    HasDerivAt (fun s : ℝ => φ (y + s • d)) ⟪q, d⟫ 0 := by
  have hγ : HasDerivAt (fun s : ℝ => y + s • d) d 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
    simpa using this
  have hφ' : HasFDerivAt φ (InnerProductSpace.toDual ℝ E q) (y + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]; exact hasGradientAt_iff_hasFDerivAt.mp hφ
  have := hφ'.comp_hasDerivAt (0 : ℝ) hγ
  exact this.congr_deriv (InnerProductSpace.toDual_apply_apply)

/-- **Gradient of a convex function is a subgradient.** -/
theorem _root_.ConvexOn.hasGradientAt_mem_subdifferential [CompleteSpace E] {H : E → ℝ} (hH : ConvexOn ℝ univ H)
    {p q : E} (hq : HasGradientAt H q p) : q ∈ subdifferential H p := by
  intro r
  set ψ : ℝ → ℝ := fun s => H (p + s • (r - p)) with hψ
  have hψconv : ConvexOn ℝ univ ψ := by
    refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab => ?_⟩
    have hpt : p + (a • s₁ + b • s₂) • (r - p)
        = a • (p + s₁ • (r - p)) + b • (p + s₂ • (r - p)) := by
      rw [show a • (p + s₁ • (r - p)) + b • (p + s₂ • (r - p))
          = (a + b) • p + (a • s₁ + b • s₂) • (r - p) by simp only [smul_eq_mul]; module, hab,
        one_smul]
    have := hH.2 (mem_univ (p + s₁ • (r - p))) (mem_univ (p + s₂ • (r - p))) ha hb hab
    simp only [hψ, hpt]
    exact this
  have hderiv : HasDerivAt ψ ⟪q, r - p⟫ 0 := hasDerivAt_comp_line hq (r - p)
  have := hψconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hderiv
  rw [slope_def_field] at this
  simp only [hψ, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at this
  linarith

/-- A subgradient at a point of differentiability is the gradient. -/
theorem eq_gradient_of_mem_subdifferential [CompleteSpace E] {H : E → ℝ} {p v q : E} (hv : v ∈ subdifferential H p)
    (hq : HasGradientAt H q p) : v = q := by
  set d := v - q with hd
  have hderiv : HasDerivAt (fun s : ℝ => H (p + s • d)) ⟪q, d⟫ 0 := hasDerivAt_comp_line hq d
  have hslope : ∀ s, 0 < s → s ≤ 1 → ⟪v, d⟫ ≤ slope (fun s : ℝ => H (p + s • d)) 0 s := by
    intro s hs _
    rw [slope_def_field, sub_zero, le_div_iff₀ hs]
    have := hv (p + s • d)
    rw [add_sub_cancel_left, inner_smul_right] at this
    simp only [zero_smul, add_zero]
    linarith
  have h := le_of_hasDerivAt_of_le_slope hderiv hslope
  have : ⟪v - q, v - q⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  have h0 : ⟪v - q, v - q⟫ = 0 := le_antisymm this real_inner_self_nonneg
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- For a differentiable convex function the subdifferential is the singleton `{∇H p}`. -/
theorem _root_.ConvexOn.subdifferential_eq_singleton [CompleteSpace E] {H : E → ℝ} (hH : ConvexOn ℝ univ H)
    {p q : E} (hq : HasGradientAt H q p) : subdifferential H p = {q} := by
  ext v
  constructor
  · intro hv; exact eq_gradient_of_mem_subdifferential hv hq
  · rintro rfl; exact hH.hasGradientAt_mem_subdifferential hq

/-! ### The Hopf–Lax functional -/

/-- The Hopf–Lax functional `u(x,t) = inf_y { t L((x − y)/t) + g y }`. -/
noncomputable def hopfLax (L g : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  sInf (range fun y => t * L (t⁻¹ • (x - y)) + g y)

/-- For convex superlinear `L`, Lipschitz `g` and `t > 0`, the Hopf–Lax functional has a
minimiser. -/
theorem exists_hopfLax_minimizer [FiniteDimensional ℝ E] {L g : E → ℝ} (hL : ConvexOn ℝ univ L)
    (hs : Superlinear L) {K : NNReal} (hg : LipschitzWith K g) {t : ℝ} (ht : 0 < t) (x : E) :
    ∃ y₀ : E, ∀ y, t * L (t⁻¹ • (x - y₀)) + g y₀ ≤ t * L (t⁻¹ • (x - y)) + g y := by
  set F : E → ℝ := fun y => t * L (t⁻¹ • (x - y)) + g y with hF
  have hLc := hL.continuous_of_univ
  have hFc : Continuous F :=
    (continuous_const.mul (hLc.comp (continuous_const.smul
      (continuous_const.sub continuous_id)))).add hg.continuous
  obtain ⟨R, hR⟩ := hs (K + 1)
  set ρ : ℝ := max (max (t * R) (F x - g x)) 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hRρ : t * R ≤ ρ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hFxρ : F x - g x ≤ ρ := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_closedBall x ρ).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self hρ0⟩ hFc.continuousOn
  refine ⟨y₀, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall x ρ
  · exact hy₀ hy
  · have hy' : ρ < ‖x - y‖ := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy; exact lt_of_not_ge hy
    have hnorm : ‖t⁻¹ • (x - y)‖ = t⁻¹ * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have h1 : R ≤ ‖t⁻¹ • (x - y)‖ := by
      rw [hnorm, le_inv_mul_iff₀ ht]; linarith
    have h2 := hR _ h1
    rw [hnorm] at h2
    have h3 : (K : ℝ) * ‖x - y‖ + ‖x - y‖ ≤ t * L (t⁻¹ • (x - y)) := by
      have := mul_le_mul_of_nonneg_left h2 ht.le
      have hc : t * ((K + 1) * (t⁻¹ * ‖x - y‖)) = (K : ℝ) * ‖x - y‖ + ‖x - y‖ := by
        field_simp
      linarith
    have h4 : g x - K * ‖x - y‖ ≤ g y := by
      have := hg.dist_le_mul x y
      rw [Real.dist_eq, dist_eq_norm] at this
      linarith [(abs_le.mp this).2]
    have h5 : F y₀ ≤ F x := hy₀ (Metric.mem_closedBall_self hρ0)
    show F y₀ ≤ F y
    simp only [hF] at h5 hFxρ ⊢
    linarith

/-- **Attainment in the Hopf–Lax formula**: for convex superlinear `L`, Lipschitz `g` and `t > 0`
the infimum defining `u(x,t)` is a minimum. -/
theorem hopfLax_isLeast [FiniteDimensional ℝ E] {L g : E → ℝ} (hL : ConvexOn ℝ univ L)
    (hs : Superlinear L) {K : NNReal} (hg : LipschitzWith K g) {t : ℝ} (ht : 0 < t) (x : E) :
    IsLeast (range fun y => t * L (t⁻¹ • (x - y)) + g y) (hopfLax L g x t) := by
  obtain ⟨y₀, hy₀⟩ := exists_hopfLax_minimizer hL hs hg ht x
  have hleast : IsLeast (range fun y => t * L (t⁻¹ • (x - y)) + g y)
      (t * L (t⁻¹ • (x - y₀)) + g y₀) := ⟨⟨y₀, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hy₀ y⟩
  rw [hopfLax, hleast.csInf_eq]; exact hleast

theorem hopfLax_le [FiniteDimensional ℝ E] {L g : E → ℝ} (hL : ConvexOn ℝ univ L)
    (hs : Superlinear L) {K : NNReal} (hg : LipschitzWith K g) {t : ℝ} (ht : 0 < t) (x y : E) :
    hopfLax L g x t ≤ t * L (t⁻¹ • (x - y)) + g y :=
  (hopfLax_isLeast hL hs hg ht x).2 ⟨y, rfl⟩

/-- **`L∞`-contraction** for the Hopf–Lax functional: if `|g¹ − g²| ≤ M` then
`|u¹(x,t) − u²(x,t)| ≤ M` (assuming both infima are finite). -/
theorem abs_hopfLax_sub_le {L g₁ g₂ : E → ℝ} {x : E} {t M : ℝ}
    (h₁ : BddBelow (range fun y => t * L (t⁻¹ • (x - y)) + g₁ y))
    (h₂ : BddBelow (range fun y => t * L (t⁻¹ • (x - y)) + g₂ y))
    (hM : ∀ y, |g₁ y - g₂ y| ≤ M) : |hopfLax L g₁ x t - hopfLax L g₂ x t| ≤ M := by
  have key : ∀ (g₁ g₂ : E → ℝ), BddBelow (range fun y => t * L (t⁻¹ • (x - y)) + g₂ y) →
      (∀ y, g₂ y - g₁ y ≤ M) → hopfLax L g₂ x t - M ≤ hopfLax L g₁ x t := by
    intro g₁ g₂ hb hle
    apply le_csInf (range_nonempty _)
    rintro _ ⟨y, rfl⟩
    have := csInf_le hb ⟨y, rfl⟩
    have := hle y
    simp only at *
    unfold hopfLax; linarith
  rw [abs_sub_le_iff]
  constructor
  · have := key g₂ g₁ h₁ fun y => (abs_le.mp (hM y)).2
    linarith
  · have := key g₁ g₂ h₂ fun y => by linarith [(abs_le.mp (hM y)).1]
    linarith

/-- **First-order condition at a Hopf–Lax minimiser**: if `y₀` minimises
`y ↦ t L((x − y)/t) + g y` and `g` has gradient `q` at `y₀`, then `q ∈ ∂L((x − y₀)/t)`. -/
theorem hopfLax_minimizer_mem_subdifferential [CompleteSpace E] {L g : E → ℝ} (hL : ConvexOn ℝ univ L) {x : E}
    {t : ℝ} (ht : 0 < t) {y₀ : E}
    (hmin : ∀ y, t * L (t⁻¹ • (x - y₀)) + g y₀ ≤ t * L (t⁻¹ • (x - y)) + g y)
    {q : E} (hg : HasGradientAt g q y₀) : q ∈ subdifferential L (t⁻¹ • (x - y₀)) := by
  set v₀ := t⁻¹ • (x - y₀) with hv₀
  intro w
  set d := w - v₀ with hd
  have hψ : HasDerivAt (fun s : ℝ => g (y₀ + s • (-(t • d)))) ⟪q, -(t • d)⟫ 0 :=
    hasDerivAt_comp_line hg (-(t • d))
  have hslope : ∀ s, 0 < s → s ≤ 1 →
      -(t * (L w - L v₀)) ≤ slope (fun s : ℝ => g (y₀ + s • (-(t • d)))) 0 s := by
    intro s hs hs1
    rw [slope_def_field, sub_zero, le_div_iff₀ hs]
    simp only [zero_smul, add_zero]
    have hpt : t⁻¹ • (x - (y₀ + s • (-(t • d)))) = v₀ + s • d := by
      rw [hv₀, smul_neg, smul_smul, mul_comm s t, ← smul_smul]
      rw [smul_sub, smul_sub, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      module
    have h1 := hmin (y₀ + s • (-(t • d)))
    rw [hpt] at h1
    have hconv : L (v₀ + s • d) ≤ (1 - s) * L v₀ + s * L w := by
      have := hL.2 (mem_univ v₀) (mem_univ w) (by linarith : (0 : ℝ) ≤ 1 - s) hs.le (by ring)
      have heq : (1 - s) • v₀ + s • w = v₀ + s • d := by rw [hd]; module
      rw [heq] at this
      simpa using this
    have h2 : t * L (v₀ + s • d) ≤ t * ((1 - s) * L v₀ + s * L w) :=
      mul_le_mul_of_nonneg_left hconv ht.le
    nlinarith
  have h := le_of_hasDerivAt_of_le_slope hψ hslope
  rw [inner_neg_right, inner_smul_right] at h
  have : ⟪q, d⟫ ≤ L w - L v₀ := by
    exact le_of_mul_le_mul_left (by linarith : t * ⟪q, d⟫ ≤ t * (L w - L v₀)) ht
  rw [hd] at this
  linarith

/-- At a Hopf–Lax minimiser `y₀`, the velocity `(x − y₀)/t` lies in `∂H(Dg(y₀))`, `H = L*`. -/
theorem hopfLax_minimizer_mem_subdifferential_legendre [FiniteDimensional ℝ E]
    [CompleteSpace E] {L g : E → ℝ}
    (hL : ConvexOn ℝ univ L) (hs : Superlinear L) {x : E} {t : ℝ} (ht : 0 < t) {y₀ : E}
    (hmin : ∀ y, t * L (t⁻¹ • (x - y₀)) + g y₀ ≤ t * L (t⁻¹ • (x - y)) + g y)
    {q : E} (hg : HasGradientAt g q y₀) : t⁻¹ • (x - y₀) ∈ subdifferential (legendre L) q :=
  mem_subdifferential_legendre_of_mem_subdifferential (hs.bddAbove_range hL.continuous_of_univ)
    (hopfLax_minimizer_mem_subdifferential hL ht hmin hg)

/-! ### Bridges to the textbook spellings -/

/-- The Legendre transform written with the inner product in Evans' order:
`H*(v) = sup_p { p·v − H(p) }`. -/
theorem legendre_eq_sSup_inner_left (H : E → ℝ) (v : E) :
    legendre H v = sSup (range fun p => ⟪p, v⟫ - H p) := by
  unfold legendre
  have h : (fun p => ⟪v, p⟫ - H p) = fun p => ⟪p, v⟫ - H p :=
    funext fun p => by rw [real_inner_comm]
  rw [h]

/-- If the Hopf–Lax infimum is attained at the value `m` (`IsLeast`), then `m = hopfLax L g x t`.
This identifies any function given by the Hopf–Lax formula "with `min`" with `hopfLax`. -/
theorem eq_hopfLax_of_isLeast {L g : E → ℝ} {x : E} {t m : ℝ}
    (hm : IsLeast (range fun y => t * L (t⁻¹ • (x - y)) + g y) m) : m = hopfLax L g x t :=
  hm.csInf_eq.symm

end HamiltonJacobi
