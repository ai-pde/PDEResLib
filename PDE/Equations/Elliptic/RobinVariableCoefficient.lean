import PDE.Equations.Elliptic.RobinLaxMilgram
import PDE.Equations.Elliptic.NeumannLaxMilgramMeanZero
import PDE.Equations.Elliptic.MixedDirichletNeumannLaxMilgram

/-!
# The weak Robin problem `−Δu = f`, `∂_νu + α u = g` with a variable coefficient `α`

For a bounded open set `U ⊆ ℝᵈ`, the weak formulation of the Robin problem is: find `u ∈ H¹(U)`
with

  `∫_U Du·Dv dx + ∫_{∂U} α (Tu)(Tv) dS = ∫_U f v dx + ∫_{∂U} g Tv dS`  for all `v ∈ H¹(U)`,

where `T : H¹(U) → L²(∂U)` is the trace operator. As in the other boundary-value modules of the
library, the boundary is modelled abstractly: `Γ` is a real Hilbert space (a model of `L²(∂U)`),
`T : H¹(U) →L Γ` is a bounded trace operator, and the multiplication by the coefficient
`α ∈ C(∂U)` is a bounded operator `A : Γ →L Γ`, so that `∫_{∂U} α (Tu)(Tv) dS = ⟪A (Tu), Tv⟫_Γ`.

* `robinFormVar T A u v = ∫_U Du·Dv + ⟪A (Tu), Tv⟫_Γ`, with its continuity bound
  `abs_robinFormVar_le`; `IsRobinWeakSolutionVar T A f g u` is the weak formulation with
  `f ∈ L²(U)`, `g ∈ Γ`.
* `IsRobinWeakSolutionVar.eq_of_pos` — **uniqueness for `α ≥ α₀ > 0`**: if `⟪Aγ, γ⟫ ≥ α₀‖γ‖²`
  (the operator form of `α ≥ α₀ > 0` on `∂U`), `U` is connected and the trace of the constant `1`
  is nonzero (`|∂U| > 0`), two weak solutions with the same data coincide. Proof: the difference
  `w` satisfies `∫|Dw|² + ⟪A Tw, Tw⟫ = 0`, so `Dw = 0`, `w` is a constant `c` (zero weak gradient
  on a connected set), and `Tw = c T1 = 0` forces `c = 0`.
* `robin_nonunique_of_zero_coeff` — **non-uniqueness for `α = 0`**: with `f = 0`, `g = 0` both
  `u = 0` and `u = 1` are weak solutions (`U` nonempty), so the pure Neumann problem determines
  `u` only up to a constant.
-/

open MeasureTheory Sobolev
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]

/-- The Robin form with variable coefficient: `a(u,v) = ∫_U Du·Dv + ⟪A (Tu), Tv⟫_Γ`, where `A`
models multiplication by `α` on `L²(∂U)`. -/
noncomputable def robinFormVar (T : HkU d 1 U hU →L[ℝ] Γ) (A : Γ →L[ℝ] Γ) (u v : HkU d 1 U hU) :
    ℝ :=
  dirichletForm u v + ⟪A (T u), T v⟫_ℝ

/-- **Weak solution of the Robin problem** `−Δu = f` in `U`, `∂_νu + αu = g` on `∂U`:
`u ∈ H¹(U)` with `∫_U Du·Dv + ∫_{∂U} α (Tu)(Tv) = ∫_U f v + ∫_{∂U} g Tv` for all `v ∈ H¹(U)`,
for data `f ∈ L²(U)` and `g ∈ Γ` (`= L²(∂U)`). -/
def IsRobinWeakSolutionVar (T : HkU d 1 U hU →L[ℝ] Γ) (A : Γ →L[ℝ] Γ) (f : Lp ℝ 2 (μU d U))
    (g : Γ) (u : HkU d 1 U hU) : Prop :=
  ∀ v : HkU d 1 U hU, robinFormVar T A u v = ⟪f, WkpU.toLp v⟫_ℝ + ⟪g, T v⟫_ℝ

/-- For a constant coefficient `α = κ`, `A = κ • id` recovers the form `robinForm T κ`. -/
theorem robinFormVar_smul_id (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) (u v : HkU d 1 U hU) :
    robinFormVar T (κ • ContinuousLinearMap.id ℝ Γ) u v = robinForm T κ u v := by
  simp only [robinFormVar, robinForm, smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_left]

theorem robinFormVar_sub_left (T : HkU d 1 U hU →L[ℝ] Γ) (A : Γ →L[ℝ] Γ)
    (u u' v : HkU d 1 U hU) :
    robinFormVar T A (u - u') v = robinFormVar T A u v - robinFormVar T A u' v := by
  simp only [robinFormVar, map_sub, inner_sub_left, dirichletForm_sub_left]
  ring

theorem robinFormVar_self (T : HkU d 1 U hU →L[ℝ] Γ) (A : Γ →L[ℝ] Γ) (v : HkU d 1 U hU) :
    robinFormVar T A v v = dirichletEnergy v + ⟪A (T v), T v⟫_ℝ := by
  rw [robinFormVar, dirichletForm_self]

/-- **Continuity of the Robin form**: `|a(u,v)| ≤ (d + ‖A‖ ‖T‖²) ‖u‖_{H¹} ‖v‖_{H¹}` — every term of
the weak formulation is well defined for `u, v ∈ H¹(U)`. -/
theorem abs_robinFormVar_le (T : HkU d 1 U hU →L[ℝ] Γ) (A : Γ →L[ℝ] Γ) (u v : HkU d 1 U hU) :
    |robinFormVar T A u v| ≤ ((Fintype.card (Fin d) : ℝ) + ‖A‖ * ‖T‖ ^ 2) * ‖u‖ * ‖v‖ := by
  unfold robinFormVar
  calc |dirichletForm u v + ⟪A (T u), T v⟫_ℝ|
      ≤ |dirichletForm u v| + |⟪A (T u), T v⟫_ℝ| := abs_add_le _ _
    _ ≤ |dirichletForm u v| + ‖A (T u)‖ * ‖T v‖ := by
        gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ (Fintype.card (Fin d) : ℝ) * ‖u‖ * ‖v‖ + (‖A‖ * (‖T‖ * ‖u‖)) * (‖T‖ * ‖v‖) := by
        gcongr
        · exact abs_dirichletForm_le u v
        · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg A))
        · exact T.le_opNorm v
    _ = ((Fintype.card (Fin d) : ℝ) + ‖A‖ * ‖T‖ ^ 2) * ‖u‖ * ‖v‖ := by ring

/-- Zero Dirichlet energy forces all weak partial derivatives to vanish. -/
theorem gradComp_eq_zero_of_dirichletEnergy_eq_zero {w : WkpU d 1 2 U hU}
    (hE : dirichletEnergy w = 0) (i : Fin d) : gradComp w i = 0 := by
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖gradComp w j‖)).mp hE i
    (Finset.mem_univ i)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsum)

/-- **Zero Dirichlet energy on a connected bounded open set ⇒ `w = c • 1`** in `H¹(U)`. -/
theorem eq_smul_oneH1_of_dirichletEnergy_eq_zero (hb : Bornology.IsBounded U)
    (hUc : IsConnected U) {w : HkU d 1 U hU} (hE : dirichletEnergy w = 0) :
    ∃ c : ℝ, w = c • oneH1 (hU := hU) hb := by
  have hgrad : ∀ i, gradComp w i = 0 := gradComp_eq_zero_of_dirichletEnergy_eq_zero hE
  obtain ⟨c, hc⟩ := WkpU.exists_ae_eq_const_of_weakDeriv_zero hU hUc w fun i => by
    have h := Lp.eq_zero_iff_ae_eq_zero.mp (hgrad i)
    exact ((WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i)).coeFn_toLp).symm.trans h
  exact ⟨c, eq_smul_oneH1_of_ae_eq_const hb hc⟩

/-- **Uniqueness for `α ≥ α₀ > 0`.** Let `U` be bounded, open and connected, let
`⟪Aγ, γ⟫_Γ ≥ α₀ ‖γ‖²_Γ` for all `γ` (the operator form of `α ≥ α₀ > 0` on `∂U`), and let the trace
of the constant function `1` be nonzero (`|∂U| > 0`). Then two weak solutions of the Robin problem
with the same data `f, g` coincide (as elements of `H¹(U)`, i.e. a.e. in `U`). -/
theorem IsRobinWeakSolutionVar.eq_of_pos (hb : Bornology.IsBounded U) (hUc : IsConnected U)
    {T : HkU d 1 U hU →L[ℝ] Γ} {A : Γ →L[ℝ] Γ} {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hA : ∀ γ : Γ, α₀ * ‖γ‖ ^ 2 ≤ ⟪A γ, γ⟫_ℝ) (hT1 : T (oneH1 (hU := hU) hb) ≠ 0)
    {f : Lp ℝ 2 (μU d U)} {g : Γ} {u₁ u₂ : HkU d 1 U hU}
    (h₁ : IsRobinWeakSolutionVar T A f g u₁) (h₂ : IsRobinWeakSolutionVar T A f g u₂) :
    u₁ = u₂ := by
  set w : HkU d 1 U hU := u₁ - u₂ with hw
  have hzero : ∀ v : HkU d 1 U hU, robinFormVar T A w v = 0 := fun v => by
    rw [hw, robinFormVar_sub_left, h₁ v, h₂ v, sub_self]
  have hself := hzero w
  rw [robinFormVar_self] at hself
  have hE0 := dirichletEnergy_nonneg w
  have hA0 : 0 ≤ ⟪A (T w), T w⟫_ℝ :=
    le_trans (mul_nonneg hα₀.le (sq_nonneg _)) (hA (T w))
  have hE : dirichletEnergy w = 0 := by linarith
  have hTw : T w = 0 := by
    have h1 : ⟪A (T w), T w⟫_ℝ = 0 := by linarith
    have h2 := hA (T w)
    rw [h1] at h2
    have h3 : ‖T w‖ ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_pos hα₀ hcon
      linarith
    have h4 : ‖T w‖ ^ 2 = 0 := le_antisymm h3 (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)
  obtain ⟨c, hc⟩ := eq_smul_oneH1_of_dirichletEnergy_eq_zero hb hUc hE
  have hc0 : c = 0 := by
    rw [hc, map_smul, smul_eq_zero] at hTw
    exact hTw.resolve_right hT1
  have hw0 : w = 0 := by rw [hc, hc0, zero_smul]
  exact sub_eq_zero.mp hw0

/-! ### The pure Neumann case `α = 0`: non-uniqueness -/

/-- `u = 0` solves the Robin problem with `α = 0` and data `f = 0`, `g = 0`. -/
theorem isRobinWeakSolutionVar_zero (T : HkU d 1 U hU →L[ℝ] Γ) :
    IsRobinWeakSolutionVar T 0 0 0 (0 : HkU d 1 U hU) := by
  intro v
  have h : dirichletForm (0 : HkU d 1 U hU) v = 0 := by
    have := dirichletForm_smul_left (0 : ℝ) v v
    rwa [zero_smul, zero_mul] at this
  simp [robinFormVar, h]

/-- `u = 1` solves the Robin problem with `α = 0` and data `f = 0`, `g = 0` (`U` bounded). -/
theorem isRobinWeakSolutionVar_oneH1 (hb : Bornology.IsBounded U) (T : HkU d 1 U hU →L[ℝ] Γ) :
    IsRobinWeakSolutionVar T 0 0 0 (oneH1 (hU := hU) hb) := by
  intro v
  simp [robinFormVar, dirichletForm_oneH1_left]

/-- The constant `1 ∈ H¹(U)` is nonzero when `U` is nonempty (`|U| > 0`). -/
theorem oneH1_ne_zero (hb : Bornology.IsBounded U) (hne : U.Nonempty) :
    oneH1 (hU := hU) hb ≠ 0 := by
  intro h
  have h1 := meanCLM_oneH1 (hU := hU) hb
  rw [h, map_zero] at h1
  exact (volume_toReal_pos (hU := hU) hb hne).ne h1

/-- **Non-uniqueness for `α = 0`**: with `f = 0`, `g = 0`, the functions `u = 0` and `v = 1` are
two distinct weak solutions. -/
theorem robin_nonunique_of_zero_coeff (hb : Bornology.IsBounded U) (hne : U.Nonempty)
    (T : HkU d 1 U hU →L[ℝ] Γ) :
    ∃ u v : HkU d 1 U hU, IsRobinWeakSolutionVar T 0 0 0 u ∧ IsRobinWeakSolutionVar T 0 0 0 v ∧
      u ≠ v :=
  ⟨0, oneH1 hb, isRobinWeakSolutionVar_zero T, isRobinWeakSolutionVar_oneH1 hb T,
    (oneH1_ne_zero hb hne).symm⟩

end Elliptic
