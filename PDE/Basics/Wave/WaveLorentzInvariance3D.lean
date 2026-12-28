import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lorentz invariance of the three-dimensional wave equation

For `|a| < 1` and `γ = 1/√(1 − a²)`, the Lorentz boost
`(x, t) ↦ (y, s)`, `s = γ(t − a x₁)`, `y₁ = γ(x₁ − a t)`, `y₂ = x₂`, `y₃ = x₃`, is a linear
automorphism `lorentz a` of space-time `ℝ³ × ℝ`, and for every jointly `C²` function `W` on
space-time the d'Alembertian `□W = W_tt − Δ_x W` satisfies `□(W ∘ lorentz a) = (□W) ∘ lorentz a`.
Consequently `U` solves `U_ss = Δ_y U` iff `ũ(x,t) = U(y(x,t), s(x,t))` solves `ũ_tt = Δ_x ũ`.

* `dAlembertian F p = D²F(p)[T,T] − Σᵢ D²F(p)[Xᵢ,Xᵢ]` with `T = (0,1)`, `Xᵢ = (eᵢ,0)`, the second
  derivative `D²F = fderiv (fderiv F)`.
* `dAlembertian_eq` — `∂ₜₜ F(x,·)(t) − Δ (F(·,t)) x = dAlembertian F (x,t)` for `C²` `F`.
* `sndFDeriv_comp_clm` — `D²(F ∘ L)(p)[v,w] = D²F(Lp)[Lv,Lw]` for a continuous linear `L`.
* `lorentz a`, `lorentz_neg_lorentz`, `lorentzEquiv` — the boost, its inverse, and the boost as a
  continuous linear automorphism; `lorentz_eq_of_coords` characterises it by the coordinate
  formulas `s = (t − a x₁)/√(1 − a²)`, `y₁ = (x₁ − a t)/√(1 − a²)`, `y₂ = x₂`, `y₃ = x₃`.
* `dAlembertian_comp_lorentz` — Lorentz invariance of the d'Alembertian.
* `waveEq_lorentz_iff` — the wave equation is preserved by the Lorentz transformation.
-/

open InnerProductSpace Laplacian Finset
open scoped RealInnerProductSpace

namespace Wave

/-- Three-dimensional Euclidean space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The space-time unit vector `Xᵢ = (eᵢ, 0)`. -/
noncomputable def spaceVec (i : Fin 3) : E3 × ℝ := (EuclideanSpace.single i 1, 0)

/-- The space-time unit vector `T = (0, 1)`. -/
def timeVec : E3 × ℝ := (0, 1)

/-- The d'Alembertian `□F(p) = ∂ₜₜF − Σᵢ ∂ᵢᵢF` of `F : ℝ³ × ℝ → ℝ`, written with the second
Fréchet derivative: `D²F(p)[T,T] − Σᵢ D²F(p)[Xᵢ,Xᵢ]`. -/
noncomputable def dAlembertian (F : E3 × ℝ → ℝ) (p : E3 × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ F) p timeVec timeVec
    - ∑ i : Fin 3, fderiv ℝ (fderiv ℝ F) p (spaceVec i) (spaceVec i)

section SecondDerivative

variable {F : E3 × ℝ → ℝ}

/-- `D²F(p)[v,w] = iteratedFDeriv ℝ 2 F p ![v, w]`. -/
theorem sndFDeriv_eq_iteratedFDeriv (F : E3 × ℝ → ℝ) (p v w : E3 × ℝ) :
    fderiv ℝ (fderiv ℝ F) p v w = iteratedFDeriv ℝ 2 F p ![v, w] := by
  rw [iteratedFDeriv_two_apply]
  simp

/-- **Second derivative of a composition with a continuous linear map**:
`D²(F ∘ L)(p)[v,w] = D²F(Lp)[Lv,Lw]`. -/
theorem sndFDeriv_comp_clm (hF : ContDiff ℝ 2 F) (L : E3 × ℝ →L[ℝ] E3 × ℝ) (p v w : E3 × ℝ) :
    fderiv ℝ (fderiv ℝ (F ∘ L)) p v w = fderiv ℝ (fderiv ℝ F) (L p) (L v) (L w) := by
  rw [sndFDeriv_eq_iteratedFDeriv, sndFDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hF p le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **Second derivative of a translate**: `D²(F(· + c))(p)[v,w] = D²F(p + c)[v,w]`. -/
theorem sndFDeriv_comp_add (F : E3 × ℝ → ℝ) (c p v w : E3 × ℝ) :
    fderiv ℝ (fderiv ℝ (fun z ↦ F (z + c))) p v w = fderiv ℝ (fderiv ℝ F) (p + c) v w := by
  rw [sndFDeriv_eq_iteratedFDeriv, sndFDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_add_right]

/-- Symmetry of the second derivative of a `C²` function. -/
theorem sndFDeriv_symm (hF : ContDiff ℝ 2 F) (p v w : E3 × ℝ) :
    fderiv ℝ (fderiv ℝ F) p v w = fderiv ℝ (fderiv ℝ F) p w v :=
  (hF.contDiffAt.isSymmSndFDerivAt (by simp)) v w

/-- The time slice `τ ↦ F(x,τ)` as a composition of a translate with `inr`. -/
theorem time_slice_eq (F : E3 × ℝ → ℝ) (x : E3) :
    (fun τ : ℝ ↦ F (x, τ)) = (fun z ↦ F (z + (x, 0))) ∘ (ContinuousLinearMap.inr ℝ E3 ℝ) := by
  funext τ
  simp [Prod.mk_add_mk]

/-- The space slice `y ↦ F(y,t)` as a composition of a translate with `inl`. -/
theorem space_slice_eq (F : E3 × ℝ → ℝ) (t : ℝ) :
    (fun y : E3 ↦ F (y, t)) = (fun z ↦ F (z + (0, t))) ∘ (ContinuousLinearMap.inl ℝ E3 ℝ) := by
  funext y
  simp [Prod.mk_add_mk]

/-- `∂ₜₜ F(x,·)(t) = D²F(x,t)[T,T]` for `C²` `F`. -/
theorem deriv_deriv_time_slice (hF : ContDiff ℝ 2 F) (x : E3) (t : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ F (x, τ))) t = fderiv ℝ (fderiv ℝ F) (x, t) timeVec timeVec := by
  have h2 : deriv (deriv (fun τ : ℝ ↦ F (x, τ))) t = iteratedDeriv 2 (fun τ : ℝ ↦ F (x, τ)) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, iteratedDeriv_eq_iteratedFDeriv, time_slice_eq F x]
  have hG : ContDiff ℝ 2 (fun z : E3 × ℝ ↦ F (z + (x, 0))) :=
    hF.comp (contDiff_id.add contDiff_const)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hG t le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right,
    iteratedFDeriv_two_apply]
  simp [timeVec, Prod.mk_add_mk]

/-- `Δ (F(·,t)) x = Σᵢ D²F(x,t)[Xᵢ,Xᵢ]` for `C²` `F`. -/
theorem laplacian_space_slice (hF : ContDiff ℝ 2 F) (x : E3) (t : ℝ) :
    Δ (fun y : E3 ↦ F (y, t)) x
      = ∑ i : Fin 3, fderiv ℝ (fderiv ℝ F) (x, t) (spaceVec i) (spaceVec i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [space_slice_eq F t]
  have hG : ContDiff ℝ 2 (fun z : E3 × ℝ ↦ F (z + (0, t))) :=
    hF.comp (contDiff_id.add contDiff_const)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hG x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right,
    iteratedFDeriv_two_apply]
  simp [spaceVec, Prod.mk_add_mk]

/-- **The d'Alembertian in slice form**: `∂ₜₜ F(x,·)(t) − Δ (F(·,t)) x = □F(x,t)`. -/
theorem dAlembertian_eq (hF : ContDiff ℝ 2 F) (x : E3) (t : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ F (x, τ))) t - Δ (fun y : E3 ↦ F (y, t)) x = dAlembertian F (x, t) := by
  rw [deriv_deriv_time_slice hF, laplacian_space_slice hF, dAlembertian]

end SecondDerivative

section Lorentz

/-- The Lorentz factor `γ = 1/√(1 − a²)`. -/
noncomputable def lorentzFactor (a : ℝ) : ℝ := 1 / Real.sqrt (1 - a ^ 2)

theorem lorentzFactor_sq_mul (a : ℝ) (ha : |a| < 1) :
    lorentzFactor a ^ 2 * (1 - a ^ 2) = 1 := by
  have h : 0 < 1 - a ^ 2 := by
    have := abs_lt.mp ha
    nlinarith [abs_nonneg a, sq_abs a]
  unfold lorentzFactor
  rw [div_pow, one_pow, Real.sq_sqrt h.le]
  field_simp

/-- **The Lorentz boost** `(x, t) ↦ (y, s)` with `s = γ(t − a x₁)`, `y₁ = γ(x₁ − a t)`,
`y₂ = x₂`, `y₃ = x₃`, as a continuous linear map on space-time `ℝ³ × ℝ`. Here
`y = x + ((γ − 1) x₁ − a γ t) e₁`. -/
noncomputable def lorentz (a : ℝ) : E3 × ℝ →L[ℝ] E3 × ℝ where
  toFun p := (p.1 + ((lorentzFactor a - 1) * p.1 0 - a * lorentzFactor a * p.2) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
    lorentzFactor a * (p.2 - a * p.1 0))
  map_add' p q := by
    ext i
    · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
      ring
  map_smul' c p := by
    ext i
    · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring
    · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
  cont := by
    apply Continuous.prodMk
    · exact continuous_fst.add
        (((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).sub
          (continuous_const.mul continuous_snd)).smul continuous_const)
    · exact continuous_const.mul (continuous_snd.sub
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)))

theorem lorentz_apply (a : ℝ) (p : E3 × ℝ) :
    lorentz a p = (p.1 + ((lorentzFactor a - 1) * p.1 0 - a * lorentzFactor a * p.2) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ), lorentzFactor a * (p.2 - a * p.1 0)) := rfl

/-- The first space-time coordinates of the boost: `s = γ(t − a x₁)`, `y₁ = γ(x₁ − a t)`. -/
theorem lorentz_coords (a : ℝ) (x : E3) (t : ℝ) :
    (lorentz a (x, t)).2 = lorentzFactor a * (t - a * x 0) ∧
    (lorentz a (x, t)).1 0 = lorentzFactor a * (x 0 - a * t) ∧
    (lorentz a (x, t)).1 1 = x 1 ∧ (lorentz a (x, t)).1 2 = x 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lorentz_apply] <;> ring

/-- The boost with parameter `−a` inverts the boost with parameter `a`. -/
theorem lorentz_neg_lorentz {a : ℝ} (ha : |a| < 1) (p : E3 × ℝ) :
    lorentz (-a) (lorentz a p) = p := by
  have hγ : lorentzFactor (-a) = lorentzFactor a := by simp [lorentzFactor]
  have hsq := lorentzFactor_sq_mul a ha
  ext i
  · simp only [lorentz_apply, hγ, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul]
    split_ifs with h
    · subst h
      simp only [mul_one]
      linear_combination (p.1 0) * hsq
    · simp
  · simp only [lorentz_apply, hγ, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, ite_true]
    linear_combination (p.2) * hsq

/-- The boost is surjective (hence a change of coordinates). -/
theorem lorentz_surjective {a : ℝ} (ha : |a| < 1) : Function.Surjective (lorentz a) :=
  fun q ↦ ⟨lorentz (-a) q, by
    have := lorentz_neg_lorentz (a := -a) (by rwa [abs_neg]) q
    rwa [neg_neg] at this⟩

/-- `L T = γ T − aγ X₀`. -/
theorem lorentz_timeVec (a : ℝ) :
    lorentz a timeVec = lorentzFactor a • timeVec - (a * lorentzFactor a) • spaceVec 0 := by
  ext i
  · simp [lorentz_apply, timeVec, spaceVec, PiLp.single_apply]
  · simp [lorentz_apply, timeVec, spaceVec]

/-- `L X₀ = γ X₀ − aγ T`. -/
theorem lorentz_spaceVec_zero (a : ℝ) :
    lorentz a (spaceVec 0) = lorentzFactor a • spaceVec 0 - (a * lorentzFactor a) • timeVec := by
  ext i
  · simp only [lorentz_apply, timeVec, spaceVec, Prod.fst_sub, Prod.smul_fst,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
      smul_eq_mul, smul_zero, PiLp.zero_apply]
    split_ifs <;> simp
  · simp [lorentz_apply, timeVec, spaceVec, mul_comm]

/-- `L Xᵢ = Xᵢ` for `i ≠ 0`. -/
theorem lorentz_spaceVec_of_ne (a : ℝ) {i : Fin 3} (hi : i ≠ 0) :
    lorentz a (spaceVec i) = spaceVec i := by
  ext j
  · simp [lorentz_apply, spaceVec, hi.symm]
  · simp [lorentz_apply, spaceVec, hi.symm]

/-- **Lorentz invariance of the d'Alembertian**: `□(W ∘ L)(p) = (□W)(Lp)` for `C²` `W`. -/
theorem dAlembertian_comp_lorentz {W : E3 × ℝ → ℝ} (hW : ContDiff ℝ 2 W) {a : ℝ} (ha : |a| < 1)
    (p : E3 × ℝ) :
    dAlembertian (W ∘ lorentz a) p = dAlembertian W (lorentz a p) := by
  set γ := lorentzFactor a with hγ
  have hsq := lorentzFactor_sq_mul a ha
  set B := fderiv ℝ (fderiv ℝ W) (lorentz a p) with hB
  have hsymm : ∀ v w, B v w = B w v := fun v w ↦ sndFDeriv_symm hW _ v w
  unfold dAlembertian
  simp only [sndFDeriv_comp_clm hW (lorentz a) p]
  rw [← hB, Fin.sum_univ_three, Fin.sum_univ_three, lorentz_timeVec, lorentz_spaceVec_zero,
    lorentz_spaceVec_of_ne a (i := 1) (by decide), lorentz_spaceVec_of_ne a (i := 2) (by decide)]
  simp only [map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul]
  rw [hsymm (spaceVec 0) timeVec]
  linear_combination (B timeVec timeVec - B (spaceVec 0) (spaceVec 0)) * hsq

end Lorentz

section WaveEquation

/-- **The wave equation is preserved by the Lorentz transformation.** For a jointly `C²` function
`U : ℝ³ → ℝ → ℝ` and `|a| < 1`, let `ũ(x,t) = U(y(x,t), s(x,t))` with
`(y, s) = lorentz a (x, t)`. Then `U_ss = Δ_y U` everywhere iff `ũ_tt = Δ_x ũ` everywhere. -/
theorem waveEq_lorentz_iff {U : E3 → ℝ → ℝ} (hU : ContDiff ℝ 2 (Function.uncurry U)) {a : ℝ}
    (ha : |a| < 1) :
    (∀ (y : E3) (s : ℝ), deriv (deriv (U y)) s = Δ (fun z ↦ U z s) y) ↔
      (∀ (x : E3) (t : ℝ),
        deriv (deriv (fun τ ↦ U (lorentz a (x, τ)).1 (lorentz a (x, τ)).2)) t
          = Δ (fun y ↦ U (lorentz a (y, t)).1 (lorentz a (y, t)).2) x) := by
  set W := Function.uncurry U with hW
  have hWL : ContDiff ℝ 2 (W ∘ lorentz a) := hU.comp (lorentz a).contDiff
  -- the transformed function is `W ∘ L` in slice form
  have hslice : ∀ (x : E3) (t : ℝ),
      deriv (deriv (fun τ ↦ U (lorentz a (x, τ)).1 (lorentz a (x, τ)).2)) t
        - Δ (fun y ↦ U (lorentz a (y, t)).1 (lorentz a (y, t)).2) x
        = dAlembertian W (lorentz a (x, t)) := by
    intro x t
    have h1 : (fun τ ↦ U (lorentz a (x, τ)).1 (lorentz a (x, τ)).2)
        = fun τ ↦ (W ∘ lorentz a) (x, τ) := rfl
    have h2 : (fun y ↦ U (lorentz a (y, t)).1 (lorentz a (y, t)).2)
        = fun y ↦ (W ∘ lorentz a) (y, t) := rfl
    rw [h1, h2, dAlembertian_eq hWL, dAlembertian_comp_lorentz hU ha]
  have hU' : ∀ (y : E3) (s : ℝ),
      deriv (deriv (U y)) s - Δ (fun z ↦ U z s) y = dAlembertian W (y, s) := fun y s ↦
    dAlembertian_eq hU y s
  constructor
  · intro h x t
    have hU'' : ∀ q : E3 × ℝ, dAlembertian W q = 0 := fun q ↦ by
      rw [← hU' q.1 q.2, h q.1 q.2, sub_self]
    have := hslice x t
    rw [hU''] at this
    exact sub_eq_zero.mp this
  · intro h y s
    obtain ⟨⟨x, t⟩, hxt⟩ := lorentz_surjective ha (y, s)
    have := hslice x t
    rw [hxt, ← hU' y s, sub_eq_zero.mpr (h x t)] at this
    exact sub_eq_zero.mp this.symm

end WaveEquation

section LorentzEquiv

/-- The boost with parameter `a` inverts the boost with parameter `−a`. -/
theorem lorentz_lorentz_neg {a : ℝ} (ha : |a| < 1) (p : E3 × ℝ) :
    lorentz a (lorentz (-a) p) = p := by
  have := lorentz_neg_lorentz (a := -a) (by rwa [abs_neg]) p
  rwa [neg_neg] at this

/-- The boost is injective. -/
theorem lorentz_injective {a : ℝ} (ha : |a| < 1) : Function.Injective (lorentz a) :=
  Function.LeftInverse.injective (g := lorentz (-a)) (lorentz_neg_lorentz ha)

/-- The boost is a bijection of space-time. -/
theorem lorentz_bijective {a : ℝ} (ha : |a| < 1) : Function.Bijective (lorentz a) :=
  ⟨lorentz_injective ha, lorentz_surjective ha⟩

/-- **The Lorentz boost as a continuous linear automorphism of space-time** (the source's
"invertible linear change of spacetime coordinates"), with inverse the boost of parameter `−a`. -/
noncomputable def lorentzEquiv (a : ℝ) (ha : |a| < 1) : (E3 × ℝ) ≃L[ℝ] (E3 × ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (lorentz a) (lorentz (-a))
    (ContinuousLinearMap.ext fun p ↦
      (ContinuousLinearMap.comp_apply _ _ p).trans (lorentz_lorentz_neg ha p))
    (ContinuousLinearMap.ext fun p ↦
      (ContinuousLinearMap.comp_apply _ _ p).trans (lorentz_neg_lorentz ha p))

@[simp]
theorem lorentzEquiv_apply (a : ℝ) (ha : |a| < 1) (p : E3 × ℝ) :
    lorentzEquiv a ha p = lorentz a p := rfl

@[simp]
theorem lorentzEquiv_symm_apply (a : ℝ) (ha : |a| < 1) (p : E3 × ℝ) :
    (lorentzEquiv a ha).symm p = lorentz (-a) p := rfl

/-- `γ r = r / √(1 − a²)`: the Lorentz factor as a division. -/
theorem lorentzFactor_mul (a r : ℝ) : lorentzFactor a * r = r / Real.sqrt (1 - a ^ 2) := by
  rw [lorentzFactor]; ring

/-- **Coordinate characterisation of the boost**: if `(y, s)` satisfies the textbook formulas
`s = (t − a x₁)/√(1 − a²)`, `y₁ = (x₁ − a t)/√(1 − a²)`, `y₂ = x₂`, `y₃ = x₃`, then
`(y, s) = lorentz a (x, t)`. -/
theorem lorentz_eq_of_coords (a : ℝ) {x y : E3} {t s : ℝ}
    (hs : s = (t - a * x 0) / Real.sqrt (1 - a ^ 2))
    (hy0 : y 0 = (x 0 - a * t) / Real.sqrt (1 - a ^ 2)) (hy1 : y 1 = x 1) (hy2 : y 2 = x 2) :
    lorentz a (x, t) = (y, s) := by
  obtain ⟨h1, h2, h3, h4⟩ := lorentz_coords a x t
  refine Prod.ext ?_ (by rw [h1, lorentzFactor_mul, hs])
  ext i
  fin_cases i
  · exact h2.trans (by rw [lorentzFactor_mul]; exact hy0.symm)
  · exact h3.trans hy1.symm
  · exact h4.trans hy2.symm

end LorentzEquiv

end Wave
