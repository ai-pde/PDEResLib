import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Extension of bounded trilinear maps from dense linear images
-/

noncomputable section

namespace PDEResLib

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module ℝ X] [Module ℝ Y] [Module ℝ Z]
variable {A B C T : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
  [NormedAddCommGroup C] [NormedAddCommGroup T] [NormedSpace ℝ A] [NormedSpace ℝ B]
  [NormedSpace ℝ C] [NormedSpace ℝ T] [CompleteSpace T]

/-- A bilinear map bounded in the norm induced by a dense inclusion extends continuously in its
second argument and retains each pointwise norm bound. -/
private theorem exists_extend_bilinear_right
    (f : X →ₗ[ℝ] Y →ₗ[ℝ] T) (j : Y →ₗ[ℝ] B) (hj : DenseRange j)
    (h : ∀ x, ∃ b : ℝ, ∀ y, ‖f x y‖ ≤ b * ‖j y‖) :
    ∃ F : X →ₗ[ℝ] B →L[ℝ] T, (∀ x y, F x (j y) = f x y) ∧
      ∀ x (b : ℝ), 0 ≤ b → (∀ y, ‖f x y‖ ≤ b * ‖j y‖) → ‖F x‖ ≤ b := by
  let G (x : X) := (f x).extendOfNorm j
  have hG (x : X) (y : Y) : G x (j y) = f x y := LinearMap.extendOfNorm_eq hj (h x) y
  let F : X →ₗ[ℝ] B →L[ℝ] T :=
    { toFun := G
      map_add' := fun x x' ↦ by
        apply ContinuousLinearMap.ext
        intro b
        exact congrFun (hj.equalizer (G (x + x')).continuous (G x + G x').continuous
          (funext fun y ↦ by simp only [Function.comp_apply, add_apply,
            hG, map_add, LinearMap.add_apply])) b
      map_smul' := fun r x ↦ by
        apply ContinuousLinearMap.ext
        intro b
        exact congrFun (hj.equalizer (G (r • x)).continuous (r • G x).continuous
          (funext fun y ↦ by simp only [Function.comp_apply, smul_apply,
            hG, map_smul, LinearMap.smul_apply])) b }
  exact ⟨F, hG, fun x b hb hbound ↦ LinearMap.opNorm_extendOfNorm_le hj hb hbound⟩

set_option maxSynthPendingDepth 4 in
set_option synthInstance.maxSize 1024 in
/-- A trilinear map bounded in three norms induced by dense linear maps has a continuous
trilinear extension. The bound carries over with the same constant. -/
theorem exists_extend_trilinear_of_bound
    (f : X →ₗ[ℝ] Y →ₗ[ℝ] Z →ₗ[ℝ] T)
    (i : X →ₗ[ℝ] A) (j : Y →ₗ[ℝ] B) (k : Z →ₗ[ℝ] C)
    (hi : DenseRange i) (hj : DenseRange j) (hk : DenseRange k)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ x y z, ‖f x y z‖ ≤ D * ‖i x‖ * ‖j y‖ * ‖k z‖) :
    ∃ F : A →L[ℝ] B →L[ℝ] C →L[ℝ] T,
      (∀ a b c, ‖F a b c‖ ≤ D * ‖a‖ * ‖b‖ * ‖c‖) ∧
      ∀ x y z, F (i x) (j y) (k z) = f x y z := by
  have hinner (x : X) : ∃ G : B →L[ℝ] C →L[ℝ] T,
      ‖G‖ ≤ D * ‖i x‖ ∧ ∀ y z, G (j y) (k z) = f x y z := by
    obtain ⟨g, hg, hgb⟩ := exists_extend_bilinear_right (f x) k hk
      (fun y ↦ ⟨D * ‖i x‖ * ‖j y‖, h x y⟩)
    have hb (y : Y) : ‖g y‖ ≤ (D * ‖i x‖) * ‖j y‖ :=
      hgb y _ (by positivity) (h x y)
    exact ⟨g.extendOfNorm j, LinearMap.opNorm_extendOfNorm_le hj (by positivity) hb,
      fun y z ↦ by rw [LinearMap.extendOfNorm_eq hj ⟨D * ‖i x‖, hb⟩, hg]⟩
  choose G hGnorm hGeq using hinner
  have heq {u v : B →L[ℝ] C →L[ℝ] T}
      (he : ∀ y z, u (j y) (k z) = v (j y) (k z)) : u = v := by
    have hb : ∀ y, u (j y) = v (j y) := by
      intro y
      apply ContinuousLinearMap.ext
      intro c
      exact congrFun (hk.equalizer (u (j y)).continuous (v (j y)).continuous
        (funext (he y))) c
    apply ContinuousLinearMap.ext
    intro b
    exact congrFun (hj.equalizer u.continuous v.continuous (funext hb)) b
  let g : X →ₗ[ℝ] B →L[ℝ] C →L[ℝ] T :=
    { toFun := G
      map_add' := fun x x' ↦ heq fun y z ↦ by
        simp only [add_apply, hGeq, map_add, LinearMap.add_apply]
      map_smul' := fun r x ↦ heq fun y z ↦ by
        simp only [smul_apply, hGeq, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hg : ∀ x, ‖g x‖ ≤ D * ‖i x‖ := hGnorm
  letI : IsBoundedSMul ℝ (B →L[ℝ] C →L[ℝ] T) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := B →L[ℝ] C →L[ℝ] T)
  let F : A →L[ℝ] B →L[ℝ] C →L[ℝ] T :=
    LinearMap.extendOfNorm (σ₁₂ := RingHom.id ℝ) g i
  refine ⟨F, ?_, fun x y z ↦ ?_⟩
  · intro a b c
    have hF : ‖F a‖ ≤ D * ‖a‖ := LinearMap.norm_extendOfNorm_apply_le (f := g) hi D hg a
    calc
      _ ≤ ‖F a b‖ * ‖c‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖F a‖ * ‖b‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ _ := by gcongr
  · change (g.extendOfNorm i (i x)) (j y) (k z) = _
    rw [LinearMap.extendOfNorm_eq (f := g) hi ⟨D, hg⟩]
    exact hGeq x y z

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module ℝ X] [Module ℝ Y]
  [Module ℝ Z] [CompleteSpace T] in
/-- Agreement on the three dense images determines a continuous trilinear map. -/
theorem trilinear_eq_of_dense
    (i : X → A) (j : Y → B) (k : Z → C)
    (hi : DenseRange i) (hj : DenseRange j) (hk : DenseRange k)
    {F G : A →L[ℝ] B →L[ℝ] C →L[ℝ] T}
    (h : ∀ x y z, F (i x) (j y) (k z) = G (i x) (j y) (k z)) : F = G := by
  have hₖ (x : X) (y : Y) : F (i x) (j y) = G (i x) (j y) :=
    ContinuousLinearMap.ext fun c ↦ congrFun
      (hk.equalizer (F (i x) (j y)).continuous (G (i x) (j y)).continuous
        (funext (h x y))) c
  have hⱼ (x : X) : F (i x) = G (i x) :=
    ContinuousLinearMap.ext fun b ↦ congrFun
      (hj.equalizer (F (i x)).continuous (G (i x)).continuous (funext (hₖ x))) b
  exact ContinuousLinearMap.ext fun a ↦ congrFun
    (hi.equalizer F.continuous G.continuous (funext hⱼ)) a

end PDEResLib
