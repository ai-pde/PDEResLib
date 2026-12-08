import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Involution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! # The velocity Leibniz rule in relative-velocity coordinates

At fixed relative velocity and angle, all three arguments of the
collision integrand are translates of the same test-velocity variable.
Integration by parts therefore differentiates all three arguments,
including the Maxwellian factor.

## Main definitions

* `testedTranslatedProduct a b c f g m h = ∫ f(v + a) g(v + b) m(v + c) h(v) dv`.
* `relativeTestedCollision u σ f g m h`: the gain-minus-loss difference of two such products,
  with shifts given by the post-collisional velocities of `(0, -u, σ)` and by the incoming ones.

## Main results

* `testedTranslatedProduct_lineDeriv_test`: integration by parts,
  `-∫ F (∂_e h) = ∫ (∂_e F) h` with the product rule on the three translated factors.
* `relativeTestedCollision_lineDeriv_test`: the same identity for the collision increment.

These identities, integrated over `(u, σ)`, give the velocity Leibniz rule (4.4) of [AMUXY12] in
`CutoffVelocityLeibniz`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib
open scoped SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Ω" => sphere (0 : V) 1

/-- Testing a product of three translated velocity fields against the fourth field. -/
def testedTranslatedProduct (a b c : V) (f g m h : S) : ℝ :=
  ∫ v : V, (f (v + a) * g (v + b) * m (v + c)) * h v

/-- The three translated factors are bounded, and the test is integrable. -/
theorem integrable_translatedProduct (a b c : V) (f g m h : S) :
    Integrable (fun v : V => (f (v + a) * g (v + b) * m (v + c)) * h v) volume := by
  have hm : Measurable (fun v : V => f (v + a) * g (v + b) * m (v + c)) :=
    (((f.continuous.comp (continuous_id.add continuous_const)).mul
      (g.continuous.comp (continuous_id.add continuous_const))).mul
      (m.continuous.comp (continuous_id.add continuous_const))).measurable
  exact h.integrable.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 f *
    SchwartzMap.seminorm ℝ 0 0 g * SchwartzMap.seminorm ℝ 0 0 m) hm.aestronglyMeasurable
    (ae_of_all _ fun v => by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (SchwartzMap.norm_le_seminorm ℝ f _) (SchwartzMap.norm_le_seminorm ℝ g _)
          (norm_nonneg _) (apply_nonneg _ _)) (norm_nonneg _) |>.trans
        (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ m _)
          (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))))

/-- A directional derivative of the translated product can fall on any of its three factors. -/
private theorem fderiv_translatedProduct (a b c e : V) (f g m : S) (v : V) :
    fderiv ℝ (fun w : V => f (w + a) * g (w + b) * m (w + c)) v e =
      (∂_{e} f) (v + a) * g (v + b) * m (v + c) +
      f (v + a) * (∂_{e} g) (v + b) * m (v + c) +
      f (v + a) * g (v + b) * (∂_{e} m) (v + c) := by
  let F (w : V) := f (w + a)
  let G (w : V) := g (w + b)
  let M (w : V) := m (w + c)
  have hF : Differentiable ℝ F := f.differentiable.comp (differentiable_id.add_const a)
  have hG : Differentiable ℝ G := g.differentiable.comp (differentiable_id.add_const b)
  have hM : Differentiable ℝ M := m.differentiable.comp (differentiable_id.add_const c)
  have hF' : fderiv ℝ F v = fderiv ℝ f (v + a) := fderiv_comp_add_right a
  have hG' : fderiv ℝ G v = fderiv ℝ g (v + b) := fderiv_comp_add_right b
  have hM' : fderiv ℝ M v = fderiv ℝ m (v + c) := fderiv_comp_add_right c
  change fderiv ℝ ((F * G) * M) v e = _
  rw [fderiv_mul (hF.mul hG).differentiableAt hM.differentiableAt,
    fderiv_mul hF.differentiableAt hG.differentiableAt, hF', hG', hM']
  simp only [add_apply, smul_apply, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    Pi.mul_apply, F, G, M]
  ring

/-- The tested velocity derivative for a fixed relative velocity and angle. -/
theorem testedTranslatedProduct_lineDeriv_test (a b c e : V) (f g m h : S) :
    -testedTranslatedProduct a b c f g m (∂_{e} h) =
      testedTranslatedProduct a b c (∂_{e} f) g m h +
        testedTranslatedProduct a b c f (∂_{e} g) m h +
        testedTranslatedProduct a b c f g (∂_{e} m) h := by
  let F (v : V) := f (v + a) * g (v + b) * m (v + c)
  let f₁ (v : V) := ((∂_{e} f) (v + a) * g (v + b) * m (v + c)) * h v
  let g₁ (v : V) := (f (v + a) * (∂_{e} g) (v + b) * m (v + c)) * h v
  let m₁ (v : V) := (f (v + a) * g (v + b) * (∂_{e} m) (v + c)) * h v
  have hf := integrable_translatedProduct a b c (∂_{e} f) g m h
  have hg := integrable_translatedProduct a b c f (∂_{e} g) m h
  have hm := integrable_translatedProduct a b c f g (∂_{e} m) h
  have hR (v : V) : fderiv ℝ F v e * h v = (f₁ v + g₁ v) + m₁ v := by
    rw [fderiv_translatedProduct, add_mul, add_mul]
  have hI : Integrable (fun v : V => fderiv ℝ F v e * h v) volume :=
    ((hf.add hg).add hm).congr (ae_of_all _ fun v => (hR v).symm)
  have hJ : Integrable (fun v : V => F v * fderiv ℝ h v e) volume := by
    simpa only [F, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      integrable_translatedProduct a b c f g m (∂_{e} h)
  have hF : Differentiable ℝ F := by
    unfold F
    exact ((f.differentiable.comp (differentiable_id.add_const a)).mul
      (g.differentiable.comp (differentiable_id.add_const b))).mul
      (m.differentiable.comp (differentiable_id.add_const c))
  have hParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hI hJ (integrable_translatedProduct a b c f g m h)
    (fun v _ => hF v) (fun v _ => h.differentiable v)
  unfold testedTranslatedProduct
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at hParts ⊢
  change -(∫ v : V, F v * fderiv ℝ h v e) = (∫ v : V, f₁ v) + (∫ v : V, g₁ v) + ∫ v : V, m₁ v
  rw [hParts, neg_neg]
  simp_rw [hR]
  have hf' : Integrable f₁ volume := hf
  have hg' : Integrable g₁ volume := hg
  have hm' : Integrable m₁ volume := hm
  calc
    _ = (∫ v : V, (f₁ + g₁) v) + ∫ v : V, m₁ v := integral_add' (hf'.add hg') hm'
    _ = _ := congrArg (· + ∫ v : V, m₁ v) (integral_add' hf' hg')

/-- The gain-minus-loss velocity integrand after fixing the incoming relative
velocity and direction. Center-velocity translation acts on all three fields. -/
def relativeTestedCollision (u : V) (σ : Ω) (f g m h : S) : ℝ :=
  testedTranslatedProduct (postVelStar 0 (-u) σ) (postVel 0 (-u) σ) (-u) f g m h -
    testedTranslatedProduct (-u) 0 (-u) f g m h

/-- The tested directional Leibniz identity for the collision increment.
In particular the background Maxwellian must be differentiated as a third argument. -/
theorem relativeTestedCollision_lineDeriv_test (u : V) (σ : Ω) (e : V) (f g m h : S) :
    -relativeTestedCollision u σ f g m (∂_{e} h) =
      relativeTestedCollision u σ (∂_{e} f) g m h +
      relativeTestedCollision u σ f (∂_{e} g) m h +
      relativeTestedCollision u σ f g (∂_{e} m) h := by
  rw [relativeTestedCollision, neg_sub, ← neg_sub_neg,
    testedTranslatedProduct_lineDeriv_test, testedTranslatedProduct_lineDeriv_test]
  unfold relativeTestedCollision
  ring

end KineticTheory.Boltzmann.AMUXY.JFA
