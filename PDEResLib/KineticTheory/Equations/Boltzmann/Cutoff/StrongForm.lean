import PDEResLib.KineticTheory.Equations.Boltzmann.CollisionGeometry.Involution
import PDEResLib.KineticTheory.Equations.Boltzmann.WeakForm

/-!
# Strong and weak forms of the cutoff Boltzmann operator

When the loss term converges absolutely,

  `∫∫∫ B(v − v⋆, σ) |f(v⋆)| |g(v)| dσ dv⋆ dv < ∞`,

the strong form `Q(f, g) = Q⁺(f, g) − g · L f` (`Cutoff.collision`) tested against a bounded
continuous `φ` is the naive weak form `Cutoff.weakCollision`: the gain term is moved onto the test
function by the pre/post-collisional exchange (`integral_comp_collisionPair_eq`),

  `∫ Q⁺(f, g) φ dv = ∫∫∫ B f(v⋆′) g(v′) φ(v) = ∫∫∫ B f(v⋆) g(v) φ(v′)`.

Under Grad's cutoff the naive weak form is the cancellation form `weakCollision`
(`weakCollision_eq_cutoff_weakCollision`), so all three agree
(`weakCollision_eq_integral_collision`).

## Main statements

* `integral_collision_smul_eq_cutoff_weakCollision`: `∫ Q(f, g) φ = ⟨Q(f, g), φ⟩` (naive form);
* `weakCollision_eq_integral_collision`: the same for the cancellation form under Grad's cutoff.

The hypotheses are measurability of `Φ`, `b`, `f`, `g` and the absolute convergence of the loss
term; Grad's cutoff is needed only for the comparison with the cancellation form. The
integrability is the natural one for the cutoff operator (e.g. `∫ b < ∞` and
`f, g ∈ L¹` with `∫∫ |f(v⋆)| |g(v)| Φ(|v − v⋆|) < ∞`).
-/

open MeasureTheory Real Set Metric Function
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.Cutoff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Strong form = weak form** for the cutoff operator: when the loss term converges absolutely,
`∫ Q(f, g)(v) φ(v) dv = ∫∫∫ B f(v⋆) g(v) (φ(v′) − φ(v))` for bounded continuous `φ`. -/
theorem integral_collision_smul_eq_cutoff_weakCollision {K : CollisionKernel d}
    (hk : Measurable K.kin) (hb : Measurable K.ang) {f g : Vel d → ℝ} (hf : Measurable f)
    (hg : Measurable g) {φ : Vel d → E} (hφ : Continuous φ) {C : ℝ} (hφC : ∀ v, ‖φ v‖ ≤ C)
    (hint : Integrable (fun x : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      K.B (x.1.1 - x.1.2) x.2 * f x.1.2 * g x.1.1)
      (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d))) :
    ∫ v, collision K f g v • φ v = weakCollision K f g φ := by
  -- the three integrands on `(((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d))`
  set Fl : (Vel d × Vel d) × sphere (0 : Vel d) 1 → E := fun x =>
    (K.B (x.1.1 - x.1.2) x.2 * f x.1.2 * g x.1.1) • φ x.1.1
  set Fp : (Vel d × Vel d) × sphere (0 : Vel d) 1 → E := fun x =>
    (K.B (x.1.1 - x.1.2) x.2 * f x.1.2 * g x.1.1) • φ (postVel x.1.1 x.1.2 x.2)
  set Fg : (Vel d × Vel d) × sphere (0 : Vel d) 1 → E := fun x =>
    (K.B (x.1.1 - x.1.2) x.2 * f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) •
      φ x.1.1
  have hbound : ∀ {a : (Vel d × Vel d) × sphere (0 : Vel d) 1 → Vel d}, Continuous a →
      Integrable (fun x => (K.B (x.1.1 - x.1.2) x.2 * f x.1.2 * g x.1.1) • φ (a x))
        (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) :=
    fun ha => hint.smul_bdd C (hφ.comp ha).aestronglyMeasurable (ae_of_all _ fun x => hφC _)
  have hFl : Integrable Fl (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) :=
    hbound (a := fun x => x.1.1) (by fun_prop)
  have hFp : Integrable Fp (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) :=
    hbound (a := fun x => postVel x.1.1 x.1.2 x.2) (by fun_prop)
  -- the exchange
  set Ψ : (Vel d × Vel d) × (Vel d × Vel d) → E := fun p => (f p.2.2 * g p.2.1) • φ p.1.1
  have hΨ : StronglyMeasurable Ψ :=
    ((hf.comp (measurable_snd.comp measurable_snd)).mul
      (hg.comp (measurable_fst.comp measurable_snd))).stronglyMeasurable.smul
      (hφ.comp (continuous_fst.comp continuous_fst)).stronglyMeasurable
  have hg' : ∀ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
      K.B (x.1.1 - x.1.2) x.2 • Ψ (collisionPair x) = Fg x := fun x => by
    simp only [Ψ, Fg, collisionPair, smul_smul, mul_assoc]
  have hp' : ∀ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
      K.B (x.1.1 - x.1.2) x.2 • Ψ (collisionPair x).swap = Fp x := fun x => by
    simp only [Ψ, Fp, collisionPair, Prod.swap, smul_smul, mul_assoc]
  have hFg : Integrable Fg (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) := by
    have h := (integrable_comp_collisionPair_iff K hk hb hΨ).2
      ((integrable_collisionMeasure_iff K hk hb).2 (hFp.congr (ae_of_all _ fun x => (hp' x).symm)))
    exact ((integrable_collisionMeasure_iff K hk hb).1 h).congr (ae_of_all _ hg')
  have hexch : ∫ x, Fg x ∂(((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) =
      ∫ x, Fp x ∂(((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) := by
    rw [← integral_congr_ae (ae_of_all _ hg'), ← integral_congr_ae (ae_of_all _ hp'),
      ← integral_collisionMeasure K hk hb, ← integral_collisionMeasure K hk hb,
      integral_comp_collisionPair_eq K hk hb hΨ]
  -- the gain and loss terms as triple integrals
  have hgain : ∀ v, gain K f g v • φ v = ∫ vs, ∫ σ, Fg ((v, vs), σ) ∂(sphereMeasure d) := by
    intro v
    rw [gain, ← integral_smul_const]
    refine integral_congr_ae (ae_of_all _ fun vs => ?_)
    simp only
    rw [← integral_smul_const]
  have hloss : ∀ v, (g v * collisionFreq K f v) • φ v =
      ∫ vs, ∫ σ, Fl ((v, vs), σ) ∂(sphereMeasure d) := by
    intro v
    rw [collisionFreq, ← integral_const_mul, ← integral_smul_const]
    refine integral_congr_ae (ae_of_all _ fun vs => ?_)
    simp only
    rw [← integral_const_mul, ← integral_smul_const]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [Fl]
    ring_nf
  have hw : weakCollision K f g φ = ∫ v, ∫ vs, ∫ σ, (Fp ((v, vs), σ) - Fl ((v, vs), σ))
      ∂(sphereMeasure d) := by
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs =>
      integral_congr_ae (ae_of_all _ fun σ => ?_)))
    simp only [Fp, Fl, smul_sub]
  have hgl : ∀ v, collision K f g v • φ v =
      (∫ vs, ∫ σ, Fg ((v, vs), σ) ∂(sphereMeasure d)) -
        ∫ vs, ∫ σ, Fl ((v, vs), σ) ∂(sphereMeasure d) :=
    fun v => by rw [collision, sub_smul, hgain, hloss]
  rw [integral_congr_ae (ae_of_all _ hgl), hw,
    integral_sub (integrable_integral_integral_of_integrable_prod hFg)
      (integrable_integral_integral_of_integrable_prod hFl),
    integral_integral_integral_eq_integral_prod hFg,
    integral_integral_integral_eq_integral_prod hFl,
    integral_integral_integral_eq_integral_prod (F := fun x => Fp x - Fl x) (hFp.sub hFl),
    integral_sub hFp hFl, hexch]

/-- **Cutoff consistency with the strong form**: under Grad's cutoff, the cancellation form of the
weak form is the strong form `Q(f, g) = Q⁺(f, g) − g · L f` tested against `φ`. -/
theorem weakCollision_eq_integral_collision {K : CollisionKernel d} (hK : IsGradCutoff K)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {f g : Vel d → ℝ} (hf : Measurable f)
    (hg : Measurable g) {φ : Vel d → E} (hφ : Continuous φ) {C : ℝ} (hφC : ∀ v, ‖φ v‖ ≤ C)
    (hint : Integrable (fun x : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      K.B (x.1.1 - x.1.2) x.2 * f x.1.2 * g x.1.1)
      (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d))) :
    Boltzmann.weakCollision K f g φ = ∫ v, collision K f g v • φ v := by
  rw [weakCollision_eq_cutoff_weakCollision hK hφ,
    integral_collision_smul_eq_cutoff_weakCollision hk hb hf hg hφ hφC hint]

end KineticTheory.Boltzmann.Cutoff
