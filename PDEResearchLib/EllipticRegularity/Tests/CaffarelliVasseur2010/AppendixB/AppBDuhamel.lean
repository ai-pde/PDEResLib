import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDuhamelFinal

/-!
# Appendix B: the Duhamel formula for weak solutions

Let `θ` be a weak solution (`IsWeakSolution`) of `∂ₜθ + div(uθ) + Λθ = 0` on every `(0, T)`, and let
`θ`, `u` have bounded `α`-Hölder (continuous) representatives `g`, `w` on `[t₁, ∞) × ℝᴺ`. Then for
every frame velocity `c`, every constant `a` and every `p = (t, x)` with `t > t₁`,

  `g(p) = (P_{t−t₁} ∗ g(t₁))(x − (t − t₁)c)`
    `− ∫_{t₁}^t ∇ₓP_{t−s} ∗ ((g − a)(w − c))(s) (x − (t − s)c) ds`.

This is Duhamel's formula for `∂ₜ + c·∇ + Λ` (fundamental solution `P_t(x − ct)`) with source
`−div((w − c)θ)`; the constant `a` can be subtracted because `div w = 0`.
Proof route: `Λ` has symbol `2π|ξ|` in Mathlib's Fourier convention (`fracLap` is
`−∂_z|_{z=0} P_z ∗ ·` since `lapConst N` is the Poisson-kernel constant), so `P_t` is the semigroup
of `∂ₜ + Λ`; test the weak formulation with `φ(s, x) = (P_{t−s} ∗ ψ)(x − (t − s)c)`
(cut off in space and smoothed in time), or argue by uniqueness on the Fourier side.
-/

open MeasureTheory Set

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Duhamel's formula** in the Galilean frame `c`, with the constant `a` subtracted. -/
theorem eq_freeTerm_sub_duhamelTerm (hN : 1 ≤ N) {θ : ℝ → E → ℝ} {u : ℝ → E → E}
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T)
    {t₁ α C : ℝ} (ht₁ : 0 < t₁) (hα : 0 < α) (hα1 : α < 1)
    {g : ℝ × E → ℝ} {w : ℝ × E → E} (hgc : Continuous g) (hwc : Continuous w)
    (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C) (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x))
    (c : E) (a : ℝ) (p : ℝ × E) (hp : t₁ < p.1) :
    g p = freeTerm (fun x => g (t₁, x)) t₁ c p -
      duhamelTerm (fun q => (g q - a) • (w q - c)) t₁ c p := by
  obtain ⟨t, x⟩ := p
  have ht : t₁ < t := hp
  have hgt : Continuous fun x => g (t, x) := hgc.comp (continuous_const.prodMk continuous_id)
  have hF := continuous_freeTerm hgc hg ht c
  have hD := continuous_duhamelTerm hgc hwc hg hw hα hα1 ht a c
  set Φ : E → ℝ := fun x => g (t, x) - freeTerm (fun x => g (t₁, x)) t₁ c (t, x) +
    duhamelTerm (Gfun g w a c) t₁ c (t, x) with hΦ
  have hΦc : Continuous Φ := (hgt.sub hF).add hD
  have h := PDEResLib.TestFunctionPairing.eq_zero_of_integral_mul_eq_zero_of_continuousOn
    (μ := volume) isOpen_univ hΦc.continuousOn (fun ψ hψ hψc _ => ?_) x (mem_univ x)
  · simp only [hΦ] at h
    show g (t, x) =
      freeTerm (fun x => g (t₁, x)) t₁ c (t, x) - duhamelTerm (Gfun g w a c) t₁ c (t, x)
    linarith
  · have hpair := pairing_identity hN hsol ht₁ hgc hwc hg hw hα hα1 hθg huw hψ hψc a c ht
    have hi : ∀ {f : E → ℝ}, Continuous f → Integrable fun x => ψ x * f x := fun hf =>
      (hψ.continuous.mul hf).integrable_of_hasCompactSupport hψc.mul_right
    simp only [hΦ, mul_add, mul_sub]
    rw [integral_add
      (f := fun x => ψ x * g (t, x) - ψ x * freeTerm (fun x => g (t₁, x)) t₁ c (t, x))
      ((hi hgt).sub (hi hF)) (hi hD), integral_sub (hi hgt) (hi hF)]
    simp only [mul_comm (ψ _) (g _)] at hpair ⊢
    linarith

end CaffarelliVasseur2010
