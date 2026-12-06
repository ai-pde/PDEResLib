import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBSteps
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBRiesz
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.EnergyInequality.UniformBound

/-!
# Caffarelli–Vasseur, Appendix B: higher regularity (Theorem 10)

A weak solution of the quasi-geostrophic equation that is bounded and `C^α` on `[t₀, ∞) × ℝᴺ` for
every `t₀ > 0` is `C^{1,β}` on `(t₀, ∞) × ℝᴺ` for every `β < 1` and `t₀ > 0`, hence classical.

Proof: Duhamel's formula `θ = P(t) ∗ θ₀ − g`, `g = ∫ P(t − s) ∗ div(uθ)`, with `P` the Poisson
kernel (the fundamental solution of `∂ₜ + Λ`); after a Galilean change of variables and subtracting
`θ(y₀)`, `u(y₀)`, the bound `|uθ(y₁)| ≤ |y₁ − y₀|^{2α}` and the cancellations of `∇ₓP̃` give
`C^{2α}`; bootstrapping to `C^α` for all `α < 1`, then second-order increments give `C^{1,β}`.

Assembly (files `AppB*.lean`):
* `appB_L2_uniform` (`EnergyInequality/UniformBound`) — `sup_t ‖θ(t)‖₂ < ∞` (the Lean hypothesis only gives
  `L^∞(0, T; L²)` for each `T`; the paper assumes `L^∞(0, ∞; L²)`);
* `appB_velocity_holder` (`AppBRiesz`) — `u = A R θ` inherits a bounded `C^{α'}` representative,
  `α' < α`;
* `qg_step` — `appB_velocity_holder` + `appB_holder_step` (`AppBSteps`): `C^a ⇒ C^b`, `b ≤ 5a/4`;
* iterate from `C^{α₀}` on `[t₀/2, ∞)` up to `C^{(3+β)/4}` on `[s_k, ∞)`, `s_k < t₀`, then
  `appB_c1beta_step` with exponent `(5 + 3β)/8 > (1 + β)/2`.
-/

open MeasureTheory

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- One bootstrap step for the QG system: `C^a` (`a < 1`) on `[t₁, ∞)` gives `C^b` on `[t₂, ∞)` for
`b ≤ 5a/4`, `b < 1` (velocity `C^{9a/10}` by Riesz, then `C^{b/2} ⇒ C^b` by `appB_holder_step`). -/
theorem qg_step (hN : 1 ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) {θ : ℝ → E → ℝ} {u : ℝ → E → E}
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (hu : IsQGVelocity A θ u) {K : ℝ}
    (hL2 : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal (θ t x ^ 2) ≤ ENNReal.ofReal K)
    {t₁ t₂ a C : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂) (ha : 0 < a) (ha1 : a < 1)
    (hθ : HolderRepr θ t₁ a C) {b : ℝ} (hb : 0 < b) (hba : b ≤ 5 * a / 4) (hb1 : b < 1) :
    ∃ C' : ℝ, HolderRepr θ t₂ b C' := by
  obtain ⟨Cu, hU⟩ := appB_velocity_holder hN A hu hθ ha ha1 (fun t ht => hL2 t (by linarith))
    (α' := 9 * a / 10) (by positivity) (by linarith)
  have hθ' := (hθ.mono_exp (α' := b / 2) (by positivity) (by linarith)).mono_const
    (le_max_left (2 * C) (2 * Cu))
  have hU' := (hU.mono_exp (α' := b / 2) (by positivity) (by linarith)).mono_const
    (le_max_right (2 * C) (2 * Cu))
  obtain ⟨C', h⟩ := appB_holder_step hN hsol ht₁ ht (by positivity) (by linarith) hθ' hU'
  exact ⟨C', by rwa [show 2 * (b / 2) = b by ring] at h⟩

variable (N) in
/-- **Theorem 10** (Caffarelli–Vasseur, Appendix B): `C^α` solutions are `C^{1,β}`. -/
theorem theorem10 (hN : 2 ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A)
    (θ : ℝ → E → ℝ) (u : ℝ → E → E)
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (hu : IsQGVelocity A θ u)
    (hreg : ∀ t₀ : ℝ, 0 < t₀ → ∃ α C : ℝ, 0 < α ∧ ∃ g : ℝ × E → ℝ,
      (∀ p ∈ Set.Ici t₀ ×ˢ (Set.univ : Set E), |g p| ≤ C) ∧
      (∀ p ∈ Set.Ici t₀ ×ˢ (Set.univ : Set E), ∀ q ∈ Set.Ici t₀ ×ˢ (Set.univ : Set E),
        |g p - g q| ≤ C * dist p q ^ α) ∧
      ∀ t, t₀ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (t₀ : ℝ) (ht₀ : 0 < t₀) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, ∃ g : ℝ × E → ℝ,
      ContDiffOn ℝ 1 g (Set.Ioi t₀ ×ˢ Set.univ) ∧
      (∀ p ∈ Set.Ioi t₀ ×ˢ (Set.univ : Set E), ∀ q ∈ Set.Ioi t₀ ×ˢ (Set.univ : Set E),
        ‖fderiv ℝ g p - fderiv ℝ g q‖ ≤ C * dist p q ^ β) ∧
      ∀ t, t₀ < t → θ t =ᵐ[volume] fun x => g (t, x) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨K, hK⟩ := appB_L2_uniform hN A hA θ u hsol hu hreg
  -- the initial regularity on `[t₀/2, ∞)`
  obtain ⟨α₀, C₀, hα₀, g₀, hb, hh, hae⟩ := hreg (t₀ / 2) (by positivity)
  have h0 : HolderRepr θ (t₀ / 2) α₀ C₀ :=
    ⟨g₀, ⟨fun p hp => by rw [Real.norm_eq_abs]; exact hb p hp,
      fun p hp q hq => by rw [Real.norm_eq_abs]; exact hh p hp q hq⟩, hae⟩
  -- exponents `m k = min(α₀ (5/4)^k, a)` and times `s k ↑ 3t₀/4`
  set a : ℝ := (3 + β) / 4 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [ha]; linarith
  set m : ℕ → ℝ := fun k => min (α₀ * (5 / 4) ^ k) a with hm
  have hm_pos : ∀ k, 0 < m k := fun k => lt_min (by positivity) ha0
  have hm_lt : ∀ k, m k < 1 := fun k => (min_le_right _ _).trans_lt ha1
  have hm_le : ∀ k, m (k + 1) ≤ 5 * m k / 4 := fun k => by
    simp only [hm]
    rcases le_total (α₀ * (5 / 4) ^ k) a with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (le_of_eq (by ring))
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  set s : ℕ → ℝ := fun k => t₀ * (3 / 4 - (1 / 2) ^ k / 4) with hs
  have hpow : ∀ k : ℕ, 0 < ((1 : ℝ) / 2) ^ k ∧ ((1 : ℝ) / 2) ^ k ≤ 1 := fun k =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hs_pos : ∀ k, 0 < s k := fun k => by
    have := (hpow k).2; simp only [hs]; nlinarith
  have hs_lt : ∀ k, s k < s (k + 1) := fun k => by
    have := (hpow k).1; simp only [hs, pow_succ]; nlinarith
  have hs_t0 : ∀ k, s k < t₀ := fun k => by
    have := (hpow k).1; simp only [hs]; nlinarith
  have iter : ∀ k : ℕ, ∃ C, HolderRepr θ (s k) (m k) C := by
    intro k
    induction k with
    | zero =>
      have hs0 : s 0 = t₀ / 2 := by simp only [hs, pow_zero]; ring
      rw [hs0]
      exact ⟨2 * C₀, h0.mono_exp (α' := m 0) (hm_pos 0).le
        (by simp only [hm, pow_zero, mul_one]; exact min_le_left _ _)⟩
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih
      exact qg_step hN1 A hsol hu hK (hs_pos k) (hs_lt k) (hm_pos k) (hm_lt k) hC (hm_pos (k + 1))
        (hm_le k) (hm_lt (k + 1))
  -- after finitely many steps the exponent is `a`
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (a / α₀) (by norm_num : (1 : ℝ) < 5 / 4)
  have hmk : m k = a := min_eq_right (by rw [div_lt_iff₀ hα₀] at hk; linarith)
  obtain ⟨C, hC⟩ := iter k
  rw [hmk] at hC
  -- the last step with exponent `α' = (5 + 3β)/8 ∈ ((1 + β)/2, a)`
  set α' : ℝ := (5 + 3 * β) / 8 with hα'
  obtain ⟨Cu, hU⟩ := appB_velocity_holder hN1 A hu hC ha0 ha1
    (fun t ht => hK t ((hs_pos k).trans_le ht)) (α' := α') (by positivity) (by rw [hα', ha]; linarith)
  have hθ' := (hC.mono_exp (α' := α') (by positivity) (by rw [hα', ha]; linarith)).mono_const
    (le_max_left (2 * C) Cu)
  have hU' := hU.mono_const (le_max_right (2 * C) Cu)
  exact appB_c1beta_step hN1 hsol (hs_pos k) (hs_t0 k) (by rw [hα']; linarith)
    (by rw [hα']; linarith) hβ (by rw [hα']; linarith) hθ' hU'

end CaffarelliVasseur2010
