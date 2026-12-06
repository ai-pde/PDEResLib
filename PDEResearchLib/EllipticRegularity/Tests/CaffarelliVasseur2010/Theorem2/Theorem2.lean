import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Proposition5.Proposition5
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.Oscillation
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2Main

/-!
# Caffarelli–Vasseur, Theorem 2: from `L^∞` to `C^α`

If `θ ∈ L²` (the standing assumption of Proposition 5) is bounded by `M` on `[−1, 0] × ℝᴺ`, `v(t) ∈ BMO(B₁)` with
`‖v(t)‖_{BMO(B₁)} + |⨍_{B₁} v(t)| ≤ C_v` for `t ∈ (−1, 0]`, and `θ`, `−θ` satisfy the localized truncated energy inequalities with drift `v` on
`(−1, 0] × box 1`, then `θ` agrees a.e. on `Q_{1/2}` with a function `g` satisfying
`|g(p) − g(q)| ≤ C M |p − q|^α`, with `α, C` depending only on `N` and `C_v`.

Proof (§7): rescaling along moving frames `x_k(s)` (the mean drift is subtracted, which keeps the
BMO norm and controls the mean, so Proposition 5 applies at every scale), Proposition 9 for
`θ̃_k` or `−θ̃_k`, and the geometric decay of the oscillation of `θ*`. Helper files:

* `Thm2Algebra`, `Thm2Frame`, `Thm2FrameLimit`, `Thm2Reframe` — `LocalEnergyDrift` in a Lipschitz
  moving frame `(t₀ + rs, X(s) + ry)` (exact change of variables for `C²` frames, then mollification
  of the frame velocity and passage to the limit);
* `Thm2BMO` — BMO under affine maps, John–Nirenberg comparison of means over nested cubes;
* `Thm2Prop9` — Proposition 9 for affine images `aθ + c` (the normalized `θ̃_k ∉ L²`), the
  oscillation step;
* `Thm2Step`, `Thm2Iter` — one step with the frame centre frozen at `0` (no ODE needed), the
  iteration at every base point;
* `Thm2Holder` — a Hölder representative from oscillation decay along backward moving frames;
* `Thm2Main` — cut-off in time and assembly.
-/

open MeasureTheory PDEResLib

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! **Statement fix (user-approved, fix A).** The first version bounded only the BMO *seminorm* of `v`,
and was false: a drift constant in space (`v = L e₁`, seminorm `0`) transports
`θ(t, x) = (P_{t+2} ∗ f)(x − L t e₁)` arbitrarily fast, breaking the time-Hölder bound as `L → ∞`
(see `Gaps/Theorem2.md`). The mean `⨍_{B₁} v(t)` is now bounded too, as in (8); the paper's own
proof (§7, Step 3) needs it.

**Standing assumption (fix B′).** `θ(t) ∈ L²`, as in Proposition 5 and as Theorem 3 provides; the
paper states Theorem 2 for bounded `θ` only, but its proof goes through Proposition 5. The
normalizations of §7 subtract constants, so inside the proof the lemmas are used for
`θ ∈ L² + constants`, a level shift of the `L²` versions. -/

variable (N) in
/-- **Theorem 2** (Caffarelli–Vasseur): `L^∞` to `C^α`. -/
theorem theorem2 (hN : 2 ≤ N) (Cv : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (θ : ℝ → E → ℝ) (v : ℝ → E → E) (M : ℝ),
      Measurable (Function.uncurry θ) → Measurable (Function.uncurry v) →
      (∀ t, MemLp (θ t) 2) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ᵐ x, |θ t x| ≤ M) →
      (∀ t ∈ Set.Ioc (-1 : ℝ) 0, BMO.MemBMOOn (BMO.cube 0 1) (v t) ∧
        BMO.seminormOn (BMO.cube 0 1) (v t) + ‖⨍ x in BMO.cube 0 1, v t x‖ₑ ≤ ENNReal.ofReal Cv) →
      LocalEnergyDrift θ v (-1) 0 1 → LocalEnergyDrift (fun t x => -θ t x) v (-1) 0 1 →
      ∃ g : ℝ × E → ℝ,
        (∀ p ∈ Set.Icc (-1 / 2 : ℝ) 0 ×ˢ BMO.cube (0 : E) (1 / 2),
          ∀ q ∈ Set.Icc (-1 / 2 : ℝ) 0 ×ˢ BMO.cube (0 : E) (1 / 2),
            |g p - g q| ≤ C * M * dist p q ^ α) ∧
        ∀ t ∈ Set.Icc (-1 / 2 : ℝ) 0, ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) (1 / 2))),
          θ t x = g (t, x) := by
  obtain ⟨α, C, hα, hC, hmain⟩ := thm2_main N hN Cv
  refine ⟨α, C, hα, hC, fun θ v M hθm hvm hθ2 hθb hv hd hd' => ?_⟩
  rcases lt_trichotomy M 0 with hM | hM | hM
  · -- `M < 0` is impossible
    obtain ⟨x, hx⟩ := (hθb 0 ⟨by norm_num, le_rfl⟩).exists
    linarith [abs_nonneg (θ 0 x)]
  · -- `M = 0`: `θ = 0` a.e., `g = 0`
    subst hM
    refine ⟨0, fun p _ q _ => by simp, fun t ht => ?_⟩
    refine ae_restrict_of_ae ((hθb t ⟨by linarith [ht.1], ht.2⟩).mono fun x hx => ?_)
    simpa using hx
  · exact hmain θ v M hM hθm hvm hθ2 hθb hv hd hd'

end CaffarelliVasseur2010
