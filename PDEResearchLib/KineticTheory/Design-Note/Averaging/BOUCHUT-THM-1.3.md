# Bouchut Theorem 1.3: the L², m = 1 case (2026-12-02)

Source: F. Bouchut, *Hypoelliptic regularity in kinetic equations*, J. Math. Pures Appl. 81 (2002)
1135–1159, Theorem 1.3 with (1.8)–(1.13), proved in §2.2 (Theorem 2.1, Lemma 2.4, proof of
Theorem 1.3). PDF: `references/Boltzmann/2-Bouchut-2002.pdf`.
Statement log: `Averaging/statements/BOUCHUT-THM-1.3.tsv`.

Downstream use: Alonso–Morimoto–Sun–Yang, Lemma 4.1 applies the averaging estimate to
`v·∇ₓh = −L_D h − Λh`. After a Riesz representation, `Λh` has the form `g₀ + ∑ⱼ ∂_{vⱼ} gⱼ`.
Only a positive spatial gain is needed.

## 1. The specialization

Paper: `∂ₜf + v·∇ₓf = (κ² − Δₓ − Ω²∂ₜ²)^{r/2} ∑_{|α|≤m} ∂_v^α g_α` with
`(1 + Ω²|v|²)^{(|α|+1)/2} g_α ∈ Lᵖ` and `D_v^β f ∈ Lᵖ` gives `f ∈ W^{s,p}_{t,x}`,
`s = (1 − r) β / (m + 1 + β)`.

Formalized: `p = 2`, `r = 0`, `m = 1`, `β = s ≥ 0`, so the source is `g₀ + ∑ⱼ ∂_{vⱼ} gⱼ` and the
gain is `s' = s / (2 + s)`. The setting is the one of `Periodic.lean`: stationary,
`x ∈ 𝕋ᵈ = (ℝ/ℤ)ᵈ`, phase space `L²_x(L²_v)`, the equation tested mode by mode in `x` and against
Schwartz functions in `v`.

- **Weights.** Only spatial regularity is claimed, i.e. Theorem 2.1 (the `x`-part of
  Theorem 1.3). There the sources are just `g_α ∈ Lᵖ`; the weights of (1.9) are needed only for
  the time regularity (Lemma 2.4, the `Ω` terms). The Lean hypotheses are `g₀, gⱼ ∈ L²_x(L²_v)`
  with no weight. This is weaker than (1.9).
- **`κ` and `‖f‖`.** On the torus every nonzero frequency has `|k| ≥ 1`, which plays the role of
  `κ = 1`, and the zero mode has weight `|0|^{2s'} = 0`. So the `Cκ^s‖f‖` term of (2.21) is not
  needed.
- **Conclusion.** The bound is the square of (2.21) with `κ = 1`, `r = 0`, `m = 1`:
  `∑ₖ |k|^{2s'} ‖f̂(k)‖² ≤ C (V^{1/(1+s)} ‖g₀‖^{2s/(1+s)} + V^{2/(2+s)} (∑ⱼ‖gⱼ‖²)^{s/(2+s)})`
  with `V = ∑ₖ ∫ |η|^{2s} |𝓕ᵥ f̂(k)(η)|² dη` and `C = 18432` (independent of `d`). As in
  Proposition 1.1, the velocity seminorm omits the factor `(2π)^{2s}` of the symbol of `D_v^s`.
  A linear form, `≤ 9216 (V + ‖g₀‖² + ∑ⱼ‖gⱼ‖²)`, and the bound at every scale `b > 0` are also
  stated.

## 2. Lean statements

Mode level (`AveragingLemma/DerivativeSource.lean`, `L²ᵥ = Lp ℂ 2 (volume : Measure (Vel d))`):

```lean
def IsWeakDivSourceTransportMode (τ : ℝ) (k : Vel d) (f g₀ : L²ᵥ) (g : Fin d → L²ᵥ) : Prop :=
  Lp.toTemperedDistribution g₀ +
      ∑ j, ∂_{EuclideanSpace.basisFun (Fin d) ℝ j} (Lp.toTemperedDistribution (g j)) =
    (2 * (Real.pi : ℂ) * τ * Complex.I) • Lp.toTemperedDistribution f +
    (2 * (Real.pi : ℂ) * Complex.I) •
      smulLeftCLM ℂ (fun v : Vel d => (⟪v, k⟫ : ℂ)) (Lp.toTemperedDistribution f)

theorem IsWeakDivSourceTransportMode.spatialFrequencyEnergy_le
    (h : IsWeakDivSourceTransportMode τ k f g₀ g) (hs : 0 ≤ s) (hk : 1 ≤ ‖k‖₊)
    {b : ℝ≥0} (hb : b ≠ 0) :
    ‖k‖ₑ ^ (2 * (s / (2 + s))) * ‖f‖ₑ ^ 2 ≤
      9216 * (((b : ℝ≥0∞) ^ (2 * s))⁻¹ * velocityFrequencyEnergy s (𝓕 f : L²ᵥ) +
        (b : ℝ≥0∞) ^ 2 * ‖g₀‖ₑ ^ 2 + (b : ℝ≥0∞) ^ 4 * ∑ j, ‖g j‖ₑ ^ 2)
```

Periodic level (`AveragingLemma/PeriodicDerivativeSource.lean`,
`L²ₓᵥ = Lp L²ᵥ 2 (volume : Measure (UnitAddTorus (Fin d)))`):

```lean
def IsWeakPeriodicStationaryDivSourceTransport (f g₀ : L²ₓᵥ) (g : Fin d → L²ₓᵥ) : Prop :=
  ∀ k, IsStationaryDivSourceTransportMode (torusWaveVector k)
    (torusVelocityMode f k) (torusVelocityMode g₀ k) fun j => torusVelocityMode (g j) k

theorem periodicSpatialEnergy_le_of_weakStationaryDivSourceTransport
    (hs : 0 ≤ s) (hfg : IsWeakPeriodicStationaryDivSourceTransport f g₀ g)
    (hf : periodicVelocityEnergy s f ≠ ⊤) :
    periodicSpatialEnergy (s / (2 + s)) f ≤
      18432 * (periodicVelocityEnergy s f ^ (1 / (1 + s)) *
          (‖g₀‖ₑ ^ 2 : ℝ≥0∞) ^ (s / (1 + s)) +
        periodicVelocityEnergy s f ^ (2 / (2 + s)) *
          (∑ j, ‖g j‖ₑ ^ 2 : ℝ≥0∞) ^ (s / (2 + s)))
```

plus `…_scale` (every `b > 0`) and `…_add` (`b = 1`). With `g = 0` the equation is
`IsWeakPeriodicStationaryTransport f g₀`
(`IsWeakPeriodicStationaryTransport.isWeakPeriodicStationaryDivSourceTransport`).

## 3. Proof and reuse of the mode-wise machinery

Bouchut's `Lᵖ` proof (mollifier `ρ_ε` at scale `ε(k)`, resolvent parameter `λ(k)`, the
multiplier Lemma 2.3, integration by parts of `∂_v^α` onto `ρ_ε` and onto the resolvent, and
`Lᵖ` interpolation (2.47)) collapses in `L²` to the velocity-Fourier shift argument already used
for Proposition 1.1:

1. **Fourier side** (`IsWeakDivSourceTransportMode.hasWeakLineDeriv_fourier`). As in
   `TransportMode.lean`, `𝓕ᵥ` turns `2πi⟪v,k⟫f` into `−∂_k 𝓕f`; the source becomes
   `𝓕g₀ + ∑ⱼ 2πi ηⱼ 𝓕gⱼ`, which grows in `η` and is not in `L²`. A new helper,
   `hasWeakLineDeriv_of_lineDerivOp_eq_add_sum`, turns the distributional identity into a
   `HasWeakLineDeriv` with a locally integrable derivative (the Toolkit `Lp` criterion
   `hasWeakLineDeriv_iff_lineDerivOp_toTemperedDistribution` needs an `L²` derivative).
2. **Time frequency.** `exists_hasWeakLineDeriv_of_imaginary_transport` (`TimeFrequency.lean`) is
   reused unchanged; it does not need an `L²` derivative.
3. **Local shift** (`lintegral_enorm_sq_le_velocityFrequencyEnergy_add_localDeriv`). The shift by
   `t k`, `|t k| = 2R`, only needs the difference `F(η + tk) − F(η)` for `|η| < R`. Its segment
   stays in `|η| < 3R`, where `|2πiηⱼ| ≤ 8 · 3R`; the Toolkit estimate
   `HasWeakLineDeriv.eLpNorm_sub_comp_add_le` on `Ω = B(0, 3R)` (after
   `HasWeakLineDeriv.mono`) bounds it. This is the `L²` form of Bouchut's integration by parts onto
   `ρ_ε` (factor `1/ε ↔ R`). It needs the frequency-shift lemma with a hypothesis on the low ball
   only: `lintegral_enorm_sq_le_velocityFrequencyEnergy_add_shiftError_of_lt` was added to
   `FrequencyShift.lean`, and the existing lemma is now its corollary (statement unchanged).
4. **Scaling** (`spatialFrequencyEnergy_le_velocityFrequencyEnergy_add_localDeriv`). With
   `R = b |k|^{1/(2+s)}` (Bouchut's `ε(k) ∝ |k|^{−1/(m+1+β)}`):
   `|k|^{2s/(2+s)} ‖F‖² ≤ 3 b^{−2s} V + 8 b² |k|^{−2/(2+s)} ∫P₀ + 72 b⁴ ∫P₁`, and
   `|k| ≥ 1` removes the middle power.
5. **Interpolation.** `le_frequencyEnergy_interpolate_two_sources` (new, `Interpolation.lean`)
   optimizes `c (b^{−2s} V + b² G₀ + b⁴ G₁)` at `b = min(b₀, b₁)`, the two balancing scales. Its
   two scale identities were factored out of the private `optimize_positive`
   (`inv_rpow_mul_eq_of_balance`, `rpow_sq_mul_eq_of_balance`), which now uses them.
6. **Summation** over `ℤᵈ` with the vector-valued Parseval `tsum_enorm_sq_torusVelocityMode`.

General `m`: the same proof works with `R = b |k|^{1/(m+1+s)}` and `|η|^{|α|} ≤ (3R)^{|α|}`; it is
not formalized because there is no multi-index derivative interface on `𝓢'` yet, and `m = 1` is
what is needed.

## 4. Deviations from the paper

- Stationary periodic `L²_x(L²_v)` instead of `Lᵖ(ℝ_t × ℝᴺ_x × ℝᴺ_v)` (the setting of the
  downstream use, as for `periodicSpatialEnergy_le_of_weakStationaryTransport`).
- Spatial regularity only; no time regularity (stationary), hence no weights and no `Ω`.
- No `κ^s ‖f‖` term (torus). Explicit constant 18432, independent of `d`.
- Squared energies in `ℝ≥0∞`; the velocity seminorm is `∫|η|^{2s}|𝓕f|²` without `(2π)^{2s}`.
- `β = s = 0` is allowed (then `s' = 0` and the bound is trivial).
- No paper error found in the parts used.

## 5. Not done

- **Whole space** (optional item). The mode estimate already allows any time frequency `τ`, but
  `|k| < 1` needs the `‖f‖` term, and the whole-space weak equation would need an extension of
  `TensorTransport.lean` (the tested equation with velocity tests `∂ⱼφ` and its a.e. mode
  version). Estimated 250–400 lines.
- **Downstream caveat.** If the Riesz representatives `gⱼ` are only in a negatively weighted
  `L²_v`, they are not in `L²_v`; the theorem then applies after a velocity cutoff of `f`.
