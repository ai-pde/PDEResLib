import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.Continuation.TameEnergy
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.Continuation.Maximal

/-!
# The Beale–Kato–Majda continuation criterion

`IsMaximalSolution a hs u₀ T* w`: `w` solves the system on every `[0, T]`, `T < T*`, from `u₀`,
and every solution from `u₀` on some `[0, T]` has `T < T*`. Maximal solutions exist
(`exists_isMaximalSolution`, from `quasilinear_maximal`) and are unique
(`IsMaximalSolution.unique`).

**Criterion** (`IsMaximalSolution.lintegral_lipNorm_eq_top`): if `T* < ∞` then
`∫₀^{T*} ‖∇U(t)‖_∞ dt = ∞`. Proof: otherwise the tame energy inequality bounds `‖w(t)‖_{Hˢ}` on
`[0, T*)`, and restarting near `T*` with the local lifespan `c/(1 + ‖w(t)‖)` and gluing extends the
solution past `T*`.

**Persistence of regularity** (`IsMaximalSolution.eq_top_of_bounded`): if `w` stays bounded in
`H^{s₀}` for some `n/2 + 1 < s₀ ≤ s`, then `T* = ∞`; so the maximal time does not depend on `s`.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace
open scoped ENNReal

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

/-- `w` is the maximal solution from `u₀`, with maximal time `Tmax`. -/
def IsMaximalSolution (hs : (n : ℝ) / 2 + 1 < s) (u₀ : 𝐇ᵣ[n, m] s) (Tmax : ℝ≥0∞)
    (w : ℝ → 𝐇ᵣ[n, m] s) : Prop :=
  w 0 = u₀ ∧ (∀ T : ℝ, ENNReal.ofReal T < Tmax → IsSolutionOn a hs T w) ∧
    ∀ (T : ℝ) (w' : ℝ → 𝐇ᵣ[n, m] s), 0 ≤ T → IsSolutionOn a hs T w' → w' 0 = u₀ →
      ENNReal.ofReal T < Tmax

/-- Assume `0 < n`, `0 < m`, and `(n : ℝ) / 2 + 1 < s`. Then there exists `(Tmax : ℝ≥0∞) (w : ℝ →
𝐇ᵣ[n, m] s)` such that `Tmax` is positive and `IsMaximalSolution a hs u₀ Tmax w`. -/
theorem exists_isMaximalSolution (hn : 0 < n) (hm : 0 < m) (hs : (n : ℝ) / 2 + 1 < s)
    (u₀ : 𝐇ᵣ[n, m] s) :
    ∃ (Tmax : ℝ≥0∞) (w : ℝ → 𝐇ᵣ[n, m] s), 0 < Tmax ∧ IsMaximalSolution a hs u₀ Tmax w := by
  obtain ⟨c, -, H⟩ := quasilinear_maximal a hn hm hs
  obtain ⟨Tmax, w, hw0, hpos, hsol, huniq, -, -⟩ := H u₀
  exact ⟨Tmax, w, zero_le.trans_lt hpos, hw0, fun T hT => (hsol T hT).1,
    fun T w' hT hw' hw'0 => (huniq T w' hT hw' hw'0).1⟩

variable {a}

/-- The maximal time of a maximal solution is at most that of any other. -/
private theorem IsMaximalSolution.le {hs : (n : ℝ) / 2 + 1 < s} {u₀ : 𝐇ᵣ[n, m] s}
    {T₁ T₂ : ℝ≥0∞} {w₁ w₂ : ℝ → 𝐇ᵣ[n, m] s} (h₁ : IsMaximalSolution a hs u₀ T₁ w₁)
    (h₂ : IsMaximalSolution a hs u₀ T₂ w₂) : T₁ ≤ T₂ := by
  by_contra hlt
  rw [not_le] at hlt
  have htop : T₂ ≠ ⊤ := ne_top_of_lt hlt
  have hT : ENNReal.ofReal T₂.toReal = T₂ := ENNReal.ofReal_toReal htop
  have h := h₂.2.2 T₂.toReal w₁ ENNReal.toReal_nonneg (h₁.2.1 _ (by rw [hT]; exact hlt)) h₁.1
  rw [hT] at h
  exact lt_irrefl _ h

/-- Two maximal solutions with the same initial data have the same lifespan and agree at every
nonnegative time before its endpoint. -/
theorem IsMaximalSolution.unique {hs : (n : ℝ) / 2 + 1 < s} {u₀ : 𝐇ᵣ[n, m] s}
    {T₁ T₂ : ℝ≥0∞} {w₁ w₂ : ℝ → 𝐇ᵣ[n, m] s} (h₁ : IsMaximalSolution a hs u₀ T₁ w₁)
    (h₂ : IsMaximalSolution a hs u₀ T₂ w₂) :
    T₁ = T₂ ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T₁ → w₁ t = w₂ t := by
  have hT : T₁ = T₂ := le_antisymm (h₁.le h₂) (h₂.le h₁)
  refine ⟨hT, fun t ht htT => ?_⟩
  have e := isSolutionOn_unique (h₂.2.1 t (hT ▸ htT)) (h₁.2.1 t htT) (by rw [h₁.1, h₂.1])
  exact e t ⟨ht, le_rfl⟩

/-- **Beale–Kato–Majda criterion**: a finite maximal time forces `∫₀^{T*} ‖∇U‖_∞ = ∞`. -/
theorem IsMaximalSolution.lintegral_lipNorm_eq_top (hn : 0 < n) (hm : 0 < m)
    {hs : (n : ℝ) / 2 + 1 < s} {u₀ : 𝐇ᵣ[n, m] s} {Tmax : ℝ≥0∞}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsMaximalSolution a hs u₀ Tmax w) (hT : Tmax ≠ ⊤) :
    ∫⁻ t in Ico 0 Tmax.toReal, lipNorm hs (w t : 𝐇[n, m] s) = ⊤ := by
  set L := Tmax.toReal
  set f : ℝ → ℝ := fun t => (lipNorm hs (w t : 𝐇[n, m] s)).toReal with hf
  obtain ⟨c, hc, hloc⟩ := exists_isSolutionOn a hn hm hs
  have hlt : ∀ t : ℝ, 0 ≤ t → t < L → ENNReal.ofReal t < Tmax := fun t ht htL =>
    (ENNReal.ofReal_lt_iff_lt_toReal ht hT).2 htL
  have hltL : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → t < L := fun t ht htT =>
    (ENNReal.ofReal_lt_iff_lt_toReal ht hT).1 htT
  -- `0 < T*`, by local existence
  have hLpos : 0 < L := by
    have hδ : 0 < c / (1 + ‖u₀‖) := div_pos hc (by positivity)
    obtain ⟨w₀, hw₀, hw₀0, -⟩ := hloc u₀ _ hδ le_rfl
    exact hδ.trans (hltL _ hδ.le (h.2.2 _ w₀ hδ.le hw₀ hw₀0))
  by_contra hI
  set Λ := (∫⁻ t in Ico 0 L, lipNorm hs (w t : 𝐇[n, m] s)).toReal
  obtain ⟨C₁, -, hC₁⟩ := exists_lipNorm_le (m := m) hs
  have hfin : ∀ t, lipNorm hs (w t : 𝐇[n, m] s) ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC₁ _)
  -- `∫₀ᵗ ‖∇U‖_∞ ≤ Λ` on `[0, T*)`
  have hint : ∀ t : ℝ, 0 ≤ t → t < L → ∫ τ in (0 : ℝ)..t, f τ ≤ Λ := by
    intro t ht htL
    have hsol := h.2.1 t (hlt t ht htL)
    have hfi : IntegrableOn f (Ioc 0 t) :=
      (hsol.continuousOn_lipNorm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le ht, ← ENNReal.ofReal_le_iff_le_toReal hI,
      ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    simp only [hf, ENNReal.ofReal_toReal (hfin _)]
    exact lintegral_mono_set fun τ hτ => ⟨hτ.1.le, hτ.2.trans_lt htL⟩
  -- the tame energy bound
  obtain ⟨C, hC, htame⟩ := exists_tame_energy a hs
  set M := C * ‖u₀‖ * Real.exp (C * Λ) with hM
  have hbound : ∀ t : ℝ, 0 ≤ t → t < L → ‖w t‖ ≤ M := by
    intro t ht htL
    have hsol := h.2.1 t (hlt t ht htL)
    refine (htame hsol t ⟨ht, le_rfl⟩).trans ?_
    rw [h.1, hM]
    gcongr
    exact hint t ht htL
  -- restart close to `T*`
  have hM0 : 0 ≤ M := by positivity
  set δ := c / (1 + M)
  have hδpos : 0 < δ := div_pos hc (by linarith)
  set t := max 0 (L - δ / 2)
  have ht0 : 0 ≤ t := le_max_left _ _
  have htL : t < L := max_lt hLpos (by linarith)
  have hLt : L - t < δ := by
    have := le_max_right 0 (L - δ / 2)
    linarith
  obtain ⟨w', hw', hagr⟩ := (h.2.1 t (hlt t ht0 htL)).extend hc hloc ht0
  have hge : δ ≤ c / (1 + ‖w t‖) :=
    div_le_div_of_nonneg_left hc.le (by positivity) (by linarith [hbound t ht0 htL])
  have hpos : 0 ≤ t + c / (1 + ‖w t‖) := by positivity
  have hw'0 : w' 0 = u₀ := by rw [hagr 0 ⟨le_rfl, ht0⟩, h.1]
  have := hltL _ hpos (h.2.2 _ w' hpos hw' hw'0)
  linarith

/-- **Persistence of regularity**: bounded in `H^{s₀}` (`n/2 + 1 < s₀ ≤ s`) implies global. -/
theorem IsMaximalSolution.eq_top_of_bounded (hn : 0 < n) (hm : 0 < m)
    {hs : (n : ℝ) / 2 + 1 < s} {s₀ : ℝ} (hs₀ : (n : ℝ) / 2 + 1 < s₀) (h₀ : s₀ ≤ s)
    {u₀ : 𝐇ᵣ[n, m] s} {Tmax : ℝ≥0∞} {w : ℝ → 𝐇ᵣ[n, m] s}
    (h : IsMaximalSolution a hs u₀ Tmax w)
    (hb : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
      ‖inclusion _ h₀ (w t : 𝐇[n, m] s)‖ ≤ M) :
    Tmax = ⊤ := by
  by_contra hT
  obtain ⟨M, hM⟩ := hb
  obtain ⟨C₀, hC₀, hC⟩ := exists_lipNorm_le (m := m) hs₀
  have hle : ∫⁻ t in Ico 0 Tmax.toReal, lipNorm hs (w t : 𝐇[n, m] s) ≤
      ∫⁻ _ in Ico 0 Tmax.toReal, ENNReal.ofReal (C₀ * M) := by
    refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
    rw [← lipNorm_incl hs₀ hs h₀]
    refine (hC _).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (hM t ht.1 ((ENNReal.ofReal_lt_iff_lt_toReal ht.1 hT).2 ht.2)) hC₀
  rw [setLIntegral_const, Real.volume_Ico, h.lintegral_lipNorm_eq_top hn hm hT, top_le_iff]
    at hle
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hle

end HyperbolicEquations.Quasilinear

end
