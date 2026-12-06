import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Continuity

/-!
# Quasilinear systems: the maximal solution and the blowup alternative

For every `u₀ ∈ Hˢ_ℝ` there is a maximal time `T* ∈ (0, ∞]` and a solution `w` on every
`[0, T]`, `T < T*`, continuous into `Hˢ`; every solution with the same data on some `[0, T]` has
`T < T*` and agrees with `w`. If `T* < ∞` then `‖w(t)‖_{Hˢ} ≥ c/(T* − t) − 1`, so
`‖w(t)‖_{Hˢ} → ∞` as `t → T*`.

Proof: `T*` is the supremum of the lengths of solution intervals; solutions agree on common
intervals (`isSolutionOn_unique`). A solution on `[0, T]` extends past `T` by restarting at `T`
with the local lifespan `c/(1 + ‖w(T)‖)` and gluing (`IsSolutionOn.glue`); the same argument at
`t < T*` gives the blowup bound.

## Main statements

* `quasilinear_maximal`.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace
open scoped ENNReal

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

variable {a} in
/-- **Extension**: a solution on `[0, T]` extends to `[0, T + c/(1 + ‖w(T)‖)]`, given local
existence with lifespan `c/(1 + ‖u₀‖)`. -/
theorem IsSolutionOn.extend {hs : (n : ℝ) / 2 + 1 < s} {c : ℝ} (hc : 0 < c)
    (hloc : ∀ (u₀ : 𝐇ᵣ[n, m] s) (T : ℝ), 0 < T → T ≤ c / (1 + ‖u₀‖) →
      ∃ w : ℝ → 𝐇ᵣ[n, m] s, IsSolutionOn a hs T w ∧ w 0 = u₀ ∧
        ∀ t ∈ Icc 0 T, ‖w t‖ ≤ 2 * ‖u₀‖ + 1)
    {T : ℝ} (hT : 0 ≤ T) {w : ℝ → 𝐇ᵣ[n, m] s} (hw : IsSolutionOn a hs T w) :
    ∃ w' : ℝ → 𝐇ᵣ[n, m] s, IsSolutionOn a hs (T + c / (1 + ‖w T‖)) w' ∧
      ∀ t ∈ Icc 0 T, w' t = w t := by
  have hδ : 0 < c / (1 + ‖w T‖) := div_pos hc (by positivity)
  obtain ⟨w₂, h₂, h₂0, -⟩ := hloc (w T) _ hδ le_rfl
  refine ⟨_, hw.glue hT hδ.le h₂ h₂0, fun t ht => ?_⟩
  simp [ht.2]

/-- **Maximal solution and blowup alternative.** -/
theorem quasilinear_maximal (hn : 0 < n) (hm : 0 < m) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ u₀ : 𝐇ᵣ[n, m] s, ∃ (Tmax : ℝ≥0∞) (w : ℝ → 𝐇ᵣ[n, m] s),
      w 0 = u₀ ∧ ENNReal.ofReal (c / (1 + ‖u₀‖)) < Tmax ∧
      (∀ T : ℝ, ENNReal.ofReal T < Tmax → IsSolutionOn a hs T w ∧ ContinuousOn w (Icc 0 T)) ∧
      (∀ (T : ℝ) (w' : ℝ → 𝐇ᵣ[n, m] s), 0 ≤ T → IsSolutionOn a hs T w' → w' 0 = u₀ →
        ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc 0 T, w' t = w t) ∧
      (Tmax ≠ ⊤ → ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
        c / (Tmax.toReal - t) - 1 ≤ ‖w t‖) ∧
      (Tmax ≠ ⊤ → Tendsto (fun t => ‖w t‖) (𝓝[<] Tmax.toReal) atTop) := by
  classical
  obtain ⟨c, hc, hloc⟩ := exists_isSolutionOn a hn hm hs
  refine ⟨c, hc, fun u₀ => ?_⟩
  set S : Set ℝ := {T | 0 ≤ T ∧ ∃ w, w 0 = u₀ ∧ IsSolutionOn a hs T w}
  set Tmax : ℝ≥0∞ := ⨆ T ∈ S, ENNReal.ofReal T
  -- every element of `S` lies strictly below `Tmax`
  have hlt : ∀ T ∈ S, ENNReal.ofReal T < Tmax := by
    rintro T ⟨hT, w, hw0, hw⟩
    obtain ⟨w', hw', hagr⟩ := hw.extend hc hloc hT
    have hδ : 0 < c / (1 + ‖w T‖) := div_pos hc (by positivity)
    have hmem : T + c / (1 + ‖w T‖) ∈ S :=
      ⟨by linarith, w', by rw [hagr 0 ⟨le_rfl, hT⟩, hw0], hw'⟩
    calc ENNReal.ofReal T < ENNReal.ofReal (T + c / (1 + ‖w T‖)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      _ ≤ Tmax := le_iSup₂ (f := fun T (_ : T ∈ S) => ENNReal.ofReal T) _ hmem
  -- below `Tmax` there is an element of `S`
  have hex : ∀ T : ℝ, ENNReal.ofReal T < Tmax → ∃ T' ∈ S, T ≤ T' := by
    intro T hT
    obtain ⟨T', hT'⟩ := lt_iSup_iff.1 hT
    obtain ⟨hT'S, hT''⟩ := lt_iSup_iff.1 hT'
    exact ⟨T', hT'S, ((ENNReal.ofReal_lt_ofReal_iff'.1 hT'').1).le⟩
  -- chosen solutions
  let W : ℝ → ℝ → 𝐇ᵣ[n, m] s := fun T =>
    if h : ∃ w, w 0 = u₀ ∧ IsSolutionOn a hs T w then h.choose else fun _ => u₀
  have hW : ∀ T ∈ S, W T 0 = u₀ ∧ IsSolutionOn a hs T (W T) := by
    rintro T ⟨-, h⟩
    simp only [W, dif_pos h]
    exact h.choose_spec
  have hcons : ∀ T₁ ∈ S, ∀ T₂ ∈ S, ∀ t ∈ Icc 0 T₁, t ≤ T₂ → W T₁ t = W T₂ t := by
    intro T₁ h₁ T₂ h₂ t ht htT₂
    have e1 := (hW T₁ h₁).2.mono (min_le_left T₁ T₂)
    have e2 := (hW T₂ h₂).2.mono (min_le_right T₁ T₂)
    exact isSolutionOn_unique e2 e1 (by rw [(hW T₁ h₁).1, (hW T₂ h₂).1]) t
      ⟨ht.1, le_min ht.2 htT₂⟩
  let w : ℝ → 𝐇ᵣ[n, m] s := fun t =>
    if h : ∃ T ∈ S, t ≤ T then W h.choose t else u₀
  have hwW : ∀ T ∈ S, ∀ t ∈ Icc 0 T, w t = W T t := by
    intro T hT t ht
    have h : ∃ T ∈ S, t ≤ T := ⟨T, hT, ht.2⟩
    simp only [w, dif_pos h]
    exact hcons _ h.choose_spec.1 T hT t ⟨ht.1, h.choose_spec.2⟩ ht.2
  have hpos : 0 < c / (1 + ‖u₀‖) := div_pos hc (by positivity)
  have hS0 : c / (1 + ‖u₀‖) ∈ S := by
    obtain ⟨w₀, hw₀, hw₀0, -⟩ := hloc u₀ _ hpos le_rfl
    exact ⟨hpos.le, w₀, hw₀0, hw₀⟩
  have hw0 : w 0 = u₀ := by
    rw [hwW _ hS0 0 ⟨le_rfl, hpos.le⟩, (hW _ hS0).1]
  have hsol : ∀ T : ℝ, ENNReal.ofReal T < Tmax → IsSolutionOn a hs T w := by
    intro T hT
    obtain ⟨T', hT'S, hTT'⟩ := hex T hT
    exact ((hW T' hT'S).2.mono hTT').congr fun t ht => hwW T' hT'S t ⟨ht.1, ht.2.trans hTT'⟩
  have hmax : ∀ (T : ℝ) (w' : ℝ → 𝐇ᵣ[n, m] s), 0 ≤ T → IsSolutionOn a hs T w' →
      w' 0 = u₀ → ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc 0 T, w' t = w t := by
    intro T w' hT hw' hw'0
    have hTl := hlt T ⟨hT, w', hw'0, hw'⟩
    exact ⟨hTl, isSolutionOn_unique (hsol T hTl) hw' (by rw [hw'0, hw0])⟩
  have hbound : Tmax ≠ ⊤ → ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
      c / (Tmax.toReal - t) - 1 ≤ ‖w t‖ := by
    intro htop t ht htT
    by_contra hcon
    push Not at hcon
    have htL : t < Tmax.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht htop).1 htT
    obtain ⟨w', hw', hagr⟩ := (hsol t htT).extend hc hloc ht
    have hδ : 0 < c / (1 + ‖w t‖) := div_pos hc (by positivity)
    have hmem : t + c / (1 + ‖w t‖) ∈ S :=
      ⟨by linarith, w', by rw [hagr 0 ⟨le_rfl, ht⟩, hw0], hw'⟩
    have h1 : t + c / (1 + ‖w t‖) < Tmax.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).1 (hlt _ hmem)
    have hd : 0 < Tmax.toReal - t := by linarith
    have h2 : Tmax.toReal - t < c / (1 + ‖w t‖) := by
      rw [lt_div_iff₀ (by positivity)]
      have := (lt_div_iff₀ hd).1 (by linarith : ‖w t‖ + 1 < c / (Tmax.toReal - t))
      linarith
    linarith
  refine ⟨Tmax, w, hw0, hlt _ hS0, fun T hT => ⟨hsol T hT, (hsol T hT).continuousOn⟩, hmax,
    hbound, fun htop => ?_⟩
  set L := Tmax.toReal
  have hL0 : c / (1 + ‖u₀‖) < L :=
    (ENNReal.ofReal_lt_iff_lt_toReal hpos.le htop).1 (hlt _ hS0)
  have hLpos : 0 < L := hpos.trans hL0
  have hsub : Tendsto (fun t => L - t) (𝓝[<] L) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t => L - t) (𝓝 L) (𝓝 (L - L)) :=
        (continuous_const.sub continuous_id).tendsto L
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (mem_Iio.1 ht)
  have hlim : Tendsto (fun t => c / (L - t) - 1) (𝓝[<] L) atTop := by
    simp_rw [div_eq_mul_inv, sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop hc)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT hLpos] with t ht
  exact hbound htop t ht.1.le ((ENNReal.ofReal_lt_iff_lt_toReal ht.1.le htop).2 ht.2)

end HyperbolicEquations.Quasilinear

end
