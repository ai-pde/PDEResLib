import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDefs
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.EnergyInequality.Monotone

/-!
# Appendix B: the `L²` norm stays bounded

The Lean hypothesis `IsWeakSolution θ u (θ 0) T` gives `θ ∈ L^∞(0, T; L²)` for each `T` separately
(the paper assumes `θ ∈ L^∞(0, ∞; L²)`). The uniform-in-time constants of Theorem 10 need a uniform
bound, which holds because the energy is nonincreasing once `θ` is `C^γ`:

for `t ≥ t₀`, with `θ_ε = ρ_ε ∗ θ`, `∂ₜθ_ε = −div ρ_ε ∗ (uθ) − Λθ_ε`, `∫θ_ε Λθ_ε ≥ 0`, and the
Constantin–E–Titi commutator `∫ ∇θ_ε · ρ_ε ∗ (uθ) → 0` (time-averaged), using `C^γ` in space of
`θ, u`, `div u = 0` and the finiteness of `∫ halfEnergy`.

Files: `EnergyInequality/Mollifier` (Young, mollifier), `EnergyInequality/Dissipation` (`∫ G ΛG ≥ 0`), `EnergyInequality/Commutator`
(the commutator estimate at a fixed time), `EnergyInequality/WeakWindow` (weak formulation and velocity on a
window `[t₁, T)`; only the `L²` bound on `(0, T + 1)` is used there), `EnergyInequality/Monotone` (time
integration and `ε → 0`). Below: on `[1/2, t + 1)` the representatives of `θ` and of `u` are bounded
and Hölder, so `‖θ(t)‖₂ ≤ ‖θ(1)‖₂`; for `t < 2` the bound on `(0, 2)` is used.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)


/-! ### Helpers -/

/-- A `β`-Hölder map on a normed group is continuous. -/
theorem continuous_of_holder' {V F : Type*} [NormedAddCommGroup V] [NormedAddCommGroup F]
    {f : V → F} {L β : ℝ} (hβ : 0 < β) (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ ^ β) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((continuous_id.sub continuous_const).norm.tendsto x : Tendsto
      (fun y : V => ‖y - x‖) (𝓝 x) (𝓝 ‖x - x‖))
  have h0 : Tendsto (fun y => L * ‖y - x‖ ^ β) (𝓝 x) (𝓝 0) := by
    simpa [Real.zero_rpow hβ.ne'] using (h1.rpow_const (Or.inr hβ.le)).const_mul L
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => hf y x) h0

/-- `[f]²_{Ḣ^{1/2}}` only depends on the a.e. class of `f`. -/
theorem halfEnergy_congr_ae {f f' : E → ℝ} (h : f =ᵐ[volume] f') : halfEnergy f = halfEnergy f' := by
  unfold halfEnergy
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- `∫ f² ≤ K` gives `‖f‖₂ ≤ √K`. -/
theorem eLpNorm_le_of_lintegral_sq {f : E → ℝ} {K : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ≤ ENNReal.ofReal K) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (Real.sqrt K) := by
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num), ← lintegral_sq_eq_eLpNorm,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt' ]
  exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- Hölder continuity with a smaller exponent, for bounded functions:
`|g p − g q| ≤ C d^α`, `|g| ≤ C` give `|g p − g q| ≤ 2C d^γ` for `γ ≤ α`. -/
theorem energy_holder_mono_exp {a b C d α γ : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hγ : 0 < γ) (hγα : γ ≤ α)
    (ha : |a| ≤ C) (hb : |b| ≤ C) (h : |a - b| ≤ C * d ^ α) : |a - b| ≤ 2 * C * d ^ γ := by
  rcases le_total d 1 with h1 | h1
  · refine h.trans ?_
    have : d ^ α ≤ d ^ γ := Real.rpow_le_rpow_of_exponent_ge' hd h1 hγ.le hγα
    nlinarith [Real.rpow_nonneg hd γ]
  · have h2 : 1 ≤ d ^ γ := Real.one_le_rpow h1 hγ.le
    have := abs_sub a b
    nlinarith

/-- **Uniform `L²` bound** for the solutions of Theorem 10. -/
theorem appB_L2_uniform (hN : 2 ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A)
    (θ : ℝ → E → ℝ) (u : ℝ → E → E)
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (hu : IsQGVelocity A θ u)
    (hreg : ∀ t₀ : ℝ, 0 < t₀ → ∃ α C : ℝ, 0 < α ∧ ∃ g : ℝ × E → ℝ,
      (∀ p ∈ Set.Ici t₀ ×ˢ (Set.univ : Set E), |g p| ≤ C) ∧
      (∀ p ∈ Set.Ici t₀ ×ˢ (Set.univ : Set E), ∀ q ∈ Set.Ici t₀ ×ˢ (Set.univ : Set E),
        |g p - g q| ≤ C * dist p q ^ α) ∧
      ∀ t, t₀ ≤ t → θ t =ᵐ[volume] fun x => g (t, x)) :
    ∃ K : ℝ, ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal (θ t x ^ 2) ≤ ENNReal.ofReal K := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨K₂, hK₂⟩ := (hsol 2 (by norm_num)).2.2.2.1
  refine ⟨K₂, fun t ht => ?_⟩
  rcases lt_or_ge t 2 with ht2 | ht2
  · exact hK₂ t ⟨ht, ht2⟩
  -- the Hölder representative on `[1/2, ∞)`, with exponent `γ = min α (1/2)`
  obtain ⟨α, C, hα, g₀, hgb, hgH, hθg₀⟩ := hreg (1 / 2) (by norm_num)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgb (1 / 2, 0) ⟨mem_Ici.2 le_rfl, trivial⟩)
  set γ := min α (1 / 2)
  have hγ : 0 < γ := lt_min hα (by norm_num)
  have hγα : γ ≤ α := min_le_left _ _
  have hγ1 : γ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set g : ℝ × E → ℝ := fun p => g₀ (max p.1 (1 / 2), p.2)
  have hmem : ∀ p : ℝ × E, (max p.1 (1 / 2), p.2) ∈ Ici (1 / 2 : ℝ) ×ˢ (univ : Set E) :=
    fun p => ⟨mem_Ici.2 (le_max_right _ _), trivial⟩
  have hgB : ∀ p, |g p| ≤ C := fun p => hgb _ (hmem p)
  have hdist : ∀ p q : ℝ × E, dist (max p.1 (1 / 2), p.2) (max q.1 (1 / 2), q.2) ≤ dist p q := by
    intro p q; rw [Prod.dist_eq, Prod.dist_eq]; refine max_le_max ?_ le_rfl
    simp only [Real.dist_eq]; exact abs_max_sub_max_le_abs _ _ _
  have hgH' : ∀ p q, |g p - g q| ≤ 2 * C * dist p q ^ γ := fun p q =>
    energy_holder_mono_exp hC dist_nonneg hγ hγα (hgB p) (hgB q) ((hgH _ (hmem p) _ (hmem q)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hdist p q) hα.le) hC))
  have hgc : Continuous g := continuous_of_holder' hγ (fun p q => by
    rw [Real.norm_eq_abs, ← dist_eq_norm]; exact hgH' p q)
  have hθg : ∀ s, 1 / 2 ≤ s → θ s =ᵐ[volume] fun x => g (s, x) := fun s hs => by
    show θ s =ᵐ[volume] fun x => g₀ (max s (1 / 2), x)
    rw [max_eq_left hs]; exact hθg₀ s hs
  have hgBH : BddHolderOn g (Ici (1 / 2) ×ˢ univ) γ (2 * C) :=
    ⟨fun p _ => by rw [Real.norm_eq_abs]; linarith [hgB p], fun p _ q _ => by
      rw [Real.norm_eq_abs]; exact hgH' p q⟩
  -- the window `[1/2, t + 1)` and the velocity representative there
  set T := t + 1
  obtain ⟨C', w₀, hw₀, huw₀⟩ := velocity_window hN1 A hsol hu (t₁ := 1 / 2) (T := T)
    (by norm_num) (by linarith) hgBH hθg hγ hγ1 (α' := γ / 2) (by positivity) (by linarith)
  have hC' : 0 ≤ C' := (norm_nonneg _).trans (hw₀.1 (1 / 2, 0) ⟨mem_Ici.2 le_rfl, trivial⟩)
  set w : ℝ × E → E := fun p => w₀ (max p.1 (1 / 2), p.2)
  have hwB : ∀ p, ‖w p‖ ≤ C' := fun p => hw₀.1 _ (hmem p)
  have hwH : ∀ p q, ‖w p - w q‖ ≤ C' * dist p q ^ (γ / 2) := fun p q =>
    (hw₀.2 _ (hmem p) _ (hmem q)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (hdist p q) (by positivity)) hC')
  have hwc : Continuous w := continuous_of_holder' (L := C') (β := γ / 2) (by positivity)
    (fun p q => by
    rw [← dist_eq_norm p q]; exact hwH p q)
  have hsp : ∀ (s : ℝ) (x y : E), dist (s, x) (s, y) = ‖x - y‖ := fun s x y => by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
  -- `L²` bounds on the window
  obtain ⟨KT, hKT⟩ := (hsol T (by linarith)).2.2.2.1
  have hgL : ∀ s ∈ Ioo (1 / 2 : ℝ) T,
      ∫⁻ x, ENNReal.ofReal (g (s, x) ^ 2) ≤ ENNReal.ofReal KT := fun s hs => by
    have e : ∫⁻ x, ENNReal.ofReal (g (s, x) ^ 2) = ∫⁻ x, ENNReal.ofReal (θ s x ^ 2) :=
      lintegral_congr_ae ((hθg s hs.1.le).mono fun x hx => by simp only; rw [hx])
    rw [e]
    exact hKT s ⟨by linarith [hs.1], hs.2⟩
  set Kg := ENNReal.ofReal (Real.sqrt KT)
  have hgL2 : ∀ s ∈ Ioo (1 / 2 : ℝ) T, MemLp (fun x => g (s, x)) 2 volume ∧
      eLpNorm (fun x => g (s, x)) 2 volume ≤ Kg := fun s hs => by
    have he := eLpNorm_le_of_lintegral_sq (hgL s hs)
    exact ⟨⟨(hgc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      he.trans_lt ENNReal.ofReal_lt_top⟩, he⟩
  set cA := ∑ j, ∑ k, |A j k|
  set Kw := ENNReal.ofReal cA * Kg
  have hwL2 : ∀ s ∈ Ioo (1 / 2 : ℝ) T, ∀ j, MemLp (fun x => w (s, x) j) 2 volume ∧
      eLpNorm (fun x => w (s, x) j) 2 volume ≤ Kw := by
    intro s hs j
    obtain ⟨hm, hle⟩ := memLp_velocity A hu s j
    have hae : (fun x => u s x j) =ᵐ[volume] fun x => w (s, x) j := by
      have hm' : max s (1 / 2) = s := max_eq_left hs.1.le
      filter_upwards [huw₀ s hs.1.le hs.2.le] with x hx
      simp only [w, hm', hx]
    have hθ : eLpNorm (θ s) 2 volume ≤ Kg :=
      (eLpNorm_congr_ae (hθg s hs.1.le)).trans_le (hgL2 s hs).2
    refine ⟨hm.ae_eq hae, (eLpNorm_congr_ae hae.symm).trans_le (hle.trans ?_)⟩
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hθ
    exact Finset.single_le_sum (f := fun j => ∑ k, |A j k|)
      (fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ j)
  -- the `Ḣ^{1/2}` energy on the window
  have hHE : ∫⁻ s in Ioo (1 / 2 : ℝ) T, halfEnergy (fun x => g (s, x)) ≠ ⊤ := by
    have h1 : ∫⁻ s in Ioo (1 / 2 : ℝ) T, halfEnergy (fun x => g (s, x)) =
        ∫⁻ s in Ioo (1 / 2 : ℝ) T, halfEnergy (θ s) :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs =>
        (halfEnergy_congr_ae (hθg s hs.1.le)).symm
    rw [h1]
    exact ne_top_of_le_ne_top (hsol T (by linarith)).2.2.2.2.1.ne
      (lintegral_mono_set (Ioo_subset_Ioo_left (by norm_num)))
  have W : WindowHyp θ u g w (1 / 2) T (max C C') C' (γ / 2) (2 * C) γ Kg Kw :=
    { hN := hN1
      hsol := hsol
      ht₁ := by norm_num
      hT := by linarith
      gc := hgc
      wc := hwc
      gB := fun p => (hgB p).trans (le_max_left _ _)
      wB := fun p => (hwB p).trans (le_max_right _ _)
      θg := fun s hs _ => hθg s hs
      uw := fun s hs hsT => by
        have hm' : max s (1 / 2) = s := max_eq_left hs
        filter_upwards [huw₀ s hs hsT.le] with x hx
        simp only [w, hm', hx]
      gH := fun s x y => by rw [← hsp s x y]; exact hgH' _ _
      Cg0 := by linarith
      αg0 := hγ
      wH := fun s x y => by rw [← hsp s x y]; exact hwH _ _
      M0 := hC'
      γ0 := by positivity
      gL2 := hgL2
      wL2 := hwL2
      Kg_ne := ENNReal.ofReal_ne_top
      Kw_ne := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      HE := hHE }
  -- the energy is nonincreasing on `[1, t]`
  have hmono := W.energy_mono (s₁ := 1) (s₂ := t) (by norm_num) (by linarith) (by linarith)
  calc ∫⁻ x, ENNReal.ofReal (θ t x ^ 2) = ∫⁻ x, ENNReal.ofReal (g (t, x) ^ 2) :=
        lintegral_congr_ae ((hθg t (by linarith)).mono fun x hx => by simp only [hx])
    _ ≤ ∫⁻ x, ENNReal.ofReal (g (1, x) ^ 2) := hmono
    _ = ∫⁻ x, ENNReal.ofReal (θ 1 x ^ 2) :=
        lintegral_congr_ae ((hθg 1 (by norm_num)).mono fun x hx => by simp only [hx])
    _ ≤ ENNReal.ofReal K₂ := hK₂ 1 ⟨by norm_num, by norm_num⟩

end CaffarelliVasseur2010
