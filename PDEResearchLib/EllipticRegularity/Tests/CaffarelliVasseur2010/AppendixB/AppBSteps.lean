import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDuhamel
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBPotential
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBFree
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBZygmund

/-!
# Appendix B: the two bootstrap steps

For a weak solution of `∂ₜθ + div(uθ) + Λθ = 0` whose `θ` and `u` have bounded `α`-Hölder
representatives `g`, `w` on `[t₁, ∞) × ℝᴺ`:

* `appB_holder_step` (`2α < 1`): `θ` is `2α`-Hölder on `[t₂, ∞) × ℝᴺ`, `t₂ > t₁`;
* `appB_c1beta_step` (`1 < 2α < 2`, `β ≤ 2α − 1`): `θ` is `C^{1,β}` on `(t₂, ∞) × ℝᴺ`.

Proof (paper, Appendix B). Fix a base point `y₀`, put `a = g(y₀)`, `c = w(y₀)`. Duhamel's formula in
the frame `c` (`eq_freeTerm_sub_duhamelTerm`) gives `g = freeTerm − duhamelTerm G`,
`G = (g − a)(w − c)`. The
Galilean change of variables `(t, x) ↦ (t, x − tc)` (`duhamelTerm_galilean`) turns the Duhamel
term into one in the rest frame, whose source vanishes to order `2α` at the image of `y₀`
(`pot_hyps`); the potential estimates (`potential_first`, `potential_second`) and the free term
bounds (`freeTerm_bounds`) then bound first and second increments at `y₀`; boundedness handles large
increments, and Zygmund's lemma (`exists_contDiffOn_one_and_fderiv_holder`) turns second differences
into `C^{1,β}`.
-/

open MeasureTheory Set

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Hölder representatives: constants, exponents, continuity -/

section Holder

variable {F : Type*} [NormedAddCommGroup F]

/-- The constant of `HolderRepr` can be enlarged. -/
theorem HolderRepr.mono_const {θ : ℝ → EuclideanSpace ℝ (Fin N) → F} {t₁ α C C' : ℝ}
    (h : HolderRepr θ t₁ α C) (hC : C ≤ C') : HolderRepr θ t₁ α C' := by
  obtain ⟨g, ⟨hb, hh⟩, hae⟩ := h
  exact ⟨g, ⟨fun p hp => (hb p hp).trans hC, fun p hp q hq => (hh p hp q hq).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _))⟩, hae⟩

/-- A Hölder representative on `[t₁, ∞)` is one on `[t₂, ∞)`, `t₂ ≥ t₁`. -/
theorem HolderRepr.mono_time {θ : ℝ → EuclideanSpace ℝ (Fin N) → F} {t₁ α C : ℝ}
    (h : HolderRepr θ t₁ α C) {t₂ : ℝ} (ht : t₁ ≤ t₂) : HolderRepr θ t₂ α C := by
  obtain ⟨g, ⟨hb, hh⟩, hae⟩ := h
  have hsub : ∀ p : ℝ × EuclideanSpace ℝ (Fin N), p ∈ Ici t₂ ×ˢ univ → p ∈ Ici t₁ ×ˢ univ :=
    fun p hp => ⟨ht.trans hp.1, hp.2⟩
  exact ⟨g, ⟨fun p hp => hb p (hsub p hp), fun p hp q hq => hh p (hsub p hp) q (hsub q hq)⟩,
    fun t ht' => hae t (ht.trans ht')⟩

/-- The constant of a Hölder representative is nonnegative. -/
theorem HolderRepr.nonneg {θ : ℝ → EuclideanSpace ℝ (Fin N) → F} {t₁ α C : ℝ}
    (h : HolderRepr θ t₁ α C) : 0 ≤ C := by
  obtain ⟨g, ⟨hb, -⟩, -⟩ := h
  exact (norm_nonneg _).trans (hb (t₁, 0) ⟨le_refl t₁, mem_univ _⟩)

/-- A bounded `α`-Hölder function is `α'`-Hölder (`0 ≤ α' ≤ α`) with constant `2C`. -/
theorem holder_mono_exp {x y C α α' : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ y) (hb : x ≤ 2 * C)
    (hh : x ≤ C * y ^ α) (hα' : 0 ≤ α') (hle : α' ≤ α) : x ≤ 2 * C * y ^ α' := by
  have hC : 0 ≤ C := by linarith
  rcases le_total y 1 with h1 | h1
  · calc x ≤ C * y ^ α := hh
      _ ≤ C * y ^ α' := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge' hd h1 hα' hle) hC
      _ ≤ 2 * C * y ^ α' := by have := Real.rpow_nonneg hd α'; nlinarith
  · calc x ≤ 2 * C * 1 := by linarith
      _ ≤ 2 * C * y ^ α' := mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 hα') (by linarith)

/-- A bounded `α`-Hölder representative is `α'`-Hölder (`0 ≤ α' ≤ α`) with constant `2C`. -/
theorem HolderRepr.mono_exp {θ : ℝ → EuclideanSpace ℝ (Fin N) → F} {t₁ α C : ℝ}
    (h : HolderRepr θ t₁ α C) {α' : ℝ} (hα' : 0 ≤ α') (hle : α' ≤ α) :
    HolderRepr θ t₁ α' (2 * C) := by
  have hC := h.nonneg
  obtain ⟨g, ⟨hb, hh⟩, hae⟩ := h
  refine ⟨g, ⟨fun p hp => (hb p hp).trans (by linarith), fun p hp q hq => ?_⟩, hae⟩
  exact holder_mono_exp (norm_nonneg _) dist_nonneg
    ((norm_sub_le _ _).trans (by linarith [hb p hp, hb q hq])) (hh p hp q hq) hα' hle

/-- The clamp `(t, x) ↦ (max t t₁, x)` onto `[t₁, ∞) × ℝᴺ`. -/
def clampT (t₁ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin N)) : ℝ × EuclideanSpace ℝ (Fin N) :=
  (max p.1 t₁, p.2)

/-- A Hölder representative can be chosen continuous on all of `ℝ × ℝᴺ`. -/
theorem HolderRepr.exists_continuous {θ : ℝ → EuclideanSpace ℝ (Fin N) → F} {t₁ α C : ℝ}
    (h : HolderRepr θ t₁ α C) (hα : 0 < α) :
    ∃ g : ℝ × EuclideanSpace ℝ (Fin N) → F, Continuous g ∧ BddHolderOn g (Ici t₁ ×ˢ univ) α C ∧
      ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x) := by
  obtain ⟨g, ⟨hb, hh⟩, hae⟩ := h
  have hmem : ∀ p, clampT t₁ p ∈ Ici t₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
    fun p => ⟨show t₁ ≤ max p.1 t₁ from le_max_right _ _, mem_univ _⟩
  have hfix : ∀ p ∈ Ici t₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))), clampT t₁ p = p :=
    fun p hp => Prod.ext (max_eq_left hp.1) rfl
  have hcl : Continuous (clampT (N := N) t₁) :=
    (continuous_fst.max continuous_const).prodMk continuous_snd
  have hcont : ContinuousOn g (Ici t₁ ×ˢ univ) := by
    intro p hp
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    have hC : 0 ≤ C := (norm_nonneg _).trans (hb p hp)
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, (C + 1) * δ ^ α < ε := by
      have ht : Filter.Tendsto (fun δ : ℝ => (C + 1) * δ ^ α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [Real.zero_rpow hα.ne'] using this.const_mul (C + 1)
      obtain ⟨δ, hδ⟩ := ((ht.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
      exact ⟨δ, hδ.2, hδ.1⟩
    refine ⟨δ, hδ, fun q hq hd => ?_⟩
    rw [dist_eq_norm]
    calc ‖g q - g p‖ ≤ C * dist q p ^ α := hh q hq p hp
      _ ≤ (C + 1) * δ ^ α := mul_le_mul (by linarith) (Real.rpow_le_rpow dist_nonneg hd.le hα.le)
          (Real.rpow_nonneg dist_nonneg _) (by linarith)
      _ < ε := hδε
  refine ⟨fun p => g (clampT t₁ p), hcont.comp_continuous hcl hmem, ⟨fun p hp => ?_,
    fun p hp q hq => ?_⟩, fun t ht => ?_⟩
  · simpa [hfix p hp] using hb p hp
  · simpa [hfix p hp, hfix q hq] using hh p hp q hq
  · filter_upwards [hae t ht] with x hx
    simp [hx, clampT, max_eq_left ht]

end Holder

/-! ### Galilean change of variables -/

/-- The Galilean map `(t, x) ↦ (t, x − tc)` (linear). -/
def gal (c : EuclideanSpace ℝ (Fin N)) (p : ℝ × EuclideanSpace ℝ (Fin N)) :
    ℝ × EuclideanSpace ℝ (Fin N) :=
  (p.1, p.2 - p.1 • c)

/-- The inverse Galilean map `(t, x) ↦ (t, x + tc)`. -/
def galInv (c : EuclideanSpace ℝ (Fin N)) (p : ℝ × EuclideanSpace ℝ (Fin N)) :
    ℝ × EuclideanSpace ℝ (Fin N) :=
  (p.1, p.2 + p.1 • c)

theorem galInv_gal (c : E) (p : ℝ × E) : galInv c (gal c p) = p := by
  simp [gal, galInv]

theorem gal_add (c : E) (p v : ℝ × E) : gal c (p + v) = gal c p + gal c v := by
  ext
  · simp [gal]
  · simp [gal, add_smul]; abel

theorem gal_sub (c : E) (p v : ℝ × E) : gal c (p - v) = gal c p - gal c v := by
  ext
  · simp [gal]
  · simp [gal, sub_smul]; abel

/-- `|(t, x + tc)| ≤ (1 + |c|) |(t, x)|`-type Lipschitz bound for `x ↦ x ± tc`. -/
theorem dist_shear_le (c : E) (s : ℝ) (p q : ℝ × E) :
    dist ((p.1, p.2 + (s * p.1) • c) : ℝ × E) (q.1, q.2 + (s * q.1) • c) ≤
      (1 + |s| * ‖c‖) * dist p q := by
  have h1 : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have h2 : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hd : 0 ≤ dist p q := dist_nonneg
  have hc : 0 ≤ |s| * ‖c‖ := by positivity
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  refine max_le (by nlinarith) ?_
  have : p.2 + (s * p.1) • c - (q.2 + (s * q.1) • c) = (p.2 - q.2) + (s * (p.1 - q.1)) • c := by
    rw [mul_sub, sub_smul]; abel
  rw [this]
  calc ‖(p.2 - q.2) + (s * (p.1 - q.1)) • c‖ ≤ ‖p.2 - q.2‖ + |s| * |p.1 - q.1| * ‖c‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ (1 + |s| * ‖c‖) * dist p q := by nlinarith [abs_nonneg s, norm_nonneg c]

theorem dist_gal_le (c : E) (p q : ℝ × E) : dist (gal c p) (gal c q) ≤ (1 + ‖c‖) * dist p q := by
  have h := dist_shear_le c (-1) p q
  simp only [neg_one_mul, neg_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at h
  exact h

theorem dist_galInv_le (c : E) (p q : ℝ × E) :
    dist (galInv c p) (galInv c q) ≤ (1 + ‖c‖) * dist p q := by
  have h := dist_shear_le c 1 p q
  simp only [one_mul, abs_one] at h
  exact h

theorem norm_gal_le (c : E) (v : ℝ × E) : ‖gal c v‖ ≤ (1 + ‖c‖) * ‖v‖ := by
  have h := dist_gal_le c v 0
  rwa [dist_zero_right, show gal c 0 = 0 by simp [gal], dist_zero_right] at h

/-- **Galilean change of variables** in the Duhamel term. -/
theorem duhamelTerm_galilean (G : ℝ × E → E) (t₁ : ℝ) (c : E) (p : ℝ × E) :
    duhamelTerm G t₁ c p = duhamelTerm (fun q => G (galInv c q)) t₁ 0 (gal c p) := by
  simp only [duhamelTerm, gal, galInv, smul_zero, sub_zero]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  rw [← integral_add_right_eq_self _ (s • c)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
  simp only
  rw [show p.2 - (p.1 - s) • c - (x₁ + s • c) = p.2 - p.1 • c - x₁ by rw [sub_smul]; abel,
    show p.2 - (p.1 - s) • c = p.2 - p.1 • c + s • c by rw [sub_smul]; abel]

/-! ### The source in the rest frame vanishes to order `2α` -/

/-- `(L d)^α ≤ L d^α` for `L ≥ 1`, `α ≤ 1`. -/
theorem rpow_mul_le_of_one_le {L d α : ℝ} (hL : 1 ≤ L) (hd : 0 ≤ d) (hα1 : α ≤ 1) :
    (L * d) ^ α ≤ L * d ^ α := by
  rw [Real.mul_rpow (by linarith) hd]
  gcongr
  calc L ^ α ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hα1
    _ = L := Real.rpow_one L

/-- Monotonicity of `d ↦ d^α` combined with `rpow_mul_le_of_one_le`. -/
theorem rpow_le_mul_rpow {L d d' α : ℝ} (hL : 1 ≤ L) (hd : 0 ≤ d) (hd' : d' ≤ L * d) (hd'0 : 0 ≤ d')
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : d' ^ α ≤ L * d ^ α :=
  (Real.rpow_le_rpow hd'0 hd' hα).trans (rpow_mul_le_of_one_le hL hd hα1)

/-- The hypotheses of the potential estimates for `G = (g − g(y₀))(w − w(y₀))` read in the frame
`c = w(y₀)`, with `M = 4C²(1 + C)²`. -/
theorem pot_hyps {g : ℝ × E → ℝ} {w : ℝ × E → E} {t₁ α C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C) (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    {y₀ : ℝ × E} (hy₀ : y₀ ∈ Ici t₁ ×ˢ (univ : Set E)) :
    (∀ y ∈ Ici t₁ ×ˢ (univ : Set E),
      ‖(g (galInv (w y₀) y) - g y₀) • (w (galInv (w y₀) y) - w y₀)‖ ≤ 4 * C ^ 2 * (1 + C) ^ 2) ∧
    (∀ y ∈ Ici t₁ ×ˢ (univ : Set E),
      ‖(g (galInv (w y₀) y) - g y₀) • (w (galInv (w y₀) y) - w y₀)‖ ≤
        4 * C ^ 2 * (1 + C) ^ 2 * dist y (gal (w y₀) y₀) ^ (2 * α)) ∧
    (∀ y ∈ Ici t₁ ×ˢ (univ : Set E), ∀ y' ∈ Ici t₁ ×ˢ (univ : Set E),
      ‖(g (galInv (w y₀) y) - g y₀) • (w (galInv (w y₀) y) - w y₀) -
        (g (galInv (w y₀) y') - g y₀) • (w (galInv (w y₀) y') - w y₀)‖ ≤
        4 * C ^ 2 * (1 + C) ^ 2 * dist y y' ^ α *
          (dist y (gal (w y₀) y₀) ^ α + dist y' (gal (w y₀) y₀) ^ α)) := by
  obtain ⟨hgb, hgh⟩ := hg
  obtain ⟨hwb, hwh⟩ := hw
  set c := w y₀
  set yt := gal c y₀
  have hC : 0 ≤ C := (norm_nonneg _).trans (hgb y₀ hy₀)
  set L := 1 + C with hLdef
  have hL : 1 ≤ L := by linarith
  have hcL : 1 + ‖c‖ ≤ L := by linarith [hwb y₀ hy₀]
  have hmem : ∀ y ∈ Ici t₁ ×ˢ (univ : Set E), galInv c y ∈ Ici t₁ ×ˢ (univ : Set E) :=
    fun y hy => ⟨hy.1, mem_univ _⟩
  have hdist : ∀ y y', dist (galInv c y) (galInv c y') ≤ L * dist y y' := fun y y' =>
    (dist_galInv_le c y y').trans (mul_le_mul_of_nonneg_right hcL dist_nonneg)
  -- the basic `α`-power comparison
  have hpow : ∀ y y', dist (galInv c y) (galInv c y') ^ α ≤ L * dist y y' ^ α := fun y y' =>
    rpow_le_mul_rpow hL dist_nonneg (hdist y y') dist_nonneg hα.le hα1
  have hy₀' : galInv c yt = y₀ := galInv_gal c y₀
  -- bounds on the factors
  have hA : ∀ y ∈ Ici t₁ ×ˢ (univ : Set E), |g (galInv c y) - g y₀| ≤ C * (L * dist y yt ^ α) :=
    fun y hy => by
      have := hgh _ (hmem y hy) y₀ hy₀
      rw [Real.norm_eq_abs] at this
      calc |g (galInv c y) - g y₀| ≤ C * dist (galInv c y) y₀ ^ α := this
        _ = C * dist (galInv c y) (galInv c yt) ^ α := by rw [hy₀']
        _ ≤ C * (L * dist y yt ^ α) := mul_le_mul_of_nonneg_left (hpow y yt) hC
  have hB : ∀ y ∈ Ici t₁ ×ˢ (univ : Set E), ‖w (galInv c y) - c‖ ≤ C * (L * dist y yt ^ α) :=
    fun y hy => by
      have := hwh _ (hmem y hy) y₀ hy₀
      calc ‖w (galInv c y) - c‖ ≤ C * dist (galInv c y) y₀ ^ α := this
        _ = C * dist (galInv c y) (galInv c yt) ^ α := by rw [hy₀']
        _ ≤ C * (L * dist y yt ^ α) := mul_le_mul_of_nonneg_left (hpow y yt) hC
  have hA2 : ∀ y ∈ Ici t₁ ×ˢ (univ : Set E), |g (galInv c y) - g y₀| ≤ 2 * C := fun y hy =>
    (abs_sub _ _).trans (by
      have h1 := hgb _ (hmem y hy); have h2 := hgb y₀ hy₀
      rw [Real.norm_eq_abs] at h1 h2; linarith)
  have hB2 : ∀ y ∈ Ici t₁ ×ˢ (univ : Set E), ‖w (galInv c y) - c‖ ≤ 2 * C := fun y hy =>
    (norm_sub_le _ _).trans (by linarith [hwb _ (hmem y hy), hwb y₀ hy₀])
  have hLL : 1 ≤ L ^ 2 := by nlinarith
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    calc |g (galInv c y) - g y₀| * ‖w (galInv c y) - c‖ ≤ (2 * C) * (2 * C) :=
          mul_le_mul (hA2 y hy) (hB2 y hy) (norm_nonneg _) (by linarith)
      _ = 4 * C ^ 2 * 1 := by ring
      _ ≤ 4 * C ^ 2 * L ^ 2 := by gcongr
  · rw [norm_smul, Real.norm_eq_abs]
    have hd := Real.rpow_nonneg (dist_nonneg (x := y) (y := yt)) α
    have h2α : dist y yt ^ (2 * α) = dist y yt ^ α * dist y yt ^ α := by
      rw [two_mul, Real.rpow_add' dist_nonneg (by linarith)]
    rw [h2α]
    calc |g (galInv c y) - g y₀| * ‖w (galInv c y) - c‖ ≤
          (C * (L * dist y yt ^ α)) * (C * (L * dist y yt ^ α)) :=
          mul_le_mul (hA y hy) (hB y hy) (norm_nonneg _) (by positivity)
      _ = 1 * C ^ 2 * L ^ 2 * (dist y yt ^ α * dist y yt ^ α) := by ring
      _ ≤ 4 * C ^ 2 * L ^ 2 * (dist y yt ^ α * dist y yt ^ α) := by gcongr; norm_num
  · have hsplit : (g (galInv c y) - g y₀) • (w (galInv c y) - c) -
        (g (galInv c y') - g y₀) • (w (galInv c y') - c) =
        (g (galInv c y) - g (galInv c y')) • (w (galInv c y) - c) +
          (g (galInv c y') - g y₀) • (w (galInv c y) - w (galInv c y')) := by
      simp only [sub_smul, smul_sub]; abel
    have hg12 : |g (galInv c y) - g (galInv c y')| ≤ C * (L * dist y y' ^ α) := by
      have := hgh _ (hmem y hy) _ (hmem y' hy')
      rw [Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hpow y y') hC)
    have hw12 : ‖w (galInv c y) - w (galInv c y')‖ ≤ C * (L * dist y y' ^ α) :=
      (hwh _ (hmem y hy) _ (hmem y' hy')).trans (mul_le_mul_of_nonneg_left (hpow y y') hC)
    have hd1 := Real.rpow_nonneg (dist_nonneg (x := y) (y := y')) α
    have hd2 := Real.rpow_nonneg (dist_nonneg (x := y) (y := yt)) α
    have hd3 := Real.rpow_nonneg (dist_nonneg (x := y') (y := yt)) α
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |g (galInv c y) - g (galInv c y')| * ‖w (galInv c y) - c‖ +
          |g (galInv c y') - g y₀| * ‖w (galInv c y) - w (galInv c y')‖ ≤
          (C * (L * dist y y' ^ α)) * (C * (L * dist y yt ^ α)) +
            (C * (L * dist y' yt ^ α)) * (C * (L * dist y y' ^ α)) := by
          have hb0 : 0 ≤ C * (L * dist y yt ^ α) := by positivity
          have hb1 : 0 ≤ C * (L * dist y' yt ^ α) := by positivity
          exact add_le_add (mul_le_mul hg12 (hB y hy) (norm_nonneg _) (by positivity))
            (mul_le_mul (hA y' hy') hw12 (norm_nonneg _) hb1)
      _ = 1 * C ^ 2 * L ^ 2 * dist y y' ^ α * (dist y yt ^ α + dist y' yt ^ α) := by ring
      _ ≤ 4 * C ^ 2 * L ^ 2 * dist y y' ^ α * (dist y yt ^ α + dist y' yt ^ α) := by
          gcongr; norm_num

/-! ### The bootstrap steps -/

/-- Duhamel's formula at a base point `y₀`, read in the rest frame of `c = w(y₀)`. -/
theorem duhamel_rest_frame (hN : 1 ≤ N) {θ : ℝ → E → ℝ} {u : ℝ → E → E}
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) {t₁ α C : ℝ} (ht₁ : 0 < t₁)
    (hα : 0 < α) (hα1 : α < 1) {g : ℝ × E → ℝ} {w : ℝ × E → E} (hgc : Continuous g)
    (hwc : Continuous w) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x)) (y₀ q : ℝ × E) (hq : t₁ < q.1) :
    g q = freeTerm (fun x => g (t₁, x)) t₁ (w y₀) q -
      duhamelTerm (fun y => (g (galInv (w y₀) y) - g y₀) • (w (galInv (w y₀) y) - w y₀)) t₁ 0
        (gal (w y₀) q) := by
  rw [eq_freeTerm_sub_duhamelTerm hN hsol ht₁ hα hα1 hgc hwc hg hw hθg huw (w y₀) (g y₀) q hq,
    duhamelTerm_galilean]

/-- The rest-frame source is continuous. -/
theorem continuous_restSource {g : ℝ × E → ℝ} {w : ℝ × E → E} (hgc : Continuous g)
    (hwc : Continuous w) (y₀ : ℝ × E) :
    Continuous fun y => (g (galInv (w y₀) y) - g y₀) • (w (galInv (w y₀) y) - w y₀) := by
  have hi : Continuous (galInv (N := N) (w y₀)) :=
    continuous_fst.prodMk (continuous_snd.add (continuous_fst.smul continuous_const))
  exact ((hgc.comp hi).sub continuous_const).smul ((hwc.comp hi).sub continuous_const)

/-- `(L d)^e ≤ L² d^e` for `L ≥ 1`, `e ≤ 2`. -/
theorem rpow_mul_le_sq {L d e : ℝ} (hL : 1 ≤ L) (hd : 0 ≤ d) (he2 : e ≤ 2) :
    (L * d) ^ e ≤ L ^ 2 * d ^ e := by
  rw [Real.mul_rpow (by linarith) hd]
  gcongr
  calc L ^ e ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL he2
    _ = L ^ 2 := by norm_cast

/-- `d^a ≤ d^b` for `0 ≤ d ≤ 1`, `b ≤ a`. -/
theorem rpow_le_rpow_small {d a b : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hb : 0 ≤ b) (hba : b ≤ a) :
    d ^ a ≤ d ^ b :=
  Real.rpow_le_rpow_of_exponent_ge' hd hd1 hb hba

/-- **First bootstrap step** (`2α < 1`): `C^α` for `θ` and `u` gives `C^{2α}` for `θ`. -/
theorem appB_holder_step (hN : 1 ≤ N) {θ : ℝ → E → ℝ} {u : ℝ → E → E}
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) {t₁ t₂ α C : ℝ} (ht₁ : 0 < t₁)
    (ht : t₁ < t₂) (hα : 0 < α) (hα2 : 2 * α < 1)
    (hθ : HolderRepr θ t₁ α C) (hu : HolderRepr u t₁ α C) :
    ∃ C' : ℝ, HolderRepr θ t₂ (2 * α) C' := by
  have hC := hθ.nonneg
  obtain ⟨g, hgc, hg, hθg⟩ := hθ.exists_continuous hα
  obtain ⟨w, hwc, hw, huw⟩ := hu.exists_continuous hα
  have hα1 : α < 1 := by linarith
  obtain ⟨K, hK⟩ := potential_first (N := N) hα hα2
  obtain ⟨Kf, hKf⟩ := freeTerm_bounds hN (sub_pos.2 ht)
  set L := 1 + C with hLdef
  have hL : 1 ≤ L := by linarith
  set M := 4 * C ^ 2 * L ^ 2 with hMdef
  have hM : 0 ≤ M := by positivity
  have hS : ∀ p : ℝ × E, p ∈ Ici t₂ ×ˢ (univ : Set E) → p ∈ Ici t₁ ×ˢ (univ : Set E) :=
    fun p hp => ⟨ht.le.trans hp.1, mem_univ _⟩
  set C' := |Kf| * C * L + |K| * M * L ^ 2 + 2 * C
  have hC'C : C ≤ C' := by
    have : 0 ≤ |Kf| * C * L + |K| * M * L ^ 2 := by positivity
    linarith
  refine ⟨C', g, ⟨fun p hp => (hg.1 p (hS p hp)).trans hC'C, fun p hp y₀ hy₀ => ?_⟩,
    fun t ht' => hθg t (ht.le.trans ht')⟩
  rw [Real.norm_eq_abs]
  set d := dist p y₀
  have hd : 0 ≤ d := dist_nonneg
  have hd2 := Real.rpow_nonneg hd (2 * α)
  -- the representation at `p` and `y₀`
  have hp1 : t₁ < p.1 := lt_of_lt_of_le ht hp.1
  have hy1 : t₁ < y₀.1 := lt_of_lt_of_le ht hy₀.1
  have hle2 : |g p - g y₀| ≤ 2 * C := by
    have e1 := hg.1 p (hS p hp); have e2 := hg.1 y₀ (hS y₀ hy₀)
    rw [Real.norm_eq_abs] at e1 e2
    exact (abs_sub _ _).trans (by linarith)
  have hrep := congrArg₂ (· - ·)
    (duhamel_rest_frame hN hsol ht₁ hα hα1 hgc hwc hg hw hθg huw y₀ p hp1)
    (duhamel_rest_frame hN hsol ht₁ hα hα1 hgc hwc hg hw hθg huw y₀ y₀ hy1)

  set c := w y₀
  have hcC : ‖c‖ ≤ C := hw.1 y₀ (hS y₀ hy₀)
  -- the potential estimate
  obtain ⟨h1, h2, h3⟩ := pot_hyps hα hα1.le hg hw (hS y₀ hy₀)
  have hpot := hK t₁ M _ (gal c y₀) (continuous_restSource hgc hwc y₀) hy1.le h1 h2 h3 (gal c p)
    ⟨(hS p hp).1, mem_univ _⟩
  have hgd : dist (gal c p) (gal c y₀) ≤ L * d :=
    (dist_gal_le c p y₀).trans (mul_le_mul_of_nonneg_right (by linarith) hd)
  have hpot' : |duhamelTerm (fun y => (g (galInv c y) - g y₀) • (w (galInv c y) - c)) t₁ 0
      (gal c p) - duhamelTerm (fun y => (g (galInv c y) - g y₀) • (w (galInv c y) - c)) t₁ 0
      (gal c y₀)| ≤ |K| * M * L ^ 2 * d ^ (2 * α) := by
    refine hpot.trans ?_
    calc K * M * dist (gal c p) (gal c y₀) ^ (2 * α) ≤ |K| * M * (L * d) ^ (2 * α) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) hM)
            (Real.rpow_le_rpow dist_nonneg hgd (by linarith)) (by positivity) (by positivity)
      _ ≤ |K| * M * (L ^ 2 * d ^ (2 * α)) :=
          mul_le_mul_of_nonneg_left (rpow_mul_le_sq hL hd (by linarith))
            (by positivity)
      _ = |K| * M * L ^ 2 * d ^ (2 * α) := by ring
  -- the free term
  have hb : ∀ x, |(fun x => g (t₁, x)) x| ≤ C := fun x => by
    have := hg.1 (t₁, x) ⟨le_refl t₁, mem_univ _⟩; rwa [Real.norm_eq_abs] at this
  have hbm : Measurable fun x => g (t₁, x) :=
    (hgc.comp (continuous_const.prodMk continuous_id)).measurable
  have hfree := (hKf _ C C t₁ c hbm hb hcC).1 p y₀ (by rw [add_sub_cancel]; exact hp.1)
    (by rw [add_sub_cancel]; exact hy₀.1)
  have hX : 0 ≤ C * L * d := by positivity
  have hfree' : |freeTerm (fun x => g (t₁, x)) t₁ c p - freeTerm (fun x => g (t₁, x)) t₁ c y₀| ≤
      |Kf| * C * L * d := by
    refine hfree.trans ?_
    calc Kf * C * (1 + C) * d = Kf * (C * L * d) := by rw [hLdef]; ring
      _ ≤ |Kf| * (C * L * d) := mul_le_mul_of_nonneg_right (le_abs_self _) hX
      _ = |Kf| * C * L * d := by ring
  -- combine
  have hcomb : |g p - g y₀| ≤ |Kf| * C * L * d + |K| * M * L ^ 2 * d ^ (2 * α) := by
    rw [hrep, show ∀ a b a' b' : ℝ, a - b - (a' - b') = (a - a') - (b - b') from
      fun _ _ _ _ => by ring]
    exact (abs_sub _ _).trans (add_le_add hfree' hpot')
  rcases le_total d 1 with hd1 | hd1
  · refine hcomb.trans ?_
    have hdd : d ≤ d ^ (2 * α) := by
      calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
        _ ≤ d ^ (2 * α) := rpow_le_rpow_small hd hd1 (by linarith) hα2.le
    have h0 : 0 ≤ |Kf| * C * L := by positivity
    have h0' : 0 ≤ |K| * M * L ^ 2 := by positivity
    nlinarith
  · have h1d : 1 ≤ d ^ (2 * α) := Real.one_le_rpow hd1 (by linarith)
    have h0 : 0 ≤ |Kf| * C * L + |K| * M * L ^ 2 := by positivity
    nlinarith


/-- Points `p ± v`, `p` lie in `[t₁, ∞) × ℝᴺ` (strictly after `t₁`) when `t ≤ p.1 − ‖v‖`, `t₁ < t`. -/
theorem mem_of_le_sub_norm {t₁ t : ℝ} (ht : t₁ < t) {p v : ℝ × E} (hpv : t ≤ p.1 - ‖v‖) :
    t₁ < (p + v).1 ∧ t₁ < (p - v).1 ∧ t₁ < p.1 := by
  have h := abs_le.1 ((Real.norm_eq_abs v.1).symm.le.trans (norm_fst_le v))
  have hv := norm_nonneg v
  simp only [Prod.fst_add, Prod.fst_sub]
  refine ⟨by linarith [h.1], by linarith [h.2], by linarith⟩

/-- **Second bootstrap step** (`1 < 2α < 2`): `C^α` for `θ` and `u` gives `C^{1,β}`, `β ≤ 2α − 1`. -/
theorem appB_c1beta_step (hN : 1 ≤ N) {θ : ℝ → E → ℝ} {u : ℝ → E → E}
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) {t₁ t₂ α β C : ℝ} (ht₁ : 0 < t₁)
    (ht : t₁ < t₂) (hα : 1 / 2 < α) (hα1 : α < 1) (hβ : 0 < β) (hβα : β ≤ 2 * α - 1)
    (hθ : HolderRepr θ t₁ α C) (hu : HolderRepr u t₁ α C) :
    ∃ C' : ℝ, ∃ g : ℝ × E → ℝ, ContDiffOn ℝ 1 g (Set.Ioi t₂ ×ˢ Set.univ) ∧
      (∀ p ∈ Set.Ioi t₂ ×ˢ (Set.univ : Set E), ∀ q ∈ Set.Ioi t₂ ×ˢ (Set.univ : Set E),
        ‖fderiv ℝ g p - fderiv ℝ g q‖ ≤ C' * dist p q ^ β) ∧
      ∀ t, t₂ < t → θ t =ᵐ[volume] fun x => g (t, x) := by
  have hα0 : 0 < α := by linarith
  have hC := hθ.nonneg
  obtain ⟨g, hgc, hg, hθg⟩ := hθ.exists_continuous hα0
  obtain ⟨w, hwc, hw, huw⟩ := hu.exists_continuous hα0
  obtain ⟨K, hK⟩ := potential_second (N := N) hα hα1
  set tm := (t₁ + t₂) / 2 with htm
  have htm1 : t₁ < tm := by rw [htm]; linarith
  have htm2 : tm < t₂ := by rw [htm]; linarith
  obtain ⟨Kf, hKf⟩ := freeTerm_bounds hN (sub_pos.2 htm1)
  set L := 1 + C with hLdef
  have hL : 1 ≤ L := by linarith
  set M := 4 * C ^ 2 * L ^ 2 with hMdef
  have hM : 0 ≤ M := by positivity
  set r₀ := min 1 ((tm - t₁) / L) with hr₀
  have hr₀0 : 0 < r₀ := lt_min one_pos (div_pos (by linarith) (by linarith))
  set Mz := C + (|Kf| * C * L ^ 2 + |K| * M * L ^ 2) + 4 * C * r₀ ^ (-(2 * α)) with hMz
  have hMzC : C ≤ Mz := by
    have : 0 ≤ |Kf| * C * L ^ 2 + |K| * M * L ^ 2 := by positivity
    have : 0 ≤ 4 * C * r₀ ^ (-(2 * α)) := by positivity
    linarith
  have hS : ∀ q : ℝ × E, t₁ < q.1 → q ∈ Ici t₁ ×ˢ (univ : Set E) :=
    fun q hq => ⟨hq.le, mem_univ _⟩
  have habs : ∀ q : ℝ × E, t₁ < q.1 → |g q| ≤ C := fun q hq => by
    have := hg.1 q (hS q hq); rwa [Real.norm_eq_abs] at this
  -- the second-difference bound
  have hz : ∀ p v : ℝ × E, tm ≤ p.1 - ‖v‖ →
      |g (p + v) + g (p - v) - 2 * g p| ≤ Mz * ‖v‖ ^ (1 + (2 * α - 1)) := by
    intro p v hpv
    rw [show 1 + (2 * α - 1) = 2 * α by ring]
    obtain ⟨hp1, hp2, hp0⟩ := mem_of_le_sub_norm htm1 hpv
    have hv := norm_nonneg v
    have hv2 := Real.rpow_nonneg hv (2 * α)
    have hbig : |g (p + v) + g (p - v) - 2 * g p| ≤ 4 * C := by
      have e1 := habs _ hp1; have e2 := habs _ hp2; have e0 := habs _ hp0
      calc |g (p + v) + g (p - v) - 2 * g p| ≤ |g (p + v)| + |g (p - v)| + 2 * |g p| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_two]
            linarith [abs_add_le (g (p + v)) (g (p - v))]
        _ ≤ 4 * C := by linarith
    rcases le_or_gt ‖v‖ r₀ with hvr | hvr
    · -- small increments: Duhamel + potential estimate + free term
      have hv1 : ‖v‖ ≤ 1 := hvr.trans (min_le_left _ _)
      have hvL : L * ‖v‖ ≤ tm - t₁ := by
        have := hvr.trans (min_le_right _ _)
        rwa [le_div_iff₀ (by linarith), mul_comm] at this
      set c := w p
      have hcC : ‖c‖ ≤ C := hw.1 p (hS p hp0)
      have hrep : ∀ q : ℝ × E, t₁ < q.1 → g q = freeTerm (fun x => g (t₁, x)) t₁ c q -
          duhamelTerm (fun y => (g (galInv c y) - g p) • (w (galInv c y) - c)) t₁ 0 (gal c q) :=
        fun q hq => duhamel_rest_frame hN hsol ht₁ hα0 hα1 hgc hwc hg hw hθg huw p q hq
      have e1 := hrep _ hp1
      have e2 := hrep _ hp2
      have e0 := hrep _ hp0
      rw [gal_add] at e1
      rw [gal_sub] at e2
      set D := duhamelTerm (fun y => (g (galInv c y) - g p) • (w (galInv c y) - c)) t₁ 0
      set Fr := freeTerm (fun x => g (t₁, x)) t₁ c
      have e : g (p + v) + g (p - v) - 2 * g p = (Fr (p + v) + Fr (p - v) - 2 * Fr p) -
          (D (gal c p + gal c v) + D (gal c p - gal c v) - 2 * D (gal c p)) := by
        linear_combination e1 + e2 - 2 * e0
      -- potential estimate
      obtain ⟨h1, h2, h3⟩ := pot_hyps hα0 hα1.le hg hw (hS p hp0)
      have hgv : ‖gal c v‖ ≤ L * ‖v‖ :=
        (norm_gal_le c v).trans (mul_le_mul_of_nonneg_right (by linarith) hv)
      have hcond : t₁ ≤ (gal c p).1 - ‖gal c v‖ := by
        show t₁ ≤ p.1 - ‖gal c v‖
        linarith
      have hpot := hK t₁ M _ (gal c p) (continuous_restSource hgc hwc p) h1 h2 h3 (gal c v) hcond
      have hpot' : |D (gal c p + gal c v) + D (gal c p - gal c v) - 2 * D (gal c p)| ≤
          |K| * M * L ^ 2 * ‖v‖ ^ (2 * α) := by
        refine hpot.trans ?_
        calc K * M * ‖gal c v‖ ^ (2 * α) ≤ |K| * M * (L * ‖v‖) ^ (2 * α) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) hM)
                (Real.rpow_le_rpow (norm_nonneg _) hgv (by linarith)) (by positivity)
                (by positivity)
          _ ≤ |K| * M * (L ^ 2 * ‖v‖ ^ (2 * α)) :=
              mul_le_mul_of_nonneg_left (rpow_mul_le_sq hL hv (by linarith))
                (by positivity)
          _ = |K| * M * L ^ 2 * ‖v‖ ^ (2 * α) := by ring
      -- free term
      have hb : ∀ x, |(fun x => g (t₁, x)) x| ≤ C := fun x => by
        have := hg.1 (t₁, x) ⟨le_refl t₁, mem_univ _⟩; rwa [Real.norm_eq_abs] at this
      have hbm : Measurable fun x => g (t₁, x) :=
        (hgc.comp (continuous_const.prodMk continuous_id)).measurable
      have hfree := (hKf _ C C t₁ c hbm hb hcC).2 p v (by rw [add_sub_cancel]; exact hpv)
      have hvv : ‖v‖ ^ 2 ≤ ‖v‖ ^ (2 * α) := by
        calc ‖v‖ ^ 2 = ‖v‖ ^ (2 : ℝ) := by norm_cast
          _ ≤ ‖v‖ ^ (2 * α) := rpow_le_rpow_small hv hv1 (by linarith) (by linarith)
      have hfree' : |Fr (p + v) + Fr (p - v) - 2 * Fr p| ≤ |Kf| * C * L ^ 2 * ‖v‖ ^ (2 * α) := by
        refine hfree.trans ?_
        have hX : 0 ≤ C * L ^ 2 := by positivity
        calc Kf * C * (1 + C) ^ 2 * ‖v‖ ^ 2 = Kf * (C * L ^ 2) * ‖v‖ ^ 2 := by rw [hLdef]; ring
          _ ≤ |Kf| * (C * L ^ 2) * ‖v‖ ^ (2 * α) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hX) hvv (by positivity)
                (by positivity)
          _ = |Kf| * C * L ^ 2 * ‖v‖ ^ (2 * α) := by ring
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add hfree' hpot').trans ?_)
      have h0 : 0 ≤ C + 4 * C * r₀ ^ (-(2 * α)) := by positivity
      have hsplit : Mz * ‖v‖ ^ (2 * α) = (|Kf| * C * L ^ 2 * ‖v‖ ^ (2 * α) +
          |K| * M * L ^ 2 * ‖v‖ ^ (2 * α)) + (C + 4 * C * r₀ ^ (-(2 * α))) * ‖v‖ ^ (2 * α) := by
        rw [hMz]; ring
      rw [hsplit]
      have := mul_nonneg h0 hv2
      linarith
    · -- large increments: boundedness
      refine hbig.trans ?_
      have hr : r₀ ^ (2 * α) ≤ ‖v‖ ^ (2 * α) := Real.rpow_le_rpow hr₀0.le hvr.le (by linarith)
      have hrr : r₀ ^ (-(2 * α)) * r₀ ^ (2 * α) = 1 := by
        rw [← Real.rpow_add hr₀0]; simp
      have h4 : 4 * C ≤ 4 * C * r₀ ^ (-(2 * α)) * ‖v‖ ^ (2 * α) := by
        have hrp : 0 ≤ r₀ ^ (-(2 * α)) := by positivity
        calc 4 * C = 4 * C * (r₀ ^ (-(2 * α)) * r₀ ^ (2 * α)) := by rw [hrr, mul_one]
          _ ≤ 4 * C * (r₀ ^ (-(2 * α)) * ‖v‖ ^ (2 * α)) := by gcongr
          _ = 4 * C * r₀ ^ (-(2 * α)) * ‖v‖ ^ (2 * α) := by ring
      have h0 : 0 ≤ (C + (|Kf| * C * L ^ 2 + |K| * M * L ^ 2)) * ‖v‖ ^ (2 * α) := by positivity
      have hsplit : Mz * ‖v‖ ^ (2 * α) = (C + (|Kf| * C * L ^ 2 + |K| * M * L ^ 2)) *
          ‖v‖ ^ (2 * α) + 4 * C * r₀ ^ (-(2 * α)) * ‖v‖ ^ (2 * α) := by
        rw [hMz]; ring
      rw [hsplit]
      linarith
  -- Zygmund
  obtain ⟨Cz, hcd, hDb, hDh⟩ := exists_contDiffOn_one_and_fderiv_holder (γ := 2 * α - 1)
      (by linarith)
    (M := Mz) htm2
    (fun q hq => (habs q (lt_of_lt_of_le htm1 hq.1)).trans hMzC) hz
  refine ⟨2 * Cz, g, hcd, fun p hp q hq => ?_, fun t ht' => hθg t (by linarith)⟩
  exact holder_mono_exp (norm_nonneg _) dist_nonneg
    ((norm_sub_le _ _).trans (by linarith [hDb p hp, hDb q hq])) (hDh p hp q hq) hβ.le hβα

end CaffarelliVasseur2010
