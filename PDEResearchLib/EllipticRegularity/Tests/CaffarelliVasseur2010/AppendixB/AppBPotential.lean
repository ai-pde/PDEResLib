import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBPotentialSlice

/-!
# Appendix B: potential estimates for `∂ₜ + Λ`

For `G : ℝ × ℝᴺ → ℝᴺ` vanishing to order `2α` at a base point `y₀` (in the product form produced by
`G = (θ − θ(y₀))(u − u(y₀))`) the Duhamel integral `D = duhamelTerm G t₁ 0` satisfies

* `potential_first` (`2α < 1`): `|D(p) − D(y₀)| ≤ K M |p − y₀|^{2α}`;
* `potential_second` (`1 < 2α < 2`): `|D(y₀ + v) + D(y₀ − v) − 2D(y₀)| ≤ K M |v|^{2α}`.

Paper (Appendix B): near/far splitting at `B_{10h}(y₀)`; near part without cancellation for the
`y₀` term, slice cancellation `∫ ∇ₓP_τ = 0` for the shifted term; far part from
`|∇K(y)| ≤ C|y|^{−m−1}` (`m = N + 1`, `K = ∇ₓP̃` homogeneous of degree `−m`). Second order:
`Q₁(y, v) = Q₀(y, v) − Q₀(y − v, v)` near, `|Q₁| ≤ C|v|²|y|^{−m−2}` far off the strip `|s − t₀| ≤ |v|`,
and `|Q₁| ≤ C|v||x|^{−N−2}` on the strip.

**Proof here (slice by slice).** With `h = |p − y₀|` and the cut `L = y₀.1 − 10h`, each time slice
`I_p(s) = ∫ ⟪∇ₓP_{t−s}(x − x₁), G(s,x₁) − G(s,x)⟫ dx₁` is bounded
(`AppBPotentialSlice`): for `s > L` separately, using the subtraction at the kernel centre and the
moments `∫ |∇ₓP_τ(z)||z|^β = c_β τ^{β−1}` (this replaces the paper's slice cancellation and strip
analysis); for `s ≤ L` through `∫ ∇ₓP_τ = 0` and the first/second differences of the kernel
(`AppBPotentialKernel`, by homogeneity and compactness). Integrating in `s` gives `h^{2α}`.
The hypotheses `hN`, `t₁ ≤ y₀.1`, `p.1 ≥ t₁`, `t₁ ≤ y₀.1 − |v|` are not needed.
-/

open MeasureTheory Set

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

variable {G : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {t₁ M α : ℝ}
  {y₀ : ℝ × EuclideanSpace ℝ (Fin N)}

/-- `dist ((s, x), y₀) ≤ ρ` from the two coordinate bounds. -/
theorem dist_pair_le {s ρ : ℝ} {x : E} (h1 : |s - y₀.1| ≤ ρ) (h2 : ‖x - y₀.2‖ ≤ ρ) :
    dist ((s, x) : ℝ × E) y₀ ≤ ρ := by
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]; exact max_le h1 h2

theorem abs_fst_sub_le (p q : ℝ × E) : |p.1 - q.1| ≤ dist p q := by
  rw [← Real.dist_eq]; exact le_max_left _ _

theorem norm_snd_sub_le (p q : ℝ × E) : ‖p.2 - q.2‖ ≤ dist p q := by
  rw [← dist_eq_norm]; exact le_max_right _ _

/-- Near-region hypothesis of `abs_sliceJ_le_near` for a point within `h` of `y₀`, with cut
`L = y₀.1 − 10h`. -/
theorem near_dist_le {p : ℝ × E} {h : ℝ} (hp : dist p y₀ ≤ h) (hh : 0 ≤ h) :
    ∀ s, y₀.1 - 10 * h < s → s < p.1 → dist ((s, p.2) : ℝ × E) y₀ ≤ 10 * h := by
  intro s hs1 hs2
  have h1 := abs_fst_sub_le p y₀
  have h2 := norm_snd_sub_le p y₀
  refine dist_pair_le (abs_le.2 ⟨by linarith, by linarith [(abs_le.1 h1).2]⟩) (by linarith)

/-- The integrated far bound: `∫_{t₁}^{L} c h^k (y₀.1 − s)^{2α−k−1} ds ≤ c 10^{2α−k} h^{2α}/(k − 2α)`
for `L = y₀.1 − 10h` and `2α < k`. -/
theorem integral_far_le {c h α : ℝ} (hc : 0 ≤ c) (hh : 0 < h) {k : ℕ} (hk : 2 * α < k) (t₀ : ℝ) :
    ∫ s in Ioc t₁ (t₀ - 10 * h), c * h ^ k * (t₀ - s) ^ (2 * α - k - 1)
      ≤ c * 10 ^ (2 * α - k) / (k - 2 * α) * h ^ (2 * α) := by
  have hL : t₀ - 10 * h < t₀ := by linarith
  rw [integral_const_mul]
  have := integral_far_rpow_le (a := t₁) (γ := 2 * α - k - 1) (by linarith) hL
  rw [sub_sub_cancel, show 2 * α - k - 1 + 1 = 2 * α - k by ring,
    show -(2 * α - k) = k - 2 * α by ring] at this
  have hpos : 0 < (k : ℝ) - 2 * α := by linarith
  calc _ ≤ c * h ^ k * ((10 * h) ^ (2 * α - k) / (k - 2 * α)) := by gcongr
    _ = c * 10 ^ (2 * α - k) / (k - 2 * α) * (h ^ k * h ^ (2 * α - k)) := by
        rw [Real.mul_rpow (by norm_num) hh.le]; ring
    _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hh]; ring_nf

/-- **First-order estimate**, assembled from the slice bounds. -/
theorem abs_duhamel_sub_le (hG : PotHyp G t₁ M α y₀) (hα : 0 < α) (hα2 : 2 * α < 1) {C₁ : ℝ}
    (hC₁0 : 0 ≤ C₁) (hC₁ : ∀ Y u : ℝ × E, 10 * ‖u‖ ≤ ‖Y‖ →
      ‖gradPK (Y + u) - gradPK Y‖ ≤ C₁ * ‖u‖ * ‖Y‖ ^ (-((N : ℝ) + 2)))
    {p : ℝ × E} :
    |duhamelTerm G t₁ 0 p - duhamelTerm G t₁ 0 y₀|
      ≤ (2 * nearConst N α + C₁ * farConst N ((N : ℝ) + 2 - 2 * α) * 10 ^ (2 * α - 1)
          / (1 - 2 * α)) * M * dist p y₀ ^ (2 * α) := by
  have hα1 : α < 1 := by linarith
  have hM := hG.M_nonneg
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist p y₀) with h0 | hh
  · rw [dist_eq_zero.1 h0.symm, sub_self, abs_zero, dist_self, Real.zero_rpow (by linarith),
      mul_zero]
  have hp1 := abs_le.1 (abs_fst_sub_le p y₀)
  set h := dist p y₀ with h_def
  set L := y₀.1 - 10 * h
  set fc := farConst N ((N : ℝ) + 2 - 2 * α)
  have hfc : 0 ≤ fc := farConst_nonneg _
  set far : ℝ → ℝ := fun s => C₁ * fc * M * h * (y₀.1 - s) ^ (2 * α - 2)
  set B : ℝ → ℝ := fun s => (Ioo L p.1).indicator (nearB N M α (10 * h) p.1) s
    + (Ioo L y₀.1).indicator (nearB N M α (10 * h) y₀.1) s + (Ioc t₁ L).indicator far s
  have i1 := (integrableOn_nearB (N := N) hα M (10 * h) L p.1).integrable_indicator
    measurableSet_Ioo
  have i2 := (integrableOn_nearB (N := N) hα M (10 * h) L y₀.1).integrable_indicator
    measurableSet_Ioo
  have i3 : Integrable ((Ioc t₁ L).indicator far) :=
    IntegrableOn.integrable_indicator ((integrableOn_far_rpow _ (by linarith : L < y₀.1)).const_mul
      (C₁ * fc * M * h)) measurableSet_Ioc
  have n1 : ∀ s, 0 ≤ (Ioo L p.1).indicator (nearB N M α (10 * h) p.1) s :=
    indicator_nonneg fun s hs => nearB_nonneg hM (by linarith) hs.2
  have n2 : ∀ s, 0 ≤ (Ioo L y₀.1).indicator (nearB N M α (10 * h) y₀.1) s :=
    indicator_nonneg fun s hs => nearB_nonneg hM (by linarith) hs.2
  have n3 : ∀ s, 0 ≤ (Ioc t₁ L).indicator far s := indicator_nonneg fun s hs => by
    have : 0 ≤ y₀.1 - s := by linarith [hs.2]
    simp only [far]; positivity
  have hpt : ∀ s, ‖sliceJ G t₁ p s - sliceJ G t₁ y₀ s‖ ≤ B s := by
    intro s
    rw [Real.norm_eq_abs]
    rcases le_or_gt s L with hsL | hsL
    · by_cases hst : t₁ < s
      · have hJp : sliceJ G t₁ p s = sliceI G p s :=
          indicator_of_mem (show s ∈ Ioo t₁ p.1 from ⟨hst, by linarith⟩) _
        have hJy : sliceJ G t₁ y₀ s = sliceI G y₀ s :=
          indicator_of_mem (show s ∈ Ioo t₁ y₀.1 from ⟨hst, by linarith⟩) _
        have hfar : (Ioc t₁ L).indicator far s = far s :=
          indicator_of_mem (show s ∈ Ioc t₁ L from ⟨hst, hsL⟩) _
        rw [hJp, hJy]
        have := abs_sliceI_sub_le hG hα1 hC₁ hC₁0 hst.le (by linarith) (by linarith)
          (by linarith)
        simp only [B, hfar, far]
        linarith [n1 s, n2 s]
      · have hJp : sliceJ G t₁ p s = 0 := indicator_of_notMem (fun hs => hst hs.1) _
        have hJy : sliceJ G t₁ y₀ s = 0 := indicator_of_notMem (fun hs => hst hs.1) _
        rw [hJp, hJy, sub_zero, abs_zero]
        linarith [n1 s, n2 s, n3 s]
    · have a1 := abs_sliceJ_le_near hG hα hα1 (by linarith) (near_dist_le le_rfl hh.le) hsL
      have a2 := abs_sliceJ_le_near hG hα hα1 (p := y₀) (by linarith)
        (near_dist_le (by rw [dist_self]; exact hh.le) hh.le) hsL
      calc _ ≤ |sliceJ G t₁ p s| + |sliceJ G t₁ y₀ s| := abs_sub _ _
        _ ≤ B s := by simp only [B]; linarith [n3 s]
  rw [duhamelTerm_eq, duhamelTerm_eq, ← integral_sub (integrable_sliceJ hG hα hα1 p)
    (integrable_sliceJ hG hα hα1 y₀), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((i1.add i2).add i3)
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_indicator measurableSet_Ioo,
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioc]
  have e1 := integral_nearB_le (N := N) hM hα hh (by linarith : L ≤ p.1) (by linarith)
    (by linarith : (0 : ℝ) ≤ 10 * h) (by linarith)
  have e2 := integral_nearB_le (N := N) hM hα hh (by linarith : L ≤ y₀.1) (by linarith)
    (by linarith : (0 : ℝ) ≤ 10 * h) (by linarith)
  have e3 := integral_far_le (t₁ := t₁) (c := C₁ * fc * M) (by positivity) hh
    (k := 1) (by rw [Nat.cast_one]; exact hα2) y₀.1
  rw [show (2 : ℝ) * α - ((1 : ℕ) : ℝ) - 1 = 2 * α - 2 by push_cast; ring, pow_one,
    Nat.cast_one] at e3
  simp only [far]
  calc _ ≤ nearConst N α * M * h ^ (2 * α) + nearConst N α * M * h ^ (2 * α)
        + C₁ * fc * M * 10 ^ (2 * α - 1) / (1 - 2 * α) * h ^ (2 * α) := by
        gcongr
    _ = _ := by ring

/-- **Second-order estimate**, assembled from the slice bounds. -/
theorem abs_duhamel_add_sub_le (hG : PotHyp G t₁ M α y₀) (hα : 1 / 2 < α) (hα1 : α < 1)
    {C₂ : ℝ} (hC₂0 : 0 ≤ C₂) (hC₂ : ∀ Y u : ℝ × E, 10 * ‖u‖ ≤ ‖Y‖ →
      ‖gradPK (Y + u) + gradPK (Y - u) - (2 : ℝ) • gradPK Y‖
        ≤ C₂ * ‖u‖ ^ 2 * ‖Y‖ ^ (-((N : ℝ) + 3)))
    (v : ℝ × E) :
    |duhamelTerm G t₁ 0 (y₀ + v) + duhamelTerm G t₁ 0 (y₀ - v) - 2 * duhamelTerm G t₁ 0 y₀|
      ≤ (4 * nearConst N α + C₂ * farConst N ((N : ℝ) + 3 - 2 * α) * 10 ^ (2 * α - 2)
          / (2 - 2 * α)) * M * ‖v‖ ^ (2 * α) := by
  have hα0 : 0 < α := by linarith
  have hM := hG.M_nonneg
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hh
  · rw [norm_eq_zero.1 h0.symm, add_zero, sub_zero, norm_zero, Real.zero_rpow (by linarith),
      mul_zero, show ∀ a : ℝ, a + a - 2 * a = 0 from fun a => by ring, abs_zero]
  have hv1 : |v.1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le v
  have hp : dist (y₀ + v) y₀ ≤ ‖v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hm : dist (y₀ - v) y₀ ≤ ‖v‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  have hpm := abs_le.1 hv1
  set h := ‖v‖ with h_def
  set L := y₀.1 - 10 * h
  set fc := farConst N ((N : ℝ) + 3 - 2 * α)
  have hfc : 0 ≤ fc := farConst_nonneg _
  have hp1 : (y₀ + v).1 = y₀.1 + v.1 := rfl
  have hm1 : (y₀ - v).1 = y₀.1 - v.1 := rfl
  set far : ℝ → ℝ := fun s => C₂ * fc * M * h ^ 2 * (y₀.1 - s) ^ (2 * α - 3)
  set f1 := (Ioo L (y₀ + v).1).indicator (nearB N M α (10 * h) (y₀ + v).1)
  set f2 := (Ioo L (y₀ - v).1).indicator (nearB N M α (10 * h) (y₀ - v).1)
  set f3 := (Ioo L y₀.1).indicator (nearB N M α (10 * h) y₀.1)
  set f4 := (Ioc t₁ L).indicator far
  have i1 : Integrable f1 :=
    (integrableOn_nearB (N := N) hα0 M (10 * h) L _).integrable_indicator measurableSet_Ioo
  have i2 : Integrable f2 :=
    (integrableOn_nearB (N := N) hα0 M (10 * h) L _).integrable_indicator measurableSet_Ioo
  have i3 : Integrable f3 :=
    (integrableOn_nearB (N := N) hα0 M (10 * h) L _).integrable_indicator measurableSet_Ioo
  have i4 : Integrable f4 :=
    IntegrableOn.integrable_indicator ((integrableOn_far_rpow _ (by linarith : L < y₀.1)).const_mul
      (C₂ * fc * M * h ^ 2)) measurableSet_Ioc
  have n1 : ∀ s, 0 ≤ f1 s := indicator_nonneg fun s hs => nearB_nonneg hM (by linarith) hs.2
  have n2 : ∀ s, 0 ≤ f2 s := indicator_nonneg fun s hs => nearB_nonneg hM (by linarith) hs.2
  have n3 : ∀ s, 0 ≤ f3 s := indicator_nonneg fun s hs => nearB_nonneg hM (by linarith) hs.2
  have n4 : ∀ s, 0 ≤ f4 s := indicator_nonneg fun s hs => by
    have : 0 ≤ y₀.1 - s := by linarith [hs.2]
    simp only [far]; positivity
  have hpt : ∀ s, ‖sliceJ G t₁ (y₀ + v) s + sliceJ G t₁ (y₀ - v) s - 2 * sliceJ G t₁ y₀ s‖
      ≤ f1 s + f2 s + 2 * f3 s + f4 s := by
    intro s
    rw [Real.norm_eq_abs]
    rcases le_or_gt s L with hsL | hsL
    · by_cases hst : t₁ < s
      · have e1 : sliceJ G t₁ (y₀ + v) s = sliceI G (y₀ + v) s :=
          indicator_of_mem (show s ∈ Ioo t₁ (y₀ + v).1 from ⟨hst, by linarith⟩) _
        have e2 : sliceJ G t₁ (y₀ - v) s = sliceI G (y₀ - v) s :=
          indicator_of_mem (show s ∈ Ioo t₁ (y₀ - v).1 from ⟨hst, by linarith⟩) _
        have e3 : sliceJ G t₁ y₀ s = sliceI G y₀ s :=
          indicator_of_mem (show s ∈ Ioo t₁ y₀.1 from ⟨hst, by linarith⟩) _
        have e4 : f4 s = far s := indicator_of_mem (show s ∈ Ioc t₁ L from ⟨hst, hsL⟩) _
        rw [e1, e2, e3, e4]
        have := abs_sliceI_add_sub_le hG hα1 hC₂ hC₂0 hst.le (by linarith) (by linarith)
          (by linarith) (by linarith)
        simp only [far]
        linarith [n1 s, n2 s, n3 s]
      · have e1 : sliceJ G t₁ (y₀ + v) s = 0 := indicator_of_notMem (fun hs => hst hs.1) _
        have e2 : sliceJ G t₁ (y₀ - v) s = 0 := indicator_of_notMem (fun hs => hst hs.1) _
        have e3 : sliceJ G t₁ y₀ s = 0 := indicator_of_notMem (fun hs => hst hs.1) _
        rw [e1, e2, e3]
        norm_num
        linarith [n1 s, n2 s, n3 s, n4 s]
    · have a1 := abs_sliceJ_le_near hG hα0 hα1 (by linarith) (near_dist_le hp hh.le) hsL
      have a2 := abs_sliceJ_le_near hG hα0 hα1 (by linarith) (near_dist_le hm hh.le) hsL
      have a3 := abs_sliceJ_le_near hG hα0 hα1 (p := y₀) (by linarith)
        (near_dist_le (by rw [dist_self]; exact hh.le) hh.le) hsL
      calc _ ≤ |sliceJ G t₁ (y₀ + v) s + sliceJ G t₁ (y₀ - v) s| + |2 * sliceJ G t₁ y₀ s| :=
            abs_sub _ _
        _ ≤ |sliceJ G t₁ (y₀ + v) s| + |sliceJ G t₁ (y₀ - v) s| + 2 * |sliceJ G t₁ y₀ s| := by
            rw [abs_mul, abs_two]; linarith [abs_add_le (sliceJ G t₁ (y₀ + v) s)
              (sliceJ G t₁ (y₀ - v) s)]
        _ ≤ _ := by linarith [n4 s]
  have jpm : Integrable fun s => sliceJ G t₁ (y₀ + v) s + sliceJ G t₁ (y₀ - v) s :=
    (integrable_sliceJ hG hα0 hα1 _).add (integrable_sliceJ hG hα0 hα1 _)
  have j0 : Integrable fun s => 2 * sliceJ G t₁ y₀ s := (integrable_sliceJ hG hα0 hα1 _).const_mul 2
  rw [duhamelTerm_eq, duhamelTerm_eq, duhamelTerm_eq, ← integral_add (integrable_sliceJ hG hα0 hα1 _)
    (integrable_sliceJ hG hα0 hα1 _), ← integral_const_mul, ← integral_sub jpm j0,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((i1.add i2).add (i3.const_mul 2)).add i4)
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_add' ((i1.add i2).add (i3.const_mul 2)) i4, integral_add' (i1.add i2) (i3.const_mul 2),
    integral_add' i1 i2]
  rw [integral_const_mul, integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioc]
  have e1 := integral_nearB_le (N := N) hM hα0 hh (L := L) (T := (y₀ + v).1) (by linarith)
    (by linarith) (by linarith : (0 : ℝ) ≤ 10 * h) (by linarith)
  have e2 := integral_nearB_le (N := N) hM hα0 hh (L := L) (T := (y₀ - v).1) (by linarith)
    (by linarith) (by linarith : (0 : ℝ) ≤ 10 * h) (by linarith)
  have e3 := integral_nearB_le (N := N) hM hα0 hh (L := L) (T := y₀.1) (by linarith)
    (by linarith) (by linarith : (0 : ℝ) ≤ 10 * h) (by linarith)
  have e4 := integral_far_le (t₁ := t₁) (c := C₂ * fc * M) (by positivity) hh
    (α := α) (k := 2) (by norm_num; linarith) y₀.1
  rw [show (2 : ℝ) * α - ((2 : ℕ) : ℝ) - 1 = 2 * α - 3 by push_cast; ring, Nat.cast_ofNat] at e4
  calc _ ≤ nearConst N α * M * h ^ (2 * α) + nearConst N α * M * h ^ (2 * α)
        + 2 * (nearConst N α * M * h ^ (2 * α))
        + C₂ * fc * M * 10 ^ (2 * α - 2) / (2 - 2 * α) * h ^ (2 * α) := by
        gcongr
    _ = _ := by ring

/-- **First-order potential estimate** (`2α < 1`). -/
theorem potential_first {α : ℝ} (hα : 0 < α) (hα2 : 2 * α < 1) :
    ∃ K : ℝ, ∀ (t₁ M : ℝ) (G : ℝ × E → E) (y₀ : ℝ × E), Continuous G → t₁ ≤ y₀.1 →
      (∀ y ∈ Ici t₁ ×ˢ (univ : Set E), ‖G y‖ ≤ M) →
      (∀ y ∈ Ici t₁ ×ˢ (univ : Set E), ‖G y‖ ≤ M * dist y y₀ ^ (2 * α)) →
      (∀ y ∈ Ici t₁ ×ˢ (univ : Set E), ∀ y' ∈ Ici t₁ ×ˢ (univ : Set E),
        ‖G y - G y'‖ ≤ M * dist y y' ^ α * (dist y y₀ ^ α + dist y' y₀ ^ α)) →
      ∀ p ∈ Ici t₁ ×ˢ (univ : Set E),
        |duhamelTerm G t₁ 0 p - duhamelTerm G t₁ 0 y₀| ≤ K * M * dist p y₀ ^ (2 * α) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_gradPK_diff1 (N := N)
  exact ⟨_, fun t₁ M G y₀ hGc _ hbdd hvan hhol p _ =>
    abs_duhamel_sub_le ⟨hGc, hbdd, hvan, hhol⟩ hα hα2 hC₁0 hC₁⟩

/-- **Second-order potential estimate** (`1 < 2α < 2`). -/
theorem potential_second {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) :
    ∃ K : ℝ, ∀ (t₁ M : ℝ) (G : ℝ × E → E) (y₀ : ℝ × E), Continuous G →
      (∀ y ∈ Ici t₁ ×ˢ (univ : Set E), ‖G y‖ ≤ M) →
      (∀ y ∈ Ici t₁ ×ˢ (univ : Set E), ‖G y‖ ≤ M * dist y y₀ ^ (2 * α)) →
      (∀ y ∈ Ici t₁ ×ˢ (univ : Set E), ∀ y' ∈ Ici t₁ ×ˢ (univ : Set E),
        ‖G y - G y'‖ ≤ M * dist y y' ^ α * (dist y y₀ ^ α + dist y' y₀ ^ α)) →
      ∀ v : ℝ × E, t₁ ≤ y₀.1 - ‖v‖ →
        |duhamelTerm G t₁ 0 (y₀ + v) + duhamelTerm G t₁ 0 (y₀ - v) - 2 * duhamelTerm G t₁ 0 y₀|
          ≤ K * M * ‖v‖ ^ (2 * α) := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_gradPK_diff2 (N := N)
  exact ⟨_, fun t₁ M G y₀ hGc hbdd hvan hhol v _ =>
    abs_duhamel_add_sub_le ⟨hGc, hbdd, hvan, hhol⟩ hα hα1 hC₂0 hC₂ v⟩

end CaffarelliVasseur2010
