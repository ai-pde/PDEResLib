import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBRieszHolder

/-!
# Appendix B: the velocity `u = A R θ` is Hölder

If `θ` has a bounded `α`-Hölder representative on `[t₁, ∞) × ℝᴺ` (`0 < α < 1`) and `‖θ(t)‖₂² ≤ K`
for `t ≥ t₁`, then `u = A R θ` has a bounded `α'`-Hölder representative for every `α' < α`.

* space: Calderón–Zygmund on Hölder spaces, `[R_j f]_α ≤ C [f]_α` (truncated Riesz kernels
  `kernelBounds_truncRiesz` + `SingularIntegralHolder.norm_conv_sub_conv_le`, odd kernels), and
  `|R_j f(x)| ≤ C(‖R_j f‖_{L²(B₁(x))} + [R_j f]_α)`;
* time: `h = θ(t) − θ(s)` has `‖h‖_∞ ≤ C δ^α`, `[h]_α ≤ 2C`, `‖h‖₂ ≤ 2√K`; interpolating
  `[h]_{α''} ≤ (2‖h‖_∞)^{1−α''/α} [h]_α^{α''/α}` and splitting `|R h(x)| ≤ C(r^{−N/2}‖h‖₂ + r^{α''}[R h]_{α''})`
  at `r = δ^{−κ}`, `κ = 2α'/N`, `α''(1 + κ) = α − α'` gives `‖R h‖_∞ ≤ C δ^{α'}`.

The spatial estimates are in `AppBRieszHolder` (`exists_holder_riesz`, `norm_le_of_holder_of_memLp`);
here `riesz_family_holder` proves the space-time bound for one `R_j` and `holderRepr_of_components`
assembles `u = A R θ`.
-/

open MeasureTheory Set Metric FourierMultiplierL2 Filter

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)


/-- The numerics of the time step: with `β(1 + κ) = α − α'`, `κN = 2α'` and `r = δ^{−κ}`,
`C₁ (2C δ^{α−β}) r^β + e/√(r^N ω) ≤ (2 C₁ C + 2D/√ω) δ^{α'}` when `e ≤ 2D`. -/
theorem time_numerics {δ α α' β κ ω C₁ C e D : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (he : e ≤ 2 * D) (hβκ : β * (1 + κ) = α - α') (hκN : κ * N = 2 * α') :
    C₁ * (2 * C * δ ^ (α - β)) * (δ ^ (-κ)) ^ β + e / Real.sqrt ((δ ^ (-κ)) ^ N * ω) ≤
      (2 * C₁ * C + 2 * D / Real.sqrt ω) * δ ^ α' := by
  have h1 : δ ^ (α - β) * (δ ^ (-κ)) ^ β = δ ^ α' := by
    rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
    congr 1
    linear_combination -hβκ
  have h2 : Real.sqrt ((δ ^ (-κ)) ^ N * ω) = (δ ^ α')⁻¹ * Real.sqrt ω := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, Real.sqrt_mul (Real.rpow_nonneg hδ.le _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le, ← Real.rpow_neg hδ.le]
    congr 2
    linear_combination -hκN / 2
  have hsω : 0 < Real.sqrt ω := Real.sqrt_pos.2 hω
  have hδα : 0 < δ ^ α' := Real.rpow_pos_of_pos hδ _
  rw [h2, div_mul_eq_div_div, div_inv_eq_mul]
  calc C₁ * (2 * C * δ ^ (α - β)) * (δ ^ (-κ)) ^ β + e * δ ^ α' / Real.sqrt ω
      = 2 * C₁ * C * (δ ^ (α - β) * (δ ^ (-κ)) ^ β) + e * δ ^ α' / Real.sqrt ω := by ring
    _ ≤ 2 * C₁ * C * δ ^ α' + 2 * D * δ ^ α' / Real.sqrt ω := by
        rw [h1]; gcongr
    _ = (2 * C₁ * C + 2 * D / Real.sqrt ω) * δ ^ α' := by ring

/-- `R_j` does not increase `L²` norms: a representative `w` of `R_j h` is in `L²` with
`‖w‖₂ ≤ ‖h‖₂`. -/
theorem riesz_rep_memLp {N : ℕ} (j : Fin N) (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))
    {w : EuclideanSpace ℝ (Fin N) → ℂ} (hw : (BMO.riesz j h : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume] w) :
    MemLp w 2 volume ∧ (eLpNorm w 2 volume).toReal ≤ ‖h‖ := by
  refine ⟨(Lp.memLp _).ae_eq hw, ?_⟩
  rw [← eLpNorm_congr_ae hw, ← Lp.norm_def]
  calc ‖BMO.riesz j h‖ ≤ (BMO.rieszSymbol j).bound * ‖h‖ := norm_multiplier_le _ _
    _ = ‖h‖ := by rw [show (BMO.rieszSymbol j).bound = 1 from rfl, one_mul]

/-- The volume of `B(x, r)` in `ℝᴺ` is `r^N |B(0, 1)|`. -/
theorem volume_real_ball {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ N * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- **Riesz transforms of a Hölder family**: if `g t ∈ L²` (`t ≥ t₁`) has the bounded, space-time
`α`-Hölder representative `f(t, ·)` and `‖g t‖₂ ≤ D`, then `R_j (g t)` has a bounded space-time
`α'`-Hölder representative, `0 < α' < α < 1`. -/
theorem riesz_family_holder (hN : 1 ≤ N) (j : Fin N) {t₁ α α' C D : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hα' : 0 < α') (hα'α : α' < α) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (g : ℝ → Lp ℂ 2 (volume : Measure E)) (f : ℝ × E → ℂ)
    (hf : BddHolderOn f (Ici t₁ ×ˢ univ) α C)
    (hgf : ∀ t, t₁ ≤ t → (g t : E → ℂ) =ᵐ[volume] fun x => f (t, x))
    (hgD : ∀ t, t₁ ≤ t → ‖g t‖ ≤ D) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ V : ℝ × E → ℂ, BddHolderOn V (Ici t₁ ×ˢ univ) α' c ∧
      ∀ t, t₁ ≤ t → (BMO.riesz j (g t) : E → ℂ) =ᵐ[volume] fun x => V (t, x) := by
  obtain ⟨hfb, hfH⟩ := hf
  have hmem : ∀ t (x : E), t₁ ≤ t → (t, x) ∈ Ici t₁ ×ˢ (univ : Set E) := fun t x ht => ⟨ht, trivial⟩
  have hfX : ∀ t, t₁ ≤ t → ∀ x y : E, ‖f (t, x) - f (t, y)‖ ≤ C * ‖x - y‖ ^ α := fun t ht x y => by
    have := hfH _ (hmem t x ht) _ (hmem t y ht)
    rwa [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)] at this
  have hfT : ∀ t s, t₁ ≤ t → t₁ ≤ s → ∀ x : E, ‖f (t, x) - f (s, x)‖ ≤ C * |t - s| ^ α :=
    fun t s ht hs x => by
      have := hfH _ (hmem t x ht) _ (hmem s x hs)
      rwa [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)] at this
  -- the auxiliary exponent `β` and the scale exponent `κ`
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set κ : ℝ := 2 * α' / N with hκ
  have hκ0 : 0 < κ := by positivity
  have hκN : κ * N = 2 * α' := by rw [hκ]; field_simp
  set β : ℝ := (α - α') / (1 + κ) with hβdef
  have hβκ : β * (1 + κ) = α - α' := by rw [hβdef]; field_simp
  have hβ : 0 < β := div_pos (by linarith) (by linarith)
  have hβα : β < α := by
    rw [hβdef, div_lt_iff₀ (by linarith)]
    nlinarith
  have hβ1 : β < 1 := hβα.trans hα1
  obtain ⟨C₀, hC₀, hR₀⟩ := exists_holder_riesz hN j hα hα1
  obtain ⟨C₁, hC₁, hR₁⟩ := exists_holder_riesz hN j hβ hβ1
  -- the spatially Hölder representatives `v t` of `R_j (g t)`
  have hex : ∀ t, ∃ v : E → ℂ, t₁ ≤ t → (BMO.riesz j (g t) : E → ℂ) =ᵐ[volume] v ∧
      ∀ x y, ‖v x - v y‖ ≤ C₀ * C * ‖x - y‖ ^ α := by
    intro t
    by_cases ht : t₁ ≤ t
    · obtain ⟨v, hv1, hv2⟩ := hR₀ (g t) (fun x => f (t, x)) C C hC
        (fun x => hfb _ (hmem t x ht)) (hfX t ht) (hgf t ht)
      exact ⟨v, fun _ => ⟨hv1, hv2⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose v hv using hex
  have hvc : ∀ t, t₁ ≤ t → Continuous (v t) := fun t ht => continuous_of_holder hα (hv t ht).2
  set ω := volume.real (ball (0 : E) 1) with hωdef
  have hω : 0 < ω := by
    haveI := SingularIntegralHolder.nontrivial_E hN
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hsω : 0 < Real.sqrt ω := Real.sqrt_pos.2 hω
  -- sup bound
  set S : ℝ := C₀ * C + D / Real.sqrt ω with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hS : ∀ t, t₁ ≤ t → ∀ x, ‖v t x‖ ≤ S := fun t ht x => by
    obtain ⟨hm, hn⟩ := riesz_rep_memLp j (g t) (hv t ht).1
    have h := norm_le_of_holder_of_memLp (mul_nonneg hC₀ hC) hα.le (hv t ht).2 hm x one_pos
    rw [Real.one_rpow, mul_one, volume_real_ball x one_pos, one_pow, one_mul] at h
    exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (hn.trans (hgD t ht))
      (Real.sqrt_nonneg _)))
  -- space
  have hX : ∀ t, t₁ ≤ t → ∀ x y, ‖v t x - v t y‖ ≤ (C₀ * C + 2 * S) * ‖x - y‖ ^ α' :=
    fun t ht x y => le_of_small_large (norm_nonneg _) (mul_nonneg hC₀ hC) hS0 hα'.le
      (fun h1 => ((hv t ht).2 x y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h1 hα'.le hα'α.le) (mul_nonneg hC₀ hC)))
      ((norm_sub_le _ _).trans (by linarith [hS t ht x, hS t ht y]))
  -- time, small increments
  set CT : ℝ := 2 * C₁ * C + 2 * D / Real.sqrt ω with hCTdef
  have hCT : 0 ≤ CT := by positivity
  have hTs : ∀ t s, t₁ ≤ t → t₁ ≤ s → ∀ x, |t - s| ≤ 1 →
      ‖v t x - v s x‖ ≤ CT * |t - s| ^ α' := by
    intro t s ht hs x _
    rcases eq_or_ne t s with rfl | hts
    · simp only [sub_self, norm_zero, abs_zero]
      exact mul_nonneg hCT (Real.rpow_nonneg le_rfl _)
    set δ := |t - s| with hδdef
    have hδ : 0 < δ := abs_pos.2 (sub_ne_zero.2 hts)
    set fh : E → ℂ := fun x => f (t, x) - f (s, x) with hfh
    have hhf : ((g t - g s : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] fh := by
      filter_upwards [Lp.coeFn_sub (g t) (g s), hgf t ht, hgf s hs] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hfhB : ∀ x, ‖fh x‖ ≤ 2 * C := fun x =>
      (norm_sub_le _ _).trans (by linarith [hfb _ (hmem t x ht), hfb _ (hmem s x hs)])
    have hfhH : ∀ x y, ‖fh x - fh y‖ ≤ 2 * C * δ ^ (α - β) * ‖x - y‖ ^ β := fun x y => by
      refine le_interp (norm_nonneg _) (by positivity) hδ.le (norm_nonneg _) hβ hβα.le ?_ ?_
      · calc ‖fh x - fh y‖ = ‖(f (t, x) - f (s, x)) - (f (t, y) - f (s, y))‖ := rfl
          _ ≤ ‖f (t, x) - f (s, x)‖ + ‖f (t, y) - f (s, y)‖ := norm_sub_le _ _
          _ ≤ 2 * C * δ ^ α := by linarith [hfT t s ht hs x, hfT t s ht hs y]
      · calc ‖fh x - fh y‖ = ‖(f (t, x) - f (t, y)) - (f (s, x) - f (s, y))‖ := by
              simp only [hfh]; congr 1; abel
          _ ≤ ‖f (t, x) - f (t, y)‖ + ‖f (s, x) - f (s, y)‖ := norm_sub_le _ _
          _ ≤ 2 * C * ‖x - y‖ ^ α := by linarith [hfX t ht x y, hfX s hs x y]
    obtain ⟨vh, hvh1, hvh2⟩ := hR₁ (g t - g s) fh (2 * C) (2 * C * δ ^ (α - β)) (by positivity)
      hfhB hfhH hhf
    have hRh : (BMO.riesz j (g t - g s) : E → ℂ) =ᵐ[volume] v t - v s := by
      rw [BMO.riesz, BMO.multiplier_sub]
      filter_upwards [Lp.coeFn_sub (BMO.riesz j (g t)) (BMO.riesz j (g s)), (hv t ht).1,
        (hv s hs).1] with x h1 h2 h3
      rw [Pi.sub_apply, ← h2, ← h3, ← Pi.sub_apply, ← h1]
      rfl
    have heq : vh = v t - v s :=
      ((continuous_of_holder hβ hvh2).ae_eq_iff_eq volume ((hvc t ht).sub (hvc s hs))).1
        (hvh1.symm.trans hRh)
    obtain ⟨hm, hn⟩ := riesz_rep_memLp j (g t - g s) hRh
    have hr : 0 < δ ^ (-κ) := Real.rpow_pos_of_pos hδ _
    have key := norm_le_of_holder_of_memLp (by positivity) hβ.le (heq ▸ hvh2) hm x hr
    rw [volume_real_ball x hr] at key
    have hn2 : (eLpNorm (v t - v s) 2 volume).toReal ≤ 2 * D :=
      hn.trans ((norm_sub_le _ _).trans (by linarith [hgD t ht, hgD s hs]))
    exact key.trans (time_numerics hδ hω hn2 hβκ hκN)
  -- time
  have hT : ∀ t s, t₁ ≤ t → t₁ ≤ s → ∀ x, ‖v t x - v s x‖ ≤ (CT + 2 * S) * |t - s| ^ α' :=
    fun t s ht hs x => le_of_small_large (abs_nonneg _) hCT hS0 hα'.le (hTs t s ht hs x)
      ((norm_sub_le _ _).trans (by linarith [hS t ht x, hS s hs x]))
  -- assemble
  refine ⟨S + (C₀ * C + 2 * S) + (CT + 2 * S), by positivity, fun p => v p.1 p.2,
    ⟨fun p hp => (hS p.1 hp.1 p.2).trans (by linarith [mul_nonneg hC₀ hC]), fun p hp q hq => ?_⟩,
    fun t ht => (hv t ht).1⟩
  have hd1 : ‖p.2 - q.2‖ ^ α' ≤ dist p q ^ α' := Real.rpow_le_rpow (norm_nonneg _)
    (by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _) hα'.le
  have hd2 : |p.1 - q.1| ^ α' ≤ dist p q ^ α' := Real.rpow_le_rpow (abs_nonneg _)
    (by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _) hα'.le
  have h0 : 0 ≤ dist p q ^ α' := Real.rpow_nonneg dist_nonneg _
  calc ‖v p.1 p.2 - v q.1 q.2‖ = ‖(v p.1 p.2 - v p.1 q.2) + (v p.1 q.2 - v q.1 q.2)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖v p.1 p.2 - v p.1 q.2‖ + ‖v p.1 q.2 - v q.1 q.2‖ := norm_add_le _ _
    _ ≤ (C₀ * C + 2 * S) * ‖p.2 - q.2‖ ^ α' + (CT + 2 * S) * |p.1 - q.1| ^ α' :=
        add_le_add (hX p.1 hp.1 _ _) (hT p.1 q.1 hp.1 hq.1 _)
    _ ≤ (S + (C₀ * C + 2 * S) + (CT + 2 * S)) * dist p q ^ α' := by
        have h3 : 0 ≤ C₀ * C + 2 * S := by positivity
        have h4 : 0 ≤ CT + 2 * S := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hd1 h3, mul_le_mul_of_nonneg_left hd2 h4,
          mul_nonneg hS0 h0]

/-- Enlarging the constant of `BddHolderOn`. -/
theorem BddHolderOn.mono_const {F : Type*} [NormedAddCommGroup F] {g : ℝ × E → F}
    {S : Set (ℝ × E)} {α C C' : ℝ} (h : BddHolderOn g S α C) (hCC : C ≤ C') :
    BddHolderOn g S α C' :=
  ⟨fun p hp => (h.1 p hp).trans hCC, fun p hp q hq => (h.2 p hp q hq).trans
    (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg dist_nonneg _))⟩

/-- `‖x‖ ≤ Σ_j |x_j|` in `ℝᴺ`. -/
theorem norm_le_sum_abs (x : E) : ‖x‖ ≤ ∑ j, |x j| := by
  rw [EuclideanSpace.norm_eq]
  simp_rw [Real.norm_eq_abs]
  exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun j _ => abs_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _⟩

/-- `|Σ_k A_{jk} a_k| ≤ Σ_k |A_{jk}| |a_k|`. -/
theorem abs_sum_mul_le (A : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → ℝ) (j : Fin N) :
    |∑ k, A j k * a k| ≤ ∑ k, |A j k| * |a k| :=
  (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])

/-- **Assembly**: if `u_j = Σ_k A_{jk} Re V_k` with each `V_k` bounded and `α'`-Hölder (constant `c`),
then `u` has a bounded `α'`-Hölder representative. -/
theorem holderRepr_of_components (A : Matrix (Fin N) (Fin N) ℝ) {u : ℝ → E → E} {t₁ α' c : ℝ}
    (V : Fin N → ℝ × E → ℂ) (hV : ∀ k, BddHolderOn (V k) (Ici t₁ ×ˢ univ) α' c)
    (hu : ∀ t, t₁ ≤ t → ∀ j, (fun x => u t x j) =ᵐ[volume] fun x => ∑ k, A j k * (V k (t, x)).re) :
    HolderRepr u t₁ α' ((∑ j, ∑ k, |A j k|) * c) := by
  set W : ℝ × E → E := fun p => WithLp.toLp 2 (fun j => ∑ k, A j k * (V k p).re) with hW
  refine ⟨W, ⟨fun p hp => ?_, fun p hp q hq => ?_⟩, fun t ht => ?_⟩
  · calc ‖W p‖ ≤ ∑ j, |W p j| := norm_le_sum_abs _
      _ ≤ ∑ j, ∑ k, |A j k| * c := Finset.sum_le_sum fun j _ =>
          (abs_sum_mul_le A _ j).trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            ((Complex.abs_re_le_norm _).trans ((hV k).1 p hp)) (abs_nonneg _))
      _ = _ := by simp [Finset.sum_mul]
  · have hd : 0 ≤ dist p q ^ α' := Real.rpow_nonneg dist_nonneg _
    calc ‖W p - W q‖ ≤ ∑ j, |(W p - W q) j| := norm_le_sum_abs _
      _ = ∑ j, |∑ k, A j k * (V k p - V k q).re| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [hW, mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ j, ∑ k, |A j k| * (c * dist p q ^ α') := Finset.sum_le_sum fun j _ =>
          (abs_sum_mul_le A _ j).trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            ((Complex.abs_re_le_norm _).trans ((hV k).2 p hp q hq)) (abs_nonneg _))
      _ = _ := by simp [Finset.sum_mul, mul_assoc]
  · filter_upwards [ae_all_iff.2 (hu t ht)] with x hx
    ext j
    exact hx j

/-- **The velocity is Hölder**: `u = A R θ` inherits a bounded `α'`-Hölder representative. -/
theorem appB_velocity_holder (hN : 1 ≤ N) (A : Matrix (Fin N) (Fin N) ℝ)
    {θ : ℝ → E → ℝ} {u : ℝ → E → E} (hu : IsQGVelocity A θ u) {t₁ α C K : ℝ}
    (hθ : HolderRepr θ t₁ α C) (hα : 0 < α) (hα1 : α < 1)
    (hL2 : ∀ t, t₁ ≤ t → ∫⁻ x, ENNReal.ofReal (θ t x ^ 2) ≤ ENNReal.ofReal K)
    {α' : ℝ} (hα' : 0 < α') (hα'α : α' < α) : ∃ C' : ℝ, HolderRepr u t₁ α' C' := by
  obtain ⟨G, ⟨hGb, hGH⟩, hθG⟩ := hθ
  have hC : 0 ≤ C := (norm_nonneg _).trans (hGb (t₁, 0) ⟨mem_Ici.2 le_rfl, trivial⟩)
  choose g hg hgu using hu
  -- the complex-valued Hölder representative of `θ`
  set f : ℝ × E → ℂ := fun p => ((G p : ℝ) : ℂ) with hfdef
  have hf : BddHolderOn f (Ici t₁ ×ˢ univ) α C :=
    ⟨fun p hp => by simpa [hfdef] using hGb p hp,
      fun p hp q hq => by simpa [hfdef, ← Complex.ofReal_sub] using hGH p hp q hq⟩
  have hgf : ∀ t, t₁ ≤ t → (g t : E → ℂ) =ᵐ[volume] fun x => f (t, x) := fun t ht => by
    filter_upwards [hg t, hθG t ht] with x h1 h2
    rw [h1, h2]
  -- `‖g t‖₂ ≤ √K`
  have hgD : ∀ t, t₁ ≤ t → ‖g t‖ ≤ Real.sqrt (max K 0) := fun t ht => by
    have hmeas : AEStronglyMeasurable (θ t) volume :=
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (g t))).congr
        (by filter_upwards [hg t] with x hx; simp [hx])
    have hcongr : (fun x => ‖g t x‖ ^ 2) =ᵐ[volume] fun x => θ t x ^ 2 := by
      filter_upwards [hg t] with x hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ‖g t‖ ^ 2 ≤ max K 0 := by
      rw [norm_sq_eq_integral, integral_congr_ae hcongr, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => sq_nonneg _) (hmeas.pow 2)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hL2 t ht)).trans_eq ENNReal.toReal_ofReal'
    simpa using Real.abs_le_sqrt h2
  -- the components `R_k θ`
  have hcomp := fun k => riesz_family_holder hN k hα hα1 hα' hα'α hC (Real.sqrt_nonneg _) g f hf
    hgf hgD
  choose c hc V hV hVR using hcomp
  have hV' : ∀ k, BddHolderOn (V k) (Ici t₁ ×ˢ univ) α' (∑ k, c k) := fun k =>
    (hV k).mono_const (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ k))
  refine ⟨_, holderRepr_of_components A V hV' fun t ht j => ?_⟩
  filter_upwards [hgu t j, ae_all_iff.2 fun k => hVR k t ht] with x h1 h2
  rw [h1]
  simp only [h2]

end CaffarelliVasseur2010
