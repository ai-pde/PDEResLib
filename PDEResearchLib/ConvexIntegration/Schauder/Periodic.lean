import PDEResearchLib.ConvexIntegration.Schauder.Interpolation
import PDEResearchLib.ConvexIntegration.Schauder.WholeSpace
import PDEResearchLib.ConvexIntegration.Schauder.PeriodicAuxLocal

/-!
# Schauder theory on the torus, V: the periodic Schauder estimate

For smooth periodic `u` on `Fin (n + 1) → ℝ` and `α ∈ (0, 1)`:

* `exists_eHolderNorm_pd_pd_le_mul_eHolderNorm_lap`: `[∂ᵢ∂ⱼ u]_α ≤ C [Δu]_α`;
* `exists_supNorm_add_eHolderNorm_le_of_integral_eq_zero`: the full `C^{2,α}` bound
  `‖u‖₀ + Σ‖∂ᵢu‖₀ + Σ‖∂ᵢ∂ⱼu‖₀ + Σ[∂ᵢ∂ⱼu]_α ≤ C [Δu]_α` for zero-mean `u`.

Proof: localize with a cutoff and transfer to `ℝⁿ⁺¹` (`exists_wholeSpace_estimate`, sup versus
Euclidean metric), absorb the lower-order terms with the interpolation inequalities, and bound
`‖u‖₀ ≤ ε [D²u]_α + C_ε ‖Δu‖₀` for zero-mean `u` through `‖u‖_{L²} ≤ C ‖Δu‖_{L²}` (Poincaré and
integration by parts) and averages over small balls.

In the formal proof the last step avoids Poincaré: `∫ |∇u|² = -∫ u Δu ≤ ‖u‖₀ ‖Δu‖₀`, a Lipschitz
function with a large value has a large `L²` norm on a small ball, and `‖u‖₀ ≤ Σ‖∂ᵢu‖₀` for
zero-mean `u` (`PeriodicAux.supNorm_le_of_zero_mean`). The localization is
`PeriodicAux.exists_local_estimate` (file `PeriodicAuxLocal`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal NNReal ContDiff

namespace Schauder

variable {n : ℕ}

namespace PeriodicAux

/-- Real form of an `ε`-interpolation bound. -/
theorem toReal_le_of_interp {m : ℕ} {X : ℝ≥0∞} {ε C : ℝ≥0} {e : Fin m → Fin m → ℝ≥0∞}
    (he : ∀ k l, e k l ≠ ⊤) {s : ℝ} (hs : 0 ≤ s)
    (h : X ≤ ε * ∑ k, ∑ l, e k l + C * ENNReal.ofReal s) :
    X.toReal ≤ ε * ∑ k, ∑ l, (e k l).toReal + C * s := by
  have hsum : ∑ k, ∑ l, e k l ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun k _ => ENNReal.sum_ne_top.2 fun l _ => he k l
  have h1 : (ε : ℝ≥0∞) * ∑ k, ∑ l, e k l ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hsum
  have h2 : (C : ℝ≥0∞) * ENNReal.ofReal s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) h
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_sum fun k _ => ENNReal.sum_ne_top.2 fun l _ => he k l]
    at this
  simpa [ENNReal.toReal_sum fun l _ => he _ l] using this

/-- A continuously differentiable periodic function is Hölder continuous in the indicated exponent
range. -/
theorem memHolder_smooth {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (hp : IsPeriodic u)
    {α : ℝ≥0} (hα1 : α ≤ 1) : MemHolder α u :=
  Schauder.IsPeriodic.memHolder hp (contDiff_one_of_smooth hu) hα1

/-- `‖f‖₀ ≤ [f]_α` for zero-mean continuous periodic `f`, in real form. -/
theorem supNorm_le_toReal {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IsPeriodic f) (hc : Continuous f)
    (h0 : ∫ x, f x ∂(vol (Fin (n + 1))) = 0) {α : ℝ≥0} (hm : MemHolder α f) :
    supNorm f ≤ (eHolderNorm α f).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hm.eHolderNorm_ne_top).1
    (ofReal_supNorm_le_eHolderNorm_of_integral_eq_zero hf hc h0)

/-- If `u` is smooth and `u` is periodic, then `∫ x, lap u x ∂(vol (Fin (n + 1)))` vanishes. -/
theorem integral_lap_eq_zero' {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : IsPeriodic u) : ∫ x, lap u x ∂(vol (Fin (n + 1))) = 0 :=
  Torus.integral_lap_eq_zero (contDiff_two_of_smooth hu) hp

/-- If `u` is smooth and `u` is periodic, then `∫ x, pd i (pd j u) x ∂(vol (Fin (n + 1)))`
vanishes. -/
theorem integral_pd_pd_eq_zero {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : IsPeriodic u) (i j : Fin (n + 1)) :
    ∫ x, pd i (pd j u) x ∂(vol (Fin (n + 1))) = 0 :=
  Torus.integral_pd_eq_zero (contDiff_one_of_smooth (contDiff_pd_smooth hu j)) (hp.pd j) i

/-- Real form of the Schauder estimate for zero-mean `u`. -/
theorem exists_sum_eHolderNorm_pd_pd_le_of_integral_eq_zero {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ u → IsPeriodic u →
      ∫ x, u x ∂(vol (Fin (n + 1))) = 0 →
      ∑ k, ∑ l, (eHolderNorm α (pd k (pd l u))).toReal
        ≤ C * (eHolderNorm α (lap u)).toReal := by
  obtain ⟨C₀, hC₀, hloc⟩ := exists_local_estimate (n := n) hα0 hα1
  set d' : ℝ := n + 1 with hd'
  have hd0 : 0 < d' := by positivity
  set B : ℝ := d' ^ 2 * C₀ with hB
  have hB0 : 0 ≤ B := by positivity
  set e : ℝ := 1 / (4 * (B * (2 * d' + 1) + 1)) with he
  have he0 : 0 < e := by positivity
  have hBe : B * (2 * d' + 1) * e ≤ 1 / 4 := by
    rw [he, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set ε : ℝ≥0 := e.toNNReal with hε_def
  have hε : 0 < ε := Real.toNNReal_pos.2 he0
  have hεe : (ε : ℝ) = e := Real.coe_toNNReal _ he0.le
  obtain ⟨C₁, h₁⟩ := exists_interp_sup_pd (n := n) hα0 hα1 hε
  obtain ⟨C₂, h₂⟩ := exists_interp_holder (n := n) hα0 hα1 hε
  obtain ⟨C₃, h₃⟩ := exists_interp_holder_pd (n := n) hα0 hα1 hε
  set K' : ℝ := d' * (C₁ + C₃) + C₂ + 1 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set r : ℝ := min (1 / 2) (1 / (8 * d' * (B * K' + 1))) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hrB : B * K' * (2 * d' * r) ≤ 1 / 4 := by
    have h1 : r ≤ 1 / (8 * d' * (B * K' + 1)) := min_le_right _ _
    have h2 : B * K' * (2 * d') * r ≤ B * K' * (2 * d') * (1 / (8 * d' * (B * K' + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : B * K' * (2 * d') * (1 / (8 * d' * (B * K' + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hB0 hK'0]
    linarith
  set q : ℝ := ((2 * r) ^ (n + 1))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  refine ⟨2 * (2 * B + B * K' * (d' ^ 2 * q)), by positivity, fun u hu hp h0 => ?_⟩
  have hα1' : α ≤ 1 := hα1.le
  have hpdpd : ∀ k l, ContDiff ℝ ∞ (pd k (pd l u)) := fun k l => contDiff_pd_pd hu k l
  have hpdpdp : ∀ k l, IsPeriodic (pd k (pd l u)) := fun k l => (hp.pd l).pd k
  have hfin : ∀ k l, eHolderNorm α (pd k (pd l u)) ≠ ⊤ := fun k l =>
    (memHolder_smooth (hpdpd k l) (hpdpdp k l) hα1').eHolderNorm_ne_top
  set S := ∑ k, ∑ l, (eHolderNorm α (pd k (pd l u))).toReal with hS
  set h := (eHolderNorm α (lap u)).toReal with hh
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    ENNReal.toReal_nonneg
  have hh0 : 0 ≤ h := ENNReal.toReal_nonneg
  have hu0 : 0 ≤ supNorm u := supNorm_nonneg _
  have hlapsup : supNorm (lap u) ≤ h :=
    supNorm_le_toReal (Schauder.IsPeriodic.lap hp) (Schauder.contDiff_lap hu).continuous
      (integral_lap_eq_zero' hu hp)
      (memHolder_smooth (Schauder.contDiff_lap hu) (Schauder.IsPeriodic.lap hp) hα1')
  have hI1 : ∀ k, supNorm (pd k u) ≤ e * S + C₁ * supNorm u := fun k => by
    have := toReal_le_of_interp hfin hu0 (h₁ u hu hp k)
    rwa [ENNReal.toReal_ofReal (supNorm_nonneg _), hεe] at this
  have hI2 : (eHolderNorm α u).toReal ≤ e * S + C₂ * supNorm u := by
    have := toReal_le_of_interp hfin hu0 (h₂ u hu hp)
    rwa [hεe] at this
  have hI3 : ∀ k, (eHolderNorm α (pd k u)).toReal ≤ e * S + C₃ * supNorm u := fun k => by
    have := toReal_le_of_interp hfin hu0 (h₃ u hu hp k)
    rwa [hεe] at this
  have hQ : lowQ α u ≤ 2 * h + (2 * d' + 1) * e * S + K' * supNorm u := by
    have hsum : ∑ k, ((eHolderNorm α (pd k u)).toReal + supNorm (pd k u))
        ≤ d' * (2 * e * S + (C₁ + C₃) * supNorm u) := by
      calc ∑ k, ((eHolderNorm α (pd k u)).toReal + supNorm (pd k u))
          ≤ ∑ _k : Fin (n + 1), (2 * e * S + (C₁ + C₃) * supNorm u) :=
            Finset.sum_le_sum fun k _ => by linarith [hI1 k, hI3 k]
        _ = d' * (2 * e * S + (C₁ + C₃) * supNorm u) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hd']
            push_cast; ring
    unfold lowQ
    nlinarith
  have hSloc : S ≤ B * lowQ α u := by
    calc S ≤ ∑ _k : Fin (n + 1), ∑ _l : Fin (n + 1), C₀ * lowQ α u :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hloc u hu hp k l
      _ = B * lowQ α u := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB, hd']
          push_cast; ring
  have hL : ∑ i, ∑ j, supNorm (pd j (pd i u)) ≤ S := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      supNorm_le_toReal (hpdpdp k l) (hpdpd k l).continuous (integral_pd_pd_eq_zero hu hp k l)
        (memHolder_smooth (hpdpd k l) (hpdpdp k l) hα1')
  have hsup := supNorm_le_of_zero_mean hu hp h0 hr0 hr1
  have hsup' : supNorm u ≤ 2 * d' * r * S + d' ^ 2 * q * h := by
    have t1 : 2 * (n + 1) * r * (∑ i, ∑ j, supNorm (pd j (pd i u))) ≤ 2 * d' * r * S :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have t2 : (n + 1) ^ 2 * ((2 * r) ^ (n + 1))⁻¹ * supNorm (lap u) ≤ d' ^ 2 * q * h :=
      mul_le_mul_of_nonneg_left hlapsup (by positivity)
    linarith
  have t1 : B * (2 * d' + 1) * e * S ≤ 1 / 4 * S := mul_le_mul_of_nonneg_right hBe hS0
  have t2 : B * K' * (2 * d' * r) * S ≤ 1 / 4 * S := mul_le_mul_of_nonneg_right hrB hS0
  have t3 : S ≤ 2 * B * h + B * (2 * d' + 1) * e * S + B * K' * supNorm u := by
    have := mul_le_mul_of_nonneg_left hQ hB0
    linarith
  have t4 : B * K' * supNorm u ≤ B * K' * (2 * d' * r) * S + B * K' * (d' ^ 2 * q) * h := by
    have := mul_le_mul_of_nonneg_left hsup' (mul_nonneg hB0 hK'0)
    linarith
  linarith

/-- From a real bound to an `ℝ≥0∞` bound. -/
theorem le_ofReal_mul_of_toReal_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (h : a.toReal ≤ C * b.toReal) : a ≤ ENNReal.ofReal C * b := by
  calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    _ ≤ ENNReal.ofReal (C * b.toReal) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal C * b := by rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hb]

/-- Assume `b ≠ ⊤`, `0 ≤ C`, and `t ≤ C * b.toReal`. Then the nonnegative extended-real value of
`t` is bounded above by `ENNReal.ofReal C * b`. -/
theorem ofReal_le_ofReal_mul {t : ℝ} {b : ℝ≥0∞} (hb : b ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (h : t ≤ C * b.toReal) : ENNReal.ofReal t ≤ ENNReal.ofReal C * b := by
  calc ENNReal.ofReal t ≤ ENNReal.ofReal (C * b.toReal) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal C * b := by rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hb]

/-- Subtracting the mean: `v = u - ⨍u` has the same derivatives. -/
theorem exists_zero_mean {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (hp : IsPeriodic u) :
    ∃ v : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ v ∧ IsPeriodic v ∧
      ∫ x, v x ∂(vol (Fin (n + 1))) = 0 ∧ (∀ k, pd k v = pd k u) ∧ lap v = lap u := by
  set m := ∫ x, u x ∂(vol (Fin (n + 1)))
  refine ⟨u - fun _ => m, hu.sub contDiff_const, hp.sub (IsPeriodic.const m), ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply]
    rw [integral_sub (integrable_vol_of_continuous hu.continuous) (integrable_const m)]
    simp [m]
  · intro k
    rw [pd_sub (hu.differentiable (by simp)) (differentiable_const m), pd_const, sub_zero]
  · have hk : ∀ k, pd k (u - fun _ => m) = pd k u := fun k => by
      rw [pd_sub (hu.differentiable (by simp)) (differentiable_const m), pd_const, sub_zero]
    funext x
    simp only [Schauder.lap, hk]

end PeriodicAux

open PeriodicAux in
/-- **The periodic Schauder estimate** `[∂ᵢ∂ⱼ u]_α ≤ C [Δu]_α`. -/
theorem exists_eHolderNorm_pd_pd_le_mul_eHolderNorm_lap {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ u : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ u → IsPeriodic u → ∀ i j,
      eHolderNorm α (pd i (pd j u)) ≤ C * eHolderNorm α (lap u) := by
  obtain ⟨C, hC0, hS⟩ := exists_sum_eHolderNorm_pd_pd_le_of_integral_eq_zero (n := n) hα0 hα1
  refine ⟨C.toNNReal, fun u hu hp i j => ?_⟩
  obtain ⟨v, hvs, hvp, hv0, hpdv, hlapv⟩ := exists_zero_mean hu hp
  have key := hS v hvs hvp hv0
  simp only [hpdv, hlapv] at key
  have hfin : ∀ k l, eHolderNorm α (pd k (pd l u)) ≠ ⊤ := fun k l =>
    (memHolder_smooth (contDiff_pd_pd hu k l) ((hp.pd l).pd k) hα1.le).eHolderNorm_ne_top
  have hij : (eHolderNorm α (pd i (pd j u))).toReal
      ≤ ∑ k, ∑ l, (eHolderNorm α (pd k (pd l u))).toReal := by
    refine (Finset.single_le_sum (f := fun l => (eHolderNorm α (pd i (pd l u))).toReal)
      (fun l _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun k => ∑ l, (eHolderNorm α (pd k (pd l u))).toReal)
      (fun k _ => Finset.sum_nonneg fun l _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  exact le_ofReal_mul_of_toReal_le (hfin i j)
    (memHolder_smooth (Schauder.contDiff_lap hu) (Schauder.IsPeriodic.lap hp)
      hα1.le).eHolderNorm_ne_top hC0 (hij.trans key)

open PeriodicAux in
/-- The full `C^{2,α}` Schauder bound for zero-mean `u`. -/
theorem exists_supNorm_add_eHolderNorm_le_of_integral_eq_zero {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) : ∃ C : ℝ≥0, ∀ u : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ u → IsPeriodic u →
      ∫ x, u x ∂(vol (Fin (n + 1))) = 0 →
      ENNReal.ofReal (supNorm u) + ∑ i, ENNReal.ofReal (supNorm (pd i u))
        + ∑ i, ∑ j, ENNReal.ofReal (supNorm (pd i (pd j u)))
        + ∑ i, ∑ j, eHolderNorm α (pd i (pd j u)) ≤ C * eHolderNorm α (lap u) := by
  obtain ⟨C, hC0, hS⟩ := exists_sum_eHolderNorm_pd_pd_le_of_integral_eq_zero (n := n) hα0 hα1
  obtain ⟨C₁, h₁⟩ := exists_interp_sup_pd (n := n) hα0 hα1 one_pos
  set d' : ℝ := n + 1 with hd'
  set c₀ : ℝ := d' * C + d' ^ 2 with hc₀
  set c : ℝ := c₀ + (C + C₁ * c₀) + C with hc
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(1 + (n + 1) + 2 * (n + 1) ^ 2) * c.toNNReal, fun u hu hp h0 => ?_⟩
  have hα1' : α ≤ 1 := hα1.le
  have hpdpd : ∀ k l, ContDiff ℝ ∞ (pd k (pd l u)) := fun k l => contDiff_pd_pd hu k l
  have hpdpdp : ∀ k l, IsPeriodic (pd k (pd l u)) := fun k l => (hp.pd l).pd k
  have hfin : ∀ k l, eHolderNorm α (pd k (pd l u)) ≠ ⊤ := fun k l =>
    (memHolder_smooth (hpdpd k l) (hpdpdp k l) hα1').eHolderNorm_ne_top
  have hlapfin : eHolderNorm α (lap u) ≠ ⊤ :=
    (memHolder_smooth (Schauder.contDiff_lap hu) (Schauder.IsPeriodic.lap hp)
      hα1').eHolderNorm_ne_top
  set S := ∑ k, ∑ l, (eHolderNorm α (pd k (pd l u))).toReal with hS_def
  set h := (eHolderNorm α (lap u)).toReal with hh
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    ENNReal.toReal_nonneg
  have hh0 : 0 ≤ h := ENNReal.toReal_nonneg
  have hSh : S ≤ C * h := hS u hu hp h0
  have hterm : ∀ k l, (eHolderNorm α (pd k (pd l u))).toReal ≤ S := fun k l =>
    (Finset.single_le_sum (f := fun l => (eHolderNorm α (pd k (pd l u))).toReal)
      (fun l _ => ENNReal.toReal_nonneg) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, (eHolderNorm α (pd k (pd l u))).toReal)
      (fun k _ => Finset.sum_nonneg fun l _ => ENNReal.toReal_nonneg) (Finset.mem_univ k))
  have hsupd : ∀ k l, supNorm (pd k (pd l u)) ≤ S := fun k l =>
    (supNorm_le_toReal (hpdpdp k l) (hpdpd k l).continuous (integral_pd_pd_eq_zero hu hp k l)
      (memHolder_smooth (hpdpd k l) (hpdpdp k l) hα1')).trans (hterm k l)
  have hlapsup : supNorm (lap u) ≤ h :=
    supNorm_le_toReal (Schauder.IsPeriodic.lap hp) (Schauder.contDiff_lap hu).continuous
      (integral_lap_eq_zero' hu hp)
      (memHolder_smooth (Schauder.contDiff_lap hu) (Schauder.IsPeriodic.lap hp) hα1')
  -- `‖u‖₀`
  have hL : ∑ i, ∑ j, supNorm (pd j (pd i u)) ≤ S := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      supNorm_le_toReal (hpdpdp k l) (hpdpd k l).continuous (integral_pd_pd_eq_zero hu hp k l)
        (memHolder_smooth (hpdpd k l) (hpdpdp k l) hα1')
  have hu_sup : supNorm u ≤ c₀ * h := by
    have := supNorm_le_of_zero_mean hu hp h0 (r := 1 / 2) (by norm_num) le_rfl
    norm_num at this
    have t1 : 2 * (n + 1) * (1 / 2) * (∑ i, ∑ j, supNorm (pd j (pd i u))) ≤ d' * (C * h) := by
      have : 2 * ((n : ℝ) + 1) * (1 / 2) = d' := by rw [hd']; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hL.trans hSh) (by positivity)
    have t2 : ((n : ℝ) + 1) ^ 2 * supNorm (lap u) ≤ d' ^ 2 * h :=
      mul_le_mul_of_nonneg_left hlapsup (by positivity)
    rw [hc₀]
    nlinarith
  have hpd_sup : ∀ k, supNorm (pd k u) ≤ (C + C₁ * c₀) * h := fun k => by
    have := toReal_le_of_interp hfin (supNorm_nonneg _) (h₁ u hu hp k)
    rw [ENNReal.toReal_ofReal (supNorm_nonneg _)] at this
    have t : (C₁ : ℝ) * supNorm u ≤ C₁ * (c₀ * h) := mul_le_mul_of_nonneg_left hu_sup C₁.coe_nonneg
    push_cast at this
    nlinarith
  -- termwise bounds with the common constant `c`
  set X := ENNReal.ofReal c * eHolderNorm α (lap u) with hX
  have hCh : C * h ≤ c * h := by
    refine mul_le_mul_of_nonneg_right ?_ hh0
    have : 0 ≤ C₁ * c₀ := by positivity
    linarith
  have e1 : ENNReal.ofReal (supNorm u) ≤ X := by
    refine ofReal_le_ofReal_mul hlapfin hc0 (hu_sup.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hh0
    have : 0 ≤ C₁ * c₀ := by positivity
    linarith
  have e2 : ∀ k, ENNReal.ofReal (supNorm (pd k u)) ≤ X := fun k => by
    refine ofReal_le_ofReal_mul hlapfin hc0 ((hpd_sup k).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hh0
    linarith
  have e3 : ∀ k l, ENNReal.ofReal (supNorm (pd k (pd l u))) ≤ X := fun k l =>
    ofReal_le_ofReal_mul hlapfin hc0 (((hsupd k l).trans hSh).trans hCh)
  have e4 : ∀ k l, eHolderNorm α (pd k (pd l u)) ≤ X := fun k l =>
    le_ofReal_mul_of_toReal_le (hfin k l) hlapfin hc0 (((hterm k l).trans hSh).trans hCh)
  have hsum1 : ∑ i : Fin (n + 1), ENNReal.ofReal (supNorm (pd i u)) ≤ (n + 1) * X := by
    calc _ ≤ ∑ _i : Fin (n + 1), X := Finset.sum_le_sum fun i _ => e2 i
      _ = (n + 1) * X := by simp
  have hsum2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ENNReal.ofReal (supNorm (pd i (pd j u)))
      ≤ (n + 1) * ((n + 1) * X) := by
    calc _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), X :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e3 i j
      _ = (n + 1) * ((n + 1) * X) := by simp
  have hsum3 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), eHolderNorm α (pd i (pd j u))
      ≤ (n + 1) * ((n + 1) * X) := by
    calc _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), X :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e4 i j
      _ = (n + 1) * ((n + 1) * X) := by simp
  calc _ ≤ X + (n + 1) * X + (n + 1) * ((n + 1) * X) + (n + 1) * ((n + 1) * X) := by
        gcongr
    _ = ((1 + (n + 1) + 2 * (n + 1) ^ 2) * c.toNNReal : ℝ≥0) * eHolderNorm α (lap u) := by
        rw [hX]
        push_cast
        rw [show ENNReal.ofReal c = (c.toNNReal : ℝ≥0∞) from rfl]
        ring

end Schauder
