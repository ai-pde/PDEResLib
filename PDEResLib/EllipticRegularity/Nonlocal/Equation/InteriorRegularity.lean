import PDEResLib.EllipticRegularity.Nonlocal.Energy.Holder
import PDEResLib.EllipticRegularity.Nonlocal.Equation.Caccioppoli

/-!
# Interior regularity of weak solutions of nonlocal equations

The De Giorgi–Nash theorem for `L_K u = 0`: weak solutions are locally bounded and Hölder
continuous. The kernel is only measurable, comparable to `|x − y|^{−d−2s}`, and need not be
symmetric.

## Main results

* `HasLocalEnergy.fractionalTail_lt_top`, `HasLocalEnergy.setLAverage_lt_top`: the norms on the
  right side of the estimates are finite.
* `IsNonlocalWeakSol.exists_ae_eq_mem_fdgClass`: weak solutions are in the De Giorgi class.
* `exists_ae_abs_le_of_isNonlocalWeakSol`: local boundedness.
* `exists_holder_representative_of_isNonlocalWeakSol`: Hölder continuity.

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Local behavior of fractional p-minimizers*, Ann. Inst. H.
  Poincaré Anal. Non Linéaire 33 (2016).
* M. Kassmann, M. Weidner, *Nonlocal operators related to nonsymmetric forms I: Hölder estimates*,
  Math. Ann. 393 (2025).
-/

open MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Functions of local energy have finite tails. -/
theorem HasLocalEnergy.fractionalTail_lt_top (hs : 0 < s) (hu : HasLocalEnergy s Ω u) (z : E)
    {r : ℝ} (hr : 0 < r) : fractionalTail d s u z r < ⊤ := by
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight (d := d) hs (isCompact_singleton (x := z)) hr
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  calc ∫⁻ y in (ball z r)ᶜ, ‖u y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s)))
      ≤ ∫⁻ y in (ball z r)ᶜ, ENNReal.ofReal M * ‖u y * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))‖ₑ := by
        refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
        have hy' : r ≤ ‖z - y‖ := by simpa [dist_eq_norm, norm_sub_rev] using hy
        rw [eNorm_mul, mul_left_comm, Real.eNorm_of_nonneg (r := (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)))
          (by positivity), ← ENNReal.ofReal_mul hM0, norm_sub_rev]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hM z rfl y hy'))
    _ ≤ ENNReal.ofReal M * ∫⁻ y, ‖u y * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.weighted.integrable.2

/-- Functions of local energy are square integrable on balls whose closure is in `Ω`. -/
theorem HasLocalEnergy.setLIntegral_sq_lt_top (hu : HasLocalEnergy s Ω u) {z : E} {R : ℝ}
    (hR : closedBall z R ⊆ Ω) : ∫⁻ x in ball z R, ENNReal.ofReal (u x ^ 2) < ⊤ :=
  (lintegral_mono_set ball_subset_closedBall).trans_lt
    (hu.memLp _ hR (isCompact_closedBall z R)).integrable_sq.lintegral_lt_top

/-- Functions of local energy have finite `L²` averages on balls whose closure is in `Ω`. -/
theorem HasLocalEnergy.setLAverage_lt_top (hu : HasLocalEnergy s Ω u) {z : E} {R : ℝ}
    (hR0 : 0 < R) (hR : closedBall z R ⊆ Ω) :
    (⨍⁻ x in ball z R, ENNReal.ofReal (u x ^ 2) ∂volume) ^ (1 / 2 : ℝ) < ⊤ := by
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  rw [setLAverage_eq]
  exact (ENNReal.div_lt_top (hu.setLIntegral_sq_lt_top hR).ne
    (measure_ball_pos volume z hR0).ne').ne

/-- **The norm in the interior estimates**: `(⨍_{B_R(z)} u²)^{1/2} + Tail(u; z, R/2)`. -/
def localNonlocalNorm (s : ℝ) (u : E → ℝ) (z : E) (R : ℝ) : ℝ :=
  ((⨍⁻ x in ball z R, ENNReal.ofReal (u x ^ 2) ∂volume) ^ (1 / 2 : ℝ) +
    fractionalTail d s u z (R / 2)).toReal

/-- The norm in the interior estimates is nonnegative. -/
theorem localNonlocalNorm_nonneg (s : ℝ) (u : E → ℝ) (z : E) (R : ℝ) :
    0 ≤ localNonlocalNorm s u z R :=
  ENNReal.toReal_nonneg

/-- For functions of local energy the norm controls the average and the tail. -/
theorem HasLocalEnergy.le_localNonlocalNorm (hs : 0 < s) (hu : HasLocalEnergy s Ω u) {z : E}
    {R : ℝ} (hR0 : 0 < R) (hR : closedBall z R ⊆ Ω) :
    (⨍⁻ x in ball z R, ENNReal.ofReal (u x ^ 2) ∂volume) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (localNonlocalNorm s u z R) ∧
      fractionalTail d s u z (R / 2) ≤ ENNReal.ofReal (localNonlocalNorm s u z R) := by
  rw [localNonlocalNorm, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2
    ⟨(hu.setLAverage_lt_top hR0 hR).ne, (hu.fractionalTail_lt_top hs z (by positivity)).ne⟩)]
  exact ⟨le_self_add, le_add_self⟩

/-- **Weak solutions are in the fractional De Giorgi class**, after a change on a null set. -/
theorem IsNonlocalWeakSol.exists_ae_eq_mem_fdgClass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsNonlocalKernel s lam Lam A K) (hu : IsNonlocalWeakSol s Ω K 0 u) {z : E}
    {R R₀ : ℝ} (hRR₀ : R ≤ R₀) (hR : closedBall z R ⊆ Ω) :
    ∃ w : E → ℝ, u =ᵐ[volume] w ∧ w ∈ fdgClass s (caccioppoliConst d s lam Lam A R₀) z R := by
  have hum := hu.1.weighted.aestronglyMeasurable
  have hw := hu.congr_ae hum.ae_eq_mk
  have hw' := hw.mono (ball_subset_closedBall.trans hR)
  refine ⟨hum.mk u, hum.ae_eq_mk, hum.stronglyMeasurable_mk.measurable,
    hw.1.setLIntegral_sq_lt_top hR, hw'.sub.memFDGPlus hd hs hs1 hK hRR₀, ?_⟩
  have h := hw'.neg.sub
  simp only [Pi.zero_apply, neg_zero] at h
  exact IsNonlocalWeakSub.memFDGPlus hd hs hs1 hK hRR₀ h

/-- The norm in the interior estimates depends only on the a.e. class. -/
theorem localNonlocalNorm_congr_ae {w : E → ℝ} (h : u =ᵐ[volume] w) (s : ℝ) (z : E) (R : ℝ) :
    localNonlocalNorm s u z R = localNonlocalNorm s w z R := by
  have h1 : ⨍⁻ x in ball z R, ENNReal.ofReal (u x ^ 2) ∂volume =
      ⨍⁻ x in ball z R, ENNReal.ofReal (w x ^ 2) ∂volume := by
    rw [setLAverage_eq, setLAverage_eq]
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae (h.mono fun x hx ↦ by simp only [hx]))
  have h2 : fractionalTail d s u z (R / 2) = fractionalTail d s w z (R / 2) := by
    unfold fractionalTail
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae (h.mono fun x hx ↦ by simp only [hx]))
  rw [localNonlocalNorm, localNonlocalNorm, h1, h2]

/-- **Local boundedness of weak solutions** of `L_K u = 0`:
`|u| ≤ C ((⨍_{B_R} u²)^{1/2} + Tail(u; z, R/2))` a.e. on `B_{R/2}(z)`, for all balls of radius
`R ≤ R₀` with closure in `Ω`. The constant depends only on `d`, `s`, `R₀` and the constants of the
kernel. -/
theorem exists_ae_abs_le_of_isNonlocalWeakSol (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hA : 0 ≤ A) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ), IsNonlocalKernel s lam Lam A K →
      IsNonlocalWeakSol s Ω K 0 u → ∀ (z : E) (R : ℝ), 0 < R → R ≤ R₀ → closedBall z R ⊆ Ω →
        ∀ᵐ y ∂volume.restrict (ball z (R / 2)), |u y| ≤ C * localNonlocalNorm s u z R := by
  obtain ⟨C, hC, h⟩ := ae_abs_le_of_mem_fdgClass (d := d) hd hs hs1
    (caccioppoliConst_nonneg (d := d) hs1 hlam hLam hA hR₀)
  refine ⟨C, by linarith, fun Ω K u hK hu z R hR hRR₀ hRΩ ↦ ?_⟩
  obtain ⟨w, huw, hw⟩ := hu.exists_ae_eq_mem_fdgClass hd hs hs1 hK hRR₀ hRΩ
  obtain ⟨n1, n2⟩ := (hu.1.congr_ae huw).le_localNonlocalNorm hs hR hRΩ
  filter_upwards [h z R hR w hw _ (localNonlocalNorm_nonneg s w z R) n1 n2,
    ae_restrict_of_ae huw] with y hy hy'
  rw [hy', localNonlocalNorm_congr_ae huw]
  exact hy

/-- **The De Giorgi–Nash theorem for nonlocal equations**: a weak solution of `L_K u = 0` in `Ω` is
a.e. equal on `B_{R/4}(z)` to a function `v` with
`|v(x) − v(y)| ≤ C (|x − y|/R)^α ((⨍_{B_R} u²)^{1/2} + Tail(u; z, R/2))`, for all balls of radius
`R ≤ R₀` with closure in `Ω`. The exponent and the constant depend only on `d`, `s`, `R₀` and the
constants of the kernel. -/
theorem exists_holder_representative_of_isNonlocalWeakSol (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hA : 0 ≤ A) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ),
      IsNonlocalKernel s lam Lam A K → IsNonlocalWeakSol s Ω K 0 u →
      ∀ (z : E) (R : ℝ), 0 < R → R ≤ R₀ → closedBall z R ⊆ Ω →
        ∃ v : E → ℝ, u =ᵐ[volume.restrict (ball z (R / 4))] v ∧
          ∀ x ∈ ball z (R / 4), ∀ y ∈ ball z (R / 4),
            |v x - v y| ≤ C * (dist x y / R) ^ α * localNonlocalNorm s u z R := by
  obtain ⟨α, C, hα, hC, h⟩ := exists_holder_representative_fdgClass (d := d) hd hs hs1
    (caccioppoliConst_nonneg (d := d) hs1 hlam hLam hA hR₀)
  refine ⟨α, C, hα, hC, fun Ω K u hK hu z R hR hRR₀ hRΩ ↦ ?_⟩
  obtain ⟨w, huw, hw⟩ := hu.exists_ae_eq_mem_fdgClass hd hs hs1 hK hRR₀ hRΩ
  obtain ⟨n1, n2⟩ := (hu.1.congr_ae huw).le_localNonlocalNorm hs hR hRΩ
  obtain ⟨v, hwv, hv⟩ := h z R hR w hw _ (localNonlocalNorm_nonneg s w z R) n1 n2
  refine ⟨v, Filter.EventuallyEq.trans (ae_restrict_of_ae huw) hwv, fun x hx y hy ↦ ?_⟩
  rw [localNonlocalNorm_congr_ae huw]
  exact hv x hx y hy

end EllipticRegularity
