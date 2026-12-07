import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.Background
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# Construction (BCGJVY §9.3, App. C): derivative bounds for `F_{m,pos}` (auxiliary)

* `bracketRatio_BD`: `⟨X⟩` is a symbol, `Y ↦ (⟨X₀ + aY⟩/⟨X₀⟩)^p` has bounded derivatives at `0`
  uniformly in `X₀` and `0 ≤ a ≤ ⟨X₀⟩`; hence `‖Dᵏ⟨X⟩‖ ≲ ⟨X⟩^{1−k}` and `bracketWt`, the spatial
  weight `φ₁ = ⟨X⟩` (so the symbol calculus applies at the scale `⟨X⟩`); `gsym_bracket_rpow`:
  `⟨X⟩^p` as a Gaussian-class symbol.
* `FmPos_resc_le`: the rescaled derivative bound (BCGJVY (C.21) for `µ^{1/4}`), proved with the
  symbol calculus (`GaussSym`), from which `FmPos_pdXV_le` (`Norms.lean`) follows.
* `bracket_pow_mul_gauss_le`: `⟨w⟩^M e^{−5|w|²/24} ≲ e^{−|w|²/10}`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

open PDEResLib (bracket bracket_pos bracket_sq contDiff_bracket contDiff_bracket_rpow
  fderiv_bracket_apply_self one_le_bracket)

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

/-- Reverse rescaling: `rᵏ ‖Dᵏ f(x₀)‖ ≤ ‖Dᵏ[f(x₀ + r·)](0)‖` for `r > 0`. -/
theorem norm_iteratedFDeriv_mul_pow_le_resc {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (x₀ : E) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f x₀‖ * r ^ k ≤
      ‖iteratedFDeriv ℝ k (fun Y => f (x₀ + r • Y)) 0‖ := by
  set g : E → F := fun Y => f (x₀ + r • Y) with hg
  have hgc : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add (contDiff_id.const_smul r))
  set L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ r⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hr.le) fun x => by
    simp [L, norm_smul, abs_of_pos hr]
  have e : (fun z => f (x₀ + z)) = g ∘ L := by
    funext z; simp [g, L, smul_smul, mul_inv_cancel₀ hr.ne']
  have h1 : iteratedFDeriv ℝ k f x₀ = iteratedFDeriv ℝ k (fun z => f (x₀ + z)) 0 := by
    rw [iteratedFDeriv_comp_add_left, add_zero]
  rw [h1, e, L.iteratedFDeriv_comp_right hgc 0 (BDn.natCast_le_top k), map_zero]
  have h2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ k g 0)
    (fun _ : Fin k => L)
  have h3 : ∏ _i : Fin k, ‖L‖ ≤ r⁻¹ ^ k := by
    calc ∏ _i : Fin k, ‖L‖ ≤ ∏ _i : Fin k, r⁻¹ :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hL
      _ = r⁻¹ ^ k := by simp
  calc ‖(iteratedFDeriv ℝ k g 0).compContinuousLinearMap fun _ => L‖ * r ^ k
      ≤ ‖iteratedFDeriv ℝ k g 0‖ * r⁻¹ ^ k * r ^ k := by
        gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    _ = ‖iteratedFDeriv ℝ k g 0‖ := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, mul_one]

/-- **`⟨X⟩` is a symbol at scale `⟨X₀⟩`**: `Y ↦ (⟨X₀ + aY⟩/⟨X₀⟩)^p` has derivatives at `0`
bounded uniformly in `X₀` and `0 ≤ a ≤ ⟨X₀⟩`. -/
theorem bracketRatio_BD (n : ℕ) (p : ℝ) : ∃ K : ℝ, ∀ (X₀ : Vel 3) (a : ℝ), 0 ≤ a → a ≤ bracket X₀ →
    BDn.BD n K (fun Y : Vel 3 => (bracket (X₀ + a • Y) / bracket X₀) ^ p) := by
  set Kh : ℝ := 2 ^ n * 2 * 2 + 1
  refine ⟨n.factorial * BDn.outerC (fun y : ℝ => y ^ (p / 2)) (Ioi 0) 1 n * max 1 Kh ^ n,
    fun X₀ a ha haJ => ?_⟩
  set J := bracket X₀ with hJ
  have hJ0 : 0 < J := by rw [hJ]; unfold bracket; positivity
  have hJ1 : 1 ≤ J := by
    rw [hJ]; unfold bracket; rw [Real.one_le_sqrt]; nlinarith [norm_nonneg X₀]
  set v₀ : Vel 3 := J⁻¹ • X₀
  set c : ℝ := a / J
  have hv₀ : ‖v₀‖ ≤ 1 := by
    simp only [v₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ0.le)]
    rw [inv_mul_le_one₀ hJ0]; unfold J bracket; exact Real.le_sqrt_of_sq_le (by linarith)
  have hc0 : 0 ≤ c := div_nonneg ha hJ0.le
  have hc1 : |c| ≤ 1 := by rw [abs_of_nonneg hc0, div_le_one hJ0]; exact haJ
  have hJi : |J⁻¹ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (inv_nonneg.2 hJ0.le) (inv_le_one_of_one_le₀ hJ1)
  have hg : BDn.BD n 2 (fun Y : Vel 3 => v₀ + c • Y) := by
    have := ((BDn.BD.const (n := n) (E := Vel 3) v₀).mono hv₀).add
      ((BDn.BD.clm (n := n) (ContinuousLinearMap.id ℝ (Vel 3))
        ContinuousLinearMap.norm_id_le).const_smul_le_one hc1)
    exact this.mono (by norm_num)
  have hh : BDn.BD n Kh (fun Y : Vel 3 => ⟪v₀ + c • Y, v₀ + c • Y⟫ + J⁻¹ ^ 2) := by
    have h1 := (hg.inner hg).add ((BDn.BD.const (n := n) (E := Vel 3) (J⁻¹ ^ 2)).mono
      (C' := 1) (by rw [Real.norm_eq_abs]; exact hJi))
    exact h1
  have hpos : ∀ Y : Vel 3, ⟪v₀ + c • Y, v₀ + c • Y⟫ + J⁻¹ ^ 2 ∈ Ioi (0 : ℝ) := fun Y => by
    rw [real_inner_self_eq_norm_sq]; exact Set.mem_Ioi.2 (by positivity)
  have h0 : ⟪v₀ + c • (0 : Vel 3), v₀ + c • (0 : Vel 3)⟫ + J⁻¹ ^ 2 = 1 := by
    rw [smul_zero, add_zero, real_inner_self_eq_norm_sq]
    simp only [v₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ0.le), mul_pow]
    have := bracket_sq X₀
    rw [← hJ] at this
    field_simp
    linarith
  have hcomp := hh.comp (fun y : ℝ => y ^ (p / 2)) isOpen_Ioi
    (fun y hy => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt) hpos h0
  refine hcomp.congr (funext fun Y => ?_)
  have e1 : ⟪v₀ + c • Y, v₀ + c • Y⟫ + J⁻¹ ^ 2 = (bracket (X₀ + a • Y) / J) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, div_pow, bracket_sq]
    have e2 : v₀ + c • Y = J⁻¹ • (X₀ + a • Y) := by
      simp only [v₀, c, smul_add, smul_smul, div_eq_inv_mul]
    rw [e2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ0.le), mul_pow]
    field_simp
    ring
  have hnn : 0 ≤ bracket (X₀ + a • Y) / J := div_nonneg (Real.sqrt_nonneg _) hJ0.le
  rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  congr 1; push_cast; ring

/-- `‖Dᵏ⟨X⟩‖ ≲ₖ ⟨X⟩^{1−k}`. -/
theorem norm_iteratedFDeriv_bracket_le (k : ℕ) : ∃ C : ℝ, ∀ X : Vel 3,
    ‖iteratedFDeriv ℝ k (fun X : Vel 3 => bracket X) X‖ ≤ C * bracket X ^ (1 - (k : ℝ)) := by
  obtain ⟨K, hK⟩ := bracketRatio_BD k 1
  refine ⟨K, fun X => ?_⟩
  set J := bracket X with hJ
  have hJ0 : 0 < J := bracket_pos X
  have hB := (hK X J hJ0.le le_rfl).2 k le_rfl
  have h1 := norm_iteratedFDeriv_mul_pow_le_resc contDiff_bracket X hJ0 k
  have e : (fun Y : Vel 3 => bracket (X + J • Y)) =
      fun Y => J • (fun Y : Vel 3 => (bracket (X + J • Y) / J) ^ (1 : ℝ)) Y := by
    funext Y; simp only [Real.rpow_one, smul_eq_mul]; field_simp
  have hc : ContDiff ℝ ∞ (fun Y : Vel 3 => (bracket (X + J • Y) / J) ^ (1 : ℝ)) := by
    simp only [Real.rpow_one]
    exact (contDiff_bracket.comp (contDiff_const.add (contDiff_id.const_smul J))).div_const J
  rw [e, show (fun Y : Vel 3 => J • (fun Y : Vel 3 => (bracket (X + J • Y) / J) ^ (1 : ℝ)) Y) =
    J • (fun Y : Vel 3 => (bracket (X + J • Y) / J) ^ (1 : ℝ)) from rfl,
    iteratedFDeriv_const_smul_apply (hc.contDiffAt.of_le (BDn.natCast_le_top k)), norm_smul,
    Real.norm_of_nonneg hJ0.le] at h1
  have h2 : ‖iteratedFDeriv ℝ k (fun X : Vel 3 => bracket X) X‖ * J ^ k ≤ J * K :=
    h1.trans (mul_le_mul_of_nonneg_left hB hJ0.le)
  rw [Real.rpow_sub hJ0, Real.rpow_one, Real.rpow_natCast]
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hJ0 k)]
  linarith

/-- **The weight `φ₁ = ⟨X⟩`** as a spatial weight of the framework. -/
def bracketWt : SpatialWeight where
  φ := fun X => bracket X
  contDiff := contDiff_bracket
  radial := fun X Y h => by simp only [bracket, h]
  comparable := ⟨1, 1, one_pos, fun X => ⟨by simp, by simp⟩⟩
  deriv_le := norm_iteratedFDeriv_bracket_le
  log_deriv := ⟨1, fun X => by
    rw [fderiv_bracket_apply_self, abs_neg, abs_of_pos (inv_pos.2 (bracket_pos X))]
    exact inv_le_one_of_one_le₀ (one_le_bracket X)⟩

/-- `bracketWt.φ X` equals the velocity bracket of `X`. -/
@[simp] theorem bracketWt_φ (X : Vel 3) : bracketWt.φ X = bracket X := rfl

open SymCalc in
/-- `⟨X⟩^p` is a symbol of order `⟨X⟩^p` at the Gaussian scales of `bracketWt`. -/
theorem gsym_bracket_rpow (B : Background) (p : ℝ) :
    GaussSym B bracketWt (fun _ X _ => bracket X ^ p) (fun _ X _ => bracket X ^ p) :=
  PhaseSpace.IsSymbol.of_normalized
    (fun _ _ => (contDiff_bracket_rpow p).comp contDiff_fst)
    (fun _ _ X _ => Real.rpow_pos_of_pos (bracket_pos X) p) fun n => by
    obtain ⟨K, hK⟩ := bracketRatio_BD n p
    refine ⟨K, fun j _ X V => ((hK X _ (gX_nonneg bracketWt j X V) (gX_le bracketWt j X V)).comp_clm
      _ (ContinuousLinearMap.norm_fst_le ℝ (Vel 3) (Vel 3))).congr (funext fun q => ?_)⟩
    simp only [ContinuousLinearMap.coe_fst', Real.div_rpow (bracket_pos _).le (bracket_pos X).le]
    field_simp

open SymCalc in
/-- **Rescaled derivative bound of `F_{m,pos}`** (BCGJVY (C.21) for `µ^{1/4}`): at the scales
`a = ⟨X₀⟩⟨w₀⟩^{−2}`, `b = C̄_0(X₀)⟨w₀⟩^{−1}` (`w₀ = V̊(X₀, V₀)`), the `n`-th derivative at `0` of
`q ↦ F_{m,pos}(X₀ + a q₁, V₀ + b q₂)` is `≲ ⟨X₀⟩^{−l} C̄_0^{−3/2}(µ(w₀)^{1/4} + ⟨w₀⟩² µ(w₀)^{1/2})`,
uniformly over siblings. -/
theorem FmPos_resc_le (B : Background) (l : ℝ) (n : ℕ) : ∃ K₁ K₂ : ℝ, ∀ B', B.Sibling B' →
    ∀ X₀ V₀ : Vel 3, ‖iteratedFDeriv ℝ n (fun q : Vel 3 × Vel 3 => FmPos B' l
      (X₀ + (bracket X₀ * (bracket (B'.Vring 0 X₀ V₀))⁻¹ ^ 2) • q.1)
      (V₀ + (B'.Cs 0 X₀ * (bracket (B'.Vring 0 X₀ V₀))⁻¹) • q.2)) 0‖ ≤
      bracket X₀ ^ (-l) * B'.Cs 0 X₀ ^ (-(3 / 2 : ℝ)) *
        (mu (B'.Vring 0 X₀ V₀) ^ (1 / 4 : ℝ) * K₁ +
          bracket (B'.Vring 0 X₀ V₀) ^ 2 * mu (B'.Vring 0 X₀ V₀) ^ (1 / 2 : ℝ) * K₂) := by
  have hmu : GaussSym B bracketWt (fun j X V => mu (vr j X V)) (fun j X V => mu (vr j X V)) :=
    (((gsym_expV B bracketWt).const_mul Background.muConst).congr fun j _ X V =>
      (mu_eq_exp _).symm).mono (inv_nonneg.2 muConst_pos.le) fun j _ X V => by
        rw [mu_eq_exp, ← mul_assoc, inv_mul_cancel₀ muConst_pos.ne', one_mul]
  have hp : ∀ j, Background.SpAux.Adm B j → ∀ X V, 0 < mu (vr j X V) :=
    fun _ _ _ _ => Implosion.mu_pos_lb _
  have T2 := PhaseSpace.IsSymbol.sum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    ((gsym_refPoly B bracketWt i).const_mul (Apos i)).mul (hmu.sqrt hp)
  have hG := ((gsym_bracket_rpow B (-l)).mul (sym_Cs_rpow B bracketWt (gX_adm bracketWt) (-(3 /
      2)))).mul
    ((((hmu.rpow hp (1 / 4)).mono (m' := fun j X V => mu (vr j X V) ^ (1 / 4 : ℝ) +
      jv j X V ^ 2 * √(mu (vr j X V))) zero_le_one fun j _ X V => by
        rw [one_mul]; exact le_add_of_nonneg_right (by have := jv_pos j X V; positivity)).sub
      (T2.mono zero_le_one fun j _ X V => by
        rw [one_mul]; exact le_add_of_nonneg_left (by have := hp j ‹_› X V; positivity))).congr
      (f' := fun j X V => Gpos (vr j X V)) fun j _ X V => by simp only [Gpos, refBasis, mul_assoc])
  obtain ⟨K, -, hK⟩ := hG.bd n
  refine ⟨K, K, fun B' hB' X₀ V₀ => le_trans (le_of_eq ?_)
    (((hK (B', 0) ⟨hB', le_rfl⟩ X₀ V₀).2 n le_rfl).trans (le_of_eq ?_))⟩
  · congr 2; funext q; rw [FmPos_eq]; rfl
  · simp only [jv, vr, Real.sqrt_eq_rpow]; ring

/-- Polynomial weights are absorbed by the Gaussian: `⟨w⟩^M e^{−5|w|²/24} ≲_M e^{−|w|²/10}`. -/
theorem bracket_pow_mul_gauss_le (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Vel 3,
    bracket w ^ M * gauss (5 / 24) w ≤ C * gauss (1 / 10) w := by
  refine ⟨M.factorial * (120 / 13) ^ M * Real.exp (13 / 120), by positivity, fun w => ?_⟩
  set t := ‖w‖ ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hj1 : 1 ≤ bracket w := by unfold bracket; rw [Real.one_le_sqrt]; nlinarith [norm_nonneg w]
  have h1 : bracket w ^ M ≤ (1 + t) ^ M := by
    calc bracket w ^ M ≤ (bracket w ^ 2) ^ M :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) M
      _ = (1 + t) ^ M := by rw [bracket_sq]
  have hx : 0 ≤ 13 / 120 * (1 + t) := by positivity
  have h2 := Real.pow_div_factorial_le_exp _ hx M
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  have h3 : (1 + t) ^ M ≤ M.factorial * (120 / 13) ^ M * Real.exp (13 / 120 * (1 + t)) := by
    have e : (1 + t) ^ M = (120 / 13) ^ M * ((13 / 120) ^ M * (1 + t) ^ M) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [e]
    calc (120 / 13 : ℝ) ^ M * ((13 / 120) ^ M * (1 + t) ^ M)
        ≤ (120 / 13) ^ M * (Real.exp (13 / 120 * (1 + t)) * M.factorial) := by gcongr
      _ = _ := by ring
  have hg : gauss (5 / 24) w = Real.exp (-(13 / 120) * t) * gauss (1 / 10) w := by
    simp only [gauss, ← ht, ← Real.exp_add]; congr 1; ring
  have hk : bracket w ^ M * Real.exp (-(13 / 120) * t) ≤
      M.factorial * (120 / 13) ^ M * Real.exp (13 / 120) := by
    have he : Real.exp (13 / 120 * (1 + t)) * Real.exp (-(13 / 120) * t) =
        Real.exp (13 / 120) := by rw [← Real.exp_add]; congr 1; ring
    calc bracket w ^ M * Real.exp (-(13 / 120) * t)
        ≤ (M.factorial * (120 / 13) ^ M * Real.exp (13 / 120 * (1 + t))) *
            Real.exp (-(13 / 120) * t) := by gcongr; exact h1.trans h3
      _ = _ := by rw [mul_assoc, he]
  rw [hg, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le

end KineticTheory.Landau.Implosion
