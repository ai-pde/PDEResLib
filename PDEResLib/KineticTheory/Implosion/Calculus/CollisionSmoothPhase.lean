import PDEResLib.KineticTheory.Implosion.Calculus.CollisionSmooth
import PDEResLib.KineticTheory.Implosion.Spaces.ProjMacroAux
import PDEResLib.KineticTheory.Implosion.Spaces.Commutators

/-!
# Smoothness of `L_M g` and `N(f, g)` in the phase-space variables

Specialisation of `CollisionSmooth.lean` (abstract `Q`, smooth families of Schwartz functions) to
the collision terms of the kinetic implosion framework (BCGJVY (2.22a)–(2.22b)):

* `isSchwartzFamily_of_pdXV`: coordinate derivative bounds `sup_{X near X₀, V} |V|ᵐ |∂^α_X ∂^β_V g|
  < ∞` give a Schwartz family; `IsPhaseRegular.isSchwartzFamily` (via the weighted Sobolev
  embedding `IsPhaseRegular.locUnif`);
* `IsSchwartzFamily.mul_bounded`: products with smooth functions whose derivatives are locally
  bounded (`IsBoundedFamily`);
* `isSchwartzFamily_sqrtM1`, `isSchwartzFamily_M` (`s ≥ 0`): `M₁^{1/2}` and `M` (Gaussian bounds
  (C.21), `deriv_sqrtM1_le`);
* `contDiff_nonlinColl`, `contDiff_linColl` (`s ≥ 0`): `(X, V) ↦ N(f, g)(X, V)` and
  `(X, V) ↦ L_M g(X, V)` are `C^∞` for Schwartz families `f, g` (in particular for
  `IsPhaseRegular` ones: `contDiff_nonlinColl_of_regular`, `contDiff_linColl_of_regular`).

The spatial weight `Wt` in the hypotheses is only used to access the Gaussian derivative bounds
(C.21) of `M₁^{1/2}`; the conclusions do not involve it.
-/

open Metric Filter Topology Set Finset
open PDEResLib (bracket bracket_le_one_add bracket_pos norm_le_bracket)
open scoped ContDiff

noncomputable section

namespace KineticTheory.Implosion


/-! ### Coordinate derivatives on phase space -/

/-- Count indices with decidable equality (as in `PhaseEmbedding`; the derived `BEq` of `Sum` has
no `LawfulBEq`). -/
local instance (priority := high) idxBEqCSP : BEq PhaseEmbedding.Idx := instBEqOfDecidableEq

section Coord

open PhaseEmbedding

/-- The coordinates of `x ∈ ℝ³ × ℝ³` in the basis `ed`. -/
theorem eq_sum_ed (x : Vel 3 × Vel 3) : x = ∑ i : Idx, coords x.1 x.2 i • ed i := by
  calc x = phi (coords x.1 x.2) := (phi_coords x.1 x.2).symm
    _ = phi (∑ i, Pi.single i (coords x.1 x.2 i)) := by rw [Finset.univ_sum_single]
    _ = _ := ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (coords x.1 x.2 i) : Idx → ℝ) = coords x.1 x.2 i • Pi.single i 1 := by
    funext j; by_cases h : j = i <;> simp [h]
  rw [this, map_smul]
  rfl

/-- The absolute value of `coords x.1 x.2 i` is bounded above by the norm of `x`. -/
theorem abs_coords_le (x : Vel 3 × Vel 3) (i : Idx) : |coords x.1 x.2 i| ≤ ‖x‖ := by
  rcases i with a | a
  · exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 a).trans (norm_fst_le x)
  · exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.2 a).trans (norm_snd_le x)

/-- `‖M‖ ≤ Σ_r |M(e_{r₁}, …, e_{rₙ})|` for a multilinear form on `ℝ³ × ℝ³`. -/
theorem norm_le_sum_ed {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Vel 3 × Vel 3) ℝ) :
    ‖M‖ ≤ ∑ r : Fin n → Idx, |M fun k => ed (r k)| := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = fun k => ∑ i : Idx, coords (v k).1 (v k).2 i • ed i := funext fun k => eq_sum_ed _
  calc ‖M v‖ = ‖M fun k => ∑ i : Idx, coords (v k).1 (v k).2 i • ed i‖ := by rw [← hv]
    _ = ‖∑ r : Fin n → Idx, (∏ k, coords (v k).1 (v k).2 (r k)) • M fun k => ed (r k)‖ := by
        rw [M.map_sum]; simp_rw [M.map_smul_univ]
    _ ≤ ∑ r : Fin n → Idx, (∏ k, ‖v k‖) * |M fun k => ed (r k)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_smul, Real.norm_eq_abs (M _), norm_prod]
        gcongr with k
        rw [Real.norm_eq_abs]
        exact abs_coords_le _ _
    _ = _ := by rw [Finset.sum_mul]; simp_rw [mul_comm]

/-- Iterated derivatives along coordinate directions are coordinate derivatives. -/
theorem iteratedFDeriv_jointFn_ed_eq_pdXV {g : PhaseFn} (hg : PhaseCalc.Sm g) {k : ℕ}
    (s : Fin k → Idx) (X V : Vel 3) :
    iteratedFDeriv ℝ k (jointFn g) (X, V) (fun j => ed (s j)) =
      pdXV (fun i => (List.ofFn s).count (.inl i)) (fun i => (List.ofFn s).count (.inr i))
        g X V :=
  iteratedFDeriv_ed_eq (P := fun α β => pdXV α β g) hg
    (fun α β X V => by rw [PhaseCalc.pdXV_eq hg, PhaseCalc.ddL_eq hg]; rfl) s X V

end Coord

/-- **Schwartz families from coordinate bounds**: a smooth phase function whose coordinate
derivatives satisfy `sup_{X near X₀, V} |V|ᵐ |∂^α_X ∂^β_V g(X, V)| < ∞` is a Schwartz family. -/
theorem isSchwartzFamily_of_pdXV {g : PhaseFn} (hg : PhaseCalc.Sm g)
    (hb : ∀ (α β : MI) (m : ℕ) (X₀ : Vel 3), ∃ C : ℝ, ∀ᶠ X in 𝓝 X₀, ∀ V : Vel 3,
      ‖V‖ ^ m * |pdXV α β g X V| ≤ C) : IsSchwartzFamily g := by
  refine ⟨hg, fun k n X₀ => ?_⟩
  set ab : (Fin n → PhaseEmbedding.Idx) → MI × MI := fun r =>
    ((fun i => (List.ofFn r).count (.inl i)), (fun i => (List.ofFn r).count (.inr i)))
  choose C hC using fun r : Fin n → PhaseEmbedding.Idx => hb (ab r).1 (ab r).2 k X₀
  refine ⟨∑ r, C r, (Filter.eventually_all.2 hC).mono fun X hX V => ?_⟩
  have hval : ∀ r : Fin n → PhaseEmbedding.Idx,
      iteratedFDeriv ℝ n (jointFn g) (X, V) (fun j => PhaseEmbedding.ed (r j)) =
        pdXV (ab r).1 (ab r).2 g X V := by
    intro r
    exact iteratedFDeriv_jointFn_ed_eq_pdXV hg r X V
  calc ‖V‖ ^ k * ‖iteratedFDeriv ℝ n (jointFn g) (X, V)‖
      ≤ ‖V‖ ^ k * ∑ r : Fin n → PhaseEmbedding.Idx,
          |iteratedFDeriv ℝ n (jointFn g) (X, V) fun j => PhaseEmbedding.ed (r j)| := by
        gcongr; exact norm_le_sum_ed _
    _ = ∑ r, ‖V‖ ^ k * |pdXV (ab r).1 (ab r).2 g X V| := by
        rw [Finset.mul_sum]; simp_rw [hval]
    _ ≤ ∑ r, C r := Finset.sum_le_sum fun r _ => hX r V

/-- **Phase-regular functions are Schwartz families** (weighted Sobolev embedding). -/
theorem IsPhaseRegular.isSchwartzFamily {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    IsSchwartzFamily g := by
  refine isSchwartzFamily_of_pdXV hg.1 fun α β m X₀ => ?_
  obtain ⟨C, hC⟩ := hg.locUnif X₀ 1 m α β
  refine ⟨C, Filter.eventually_of_mem (Metric.ball_mem_nhds X₀ one_pos) fun X hX V => ?_⟩
  refine le_trans ?_ (hC X hX V)
  gcongr
  exact norm_le_bracket V

/-! ### Products with bounded families -/

section Bounded

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smooth families whose joint derivatives are bounded uniformly in `v` and locally uniformly in
`p` (no decay in `v` required). -/
def IsBoundedFamily (c : P → Vel 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ (jointFn c) ∧ ∀ (n : ℕ) (p₀ : P), ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ v : Vel 3,
    ‖iteratedFDeriv ℝ n (jointFn c) (p, v)‖ ≤ C

/-- A Schwartz family satisfies the bounded-family estimates. -/
theorem IsSchwartzFamily.isBoundedFamily {f : P → Vel 3 → ℝ} (hf : IsSchwartzFamily f) :
    IsBoundedFamily f := by
  refine ⟨hf.1, fun n p₀ => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 0 n p₀
  exact ⟨C, hC.mono fun p hp v => by simpa using hp v⟩

/-- Functions of the parameter alone are bounded families. -/
theorem isBoundedFamily_of_param {a : P → ℝ} (ha : ContDiff ℝ ∞ a) :
    IsBoundedFamily (fun p (_ : Vel 3) => a p) := by
  have e : jointFn (fun p (_ : Vel 3) => a p) = a ∘ ContinuousLinearMap.fst ℝ P (Vel 3) := rfl
  refine ⟨by rw [e]; exact ha.comp (ContinuousLinearMap.fst ℝ P (Vel 3)).contDiff,
    fun n p₀ => ?_⟩
  have hc : Continuous fun p => ‖iteratedFDeriv ℝ n a p‖ :=
    (ha.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  refine ⟨‖iteratedFDeriv ℝ n a p₀‖ + 1,
    (hc.continuousAt.eventually_lt continuousAt_const (lt_add_one _)).mono fun p hp v => ?_⟩
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ ha _ (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _i : Fin n, ‖ContinuousLinearMap.fst ℝ P (Vel 3)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      ContinuousLinearMap.norm_fst_le ℝ P (Vel 3)
  calc _ ≤ ‖iteratedFDeriv ℝ n a p‖ * 1 := by gcongr; exact le_rfl
    _ ≤ _ := by rw [mul_one]; exact hp.le

/-- **Products**: a bounded family times a Schwartz family is a Schwartz family. -/
theorem IsSchwartzFamily.mul_bounded {c f : P → Vel 3 → ℝ} (hc : IsBoundedFamily c)
    (hf : IsSchwartzFamily f) : IsSchwartzFamily (fun p v => c p v * f p v) := by
  have e : jointFn (fun p v => c p v * f p v) = fun q => jointFn c q * jointFn f q := rfl
  refine ⟨by rw [e]; exact hc.1.mul hf.1, fun k n p₀ => ?_⟩
  choose Cc hCc using fun i : ℕ => hc.2 i p₀
  choose Cf hCf using fun i : ℕ => hf.2 k i p₀
  set S := Finset.range (n + 1)
  refine ⟨∑ i ∈ S, (n.choose i : ℝ) * |Cc i| * |Cf (n - i)|,
    ((Filter.eventually_all_finset S).2 fun i _ => (hCc i).and (hCf (n - i))).mono
      fun p hp v => ?_⟩
  rw [e]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hc.1 hf.1 (p, v)
    (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h1, h2⟩ := hp i hi
  have b1 := (h1 v).trans (le_abs_self _)
  have b2 := (h2 v).trans (le_abs_self _)
  calc ‖v‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (jointFn c) (p, v)‖ *
        ‖iteratedFDeriv ℝ (n - i) (jointFn f) (p, v)‖)
      = (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (jointFn c) (p, v)‖ *
        (‖v‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (jointFn f) (p, v)‖) := by ring
    _ ≤ (n.choose i : ℝ) * |Cc i| * |Cf (n - i)| := by gcongr

end Bounded

/-! ### The local Maxwellians -/

/-- `(1 + t)ʲ e^{−a t²} ≤ 2ʲ (2 + j!/aʲ)` for `t ≥ 0`, `a > 0`. -/
theorem one_add_pow_mul_exp_le {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (j : ℕ) :
    (1 + t) ^ j * Real.exp (-(a * t ^ 2)) ≤ 2 ^ j * (2 + j.factorial / a ^ j) := by
  have he : 0 < Real.exp (a * t ^ 2) := Real.exp_pos _
  have h1 : (1 + t) ^ j ≤ 2 ^ j * (1 + t ^ j) := by
    simpa using add_pow_le_two_pow zero_le_one ht j
  have h2 : t ^ j ≤ 1 + t ^ (2 * j) := by
    rcases le_total t 1 with h | h
    · have h' : t ^ j ≤ 1 := pow_le_one₀ ht h
      have := pow_nonneg ht (2 * j); linarith
    · have h' : t ^ j ≤ t ^ (2 * j) := pow_le_pow_right₀ h (by omega)
      linarith
  have h3 : t ^ (2 * j) ≤ j.factorial / a ^ j * Real.exp (a * t ^ 2) := by
    have := Real.pow_div_factorial_le_exp (x := a * t ^ 2) (by positivity) j
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_mul]
    calc (t ^ 2) ^ j * a ^ j = (a * t ^ 2) ^ j := by ring
      _ ≤ _ := by linarith
  have hE : Real.exp (a * t ^ 2) * Real.exp (-(a * t ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hE0 : 0 < Real.exp (-(a * t ^ 2)) := Real.exp_pos _
  have hE1 : Real.exp (-(a * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := sq_nonneg t; nlinarith)
  have h4 : t ^ (2 * j) * Real.exp (-(a * t ^ 2)) ≤ j.factorial / a ^ j :=
    calc t ^ (2 * j) * Real.exp (-(a * t ^ 2))
        ≤ (j.factorial / a ^ j * Real.exp (a * t ^ 2)) * Real.exp (-(a * t ^ 2)) :=
          mul_le_mul_of_nonneg_right h3 hE0.le
      _ = j.factorial / a ^ j := by rw [mul_assoc, hE, mul_one]
  have h5 : (1 + t) ^ j ≤ 2 ^ j * (2 + t ^ (2 * j)) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h22 : (0 : ℝ) ≤ 2 ^ j := by positivity
  calc (1 + t) ^ j * Real.exp (-(a * t ^ 2))
      ≤ 2 ^ j * (2 + t ^ (2 * j)) * Real.exp (-(a * t ^ 2)) :=
        mul_le_mul_of_nonneg_right h5 hE0.le
    _ = 2 ^ j * (2 * Real.exp (-(a * t ^ 2)) + t ^ (2 * j) * Real.exp (-(a * t ^ 2))) := by
        ring
    _ ≤ 2 ^ j * (2 * 1 + j.factorial / a ^ j) := by gcongr
    _ = 2 ^ j * (2 + j.factorial / a ^ j) := by ring

namespace Background

variable (B : Background)

/-- The weighted Gaussian bound `|V|ᵐ ⟨V̊⟩ᴺ M₁^{1/2} ≤ F(X)` with `F` continuous. -/
theorem weighted_sqrtM1_le (s : ℝ) (m N : ℕ) : ∃ F : Vel 3 → ℝ, Continuous F ∧ ∀ X V,
    ‖V‖ ^ m * bracket (B.Vring s X V) ^ N * √(B.M1 s X V) ≤ F X := by
  set κ : Vel 3 → ℝ := fun X => √((2 * Real.pi * B.thetaS s X) ^ (-(3 : ℝ) / 2))
  set a : Vel 3 → ℝ := fun X => 1 / (4 * B.thetaS s X)
  refine ⟨fun X => (‖B.Ubar X‖ + 1) ^ m * (1 + (B.Cs s X)⁻¹) ^ N * κ X *
    (2 ^ (m + N) * (2 + (m + N).factorial / a X ^ (m + N))), ?_, fun X V => ?_⟩
  · have hC : Continuous (B.Cs s) := (SpAux.contDiff_Cs B s).continuous
    have hCp : ∀ X, B.Cs s X ≠ 0 := fun X => (B.Cs_pos s X).ne'
    have hθ : Continuous (B.thetaS s) := by
      show Continuous fun X => 3 / 5 * B.Cs s X ^ 2; fun_prop
    have hθp : ∀ X, B.thetaS s X ≠ 0 := fun X => (B.thetaS_pos s X).ne'
    have hU : Continuous B.Ubar := B.P.contDiff_vel.continuous
    have hκ : Continuous κ := by
      refine Continuous.sqrt (Continuous.rpow_const (by fun_prop) fun X => Or.inl ?_)
      have := B.thetaS_pos s X; positivity
    have ha : Continuous a := continuous_const.div (continuous_const.mul hθ) fun X =>
      mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) (hθp X)
    have hap : ∀ X, a X ^ (m + N) ≠ 0 := fun X => by
      have := B.thetaS_pos s X; simp only [a]; positivity
    exact (((((hU.norm.add continuous_const).pow m).mul ((continuous_const.add
      (hC.inv₀ hCp)).pow N)).mul hκ).mul (continuous_const.mul (continuous_const.add
      (continuous_const.div (ha.pow (m + N)) hap))))
  · have hc := B.Cs_pos s X
    have hθ := B.thetaS_pos s X
    have haX : 0 < a X := by simp only [a]; positivity
    set y := V - B.Ubar X
    have hsq : √(B.M1 s X V) = κ X * Real.exp (-(a X * ‖y‖ ^ 2)) := by
      rw [FMAux.sqrtM1_exp]; simp only [κ, a, y]; ring_nf
    have hV : ‖V‖ ≤ (‖B.Ubar X‖ + 1) * (1 + ‖y‖) := by
      have : V = y + B.Ubar X := by simp [y]
      rw [this]
      refine (norm_add_le _ _).trans ?_
      nlinarith [norm_nonneg y, norm_nonneg (B.Ubar X)]
    have hJ : bracket (B.Vring s X V) ≤ (1 + (B.Cs s X)⁻¹) * (1 + ‖y‖) := by
      refine (bracket_le_one_add _).trans ?_
      have : ‖B.Vring s X V‖ = (B.Cs s X)⁻¹ * ‖y‖ := by
        simp only [Vring, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, y]
      rw [this]
      have : 0 ≤ (B.Cs s X)⁻¹ := by positivity
      nlinarith [norm_nonneg y]
    have hκ0 : 0 ≤ κ X := Real.sqrt_nonneg _
    have hG := one_add_pow_mul_exp_le (norm_nonneg y) haX (m + N)
    rw [hsq]
    calc ‖V‖ ^ m * bracket (B.Vring s X V) ^ N * (κ X * Real.exp (-(a X * ‖y‖ ^ 2)))
        ≤ ((‖B.Ubar X‖ + 1) * (1 + ‖y‖)) ^ m * ((1 + (B.Cs s X)⁻¹) * (1 + ‖y‖)) ^ N *
          (κ X * Real.exp (-(a X * ‖y‖ ^ 2))) := by
          gcongr
          all_goals first
            | exact pow_nonneg (bracket_pos _).le _
            | exact (bracket_pos _).le
      _ = (‖B.Ubar X‖ + 1) ^ m * (1 + (B.Cs s X)⁻¹) ^ N * κ X *
          ((1 + ‖y‖) ^ (m + N) * Real.exp (-(a X * ‖y‖ ^ 2))) := by
          rw [mul_pow, mul_pow, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG
          (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hκ0)

/-- **`M₁^{1/2}` is a Schwartz family** (for `s ≥ 0`), from the Gaussian derivative bounds
(C.21) (`deriv_sqrtM1_le`). -/
theorem isSchwartzFamily_sqrtM1 (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s) :
    IsSchwartzFamily (fun X V => √(B.M1 s X V)) := by
  refine isSchwartzFamily_of_pdXV (FMAux.sm_sqrtM1 B s) fun α β m X₀ => ?_
  obtain ⟨C, hC⟩ := B.deriv_sqrtM1_le Wt α β
  obtain ⟨F, hF, hFb⟩ := B.weighted_sqrtM1_le s m (β.abs + 2 * α.abs)
  set w : Vel 3 → ℝ := fun X => Wt.φ X ^ α.abs * B.Cs s X ^ β.abs
  obtain ⟨c, C', hc, hcomp⟩ := Wt.comparable
  have hw : ∀ X, 0 < w X := fun X => by
    have : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (hcomp X).1
    have := B.Cs_pos s X; positivity
  have hwc : Continuous w :=
    (Wt.contDiff.continuous.pow _).mul ((SpAux.contDiff_Cs B s).continuous.pow _)
  set G : Vel 3 → ℝ := fun X => |C| * F X / w X
  have hG : Continuous G := (continuous_const.mul hF).div hwc fun X => (hw X).ne'
  refine ⟨G X₀ + 1, (hG.continuousAt.eventually_lt continuousAt_const (lt_add_one _)).mono
    fun X hX V => le_trans ?_ hX.le⟩
  have h1 := (hC B ⟨rfl, rfl⟩ s hs X V).1
  have hD : B.Dab Wt s α β (fun Y W => √(B.M1 s Y W)) X V =
      w X * pdXV α β (fun Y W => √(B.M1 s Y W)) X V := rfl
  rw [hD, abs_mul, abs_of_pos (hw X)] at h1
  have hsq := Real.sqrt_nonneg (B.M1 s X V)
  have hJ := (bracket_pos (B.Vring s X V)).le
  have hF' := hFb X V
  rw [le_div_iff₀ (hw X)]
  calc ‖V‖ ^ m * |pdXV α β (fun Y W => √(B.M1 s Y W)) X V| * w X
      = ‖V‖ ^ m * (w X * |pdXV α β (fun Y W => √(B.M1 s Y W)) X V|) := by ring
    _ ≤ ‖V‖ ^ m * (C * bracket (B.Vring s X V) ^ (β.abs + 2 * α.abs) * √(B.M1 s X V)) := by
        gcongr
    _ ≤ ‖V‖ ^ m * (|C| * bracket (B.Vring s X V) ^ (β.abs + 2 * α.abs) * √(B.M1 s X V)) := by
        gcongr; exact le_abs_self _
    _ = |C| * (‖V‖ ^ m * bracket (B.Vring s X V) ^ (β.abs + 2 * α.abs) * √(B.M1 s X V)) := by
        ring
    _ ≤ |C| * F X := by gcongr

/-- `M = C̄_s³ (M₁^{1/2})²` is a Schwartz family (for `s ≥ 0`). -/
theorem isSchwartzFamily_M (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s) :
    IsSchwartzFamily (fun X V => B.M s X V) := by
  have h := IsSchwartzFamily.mul_bounded
    (isBoundedFamily_of_param ((SpAux.contDiff_Cs B s).pow 3))
    (IsSchwartzFamily.mul_bounded (B.isSchwartzFamily_sqrtM1 Wt hs).isBoundedFamily
      (B.isSchwartzFamily_sqrtM1 Wt hs))
  have e : (fun X V => B.M s X V) =
      fun X V => B.Cs s X ^ 3 * (√(B.M1 s X V) * √(B.M1 s X V)) := by
    funext X V
    have h1 : B.M s X V = B.rhoS s X * B.M1 s X V := by unfold M M1 maxwellian; ring
    rw [h1, rhoS, Real.mul_self_sqrt (B.M1_pos s X V).le]
  rw [e]; exact h

/-- `M₁^{1/2} g` is a Schwartz family when `g` is. -/
theorem isSchwartzFamily_sqrtM1_mul (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s) {g : PhaseFn}
    (hg : IsSchwartzFamily g) : IsSchwartzFamily (fun X W => √(B.M1 s X W) * g X W) :=
  IsSchwartzFamily.mul_bounded (B.isSchwartzFamily_sqrtM1 Wt hs).isBoundedFamily hg

/-- `M₁^{−1/2}` is smooth on phase space. -/
theorem contDiff_sqrtM1_inv (s : ℝ) :
    ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => (√(B.M1 s p.1 p.2))⁻¹) :=
  (FMAux.sm_sqrtM1 B s).inv fun p => (Real.sqrt_pos.2 (B.M1_pos s p.1 p.2)).ne'

/-- **`N(f, g)` is smooth in `(X, V)`** (BCGJVY (2.22b)) for Schwartz families `f, g` and
`s ≥ 0`. -/
theorem contDiff_nonlinColl (Wt : SpatialWeight) (Q : CollisionOperator) {s : ℝ} (hs : 0 ≤ s)
    {f g : PhaseFn} (hf : IsSchwartzFamily f) (hg : IsSchwartzFamily g) :
    ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B.nonlinColl Q s f g p.1 p.2) :=
  (B.contDiff_sqrtM1_inv s).mul (Q.contDiff_collision (B.isSchwartzFamily_sqrtM1_mul Wt hs hf)
    (B.isSchwartzFamily_sqrtM1_mul Wt hs hg))

/-- **`L_M g` is smooth in `(X, V)`** (BCGJVY (2.22a)) for a Schwartz family `g` and `s ≥ 0`. -/
theorem contDiff_linColl (Wt : SpatialWeight) (Q : CollisionOperator) {s : ℝ} (hs : 0 ≤ s)
    {g : PhaseFn} (hg : IsSchwartzFamily g) :
    ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B.linColl Q s g p.1 p.2) :=
  (B.contDiff_sqrtM1_inv s).mul
    ((Q.contDiff_collision (B.isSchwartzFamily_M Wt hs)
      (B.isSchwartzFamily_sqrtM1_mul Wt hs hg)).add
      (Q.contDiff_collision (B.isSchwartzFamily_sqrtM1_mul Wt hs hg) (B.isSchwartzFamily_M Wt hs)))

/-- `N(f, g)` is smooth for phase-regular `f, g` (any decay exponents). -/
theorem contDiff_nonlinColl_of_regular (Wt : SpatialWeight) (Q : CollisionOperator) {s : ℝ}
    (hs : 0 ≤ s) {η₁ η₂ : ℝ} {f g : PhaseFn} (hf : IsPhaseRegular η₁ f)
    (hg : IsPhaseRegular η₂ g) :
    ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B.nonlinColl Q s f g p.1 p.2) :=
  B.contDiff_nonlinColl Wt Q hs hf.isSchwartzFamily hg.isSchwartzFamily

/-- `L_M g` is smooth for phase-regular `g`. -/
theorem contDiff_linColl_of_regular (Wt : SpatialWeight) (Q : CollisionOperator) {s : ℝ}
    (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B.linColl Q s g p.1 p.2) :=
  B.contDiff_linColl Wt Q hs hg.isSchwartzFamily

end Background

end KineticTheory.Implosion
