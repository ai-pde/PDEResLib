import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.Augmented.AugmentedDt
import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.Norms
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# Construction: `Yⁿ` bounds for products `c(X) ψ(X, V)` and for `rfS`

Auxiliary for `aug_FE_projMicro_dt_bound` (`AugmentedFinal.lean`).

* `aug_lint_rfS_le` — `∫ Σ_{|α| ≤ n} ⟨X⟩^{η+2|α|}‖∂^α_X f‖²_{L²_V} dX ≤ C ‖f‖²_{Yⁿ_η}` (`ν > 0`;
  only the terms `β = 0` of `Yⁿ` and `φ₁ ≳ ⟨X⟩` are used);
* `aug_Yk_mulX_le` — `‖c ψ‖²_{Yⁿ_η} ≤ C ∫ Σ_{k ≤ n} ⟨X⟩^{η+2k} |Dᵏc|² dX` for `ψ` with Gaussian
  bounds `|∂^α_X ∂^β_V ψ| ≤ K ⟨X⟩^{−|α|} e^{−a|V − Ū|²}` and `C̄_s ≤ K_C` (Leibniz,
  `FMAux.Dab_mulX_eq`, and Cauchy–Schwarz).
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos bracket_rpow_nonneg)
open Background.FMAux

/-- `bracket X ^ (η + 2 * (k : ℝ))` equals `bracket X ^ η * (bracket X ^ k) ^ 2`. -/
theorem aug_rpow_split (X : Vel 3) (η : ℝ) (k : ℕ) :
    bracket X ^ (η + 2 * (k : ℝ)) = bracket X ^ η * (bracket X ^ k) ^ 2 := by
  have h2 : (2 * (k : ℝ)) = ((k * 2 : ℕ) : ℝ) := by push_cast; ring
  rw [Real.rpow_add (bracket_pos X), h2, Real.rpow_natCast, pow_mul]

/-- The term `(α, β)` of `‖g‖²_{Yⁿ}`. -/
theorem aug_YNormSq_le_Yk {ν : ℝ} (hν : 0 < ν) (B' : Background) (Wt : SpatialWeight) (s : ℝ)
    {n : ℕ} (η : ℝ) (g : PhaseFn) {α β : MI} (h : α.abs + β.abs ≤ n) :
    YNormSq η (B'.Dab Wt s α β g) ≤
      (ENNReal.ofReal (Background.yCoeff ν n α β))⁻¹ * B'.YkNormSq Wt s ν n η g := by
  have hy := Implosion.Background.FMAux.yCoeff_pos hν n α β
  have h0 : ENNReal.ofReal (Background.yCoeff ν n α β) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact hy
  have hm : ((α, β) : MI × MI) ∈ miPairs n := PhaseCalc.mem_miPairs.2 h
  have key : ENNReal.ofReal (Background.yCoeff ν n α β) * YNormSq η (B'.Dab Wt s α β g) ≤
      B'.YkNormSq Wt s ν n η g := by
    have k := Finset.single_le_sum (f := fun p : MI × MI => ENNReal.ofReal
      (Background.yCoeff ν n p.1 p.2) * YNormSq η (B'.Dab Wt s p.1 p.2 g))
      (fun _ _ => zero_le) hm
    dsimp only at k
    unfold Background.YkNormSq
    exact k
  calc YNormSq η (B'.Dab Wt s α β g)
      = (ENNReal.ofReal (Background.yCoeff ν n α β))⁻¹ *
          (ENNReal.ofReal (Background.yCoeff ν n α β) * YNormSq η (B'.Dab Wt s α β g)) :=
        (ENNReal.inv_mul_cancel_left h0 ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by gcongr

/-! ### `rfS` and `Yⁿ` -/

/-- **`∫ rfS ≲ ‖·‖²_{Yⁿ}`** (`ν > 0`, the terms `β = 0`, `φ₁ ≥ c⟨X⟩`). -/
theorem aug_lint_rfS_le (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) (n : ℕ) (η : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (B' : Background) (s : ℝ) (f : PhaseFn), PhaseCalc.Sm f →
      ∫⁻ X, rfS η n f X ≤ C * B'.YkNormSq Wt s ν n η f := by
  obtain ⟨c, Cφ, hc, hφ⟩ := Wt.comparable
  refine ⟨∑ p ∈ miPairs n, ENNReal.ofReal ((c⁻¹) ^ (2 * p.1.abs)) *
    (ENNReal.ofReal (Background.yCoeff ν n p.1 0))⁻¹, ?_, fun B' s f hf => ?_⟩
  · refine ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (Implosion.Background.FMAux.yCoeff_pos hν n
        p.1 0))
  have hmeas : ∀ p : MI × MI, Measurable fun X => ∫⁻ V, ENNReal.ofReal
      (bracket X ^ (η + 2 * (p.1.abs : ℝ)) * pdXV p.1 0 f X V ^ 2) := by
    intro p
    have cJ : Continuous fun V : Vel 3 => bracket V := by unfold bracket; fun_prop
    exact (ENNReal.continuous_ofReal.comp (((cJ.comp continuous_fst).rpow_const fun q =>
      Or.inl (bracket_pos _).ne').mul ((Implosion.Background.PairSplit.continuous_pdXV hf p.1
          0).pow 2))
      ).measurable.lintegral_prod_right'
  unfold rfS
  rw [lintegral_finsetSum _ fun p _ => hmeas p, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' : p.1.abs + (0 : MI).abs ≤ n := by
    have := PhaseCalc.mem_miPairs.1 hp; rw [miabs_zero]; omega
  have hpt : ∀ (X : Vel 3) V, ENNReal.ofReal (bracket X ^ (η + 2 * (p.1.abs : ℝ)) *
      pdXV p.1 0 f X V ^ 2) ≤
      ENNReal.ofReal ((c⁻¹) ^ (2 * p.1.abs)) *
        ENNReal.ofReal (bracket X ^ η * B'.Dab Wt s p.1 0 f X V ^ 2) := by
    intro X V
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hJ := bracket_pos X
    have hcJ : c * bracket X ≤ Wt.φ X := (hφ X).1
    have hφ0 : 0 ≤ Wt.φ X := le_trans (by positivity) hcJ
    have h1 : bracket X ^ p.1.abs ≤ c⁻¹ ^ p.1.abs * Wt.φ X ^ p.1.abs := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hJ.le ?_ _
      rw [le_inv_mul_iff₀ hc]; exact hcJ
    have h2 : (bracket X ^ p.1.abs) ^ 2 ≤ (c⁻¹ ^ p.1.abs * Wt.φ X ^ p.1.abs) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [aug_rpow_split]
    simp only [Background.Dab, miabs_zero, pow_zero, mul_one]
    have hη := bracket_rpow_nonneg X η
    calc bracket X ^ η * (bracket X ^ p.1.abs) ^ 2 * pdXV p.1 0 f X V ^ 2
        ≤ bracket X ^ η * (c⁻¹ ^ p.1.abs * Wt.φ X ^ p.1.abs) ^ 2 * pdXV p.1 0 f X V ^ 2 := by
          gcongr
      _ = c⁻¹ ^ (2 * p.1.abs) * (bracket X ^ η * (Wt.φ X ^ p.1.abs * pdXV p.1 0 f X V) ^ 2) := by
          rw [pow_mul]; ring
  calc ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ (η + 2 * (p.1.abs : ℝ)) * pdXV p.1 0 f X V ^ 2)
      ≤ ∫⁻ X, ∫⁻ V, ENNReal.ofReal ((c⁻¹) ^ (2 * p.1.abs)) *
          ENNReal.ofReal (bracket X ^ η * B'.Dab Wt s p.1 0 f X V ^ 2) :=
        lintegral_mono fun X => lintegral_mono fun V => hpt X V
    _ = ENNReal.ofReal ((c⁻¹) ^ (2 * p.1.abs)) * YNormSq η (B'.Dab Wt s p.1 0 f) := by
        rw [YNormSq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun X => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((c⁻¹) ^ (2 * p.1.abs)) *
          ((ENNReal.ofReal (Background.yCoeff ν n p.1 0))⁻¹ * B'.YkNormSq Wt s ν n η f) := by
        gcongr; exact aug_YNormSq_le_Yk hν B' Wt s η f hp'
    _ = _ := by ring

/-! ### Products `c(X) ψ(X, V)` -/

/-- `|∂^l c(X)| ≤ ‖D^{|l|} c(X)‖`. -/
theorem aug_abs_dXL_le {c : Vel 3 → ℝ} (hc : ContDiff ℝ ∞ c) (l : List (Fin 3)) (X : Vel 3) :
    |PhaseCalc.dXL l c X| ≤ ‖iteratedFDeriv ℝ l.length c X‖ := by
  have e : PhaseCalc.dXL l c X =
      PhaseCalc.dXL (List.ofFn fun k : Fin l.length => l[(k : ℕ)]) c X := by
    rw [List.ofFn_getElem]
  rw [e, dXL_ofFn hc, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  simp

/-- The Leibniz list of `∂^α(c ψ)`. -/
def augLα (α : MI) : List (List (Fin 3) × List (Fin 3)) :=
  (PhaseCalc.lX α, ([] : List (Fin 3))) :: PhaseCalc.partsNR (PhaseCalc.lX α)

/-- For every `q ∈ augLα α`, `q.1.length + (PhaseCalc.cnt q.2).abs` equals `α.abs`. -/
theorem augLα_spec (α : MI) : ∀ q ∈ augLα α, q.1.length + (PhaseCalc.cnt q.2).abs = α.abs := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hp
  · simp [PhaseCalc.length_lX, PhaseCalc.cnt_nil, miabs_zero]
  · obtain ⟨-, h2, -⟩ := PhaseCalc.partsNR_spec (PhaseCalc.lX α) q hp
    rw [← PhaseCalc.miabs_cnt, ← PhaseCalc.miabs_add, h2, PhaseCalc.cnt_lX]

/-- **Leibniz for `D_{α,β}(c ψ)`** as one sum. -/
theorem aug_Dab_mulX_eq (B' : Background) (Wt : SpatialWeight) (s : ℝ) {c : Vel 3 → ℝ}
    (hc : ContDiff ℝ ∞ c) {ψ : PhaseFn} (hψ : PhaseCalc.Sm ψ) (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (fun X V => c X * ψ X V) X V = ∑ t : Fin (augLα α).length,
      (Wt.φ X ^ ((augLα α)[t.1]).1.length * PhaseCalc.dXL ((augLα α)[t.1]).1 c X) *
        B'.Dab Wt s (PhaseCalc.cnt ((augLα α)[t.1]).2) β ψ X V := by
  have h := Dab_mulX_eq B' Wt s hc hψ α β X V
  rw [Fin.sum_univ_fun_getElem (augLα α) (fun q => (Wt.φ X ^ q.1.length *
    PhaseCalc.dXL q.1 c X) * B'.Dab Wt s (PhaseCalc.cnt q.2) β ψ X V)]
  rw [Fin.sum_univ_fun_getElem (PhaseCalc.partsNR (PhaseCalc.lX α)) (fun q => (Wt.φ X ^
    q.1.length * PhaseCalc.dXL q.1 c X) * B'.Dab Wt s (PhaseCalc.cnt q.2) β ψ X V)] at h
  rw [augLα, List.map_cons, List.sum_cons, PhaseCalc.length_lX, PhaseCalc.cnt_nil]
  exact h

/-- One term `(α, β)` of `‖c ψ‖²_{Yⁿ}`. -/
theorem aug_YNormSq_Dab_mulX_le (Wt : SpatialWeight) (n : ℕ) (η : ℝ) (K a : MI → MI → ℝ)
    (ha : ∀ α β, 0 < a α β) (KC : ℝ) (α β : MI) (hαβ : α.abs + β.abs ≤ n) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (B' : Background) (s : ℝ), (∀ X, B'.Cs s X ≤ KC) →
      ∀ ψ : PhaseFn, PhaseCalc.Sm ψ → (∀ α β X V, |pdXV α β ψ X V| ≤
        K α β * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a α β * ‖V - B'.Ubar X‖ ^ 2))) →
      ∀ c : Vel 3 → ℝ, ContDiff ℝ ∞ c →
        YNormSq η (B'.Dab Wt s α β (fun X V => c X * ψ X V)) ≤
          C * ∫⁻ X, ∑ k ∈ Finset.range (n + 1),
            ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) * ‖iteratedFDeriv ℝ k c X‖ ^ 2) := by
  obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
  set N := (augLα α).length with hN
  set Cp := max Cφ 1 with hCp
  set Kc := max KC 1 with hKc
  have hCp1 : 1 ≤ Cp := le_max_right _ _
  have hKc1 : 1 ≤ Kc := le_max_right _ _
  set M := Cp ^ n * Cp ^ n * Kc ^ n with hM
  set Q : ℝ≥0∞ := ∑ p ∈ miPairs n, ENNReal.ofReal (K p.1 p.2 ^ 2) * rfM (2 * a p.1 p.2) with hQ
  refine ⟨ENNReal.ofReal ((N : ℝ) * M ^ 2) * (N * Q), ?_, ?_⟩
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) ?_)
    exact ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (rfM_lt_top (by linarith [ha p.1 p.2]))
  intro B' s hCs ψ hψ hb c hc
  set S : Vel 3 → ℝ≥0∞ := fun X => ∑ k ∈ Finset.range (n + 1),
    ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) * ‖iteratedFDeriv ℝ k c X‖ ^ 2) with hS
  -- the pointwise bound of one Leibniz term
  have hterm : ∀ (t : Fin N) (X V : Vel 3),
      |(Wt.φ X ^ ((augLα α)[t.1]).1.length * PhaseCalc.dXL ((augLα α)[t.1]).1 c X) *
        B'.Dab Wt s (PhaseCalc.cnt ((augLα α)[t.1]).2) β ψ X V| ≤
      M * (bracket X ^ ((augLα α)[t.1]).1.length *
        ‖iteratedFDeriv ℝ ((augLα α)[t.1]).1.length c X‖) *
        (|K (PhaseCalc.cnt ((augLα α)[t.1]).2) β| *
          Real.exp (-(a (PhaseCalc.cnt ((augLα α)[t.1]).2) β * ‖V - B'.Ubar X‖ ^ 2))) := by
    intro t X V
    obtain ⟨q, hq⟩ : ∃ q, q = (augLα α)[t.1] := ⟨_, rfl⟩
    rw [← hq]
    have hqm : q ∈ augLα α := hq ▸ List.getElem_mem t.2
    have hsp := augLα_spec α q hqm
    set l := q.1.length
    set γ := PhaseCalc.cnt q.2
    have hJ := bracket_pos X
    have hφ0 : 0 ≤ Wt.φ X := le_trans (by positivity) (hφ X).1
    have hφle : Wt.φ X ≤ Cp * bracket X :=
      (hφ X).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ.le)
    have hC0 := (B'.Cs_pos s X).le
    have hCle : B'.Cs s X ≤ Kc := (hCs X).trans (le_max_left _ _)
    have hl : l ≤ n := by omega
    have hg : γ.abs ≤ n := by omega
    have hβ : β.abs ≤ n := by omega
    have hx : |Wt.φ X ^ l * PhaseCalc.dXL q.1 c X| ≤
        Cp ^ n * (bracket X ^ l * ‖iteratedFDeriv ℝ l c X‖) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hφ0 _)]
      calc Wt.φ X ^ l * |PhaseCalc.dXL q.1 c X| ≤ (Cp * bracket X) ^ l *
            ‖iteratedFDeriv ℝ l c X‖ :=
            mul_le_mul (pow_le_pow_left₀ hφ0 hφle l) (aug_abs_dXL_le hc q.1 X)
              (abs_nonneg _) (by positivity)
        _ ≤ Cp ^ n * (bracket X ^ l * ‖iteratedFDeriv ℝ l c X‖) := by
            rw [mul_pow, mul_assoc]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCp1 hl) (by positivity)
    have hy : |B'.Dab Wt s γ β ψ X V| ≤ Cp ^ n * Kc ^ n *
        (|K γ β| * Real.exp (-(a γ β * ‖V - B'.Ubar X‖ ^ 2))) := by
      have h1 := hb γ β X V
      simp only [Background.Dab]
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hφ0 _), abs_of_nonneg (pow_nonneg hC0 _)]
      have hE := Real.exp_pos (-(a γ β * ‖V - B'.Ubar X‖ ^ 2))
      have h1' : |pdXV γ β ψ X V| ≤
          |K γ β| * (bracket X)⁻¹ ^ γ.abs * Real.exp (-(a γ β * ‖V - B'.Ubar X‖ ^ 2)) :=
        h1.trans (by gcongr; exact le_abs_self _)
      calc Wt.φ X ^ γ.abs * B'.Cs s X ^ β.abs * |pdXV γ β ψ X V|
          ≤ (Cp * bracket X) ^ γ.abs * Kc ^ β.abs *
              (|K γ β| * (bracket X)⁻¹ ^ γ.abs * Real.exp (-(a γ β * ‖V - B'.Ubar X‖ ^ 2))) := by
            gcongr
        _ = Cp ^ γ.abs * Kc ^ β.abs *
              (|K γ β| * Real.exp (-(a γ β * ‖V - B'.Ubar X‖ ^ 2))) := by
            rw [mul_pow, inv_pow]; field_simp
        _ ≤ Cp ^ n * Kc ^ n * (|K γ β| * Real.exp (-(a γ β * ‖V - B'.Ubar X‖ ^ 2))) := by
            gcongr
    rw [abs_mul]
    calc |Wt.φ X ^ l * PhaseCalc.dXL q.1 c X| * |B'.Dab Wt s γ β ψ X V|
        ≤ (Cp ^ n * (bracket X ^ l * ‖iteratedFDeriv ℝ l c X‖)) * (Cp ^ n * Kc ^ n *
            (|K γ β| * Real.exp (-(a γ β * ‖V - B'.Ubar X‖ ^ 2)))) :=
          mul_le_mul hx hy (abs_nonneg _) (by positivity)
      _ = _ := by rw [hM]; ring
  have hCt : ENNReal.ofReal ((N : ℝ) * M ^ 2) * (N * Q) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) ?_)
    exact (ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (rfM_lt_top (by linarith [ha p.1 p.2]))).ne
  have hV : ∀ X : Vel 3, ∫⁻ V, ENNReal.ofReal (bracket X ^ η *
      B'.Dab Wt s α β (fun X V => c X * ψ X V) X V ^ 2) ≤
      ENNReal.ofReal ((N : ℝ) * M ^ 2) * (N * Q) * S X := by
    intro X
    have hη := bracket_rpow_nonneg X η
    set l : Fin N → ℕ := fun t => ((augLα α)[t.1]).1.length with hl
    set γ : Fin N → MI := fun t => PhaseCalc.cnt ((augLα α)[t.1]).2 with hγ
    set P : Fin N → ℝ := fun t => bracket X ^ (η + 2 * (l t : ℝ)) *
      ‖iteratedFDeriv ℝ (l t) c X‖ ^ 2 with hP
    set G : Fin N → Vel 3 → ℝ := fun t V => K (γ t) β ^ 2 *
      Real.exp (-(2 * a (γ t) β) * ‖V - B'.Ubar X‖ ^ 2) with hG
    have hP0 : ∀ t, 0 ≤ P t := fun t => mul_nonneg (bracket_rpow_nonneg X _) (sq_nonneg _)
    have hG0 : ∀ t V, 0 ≤ G t V := fun t V => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hM0 : 0 ≤ (N : ℝ) * M ^ 2 := by positivity
    have hpt : ∀ V, ENNReal.ofReal (bracket X ^ η *
        B'.Dab Wt s α β (fun X V => c X * ψ X V) X V ^ 2) ≤
        ∑ t, ENNReal.ofReal ((N : ℝ) * M ^ 2 * P t) * ENNReal.ofReal (G t V) := by
      intro V
      simp_rw [← ENNReal.ofReal_mul (mul_nonneg hM0 (hP0 _))]
      rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (mul_nonneg hM0 (hP0 t))
        (hG0 t V)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [aug_Dab_mulX_eq B' Wt s hc hψ α β X V]
      set z : Fin N → ℝ := fun t =>
        (Wt.φ X ^ ((augLα α)[t.1]).1.length * PhaseCalc.dXL ((augLα α)[t.1]).1 c X) *
          B'.Dab Wt s (PhaseCalc.cnt ((augLα α)[t.1]).2) β ψ X V with hz
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := z)
      rw [Finset.card_univ, Fintype.card_fin] at hcs
      have hz2 : ∀ t, z t ^ 2 ≤ M ^ 2 * ((bracket X ^ l t) ^ 2 * ‖iteratedFDeriv ℝ (l t) c X‖ ^ 2) *
          G t V := by
        intro t
        have h := hterm t X V
        have e : Real.exp (-(a (γ t) β * ‖V - B'.Ubar X‖ ^ 2)) ^ 2 =
            Real.exp (-(2 * a (γ t) β) * ‖V - B'.Ubar X‖ ^ 2) := by
          rw [sq, ← Real.exp_add]; ring_nf
        calc z t ^ 2 = |z t| ^ 2 := (sq_abs _).symm
          _ ≤ (M * (bracket X ^ l t * ‖iteratedFDeriv ℝ (l t) c X‖) *
              (|K (γ t) β| * Real.exp (-(a (γ t) β * ‖V - B'.Ubar X‖ ^ 2)))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = _ := by rw [hG]; simp only; rw [← e]; ring_nf; rw [sq_abs]; ring
      calc bracket X ^ η * (∑ t, z t) ^ 2 ≤ bracket X ^ η * ((N : ℝ) * ∑ t, z t ^ 2) :=
            mul_le_mul_of_nonneg_left hcs hη
        _ ≤ bracket X ^ η * ((N : ℝ) * ∑ t, M ^ 2 *
              ((bracket X ^ l t) ^ 2 * ‖iteratedFDeriv ℝ (l t) c X‖ ^ 2) * G t V) := by
            gcongr with t; exact hz2 t
        _ = ∑ t, (N : ℝ) * M ^ 2 * P t * G t V := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hP]; simp only; rw [aug_rpow_split]; ring
    have hGint : ∀ t, ∫⁻ V, ENNReal.ofReal (G t V) =
        ENNReal.ofReal (K (γ t) β ^ 2) * rfM (2 * a (γ t) β) := by
      intro t
      simp only [hG]
      simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rfM,
        lintegral_sub_right_eq_self
          (fun V => ENNReal.ofReal (Real.exp (-(2 * a (γ t) β) * ‖V‖ ^ 2))) (B'.Ubar X)]
    have hmeas : ∀ t, Measurable fun V => ENNReal.ofReal ((N : ℝ) * M ^ 2 * P t) *
        ENNReal.ofReal (G t V) := fun t => by
      refine Measurable.const_mul (ENNReal.measurable_ofReal.comp ?_) _
      simp only [hG]
      exact (Continuous.measurable (by fun_prop))
    have hS : ∀ t, ENNReal.ofReal (P t) ≤ S X := fun t => by
      have htn : l t ∈ Finset.range (n + 1) := by
        have := augLα_spec α _ (List.getElem_mem t.2)
        simp only [Finset.mem_range]; simp only [hl]; omega
      exact Finset.single_le_sum (f := fun k : ℕ => ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
        ‖iteratedFDeriv ℝ k c X‖ ^ 2)) (fun _ _ => zero_le) htn
    have hQt : ∀ t, ENNReal.ofReal (K (γ t) β ^ 2) * rfM (2 * a (γ t) β) ≤ Q := fun t => by
      have hm : (γ t, β) ∈ miPairs n := by
        have := augLα_spec α _ (List.getElem_mem t.2)
        exact PhaseCalc.mem_miPairs.2 (by simp only [hγ]; omega)
      exact Finset.single_le_sum (f := fun p : MI × MI => ENNReal.ofReal (K p.1 p.2 ^ 2) *
        rfM (2 * a p.1 p.2)) (fun _ _ => zero_le) hm
    calc ∫⁻ V, ENNReal.ofReal (bracket X ^ η * B'.Dab Wt s α β (fun X V => c X * ψ X V) X V ^ 2)
        ≤ ∫⁻ V, ∑ t, ENNReal.ofReal ((N : ℝ) * M ^ 2 * P t) * ENNReal.ofReal (G t V) :=
          lintegral_mono hpt
      _ = ∑ t, ENNReal.ofReal ((N : ℝ) * M ^ 2 * P t) *
            (ENNReal.ofReal (K (γ t) β ^ 2) * rfM (2 * a (γ t) β)) := by
          rw [lintegral_finsetSum _ fun t _ => hmeas t]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hGint]
      _ ≤ ∑ _t : Fin N, ENNReal.ofReal ((N : ℝ) * M ^ 2) * (S X * Q) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [ENNReal.ofReal_mul hM0, mul_assoc]
          gcongr
          exacts [hS t, hQt t]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [YNormSq_eq_lintegral, ← lintegral_const_mul' _ _ hCt]
  exact lintegral_mono fun X => hV X

/-- **`‖c ψ‖²_{Yⁿ_η} ≤ C ∫ Σ_{k ≤ n} ⟨X⟩^{η+2k}|Dᵏc|²`** for `ψ` with Gaussian bounds and
`C̄_s ≤ K_C`; `C` depends only on the bounds. -/
theorem aug_Yk_mulX_le (Wt : SpatialWeight) (ν : ℝ) (n : ℕ) (η : ℝ) (K a : MI → MI → ℝ)
    (ha : ∀ α β, 0 < a α β) (KC : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (B' : Background) (s : ℝ), (∀ X, B'.Cs s X ≤ KC) →
      ∀ ψ : PhaseFn, PhaseCalc.Sm ψ → (∀ α β X V, |pdXV α β ψ X V| ≤
        K α β * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a α β * ‖V - B'.Ubar X‖ ^ 2))) →
      ∀ c : Vel 3 → ℝ, ContDiff ℝ ∞ c →
        B'.YkNormSq Wt s ν n η (fun X V => c X * ψ X V) ≤
          C * ∫⁻ X, ∑ k ∈ Finset.range (n + 1),
            ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) * ‖iteratedFDeriv ℝ k c X‖ ^ 2) := by
  have h : ∀ p ∈ miPairs n, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (B' : Background) (s : ℝ),
      (∀ X, B'.Cs s X ≤ KC) → ∀ ψ : PhaseFn, PhaseCalc.Sm ψ → (∀ α β X V, |pdXV α β ψ X V| ≤
        K α β * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a α β * ‖V - B'.Ubar X‖ ^ 2))) →
      ∀ c : Vel 3 → ℝ, ContDiff ℝ ∞ c →
        YNormSq η (B'.Dab Wt s p.1 p.2 (fun X V => c X * ψ X V)) ≤
          C * ∫⁻ X, ∑ k ∈ Finset.range (n + 1),
            ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) * ‖iteratedFDeriv ℝ k c X‖ ^ 2) :=
    fun p hp => aug_YNormSq_Dab_mulX_le Wt n η K a ha KC p.1 p.2 (PhaseCalc.mem_miPairs.1 hp)
  choose! C hC hb using h
  refine ⟨∑ p ∈ miPairs n, ENNReal.ofReal (Background.yCoeff ν n p.1 p.2) * C p,
    ENNReal.sum_lt_top.2 fun p hp => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hC p hp),
    fun B' s hCs ψ hψ hbψ c hc => ?_⟩
  unfold Background.YkNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [mul_assoc]
  gcongr
  exact hb p hp B' s hCs ψ hψ hbψ c hc

end KineticTheory.Landau.Implosion

end
