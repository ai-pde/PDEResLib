import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.TimeDependent
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.Theorem42

/-!
# Weighted jets of `L_{E,s}` and `L_E`; (4.5c) for every `ϖ`

Pointwise tools for extending part B's estimates from test fields to fields with finite weighted
norms (used by the bridge to the kinetic framework, `KineticTheory/Equations/Landau/Implosion/Bridge`).

* `jet N g X = Σ_{i ≤ N} ⟨X⟩ⁱ ‖Dⁱg(X)‖`, the weighted `N`-jet; `jet_bil_le` (Leibniz rule against
  a symbol `a` of order `A`: `jet N (B(a, V)) ≤ C A jet N V`), `jet_pd_le`
  (`⟨X⟩ jet N (∂ⱼV) ≤ jet (N+1) V`).
* **Symbol bounds of the coefficients of `L_{E,s}`** at all orders, uniformly in `R₀ ≥ 1`,
  `s ≥ 0`: `exists_symb_Acoef` (`A_j` of order `1`), `exists_symb_Zcoef` (`Z` of order `0`; part B's
  `Zcoef_iteratedFDeriv_le` is the case `n ≥ 1`).
* `jet_LEs_le`, `jet_LE_le`: `jet N (L_{E,s}V) ≲ jet (N+1) V`, `jet N (L_E V) ≲ jet (N+1) V`.
* `coercivity_critical_varpi`: (4.5c) (corrected, part B `coercivity_critical`) for every `ϖ > 0`
  (part B states it for `ϖ = 1`; the proof is the same).
-/

open Real Set MeasureTheory Filter Topology
open PDEResLib (bracket bracket_pos bracket_rpow_mul_inv bracket_rpow_sub_nat
  continuous_bracket_rpow norm_le_bracket one_le_bracket)
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open HyperbolicEquations (pd)
open Symb

/-! ### Weighted jets -/

section Jet

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The weighted `N`-jet `Σ_{i ≤ N} ⟨X⟩ⁱ ‖Dⁱg(X)‖`. -/
def jet (N : ℕ) (g : R3 → F) (X : R3) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖

/-- `bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖` is nonnegative. -/
theorem jet_term_nonneg (g : R3 → F) (X : R3) (i : ℕ) :
    0 ≤ bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖ :=
  mul_nonneg (pow_nonneg (bracket_pos X).le _) (norm_nonneg _)

/-- `jet N g X` is nonnegative. -/
theorem jet_nonneg (N : ℕ) (g : R3 → F) (X : R3) : 0 ≤ jet N g X :=
  Finset.sum_nonneg fun i _ => jet_term_nonneg g X i

/-- If `i ≤ N`, then `bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖` is bounded above by `jet N g X`.
-/
theorem le_jet {N i : ℕ} (hi : i ≤ N) (g : R3 → F) (X : R3) :
    bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖ ≤ jet N g X :=
  Finset.single_le_sum (f := fun i => bracket X ^ i * ‖iteratedFDeriv ℝ i g X‖)
    (fun i _ => jet_term_nonneg g X i) (Finset.mem_range.2 (by omega))

/-- If `N ≤ M`, then `jet N g X` is bounded above by `jet M g X`. -/
theorem jet_mono {N M : ℕ} (h : N ≤ M) (g : R3 → F) (X : R3) : jet N g X ≤ jet M g X :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun i _ _ => jet_term_nonneg g X i

/-- `jet N f X` equals `jet N g X`. -/
theorem jet_congr {f g : R3 → F} {X : R3} (h : f =ᶠ[𝓝 X] g) (N : ℕ) : jet N f X = jet N g X :=
  Finset.sum_congr rfl fun i _ => by rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]

/-- If `f` is smooth and `g` is smooth, then `jet N (fun Y => f Y + g Y) X` is bounded above by
`jet N f X + jet N g X`. -/
theorem jet_add_le {f g : R3 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (N : ℕ) (X : R3) :
    jet N (fun Y => f Y + g Y) X ≤ jet N f X + jet N g X := by
  unfold jet
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_fun_add_le hf hg i X)
    (pow_nonneg (bracket_pos X).le _)

/-- `jet N (fun Y => -f Y) X` equals `jet N f X`. -/
theorem jet_neg (f : R3 → F) (N : ℕ) (X : R3) : jet N (fun Y => -f Y) X = jet N f X := by
  unfold jet
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun Y => -f Y) = -f from rfl, iteratedFDeriv_neg_apply, norm_neg]

/-- `jet N (fun _ : R3 => (0 : F)) X` vanishes. -/
theorem jet_zero_fun (N : ℕ) (X : R3) : jet N (fun _ : R3 => (0 : F)) X = 0 := by
  unfold jet
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [iteratedFDeriv_fun_zero]
  simp

/-- If `∀ k, ContDiff ℝ ∞ (f k)`, then `jet N (fun Y => ∑ k ∈ s, f k Y) X` is bounded above by `∑
k ∈ s, jet N (f k) X`. -/
theorem jet_sum_le {ι : Type*} (s : Finset ι) {f : ι → R3 → F}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (N : ℕ) (X : R3) :
    jet N (fun Y => ∑ k ∈ s, f k Y) X ≤ ∑ k ∈ s, jet N (f k) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, jet_zero_fun, le_refl]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (jet_add_le (hf a) (ContDiff.sum fun k _ => hf k) N X).trans (add_le_add le_rfl ih)

/-- The Leibniz constant `Σ_{n ≤ N} Σ_{i ≤ n} C(n,i) Kᵢ`. -/
def leibC (K : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K i

/-- If `∀ i, 0 ≤ K i`, then `leibC K N` is nonnegative. -/
theorem leibC_nonneg {K : ℕ → ℝ} (hK : ∀ i, 0 ≤ K i) (N : ℕ) : 0 ≤ leibC K N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hK i)

/-- **Leibniz rule for jets**: against a symbol `a` (`‖Dⁱa‖ ≤ Kᵢ A ⟨X⟩^{−i}`),
`jet N (B(a, V)) ≤ ‖B‖ C_N A jet N V`. -/
theorem jet_bil_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) {a : R3 → E} {V : R3 → F}
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) {K : ℕ → ℝ} (hK : ∀ i, 0 ≤ K i) {A : ℝ}
    (hA : 0 ≤ A) {X : R3} (hs : SymbAt a K A X) (N : ℕ) :
    jet N (fun Y => B (a Y) (V Y)) X ≤ ‖B‖ * leibC K N * A * jet N V X := by
  have hJ := jet_nonneg N V X
  have hn : ∀ n ∈ Finset.range (N + 1),
      bracket X ^ n * ‖iteratedFDeriv ℝ n (fun Y => B (a Y) (V Y)) X‖ ≤
        ‖B‖ * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K i) * A * jet N V X := by
    intro n hn
    have hnN : n ≤ N := by simp at hn; omega
    have h1 := B.norm_iteratedFDeriv_le_of_bilinear ha hV X (n := n) (infty_ge n)
    have hjn : 0 ≤ bracket X ^ n := pow_nonneg (bracket_pos X).le _
    calc bracket X ^ n * ‖iteratedFDeriv ℝ n (fun Y => B (a Y) (V Y)) X‖
        ≤ bracket X ^ n * (‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i a X‖ * ‖iteratedFDeriv ℝ (n - i) V X‖) :=
          mul_le_mul_of_nonneg_left h1 hjn
      _ ≤ ∑ i ∈ Finset.range (n + 1), ‖B‖ * ((n.choose i : ℝ) * K i) * A * jet N V X := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          have hin : i ≤ n := by simp at hi; omega
          have hai := hs i
          have hV' := le_jet (N := N) (i := n - i) (by omega) V X
          have e : bracket X ^ n * (bracket X)⁻¹ ^ i = bracket X ^ (n - i) := by
            rw [pow_sub₀ _ (bracket_pos X).ne' hin, inv_pow]
          have hc : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
          calc bracket X ^ n * (‖B‖ * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i a X‖ *
                ‖iteratedFDeriv ℝ (n - i) V X‖))
              ≤ bracket X ^ n * (‖B‖ * ((n.choose i : ℝ) * (K i * A * (bracket X)⁻¹ ^ i) *
                ‖iteratedFDeriv ℝ (n - i) V X‖)) := by gcongr
            _ = ‖B‖ * ((n.choose i : ℝ) * K i) * A *
                (bracket X ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) V X‖) := by
                rw [← e]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hV'
                (mul_nonneg (mul_nonneg (norm_nonneg B) (mul_nonneg hc (hK i))) hA)
      _ = _ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  calc jet N (fun Y => B (a Y) (V Y)) X
      ≤ ∑ n ∈ Finset.range (N + 1),
          ‖B‖ * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K i) * A * jet N V X :=
        Finset.sum_le_sum hn
    _ = _ := by
        unfold leibC
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]

end Jet

/-- `⟨X⟩ jet N (∂ⱼV) ≤ jet (N+1) V`. -/
theorem jet_pd_le {V : R3 → St5} (hV : ContDiff ℝ ∞ V) (j : Fin 3) (N : ℕ) (X : R3) :
    bracket X * jet N (pd j V) X ≤ jet (N + 1) V X := by
  unfold jet
  rw [Finset.mul_sum, Finset.sum_range_succ' _ (N + 1)]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => ?_) (jet_term_nonneg V X 0)
  rw [← mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_pd_le hV j i X)
    (pow_nonneg (bracket_pos X).le _)

/-! ### Symbol bounds of the coefficients -/

variable (P : ImplodingProfile)

/-- `bracket X ^ (-P.r + 1)` is bounded above by `1`. -/
theorem bracket_rpow_one_sub_r_le (X : R3) : bracket X ^ (-P.r + 1) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by linarith [P.one_lt_r])

/-- A continuous linear map `L : ℝ³ → E` is a symbol of order `1`. -/
theorem symbAt_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : R3 →L[ℝ] E)
    (X : R3) : SymbAt (⇑L) (fun _ => ‖L‖) (bracket X) X := by
  intro i
  have hρ := rho_nonneg X i
  rcases i with _ | _ | i
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    exact (L.le_opNorm X).trans (mul_le_mul_of_nonneg_left (norm_le_bracket X) (norm_nonneg _))
  · rw [norm_iteratedFDeriv_one, L.fderiv, pow_one, mul_assoc,
      mul_inv_cancel₀ (bracket_pos X).ne', mul_one]
  · rw [iteratedFDeriv_clm_eq_zero L (by omega) X]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (bracket_pos X).le) hρ

/-- **The principal coefficients `A_j` of `L_{E,s}` are symbols of order `1`** (all orders of
derivatives, uniformly in `R₀ ≥ 1`, `s ≥ 0`). -/
theorem exists_symb_Acoef {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ (X : R3) (j : Fin 3),
      SymbAt (Acoef (P.modBg χ R0) s j) K (bracket X) X := by
  choose KU hKU using P.vel_decay
  obtain ⟨KC, hKC0, hKC⟩ := exists_modSound_symb P hχ
  obtain ⟨c, KS, hc, hCS⟩ := modSound_comparable P hχ
  set S : ℝ := ∑ j : Fin 3, ‖Sm j‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨fun i => (|P.cx| + |KU i|) + (KC i + 2 * |KS|) * S, fun i => by
    have := hKC0 i; positivity, fun R0 s hR0 hs X j i => ?_⟩
  have hR0' : (0 : ℝ) < R0 := by linarith
  have hUb : ContDiff ℝ ∞ (velField P.U) := P.contDiff_vel
  have hCs : ContDiff ℝ ∞ (modSound P χ R0 s) := contDiff_modSound P hχ R0 s
  have hU : ContDiff ℝ ∞ (fun Y : R3 => velField P.U Y j) :=
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.comp hUb
  set L : R3 →L[ℝ] ℝ := P.cx • (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)
  have ha : ContDiff ℝ ∞ (aFun (P.modBg χ R0) j) := by
    have e2 : aFun (P.modBg χ R0) j = fun Y => L Y + velField P.U Y j := by
      funext Y; simp [aFun, ImplodingProfile.modBg, L]
    rw [e2]; exact L.contDiff.add hU
  have e : Acoef (P.modBg χ R0) s j = fun Y => aFun (P.modBg χ R0) j Y • (1 : St5 →L[ℂ] St5) +
      modSound P χ R0 s Y • Sm j := funext fun Y => Acoef_eq _ s j Y
  have hρ := rho_nonneg X i
  have hj := bracket_pos X
  have hj1 := one_le_bracket X
  have hL : ‖L‖ ≤ |P.cx| := by
    refine (norm_smul_le P.cx (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simpa using PiLp.norm_apply_le v j
  have ha' : ‖iteratedFDeriv ℝ i (aFun (P.modBg χ R0) j) X‖ ≤
      (|P.cx| + |KU i|) * bracket X * (bracket X)⁻¹ ^ i := by
    have e2 : aFun (P.modBg χ R0) j = fun Y => L Y + velField P.U Y j := by
      funext Y; simp [aFun, ImplodingProfile.modBg, L]
    rw [e2]
    refine (norm_iteratedFDeriv_fun_add_le L.contDiff hU i X).trans ?_
    have h1 := (symbAt_clm L X) i
    have h2 : ‖iteratedFDeriv ℝ i (fun Y => velField P.U Y j) X‖ ≤
        |KU i| * bracket X * (bracket X)⁻¹ ^ i := by
      refine (norm_iteratedFDeriv_coord_le hUb j i X).trans ((hKU i X).trans ?_)
      rw [bracket_rpow_sub_nat, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hρ
      refine mul_le_mul (le_abs_self _) ((bracket_rpow_one_sub_r_le P X).trans hj1)
        (Real.rpow_pos_of_pos hj _).le (abs_nonneg _)
    calc _ ≤ ‖L‖ * bracket X * (bracket X)⁻¹ ^ i + |KU i| * bracket X * (bracket X)⁻¹ ^ i :=
        add_le_add h1 h2
      _ ≤ |P.cx| * bracket X * (bracket X)⁻¹ ^ i + |KU i| * bracket X * (bracket X)⁻¹ ^ i :=
          by gcongr
      _ = _ := by ring
  have hc' : ‖iteratedFDeriv ℝ i (modSound P χ R0 s) X‖ ≤
      (KC i + 2 * |KS|) * bracket X * (bracket X)⁻¹ ^ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs,
        abs_of_pos (P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0' s X)]
      have h1 := (hCS R0 s hR0 hs X).2
      have hR := one_le_Rs P hR0 hs
      have hb : Rs R0 P.cx s ^ (-P.r + 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith [P.one_lt_r])
      have hb0 : 0 ≤ Rs R0 P.cx s ^ (-P.r + 1) := (Real.rpow_pos_of_pos (by linarith) _).le
      have hJ := bracket_rpow_one_sub_r_le P X
      have hJ0 : 0 ≤ bracket X ^ (-P.r + 1) := (Real.rpow_pos_of_pos hj _).le
      have hKS : KS * (bracket X ^ (-P.r + 1) + Rs R0 P.cx s ^ (-P.r + 1)) ≤ 2 * |KS| := by
        calc KS * (bracket X ^ (-P.r + 1) + Rs R0 P.cx s ^ (-P.r + 1))
            ≤ |KS| * (bracket X ^ (-P.r + 1) + Rs R0 P.cx s ^ (-P.r + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |KS| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ = _ := by ring
      have := hKC0 0
      calc modSound P χ R0 s X ≤ 2 * |KS| := h1.trans hKS
        _ ≤ (KC 0 + 2 * |KS|) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hj1 (by positivity)
    · refine (hKC R0 s hR0 hs X i hi).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hρ
      have := bracket_rpow_one_sub_r_le P X
      have := hKC0 i
      nlinarith [abs_nonneg KS, (Real.rpow_pos_of_pos hj (-P.r + 1)).le]
  rw [e]
  refine (norm_iteratedFDeriv_fun_add_le (ha.smul contDiff_const) (hCs.smul contDiff_const) i
    X).trans ?_
  have h1 := norm_iteratedFDeriv_smul_const_le ha (1 : St5 →L[ℂ] St5) i X
  have h2 := norm_iteratedFDeriv_smul_const_le hCs (Sm j) i X
  have hone : ‖(1 : St5 →L[ℂ] St5)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hS : ‖Sm j‖ ≤ S := Finset.single_le_sum (f := fun j => ‖Sm j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hp : 0 ≤ bracket X * (bracket X)⁻¹ ^ i := mul_nonneg hj.le hρ
  calc _ ≤ ‖iteratedFDeriv ℝ i (aFun (P.modBg χ R0) j) X‖ * ‖(1 : St5 →L[ℂ] St5)‖ +
        ‖iteratedFDeriv ℝ i (modSound P χ R0 s) X‖ * ‖Sm j‖ := add_le_add h1 h2
    _ ≤ (|P.cx| + |KU i|) * bracket X * (bracket X)⁻¹ ^ i * 1 +
        (KC i + 2 * |KS|) * bracket X * (bracket X)⁻¹ ^ i * S := by
        have := hKC0 i
        exact add_le_add (mul_le_mul ha' hone (norm_nonneg _) (by positivity))
          (mul_le_mul hc' hS (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- **The zero-order coefficient `Z` of `L_{E,s}` is a symbol of order `0`** at all orders of
derivatives (part B's `Zcoef_iteratedFDeriv_le` gives `n ≥ 1`, with decay; the order `n = 0` adds
the constant `3c̄_v` on the diagonal), uniformly in `R₀ ≥ 1`, `s ≥ 0`. -/
theorem exists_symb_Zcoef {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      SymbAt (Zcoef (P.modBg χ R0) s) K 1 X := by
  choose KU hKU using P.vel_decay
  choose KS hKS using P.sound_decay
  obtain ⟨KC, hKC0, hKC⟩ := exists_modSound_symb P hχ
  choose KE hKE using fun k => EC_iteratedFDeriv_le P hχ k
  choose KEU hKEU using fun k => EU_iteratedFDeriv_le P hχ k
  obtain ⟨Kr, hKr0, hKr⟩ := exists_symb_ratio P hχ
  set Kd : ℕ → ℝ := fun n => |KS (n + 1)|
  set Ks : ℕ → ℝ := fun n => (1 + ‖divL‖) * |KU (n + 1)| + |KE n| + KC (n + 1) +
    leib Kr Kd n + |KEU n|
  have hKs0 : ∀ n, 0 ≤ Ks n := fun n => by
    have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
    have := hKC0 (n + 1)
    have : 0 ≤ (1 + ‖divL‖) * |KU (n + 1)| := by positivity
    simp only [Ks]; positivity
  refine ⟨fun n => 150 * Ks n + 75 * |P.cv|, fun n => by have := hKs0 n; positivity,
    fun R0 s hR0 hs X n => ?_⟩
  have hR0' : (0 : ℝ) < R0 := by linarith
  have h := coeffSmooth_modBg P hχ hR0' s
  set bg := P.modBg χ R0
  set A := bracket X ^ (-P.r)
  have hA : 0 ≤ A := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have hρ : ∀ n, 0 ≤ (bracket X)⁻¹ ^ n := rho_nonneg X
  have hj1 : ∀ e : ℝ, ∀ n : ℕ, bracket X ^ (e - ((n + 1 : ℕ) : ℝ)) =
      bracket X ^ (e - 1) * (bracket X)⁻¹ ^ n := fun e n => by
    rw [← bracket_rpow_sub_nat]; congr 1; push_cast; ring
  have hUb : ContDiff ℝ ∞ bg.Ub := h.Ub
  have hdUb : ContDiff ℝ ∞ (fun Y => fderiv ℝ bg.Ub Y) := hUb.fderiv_right (m := ∞) le_rfl
  -- the sources
  have sgU : ∀ a b : Fin 3, SGood Ks A X (fun Y => fderiv ℝ bg.Ub Y (e3 b) a) 1 := by
    intro a b
    have hc : ContDiff ℝ ∞ (fun Y => fderiv ℝ bg.Ub Y (e3 b)) := hdUb.clm_apply contDiff_const
    refine sGood_of_le ((EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp hc) hA
      (Ks := fun n => |KU (n + 1)|) (fun n => ?_) fun n => ?_
    · refine (norm_iteratedFDeriv_coord_le hc a n X).trans ?_
      refine (norm_iteratedFDeriv_fderiv_apply_le hUb (e3 b) n X).trans ?_
      rw [norm_e3, one_mul]
      refine (hKU (n + 1) X).trans ?_
      rw [show -P.r + 1 - ((n + 1 : ℕ) : ℝ) = -P.r - n by push_cast; ring, bracket_rpow_sub_nat]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
    · simp only [Ks]
      have := hKC0 (n + 1)
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      have : |KU (n + 1)| ≤ (1 + ‖divL‖) * |KU (n + 1)| :=
        le_mul_of_one_le_left (abs_nonneg _) (by linarith [norm_nonneg divL])
      linarith [abs_nonneg (KE n), abs_nonneg (KEU n)]
  have sdiv : SGood Ks A X (div3 bg.Ub) 1 := by
    rw [div3_eq]
    refine sGood_of_le (divL.contDiff.comp hdUb) hA (Ks := fun n => ‖divL‖ * |KU (n + 1)|)
      (fun n => ?_) fun n => ?_
    · refine (norm_iteratedFDeriv_comp_clm_le hdUb divL n X).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      have hb : ‖iteratedFDeriv ℝ (n + 1) bg.Ub X‖ ≤ |KU (n + 1)| * A * (bracket X)⁻¹ ^ n := by
        refine (hKU (n + 1) X).trans ?_
        rw [show -P.r + 1 - ((n + 1 : ℕ) : ℝ) = -P.r - n by push_cast; ring, bracket_rpow_sub_nat]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
      calc _ ≤ ‖divL‖ * (|KU (n + 1)| * A * (bracket X)⁻¹ ^ n) :=
            mul_le_mul_of_nonneg_left hb divL.opNorm_nonneg
        _ = _ := by ring
    · simp only [Ks]
      have := hKC0 (n + 1)
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1))]
  have sEC : SGood Ks A X (bg.EC s) 1 := by
    refine sGood_of_le h.EC hA (Ks := fun n => |KE n|) (fun n => ?_) fun n => ?_
    · refine (hKE n R0 s hR0 hs X).trans ?_
      rw [bracket_rpow_sub_nat, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
    · simp only [Ks]
      have := hKC0 (n + 1)
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1)),
        norm_nonneg divL]
  have sdCs : ∀ a : Fin 3, SGood Ks A X (fun Y => fderiv ℝ (bg.Cs s) Y (e3 a)) 1 := by
    intro a
    refine sGood_of_le ((h.Cs.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const) hA
      (Ks := fun n => KC (n + 1)) (fun n => ?_) fun n => ?_
    · refine (norm_iteratedFDeriv_fderiv_apply_le h.Cs (e3 a) n X).trans ?_
      rw [norm_e3, one_mul]
      refine (hKC R0 s hR0 hs X (n + 1) (by omega)).trans (le_of_eq ?_)
      have e : bracket X ^ (-P.r + 1) * (bracket X)⁻¹ = bracket X ^ (-P.r) := by
        rw [bracket_rpow_mul_inv]; congr 1; ring
      simp only [A, ← e, pow_succ]; ring
    · simp only [Ks]
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1)),
        norm_nonneg divL]
  have srd : ∀ a : Fin 3, SGood Ks A X
      (fun Y => bg.C Y / bg.Cs s Y * fderiv ℝ bg.C Y (e3 a)) 1 := by
    intro a
    have hdC : ContDiff ℝ ∞ (fun Y => fderiv ℝ bg.C Y (e3 a)) :=
      (h.C.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hrat : ContDiff ℝ ∞ fun Y => bg.C Y / bg.Cs s Y :=
      h.C.div h.Cs fun Y => (h.Cs_pos Y).ne'
    have s1 : SymbAt (fun Y => fderiv ℝ bg.C Y (e3 a)) Kd A X := fun n => by
      refine (norm_iteratedFDeriv_fderiv_apply_le h.C (e3 a) n X).trans ?_
      rw [norm_e3, one_mul]
      refine (hKS (n + 1) X).trans ?_
      rw [show -P.r + 1 - ((n + 1 : ℕ) : ℝ) = -P.r - n by push_cast; ring, bracket_rpow_sub_nat]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
    have hm := SymbAt.mul hrat hdC (hKr R0 s hR0 hs X) s1
    rw [one_mul] at hm
    refine sGood_of_le (hrat.mul hdC) hA (Ks := leib Kr Kd) hm fun n => ?_
    simp only [Ks]
    have := hKC0 (n + 1)
    nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1)),
      norm_nonneg divL]
  have sEU : ∀ a : Fin 3, SGood Ks A X (fun Y => bg.EU s Y a) 1 := by
    intro a
    refine sGood_of_le ((EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp h.EU) hA
      (Ks := fun n => |KEU n|) (fun n => ?_) fun n => ?_
    · refine (norm_iteratedFDeriv_coord_le h.EU a n X).trans ((hKEU n R0 s hR0 hs X).trans ?_)
      rw [bracket_rpow_sub_nat, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
    · simp only [Ks]
      have := hKC0 (n + 1)
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1)),
        norm_nonneg divL]
  have hent := fun a b => sGood_zMat (X := X) (gU := fun Y i j => fderiv ℝ bg.Ub Y (e3 j) i)
    (dCs := fun Y i => fderiv ℝ (bg.Cs s) Y (e3 i)) (dC := fun Y i => fderiv ℝ bg.C Y (e3 i))
    (ratio := fun Y => bg.C Y / bg.Cs s Y) (EU := fun Y i => bg.EU s Y i) hKs0 hA
    (fun a b => sgU a b) sdiv sEC sdCs srd sEU a b
  have hA1 : A ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by linarith [P.one_lt_r])
  have hZ : Zcoef bg s = fun Y => matOf (zEnt bg s Y) := rfl
  rw [hZ]
  refine (norm_iteratedFDeriv_matOf_sum_le (contDiff_zEnt h) n X).trans ?_
  have hterm : ∀ a b, ‖iteratedFDeriv ℝ n (fun Y => zEnt bg s Y a b) X‖ ≤
      (6 * Ks n + 3 * |P.cv|) * (bracket X)⁻¹ ^ n := by
    intro a b
    have e : (fun Y => zEnt bg s Y a b) = fun Y => zMat (fun i j => fderiv ℝ bg.Ub Y (e3 j) i)
        (div3 bg.Ub Y) (bg.EC s Y) (fun i => fderiv ℝ (bg.Cs s) Y (e3 i))
        (fun i => fderiv ℝ bg.C Y (e3 i)) (bg.C Y / bg.Cs s Y) (fun i => bg.EU s Y i) 0 a b +
          (if a = b then 3 * bg.cv else 0) := funext fun Y => zMat_cv _ _ _ _ _ _ _ _ a b
    rw [e, fun_iteratedFDeriv_add_apply ((hent a b).1.contDiffAt.of_le (infty_ge n))
      contDiff_const.contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have h1 := (hent a b).2 n
    have h2 : ‖iteratedFDeriv ℝ n (fun _ : R3 => if a = b then 3 * bg.cv else 0) X‖ ≤
        3 * |P.cv| * (bracket X)⁻¹ ^ n := by
      rcases n with _ | n
      · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
        have hcv : bg.cv = P.cv := rfl
        split_ifs
        · rw [hcv, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        · simp
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
        simp only [Pi.zero_apply, norm_zero]
        exact mul_nonneg (by positivity) (rho_nonneg X _)
    have hρ := rho_nonneg X n
    have := hKs0 n
    calc _ ≤ 6 * Ks n * A * (bracket X)⁻¹ ^ n + 3 * |P.cv| * (bracket X)⁻¹ ^ n := add_le_add h1 h2
      _ ≤ 6 * Ks n * 1 * (bracket X)⁻¹ ^ n + 3 * |P.cv| * (bracket X)⁻¹ ^ n := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, (6 * Ks n + 3 * |P.cv|) * (bracket X)⁻¹ ^ n :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = (150 * Ks n + 75 * |P.cv|) * 1 * (bracket X)⁻¹ ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ### Jets of `L_{E,s}` and `L_E` -/

/-- If `a` is smooth and `V` is smooth, then the map `fun Y => B (a Y) (V Y)` is smooth. -/
theorem contDiff_bil {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] G →L[ℝ] H) {a : R3 → E} {V : R3 → G} (ha : ContDiff ℝ ∞ a)
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (fun Y => B (a Y) (V Y)) :=
  B.isBoundedBilinearMap.contDiff.comp (ha.prodMk hV)

/-- **`jet N (L_{E,s}V) ≲ jet (N+1) V`**, uniformly in `R₀ ≥ 1`, `s ≥ 0`. -/
theorem jet_LEs_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ V : R3 → St5, ContDiff ℝ ∞ V →
      ∀ X : R3, jet N (LEs P χ R0 s V) X ≤ C * jet (N + 1) V X := by
  obtain ⟨KA, hKA0, hKA⟩ := exists_symb_Acoef P hχ
  obtain ⟨KZ, hKZ0, hKZ⟩ := exists_symb_Zcoef P hχ
  set B := ContinuousLinearMap.restrictScalarsL ℂ St5 St5 ℝ ℝ
  have hcA := leibC_nonneg hKA0 N
  have hcZ := leibC_nonneg hKZ0 N
  have hB := norm_nonneg B
  refine ⟨3 * (‖B‖ * leibC KA N) + ‖B‖ * leibC KZ N, by positivity,
    fun R0 s hR0 hs V hV X => ?_⟩
  have hR0' : (0 : ℝ) < R0 := by linarith
  have hsm := modBg_smooth P hχ hR0' s
  have hA : ∀ k, ContDiff ℝ ∞ (Acoef (P.modBg χ R0) s k) := fun k => hsm.contDiff_Acoef k
  have hZ : ContDiff ℝ ∞ (Zcoef (P.modBg χ R0) s) := hsm.contDiff_Zcoef
  have hpd : ∀ k, ContDiff ℝ ∞ (pd k V) := fun k => contDiff_pd hV k
  have e : LEs P χ R0 s V = fun Y => -(∑ k, B (Acoef (P.modBg χ R0) s k Y) (pd k V Y)) +
      B (Zcoef (P.modBg χ R0) s Y) (V Y) := by
    funext Y; simp [LEs, opE, B]
  have hS : ContDiff ℝ ∞ fun Y => ∑ k, B (Acoef (P.modBg χ R0) s k Y) (pd k V Y) :=
    ContDiff.sum fun k _ => contDiff_bil B (hA k) (hpd k)
  rw [e]
  refine (jet_add_le hS.neg (contDiff_bil B hZ hV) N X).trans ?_
  rw [jet_neg]
  have h1 := jet_sum_le Finset.univ
    (f := fun k Y => B (Acoef (P.modBg χ R0) s k Y) (pd k V Y))
    (fun k => contDiff_bil B (hA k) (hpd k)) N X
  have h2 : ∀ k, jet N (fun Y => B (Acoef (P.modBg χ R0) s k Y) (pd k V Y)) X ≤
      ‖B‖ * leibC KA N * jet (N + 1) V X := by
    intro k
    refine (jet_bil_le B (hA k) (hpd k) hKA0 (bracket_pos X).le (hKA R0 s hR0 hs X k) N).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (jet_pd_le hV k N X) (mul_nonneg hB hcA)
  have h3 : jet N (fun Y => B (Zcoef (P.modBg χ R0) s Y) (V Y)) X ≤
      ‖B‖ * leibC KZ N * jet (N + 1) V X := by
    refine (jet_bil_le B hZ hV hKZ0 zero_le_one (hKZ R0 s hR0 hs X) N).trans ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (jet_mono (Nat.le_succ N) V X) (mul_nonneg hB hcZ)
  have h4 : ∑ k : Fin 3, jet N (fun Y => B (Acoef (P.modBg χ R0) s k Y) (pd k V Y)) X ≤
      3 * (‖B‖ * leibC KA N * jet (N + 1) V X) := by
    refine (Finset.sum_le_sum fun k _ => h2 k).trans (le_of_eq ?_)
    simp
  calc _ ≤ ∑ k : Fin 3, jet N (fun Y => B (Acoef (P.modBg χ R0) s k Y) (pd k V Y)) X +
        jet N (fun Y => B (Zcoef (P.modBg χ R0) s Y) (V Y)) X := add_le_add h1 le_rfl
    _ ≤ 3 * (‖B‖ * leibC KA N * jet (N + 1) V X) + ‖B‖ * leibC KZ N * jet (N + 1) V X :=
        add_le_add h4 h3
    _ = _ := by ring

/-- **`jet N (L_E V) ≲ jet (N+1) V`**: near any `X`, `L_E V = L_{E,s} V` for `R_s > |X|`
(`LEs_sub_LE_eventually_zero`), and `jet_LEs_le` is uniform in `s`. -/
theorem jet_LE_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : R3 → St5, ContDiff ℝ ∞ V → ∀ X : R3,
      jet N (LE P V) X ≤ C * jet (N + 1) V X := by
  obtain ⟨C, hC0, hC⟩ := jet_LEs_le P hχ N
  refine ⟨C, hC0, fun V hV X => ?_⟩
  have hcx := cx_pos P
  set s := ‖X‖ / P.cx
  have hs : 0 ≤ s := by positivity
  have hRs : ‖X‖ < Rs 1 P.cx s := by
    unfold Rs
    have he : P.cx * s = ‖X‖ := by simp only [s]; field_simp
    rw [he, one_mul]
    linarith [Real.add_one_le_exp ‖X‖]
  have hev := LEs_sub_LE_eventually_zero P hχ one_pos s V hRs
  have hev' : LE P V =ᶠ[𝓝 X] LEs P χ 1 s V := by
    filter_upwards [hev] with Y hY
    have := sub_eq_zero.1 hY
    exact this.symm
  rw [jet_congr hev' N]
  exact hC 1 s le_rfl hs V hV X

/-! ### (4.5c) for every `ϖ > 0` -/

/-- **Theorem 4.2, (4.5c)** (critical exponent, corrected right side) **for every `ϖ > 0`**: the
proof of part B's `coercivity_critical` (stated there for `ϖ = 1`) with the weighted `L²` part
multiplied by `ϖ`. -/
theorem coercivity_critical_varpi {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k → ∀ ϖ : ℝ, 0 < ϖ → ∃ Cb : ℝ, 0 < Cb ∧
      ∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
        RCLike.re (xInner w.field (etaBar P) ϖ (2 * k) (LEs P χ R0 s W) W) ≤
          Cb * ∫ X, (bracket X ^ (etaBar P - P.r) +
            Rs R0 P.cx s ^ (-P.r + 1) * bracket X ^ (etaBar P - 1)) * ‖W X‖ ^ 2 := by
  obtain ⟨k0, hk0, htop⟩ := coercivity_top P hχ w hr
  obtain ⟨C', hC'⟩ := coercivity_l2 P hχ hr
  refine ⟨k0, hk0, fun k hk ϖ hϖ => ?_⟩
  obtain ⟨C, hC⟩ := htop (etaBar P) ⟨neg_six_le_etaBar P, le_rfl⟩ k hk
  refine ⟨|C| + ϖ * (3 / 2 * |C'|) + 1, by positivity,
    fun R0 s hR01 hR0 hs W hW => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hR0' : (0 : ℝ) < R0 := by linarith
  set η := etaBar P
  set ρ := Rs R0 P.cx s ^ (-P.r + 1)
  have hρ : 0 ≤ ρ := (Real.rpow_pos_of_pos (Rs_pos hR0' _ _) _).le
  have hc := hW.1.continuous
  have hT := hC R0 s hR01 hR0 hs W hW
  rw [lamEta_etaBar, mul_zero, neg_zero, zero_mul, zero_add] at hT
  have hL := hC' η ⟨neg_six_le_etaBar P, le_rfl⟩ R0 s hR0 hs W ⟨hW.1, hW.2.1⟩
  have hm : 3 * P.cv + P.cx / 2 * (η + 3) = 0 := by
    have := lamEta_etaBar P; simp only [lamEta] at this; linarith
  rw [hm] at hL
  set F : R3 → ℝ := fun X => (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) * ‖W X‖ ^ 2
  have hF0 : ∀ X, 0 ≤ F X := fun X => mul_nonneg (add_nonneg
    (Real.rpow_pos_of_pos (bracket_pos X) _).le
    (mul_nonneg hρ (Real.rpow_pos_of_pos (bracket_pos X) _).le)) (sq_nonneg _)
  have hFi : Integrable F := integrable_of_test (((continuous_bracket_rpow _).add
    (continuous_const.mul (continuous_bracket_rpow _))).mul (hc.norm.pow 2)) hW.2.1
      fun X h0 => by simp [F, h0]
  have hI0 : 0 ≤ ∫ X, F X := integral_nonneg hF0
  have h1 : ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 ≤ ∫ X, F X := by
    refine integral_mono (integrable_of_test ((continuous_bracket_rpow _).mul (hc.norm.pow 2))
      hW.2.1 fun X h0 => by simp [h0]) hFi fun X => ?_
    have := mul_nonneg (mul_nonneg hρ (Real.rpow_pos_of_pos (bracket_pos X) (η - 1)).le)
      (sq_nonneg ‖W X‖)
    simp only [F]; nlinarith
  have h2 : ∫ X, (0 + C' * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))) * bracket X ^ η *
      wNormSq (W X) ≤ ∫ X, 3 / 2 * |C'| * F X := by
    refine integral_mono (integrable_of_test (((continuous_const.add (continuous_const.mul
      ((continuous_bracket_rpow _).add (continuous_const.mul (continuous_bracket_rpow _))))).mul
      (continuous_bracket_rpow _)).mul (LinearStability.continuous_wNormSq' hc)) hW.2.1
      fun X h0 => by simp [h0, wNormSq]) (hFi.const_mul _) fun X => ?_
    have hj := bracket_pos X
    have e1 : bracket X ^ (-P.r) * bracket X ^ η = bracket X ^ (η - P.r) := by
      rw [← Real.rpow_add hj]; ring_nf
    have e2 : bracket X ^ (-1 : ℝ) * bracket X ^ η = bracket X ^ (η - 1) := by
      rw [← Real.rpow_add hj]; ring_nf
    have hG : 0 ≤ bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1) := add_nonneg
      (Real.rpow_pos_of_pos hj _).le (mul_nonneg hρ (Real.rpow_pos_of_pos hj _).le)
    have hl : (0 + C' * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))) * bracket X ^ η =
        C' * (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) := by
      rw [← e1, ← e2]; ring
    rw [hl]
    have hw := wNormSq_le (W X)
    have hw0 := wNormSq_nonneg (W X)
    calc C' * (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) * wNormSq (W X)
        ≤ |C'| * (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) * wNormSq (W X) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hG) hw0
      _ ≤ |C'| * (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) * (3 / 2 * ‖W X‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg _) hG)
      _ = 3 / 2 * |C'| * F X := by simp only [F]; ring
  rw [integral_const_mul] at h2
  rw [re_xInner_two_mul _ _ _ hk1]
  have h3 : C * ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 ≤ |C| * ∫ X, F X :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (integral_bracket_sub_nonneg _ W)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
  have h4 := mul_le_mul_of_nonneg_left (hL.trans h2) hϖ.le
  nlinarith [abs_nonneg C']

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
