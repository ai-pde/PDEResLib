import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Semigroup.A2Ode
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Semigroup.A2Speed
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.Fields
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Semigroup.A2Orbit

/-!
# Orbits of radial test fields as smooth functions of `(s, X)`

For a radial test field `h` and part B's semigroup `T = e^{sL_E}` on `X^{2k}_{ℂ,η}`, the
**orbit function** `orbitFn T ψ ε h : ℝ → R3 → ℂ⁵` is `repr (T s h)` for `s ≥ 0` (`A2Eval.repr`)
and the pointwise Borel series `Σⱼ ψ(s/εⱼ) sʲ/j! (L_Eʲh)(X)` for `s < 0`. With scales `εⱼ` adapted
to all levels at once (`EpsOK`, `exists_epsOK`):

* `orbitFn_eq_repr_ext`: at every level `X^{2n}_{ℂ,η}` (same `η`, `ϖ`), `orbitFn` is the
  representation of the extended orbit of `A2Orbit.contDiff_orbit_extension` (compatibility of
  the orbits, `repr_orbit_eq`, and of the Borel series, `repr_borel`, across levels);
* `contDiff_orbitFn`: `orbitFn` is jointly `C^∞` (all levels, `contDiff_repr_curve`);
* `hasDerivWithinAt_orbitFn`: `∂ₛ orbitFn = L_E orbitFn` for `s ≥ 0` (`repr_generator`);
* `isRadialMacro_orbitFn`: the real parts are radial (all representations are,
  `isRadialMacro_repr`);
* `orbitFn_eq_zero_far`: on `[−T, T]` the orbit function vanishes off a fixed ball (outward finite
  speed `LE_eq_zero_far` for `s ≥ 0`, locality of `L_E` for `s < 0`).
-/

open Set Filter Topology
open scoped ContDiff Nat

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open KineticTheory.Implosion
open KineticTheory.Landau.Implosion (st5ToMacro reSt5 isRadialMacro_st5ToMacro)
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability
open Toolkit.Calculus

local instance (p : XPar) (n : ℕ) : ContinuousSMul ℂ (XC p n) :=
  IsBoundedSMul.continuousSMul

/-! ### Summability of the Borel series -/

section Borel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ψ : ℝ → ℝ}

/-- Assume `ψ` is smooth, `∀ t, 1 ≤ |t| → ψ t = 0`, `∀ j, 0 < ε j ∧ ε j ≤ 1`, and `∀ j, j₀ ≤ j → ε
j * ‖v j‖ ≤ 1`. Then the map `fun j => borelTerm ψ (ε j) j t • v j` is summable. -/
theorem summable_borel (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {ε : ℕ → ℝ}
    (hε : ∀ j, 0 < ε j ∧ ε j ≤ 1) {v : ℕ → E} {j₀ : ℕ} (hv : ∀ j, j₀ ≤ j → ε j * ‖v j‖ ≤ 1)
    (t : ℝ) : Summable fun j => borelTerm ψ (ε j) j t • v j := by
  obtain ⟨M, hM⟩ := exists_iteratedDeriv_le hψ hψ0
  have hM0 : 0 ≤ M 0 := (norm_nonneg _).trans (hM 0 0)
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_pow_div_factorial 1).mul_left (M 0)) ?_
  filter_upwards [eventually_ge_atTop (j₀ + 1)] with j hj
  have h1 := abs_iteratedDeriv_borelTerm_le hψ hψ0 hM (hε j).1 (j := j) (k := 0)
    (Nat.zero_le _) t
  simp only [iteratedDeriv_zero, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero] at h1
  have hε1 : ε j ^ j * ‖v j‖ ≤ 1 := by
    have e : ε j ^ j = ε j ^ (j - 1) * ε j := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [e, mul_assoc]
    exact mul_le_one₀ (pow_le_one₀ (hε j).1.le (hε j).2)
      (mul_nonneg (hε j).1.le (norm_nonneg _)) (hv j (by omega))
  rw [norm_smul, Real.norm_eq_abs, one_pow]
  calc |borelTerm ψ (ε j) j t| * ‖v j‖ ≤ M 0 * (ε j ^ j / (j ! : ℝ)) * ‖v j‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = M 0 / (j ! : ℝ) * (ε j ^ j * ‖v j‖) := by ring
    _ ≤ M 0 / (j ! : ℝ) * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
    _ = M 0 * (1 / (j ! : ℝ)) := by ring

end Borel

/-! ### Locality of `L_E` -/

/-- `LE P W X` vanishes. -/
theorem LE_eq_zero_of_eventuallyEq (P : ImplodingProfile) {W : R3 → St5} {X : R3}
    (h : W =ᶠ[𝓝 X] 0) : LE P W X = 0 := by
  rw [LE_eq_aR, h.fderiv_eq, h.eq_of_nhds]
  simp

/-- If `∀ X : R3, ρ < ‖X‖ → W X = 0` and `ρ < ‖X‖`, then `LE P W X` vanishes. -/
theorem LE_eq_zero_off (P : ImplodingProfile) {W : R3 → St5} {ρ : ℝ}
    (h : ∀ X : R3, ρ < ‖X‖ → W X = 0) (X : R3) (hX : ρ < ‖X‖) : LE P W X = 0 := by
  refine LE_eq_zero_of_eventuallyEq P ?_
  have ho : IsOpen {Y : R3 | ρ < ‖Y‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [ho.mem_nhds hX] with Y hY using h Y hY

/-- If `∀ X : R3, ρ < ‖X‖ → (W : R3 → St5) X = 0`, then for every `X : R3`, if `ρ` is strictly
less than the norm of `X`, then `((LERad P ^ j) W : R3 → St5) X` vanishes. -/
theorem LERad_pow_eq_zero_far (P : ImplodingProfile) {W : radialTest} {ρ : ℝ}
    (h : ∀ X : R3, ρ < ‖X‖ → (W : R3 → St5) X = 0) (j : ℕ) :
    ∀ X : R3, ρ < ‖X‖ → ((LERad P ^ j) W : R3 → St5) X = 0 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    intro X hX
    rw [pow_succ', Module.End.mul_apply]
    exact LE_eq_zero_off P ih X hX

/-! ### Compatibility across levels -/

variable {P : ImplodingProfile} {χ : R3 → ℝ} {w : Phi1Weight P χ} {η ϖ : ℝ} {hϖ : 0 < ϖ}
  {k : ℕ}

/-- **The orbits of a test field at two levels have the same representation.** -/
theorem repr_orbit_eq (hk : 2 ≤ k) {ϖ' : ℝ} {hϖ' : 0 < ϖ'} {k' : ℕ} (hkk : 2 * k ≤ 2 * k')
    {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))}
    (hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure)
    {T' : C0Semigroup ℂ (XC (w.par η ϖ' hϖ') (2 * k'))}
    (hT' : T'.generator = (preOpX (w.par η ϖ' hϖ') (2 * k') (LERad P)).closure) {s : ℝ}
    (hs : 0 ≤ s) (h : radialTest) : repr (T s (ofRad h)) = repr (T' s (ofRad h)) := by
  have e := incl_orbit P (inclK w η hϖ hϖ' hkk) (inclK_ofRad hkk) hT hT' hs (ofRad h)
  rw [inclK_ofRad] at e
  rw [← e, repr_inclK hk]

/-- If `f` is summable, then `repr (∑' j, f j) X` expands as the sum `∑' j, repr (f j) X`. -/
theorem repr_apply_tsum {f : ℕ → XC (w.par η ϖ hϖ) (2 * k)} (hf : Summable f)
    (X : R3) : repr (∑' j, f j) X = ∑' j, repr (f j) X :=
  ((evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X).restrictScalars ℝ).map_tsum hf

/-- **The Borel series is evaluated termwise.** -/
theorem repr_borel (hk : 2 ≤ k) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j ∧ ε j ≤ 1) {h : radialTest}
    {j₀ : ℕ} (hv : ∀ j, j₀ ≤ j →
      ε j * ‖(ofRad ((LERad P ^ j) h) : XC (w.par η ϖ hϖ) (2 * k))‖ ≤ 1) (t : ℝ) (X : R3) :
    repr (borel ψ ε (fun j => (ofRad ((LERad P ^ j) h) : XC (w.par η ϖ hϖ) (2 * k))) t) X =
      ∑' j, borelTerm ψ (ε j) j t • ((LERad P ^ j) h : R3 → St5) X := by
  rw [Toolkit.Calculus.borel, repr_apply_tsum (summable_borel hψ hψ0 hε hv t)]
  refine tsum_congr fun j => ?_
  have e : repr (w := w) (η := η) (hϖ := hϖ) (k := k)
      (borelTerm ψ (ε j) j t • (ofRad ((LERad P ^ j) h) : XC (w.par η ϖ hϖ) (2 * k))) X =
      borelTerm ψ (ε j) j t • repr (w := w) (η := η) (hϖ := hϖ) (k := k)
        (ofRad ((LERad P ^ j) h)) X :=
    ((evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X).restrictScalars ℝ).map_smul _ _
  rw [e, repr_ofRad hk]

/-! ### The orbit function -/

variable (w η hϖ k) in
/-- **The orbit function** of a radial test field: `repr (T s h)` for `s ≥ 0`, the pointwise Borel
series of the jets `L_Eʲh` for `s < 0`. -/
def orbitFn (T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))) (ψ : ℝ → ℝ) (ε : ℕ → ℝ)
    (h : radialTest) (s : ℝ) : R3 → St5 :=
  if 0 ≤ s then repr (T s (ofRad h))
  else fun X => ∑' j, borelTerm ψ (ε j) j s • ((LERad P ^ j) h : R3 → St5) X

variable (w η hϖ) in
/-- Borel scales adapted to all levels `X^{2n}_{ℂ,η}` (fixed `ϖ`). -/
def EpsOK (h : radialTest) (ε : ℕ → ℝ) : Prop :=
  (∀ j, 0 < ε j ∧ ε j ≤ 1) ∧ ∀ n : ℕ, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j →
    ε j * ‖(ofRad ((LERad P ^ j) h) : XC (w.par η ϖ hϖ) (2 * n))‖ ≤ 1

variable (w η hϖ) in
/-- There exists `ε` such that `EpsOK w η hϖ h ε`. -/
theorem exists_epsOK (h : radialTest) : ∃ ε, EpsOK w η hϖ h ε := by
  set S : ℕ → ℝ := fun j => ∑ n ∈ Finset.range (j + 1),
    ‖(ofRad ((LERad P ^ j) h) : XC (w.par η ϖ hϖ) (2 * n))‖
  have hS : ∀ j, 0 ≤ S j := fun j => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨fun j => 1 / (1 + S j), fun j => ⟨by have := hS j; positivity, ?_⟩, fun n => ⟨n,
    fun j hj => ?_⟩⟩
  · rw [div_le_one (by linarith [hS j])]; linarith [hS j]
  · have h1 : ‖(ofRad ((LERad P ^ j) h) : XC (w.par η ϖ hϖ) (2 * n))‖ ≤ S j :=
      Finset.single_le_sum (f := fun n => ‖(ofRad ((LERad P ^ j) h) :
        XC (w.par η ϖ hϖ) (2 * n))‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (by omega))
    dsimp only
    rw [one_div, inv_mul_le_iff₀ (by linarith [hS j])]
    linarith

/-- **`orbitFn` is the representation of the extended orbit at every level.** -/
theorem orbitFn_eq_repr_ext (hk : 2 ≤ k) {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))}
    (hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure) {n : ℕ} (hn : 2 ≤ n)
    {Tn : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * n))}
    (hTn : Tn.generator = (preOpX (w.par η ϖ hϖ) (2 * n) (LERad P)).closure) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {h : radialTest} {ε : ℕ → ℝ}
    (hε : EpsOK w η hϖ h ε) (s : ℝ) :
    orbitFn w η hϖ k T ψ ε h s = repr (if 0 ≤ s then Tn s (ofRad h) else
      borel ψ ε (fun j => (ofRad ((LERad P ^ j) h) : XC (w.par η ϖ hϖ) (2 * n))) s) := by
  unfold orbitFn
  split_ifs with hs
  · rcases le_total k n with hkn | hnk
    · exact repr_orbit_eq hk (by omega) hT hTn hs h
    · exact (repr_orbit_eq hn (by omega) hTn hT hs h).symm
  · funext X
    obtain ⟨j₀, hj₀⟩ := hε.2 n
    exact (repr_borel hn hψ hψ0 hε.1 hj₀ s X).symm

/-- **The orbit function is jointly `C^∞`.** -/
theorem contDiff_orbitFn (hk : 2 ≤ k) {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))}
    (hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure) {n₀ : ℕ}
    (hgen : ∀ n, n₀ ≤ n → ∃ Tn : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * n)),
      Tn.generator = (preOpX (w.par η ϖ hϖ) (2 * n) (LERad P)).closure)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ1 : ∀ t, |t| ≤ 1 / 2 → ψ t = 1)
    (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {h : radialTest} {ε : ℕ → ℝ} (hε : EpsOK w η hϖ h ε) :
    ContDiff ℝ ∞ fun q : ℝ × R3 => orbitFn w η hϖ k T ψ ε h q.1 q.2 := by
  refine contDiff_infty.2 fun m => ?_
  set n := max (max n₀ 2) (m + 3)
  obtain ⟨Tn, hTn⟩ := hgen n (le_trans (le_max_left _ _) (le_max_left _ _))
  have hn : 2 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨j₀, hj₀⟩ := hε.2 n
  have hext := contDiff_orbit_extension Tn (x := fun j => ofRad ((LERad P ^ j) h))
    (chain_ofRad P hTn h) hψ hψ1 hψ0 hε.1 hj₀
  simp only [pow_zero, Module.End.one_apply] at hext
  have hc := contDiff_repr_curve (w := w) (η := η) (hϖ := hϖ) (k := n) (m := m)
    (by omega) (hext.of_le (by exact_mod_cast le_top))
  have e : (fun q : ℝ × R3 => orbitFn w η hϖ k T ψ ε h q.1 q.2) = fun q => repr
      (if 0 ≤ q.1 then Tn q.1 (ofRad h) else borel ψ ε (fun j =>
        (ofRad ((LERad P ^ j) h) : XC (w.par η ϖ hϖ) (2 * n))) q.1) q.2 :=
    funext fun q => by rw [orbitFn_eq_repr_ext hk hT hn hTn hψ hψ0 hε]
  rw [e]
  exact hc

/-- **The orbit function solves `∂ₛu = L_E u`** on `[0, ∞)`. -/
theorem hasDerivWithinAt_orbitFn (hk : 4 ≤ k) {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))}
    (hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure) (ψ : ℝ → ℝ)
    (ε : ℕ → ℝ) (h : radialTest) {s : ℝ} (hs : 0 ≤ s) (X : R3) :
    HasDerivWithinAt (fun τ => orbitFn w η hϖ k T ψ ε h τ X)
      (LE P (orbitFn w η hϖ k T ψ ε h s) X) (Ici 0) s := by
  set x : T.generator.domain := ⟨ofRad h, ofRad_mem_domain P hT h⟩
  have hd := T.hasDerivWithinAt_apply x hs
  set L := (evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X).restrictScalars ℝ
  have hL := L.hasFDerivAt.comp_hasDerivWithinAt s hd
  have hval : L (T s (T.generator x)) = LE P (repr (T s (ofRad h))) X := by
    rw [← T.generator_apply_apply x hs]
    exact repr_generator hk hT _ X
  rw [hval] at hL
  have e : ∀ τ ∈ Ici (0 : ℝ), orbitFn w η hϖ k T ψ ε h τ X = (L ∘ fun τ => T τ x) τ :=
    fun τ hτ => by simp only [orbitFn, if_pos (show (0 : ℝ) ≤ τ from hτ)]; rfl
  have e2 : orbitFn w η hϖ k T ψ ε h s = repr (T s (ofRad h)) := by
    simp only [orbitFn, if_pos hs]
  rw [e2]
  exact hL.congr e (e s hs)

/-! ### Radial symmetry -/

/-- **Representations are radial.** -/
theorem isRadialMacro_repr (hk : 2 ≤ k) (x : XC (w.par η ϖ hϖ) (2 * k)) :
    IsRadialMacro (st5ToMacro (repr x)) := by
  refine isClosed_property (p := fun x => IsRadialMacro (st5ToMacro (repr x)))
    (denseRange_ofRad (w.par η ϖ hϖ) (2 * k)) ?_ (fun W => ?_) x
  · simp only [IsRadialMacro, setOf_forall]
    refine isClosed_iInter fun R => isClosed_iInter fun X => isClosed_eq ?_ ?_
    · exact reSt5.continuous.comp (evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) (R X)).continuous
    · have hc := reSt5.continuous.comp (evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X).continuous
      exact (R.continuous.comp (continuous_fst.comp hc)).prodMk
        ((continuous_fst.comp (continuous_snd.comp hc)).prodMk
          (continuous_snd.comp (continuous_snd.comp hc)))
  · rw [repr_ofRad hk]
    exact isRadialMacro_st5ToMacro W.2.2.2

/-! ### Compact support on bounded time intervals -/

/-- If `2 ≤ k`, then `orbitFn w η hϖ k T ψ ε h 0` equals `h`. -/
theorem orbitFn_zero (hk : 2 ≤ k) (T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))) (ψ : ℝ → ℝ)
    (ε : ℕ → ℝ) (h : radialTest) : orbitFn w η hϖ k T ψ ε h 0 = h := by
  simp only [orbitFn, le_refl, if_true, C0Semigroup.map_zero_apply]
  exact repr_ofRad hk h

/-- **Uniform compact support** of the orbit function on `[−T₀, T₀]`. -/
theorem orbitFn_eq_zero_far (hk : 4 ≤ k) {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))}
    (hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure) {n₀ : ℕ}
    (hgen : ∀ n, n₀ ≤ n → ∃ Tn : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * n)),
      Tn.generator = (preOpX (w.par η ϖ hϖ) (2 * n) (LERad P)).closure)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ1 : ∀ t, |t| ≤ 1 / 2 → ψ t = 1)
    (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {h : radialTest} {ε : ℕ → ℝ} (hε : EpsOK w η hϖ h ε)
    (T₀ : ℝ) : ∃ R : ℝ, ∀ s ∈ Icc (-T₀) T₀, ∀ X : R3, R < ‖X‖ →
      orbitFn w η hϖ k T ψ ε h s X = 0 := by
  obtain ⟨ρ, -, hρ⟩ := h.2.2.1.exists_pos_le_norm
  have hρ' : ∀ X : R3, ρ < ‖X‖ → (h : R3 → St5) X = 0 := fun X hX => hρ X hX.le
  have hu := (contDiff_orbitFn (by omega) hT hgen hψ hψ1 hψ0 hε).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
  obtain ⟨R₁, hR₁⟩ := A2.LE_eq_zero_far hu
    (fun s hs X => hasDerivWithinAt_orbitFn hk hT ψ ε h hs X)
    (fun x hx => by rw [orbitFn_zero (by omega)]; exact hρ' x hx) T₀
  refine ⟨max R₁ ρ, fun s hs X hX => ?_⟩
  rcases le_or_gt 0 s with h0 | h0
  · exact hR₁ s ⟨h0, hs.2⟩ X ((le_max_left _ _).trans_lt hX)
  · simp only [orbitFn, if_neg (not_le.2 h0)]
    have hz : ∀ j, borelTerm ψ (ε j) j s • ((LERad P ^ j) h : R3 → St5) X = 0 := fun j => by
      rw [LERad_pow_eq_zero_far P hρ' j X ((le_max_right _ _).trans_lt hX), smul_zero]
    simp [hz]

end KineticTheory.Landau.Implosion.A2
