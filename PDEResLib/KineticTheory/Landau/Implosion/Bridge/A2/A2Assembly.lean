import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Semigroup.A2OrbitFun
import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Semigroup.A2Duhamel
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Inhomogeneous

/-!
# The function `U(s, X)` of the construction of `A₂` (BCGJVY (9.4))

`U = Σₗ αₗ e^{sL_E}φₗ + Σᵢ ∫₀ˢ cᵢ(s') e^{(s−s')L_E}hᵢ ds'` (finitely many radial test fields
`φₗ`, `hᵢ`; orbits extended to `s < 0` by `orbitFn`), as a function of `(s, X)` (`Ufn`):

* `contDiff_Ufn`: jointly `C^∞` (`contDiff_orbitFn`, Duhamel integrals of smooth data
  `contDiff_duhFn`);
* `Ufn_eq_zero_far`: on `[−T, T]`, `U` vanishes off a ball independent of `α`, `c`;
* `repr_Yc`: `U(s) = repr Y(s)` for the curve `Y` of part B's space (`Yc`), hence radial
  (`isRadialMacro_Ufn`);
* `Yc_eq_mild`: for `s ≥ 0`, `Y(s)` is the mild solution of `Y' = L̄_E Y + Σᵢ cᵢhᵢ` with data
  `Σₗ αₗφₗ`; hence `∂ₛU = L_E U + Σᵢ cᵢhᵢ` for `s > 0` (`hasDerivAt_Ufn`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open KineticTheory.Implosion
open KineticTheory.Landau.Implosion (st5ToMacro)
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability

/-- Scalar multiplication on `XC p n` is continuous. -/
local instance (p : XPar) (n : ℕ) : ContinuousSMul ℂ (XC p n) :=
  IsBoundedSMul.continuousSMul

/-! ### Duhamel integrals of functions of `(s, X)` -/

/-- `∫₀ˢ c(s') O(s − s', X) ds'`. -/
def duhFn (c : ℝ → ℝ) (O : ℝ → R3 → St5) (s : ℝ) (X : R3) : St5 :=
  ∫ s' in (0 : ℝ)..s, c s' • O (s - s') X

/-- If `c` is smooth and `fun q : ℝ × R3 ↦ O q.1 q.2` is smooth, then `fun q : ℝ × R3 ↦ duhFn c
O q.1 q.2` is smooth. -/
theorem contDiff_duhFn {c : ℝ → ℝ} {O : ℝ → R3 → St5} (hc : ContDiff ℝ ∞ c)
    (hO : ContDiff ℝ ∞ fun q : ℝ × R3 ↦ O q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × R3 ↦ duhFn c O q.1 q.2 := by
  have e : (fun q : ℝ × R3 ↦ duhFn c O q.1 q.2) =
      fun q ↦ q.1 • ∫ u in (0 : ℝ)..1, c (q.1 * u) • O (q.1 - q.1 * u) q.2 :=
    funext fun q ↦ duhamel_eq_scaled c (fun τ ↦ O τ q.2) q.1
  rw [e]
  have hF : ContDiff ℝ ∞ fun p : (ℝ × R3) × ℝ ↦
      c (p.1.1 * p.2) • O (p.1.1 - p.1.1 * p.2) p.1.2 :=
    (hc.comp (contDiff_fst.fst.mul contDiff_snd)).smul
      (hO.comp ((contDiff_fst.fst.sub (contDiff_fst.fst.mul contDiff_snd)).prodMk
        contDiff_fst.snd))
  have hI := ParametricIntervalIntegral.contDiffOn_infty_intervalIntegral (U := univ)
    isOpen_univ (F := fun p : (ℝ × R3) × ℝ ↦ c (p.1.1 * p.2) • O (p.1.1 - p.1.1 * p.2) p.1.2)
    hF.contDiffOn 0 1
  exact contDiff_fst.smul (contDiffOn_univ.1 hI)

/-- If `∀ τ ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → O τ X = 0`, then for every `s ∈ Icc (-T) T`, for
every `X : R3`, if `R` is strictly less than the norm of `X`, then `duhFn c O s X` vanishes. -/
theorem duhFn_eq_zero_far {c : ℝ → ℝ} {O : ℝ → R3 → St5} {T R : ℝ}
    (hO : ∀ τ ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → O τ X = 0) :
    ∀ s ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → duhFn c O s X = 0 := by
  intro s hs X hX
  unfold duhFn
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : St5)) fun s' hs' ↦ ?_,
    intervalIntegral.integral_zero]
  have hτ : s - s' ∈ Icc (-T) T := by
    rcases le_total 0 s with h0 | h0
    · rw [uIcc_of_le h0] at hs'
      exact ⟨by linarith [hs.1, hs'.2, hs.2], by linarith [hs'.1, hs.2]⟩
    · rw [uIcc_of_ge h0] at hs'
      exact ⟨by linarith [hs.1, hs'.2], by linarith [hs'.1, hs.2, hs.1]⟩
  simp [hO _ hτ X hX]

/-! ### The function `U` -/

/-- `U(s, X) = Σₗ αₗ O_{φₗ}(s, X) + Σᵢ ∫₀ˢ cᵢ(s') O_{hᵢ}(s − s', X) ds'`. -/
def Ufn {L N : ℕ} (O : Fin L → ℝ → R3 → St5) (Oh : Fin N → ℝ → R3 → St5) (α : Fin L → ℂ)
    (c : Fin N → ℝ → ℝ) (s : ℝ) (X : R3) : St5 :=
  ∑ l, α l • O l s X + ∑ i, duhFn (c i) (Oh i) s X

/-- Assume `∀ l, ContDiff ℝ ∞ fun q : ℝ × R3 ↦ O l q.1 q.2`, `∀ i, ContDiff ℝ ∞ fun q : ℝ × R3 ↦
Oh i q.1 q.2`, and `∀ i, ContDiff ℝ ∞ (c i)`. Then `fun q : ℝ × R3 ↦ Ufn O Oh α c q.1 q.2` is
smooth. -/
theorem contDiff_Ufn {L N : ℕ} {O : Fin L → ℝ → R3 → St5} {Oh : Fin N → ℝ → R3 → St5}
    (hO : ∀ l, ContDiff ℝ ∞ fun q : ℝ × R3 ↦ O l q.1 q.2)
    (hOh : ∀ i, ContDiff ℝ ∞ fun q : ℝ × R3 ↦ Oh i q.1 q.2) (α : Fin L → ℂ)
    {c : Fin N → ℝ → ℝ} (hc : ∀ i, ContDiff ℝ ∞ (c i)) :
    ContDiff ℝ ∞ fun q : ℝ × R3 ↦ Ufn O Oh α c q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × R3 ↦ ∑ l, α l • O l q.1 q.2 :=
    ContDiff.sum fun l _ ↦ (hO l).const_smul (α l)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × R3 ↦ ∑ i, duhFn (c i) (Oh i) q.1 q.2 :=
    ContDiff.sum fun i _ ↦ contDiff_duhFn (hc i) (hOh i)
  exact h1.add h2

/-- The coefficient field vanishes outside a common spatial ball uniformly on the compact time
window. -/
theorem Ufn_eq_zero_far {L N : ℕ} {O : Fin L → ℝ → R3 → St5} {Oh : Fin N → ℝ → R3 → St5}
    {T R : ℝ} (hO : ∀ l, ∀ τ ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → O l τ X = 0)
    (hOh : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → Oh i τ X = 0) (α : Fin L → ℂ)
    (c : Fin N → ℝ → ℝ) : ∀ s ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → Ufn O Oh α c s X = 0 := by
  intro s hs X hX
  unfold Ufn
  rw [Finset.sum_eq_zero (fun l _ ↦ by rw [hO l s hs X hX, smul_zero]),
    Finset.sum_eq_zero (fun i _ ↦ duhFn_eq_zero_far (hOh i) s hs X hX), add_zero]

/-! ### The curve in part B's space -/

variable {P : ImplodingProfile} {χ : R3 → ℝ} {w : Phi1Weight P χ} {η ϖ : ℝ} {hϖ : 0 < ϖ}
  {k : ℕ}

variable (w η hϖ k) in
/-- The extended orbit `e^{sL_E}h` (`s ≥ 0`), Borel series (`s < 0`), in `X^{2k}_{ℂ,η}`. -/
def extC (T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))) (ψ : ℝ → ℝ) (ε : ℕ → ℝ)
    (h : radialTest) (s : ℝ) : XC (w.par η ϖ hϖ) (2 * k) :=
  if 0 ≤ s then T s (ofRad h)
  else Toolkit.Calculus.borel ψ ε (fun j ↦ (ofRad ((LERad P ^ j) h) : XC (w.par η ϖ hϖ) (2 * k))) s

/-- Assume `T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure`, `ψ` is smooth, `∀ t,
|t| ≤ 1 / 2 → ψ t = 1`, `∀ t, 1 ≤ |t| → ψ t = 0`, and `EpsOK w η hϖ h ε`. Then `extC w η hϖ k T ψ
ε h` is continuous. -/
theorem continuous_extC {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))}
    (hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ1 : ∀ t, |t| ≤ 1 / 2 → ψ t = 1) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0)
    {h : radialTest} {ε : ℕ → ℝ} (hε : EpsOK w η hϖ h ε) :
    Continuous (extC w η hϖ k T ψ ε h) := by
  obtain ⟨j₀, hj₀⟩ := hε.2 k
  have hext := contDiff_orbit_extension T (x := fun j ↦ ofRad ((LERad P ^ j) h))
    (chain_ofRad P hT h) hψ hψ1 hψ0 hε.1 hj₀
  simp only [pow_zero, one_apply_eq_self] at hext
  exact hext.continuous

/-- Assume `2 ≤ k`, `T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure`, `ψ` is
smooth, `∀ t, 1 ≤ |t| → ψ t = 0`, and `EpsOK w η hϖ h ε`. Then `repr (extC w η hϖ k T ψ ε h s)`
equals `orbitFn w η hϖ k T ψ ε h s`. -/
theorem repr_extC (hk : 2 ≤ k) {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))}
    (hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {h : radialTest} {ε : ℕ → ℝ}
    (hε : EpsOK w η hϖ h ε) (s : ℝ) :
    repr (extC w η hϖ k T ψ ε h s) = orbitFn w η hϖ k T ψ ε h s :=
  (orbitFn_eq_repr_ext hk hT hk hT hψ hψ0 hε s).symm

variable (w η hϖ k) in
/-- **The curve `Y(s)`** with `repr Y(s) = U(s)`. -/
def Yc {L N : ℕ} (T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))) (ψ : ℝ → ℝ)
    (φ : Fin L → radialTest) (εφ : Fin L → ℕ → ℝ) (h : Fin N → radialTest)
    (εh : Fin N → ℕ → ℝ) (α : Fin L → ℂ) (c : Fin N → ℝ → ℝ) (s : ℝ) :
    XC (w.par η ϖ hϖ) (2 * k) :=
  ∑ l, α l • extC w η hϖ k T ψ (εφ l) (φ l) s +
    ∑ i, ∫ s' in (0 : ℝ)..s, c i s' • extC w η hϖ k T ψ (εh i) (h i) (s - s')

/-- The data of the construction: part B's semigroup and the Borel scales. -/
structure UData (T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))) (ψ : ℝ → ℝ) {L N : ℕ}
    (φ : Fin L → radialTest) (εφ : Fin L → ℕ → ℝ) (h : Fin N → radialTest)
    (εh : Fin N → ℕ → ℝ) : Prop where
  /-- `4` is bounded above by `k`. -/
  hk : 4 ≤ k
  /-- `T.generator` equals `(preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure`. -/
  hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure
  /-- `ψ` is smooth. -/
  hψ : ContDiff ℝ ∞ ψ
  /-- For every `t`, if the absolute value of `t` is bounded above by `1 / 2`, then `ψ t` equals
  one. -/
  hψ1 : ∀ t, |t| ≤ 1 / 2 → ψ t = 1
  /-- For every `t`, if `1` is bounded above by the absolute value of `t`, then `ψ t` vanishes. -/
  hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0
  /-- For every `l`, `EpsOK w η hϖ (φ l) (εφ l)`. -/
  hεφ : ∀ l, EpsOK w η hϖ (φ l) (εφ l)
  /-- For every `i`, `EpsOK w η hϖ (h i) (εh i)`. -/
  hεh : ∀ i, EpsOK w η hϖ (h i) (εh i)

variable {T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))} {ψ : ℝ → ℝ} {L N : ℕ}
  {φ : Fin L → radialTest} {εφ : Fin L → ℕ → ℝ} {h : Fin N → radialTest}
  {εh : Fin N → ℕ → ℝ}

/-- If `f` is integrable between `a` and `b` with respect to `volume`, then `repr (∫ s in a..b, f
s) X` is the integral `∫ s in a..b, repr (f s) X`. -/
theorem repr_apply_intervalIntegral {f : ℝ → XC (w.par η ϖ hϖ) (2 * k)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (X : R3) :
    repr (∫ s in a..b, f s) X = ∫ s in a..b, repr (f s) X :=
  (((evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X).restrictScalars ℝ).intervalIntegral_comp_comm
    hf).symm

/-- If `∀ i, Continuous (c i)` and `UData T ψ φ εφ h εh`, then `repr (Yc w η hϖ k T ψ φ εφ h εh α
c s)` equals `Ufn (fun l ↦ orbitFn w η hϖ k T ψ (εφ l) (φ l)) (fun i ↦ orbitFn w η hϖ k T ψ (εh
i) (h i)) α c s`. -/
theorem repr_Yc (D : UData T ψ φ εφ h εh) (α : Fin L → ℂ) {c : Fin N → ℝ → ℝ}
    (hc : ∀ i, Continuous (c i)) (s : ℝ) :
    repr (Yc w η hϖ k T ψ φ εφ h εh α c s) =
      Ufn (fun l ↦ orbitFn w η hϖ k T ψ (εφ l) (φ l))
        (fun i ↦ orbitFn w η hϖ k T ψ (εh i) (h i)) α c s := by
  funext X
  have hk2 : 2 ≤ k := by have := D.hk; omega
  have hlin : ∀ x y : XC (w.par η ϖ hϖ) (2 * k), repr (x + y) X = repr x X + repr y X :=
    fun x y ↦ map_add (evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X) x y
  have hsum : ∀ {ι : Type} (S : Finset ι) (F : ι → XC (w.par η ϖ hϖ) (2 * k)),
      repr (∑ i ∈ S, F i) X = ∑ i ∈ S, repr (F i) X :=
    fun S F ↦ map_sum (evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X) F S
  unfold Yc Ufn
  rw [hlin, hsum, hsum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    change evalC w η hϖ k _ X (α l • _) = _
    rw [map_smul]
    change α l • repr _ X = _
    rw [repr_extC hk2 D.hT D.hψ D.hψ0 (D.hεφ l)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcont : Continuous fun s' ↦ c i s' • extC w η hϖ k T ψ (εh i) (h i) (s - s') :=
      (hc i).smul ((continuous_extC D.hT D.hψ D.hψ1 D.hψ0 (D.hεh i)).comp
        (continuous_const.sub continuous_id))
    rw [repr_apply_intervalIntegral (hcont.intervalIntegrable _ _)]
    unfold duhFn
    refine intervalIntegral.integral_congr fun s' _ ↦ ?_
    have e : repr (w := w) (η := η) (hϖ := hϖ) (k := k)
        (c i s' • extC w η hϖ k T ψ (εh i) (h i) (s - s')) X =
        c i s' • repr (extC w η hϖ k T ψ (εh i) (h i) (s - s')) X :=
      ((evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X).restrictScalars ℝ).map_smul _ _
    simp only
    rw [e, repr_extC hk2 D.hT D.hψ D.hψ0 (D.hεh i)]

/-- **`U` is radial.** -/
theorem isRadialMacro_Ufn (D : UData T ψ φ εφ h εh) (α : Fin L → ℂ) {c : Fin N → ℝ → ℝ}
    (hc : ∀ i, Continuous (c i)) (s : ℝ) :
    IsRadialMacro (st5ToMacro (Ufn (fun l ↦ orbitFn w η hϖ k T ψ (εφ l) (φ l))
      (fun i ↦ orbitFn w η hϖ k T ψ (εh i) (h i)) α c s)) := by
  rw [← repr_Yc D α hc s]
  exact isRadialMacro_repr (by have := D.hk; omega) _

/-- The forcing `Σᵢ cᵢ(s) hᵢ` in part B's space. -/
def forceC (h : Fin N → radialTest) (c : Fin N → ℝ → ℝ) (s : ℝ) :
    XC (w.par η ϖ hϖ) (2 * k) :=
  ∑ i, c i s • (ofRad (h i) : XC (w.par η ϖ hϖ) (2 * k))

/-- **For `s ≥ 0`, `Y` is the mild solution.** -/
theorem Yc_eq_mild (_D : UData T ψ φ εφ h εh) (α : Fin L → ℂ) {c : Fin N → ℝ → ℝ}
    (hc : ∀ i, Continuous (c i)) {s : ℝ} (hs : 0 ≤ s) :
    Yc w η hϖ k T ψ φ εφ h εh α c s =
      T.mild (ofRad (∑ l, α l • φ l)) (forceC (w := w) (η := η) (hϖ := hϖ) (k := k) h c) s := by
  unfold Yc C0Semigroup.mild forceC
  congr 1
  · rw [show (ofRad (∑ l, α l • φ l) : XC (w.par η ϖ hϖ) (2 * k)) =
        ∑ l, α l • (ofRad (φ l) : XC (w.par η ϖ hϖ) (2 * k)) by
      change ofRadL _ _ _ = _
      simp only [map_sum, map_smul]
      rfl]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul]
    simp only [extC, ite_eq_left hs]
  · have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
        (fun s' ↦ T (s - s') (c i s' • (ofRad (h i) : XC (w.par η ϖ hϖ) (2 * k)))) volume 0 s := by
      intro i _
      refine ContinuousOn.intervalIntegrable_of_Icc hs ?_
      refine T.continuousOn_uncurry.comp
        (f := fun r ↦ (s - r, c i r • (ofRad (h i) : XC (w.par η ϖ hϖ) (2 * k))))
        ((continuous_const.sub continuous_id).prodMk
          ((hc i).smul continuous_const)).continuousOn fun r hr ↦ ⟨?_, mem_univ _⟩
      change (0 : ℝ) ≤ s - r
      linarith [hr.2]
    simp_rw [map_sum]
    rw [intervalIntegral.integral_finsetSum hint]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine intervalIntegral.integral_congr fun s' hs' ↦ ?_
    rw [uIcc_of_le hs] at hs'
    simp only [extC, ite_eq_left (show 0 ≤ s - s' by linarith [hs'.2])]
    exact (ContinuousLinearMap.map_smul_of_tower _ _ _).symm

/-- **The equation `∂ₛU = L_E U + Σᵢ cᵢhᵢ`** for `s > 0`. -/
theorem hasDerivAt_Ufn (D : UData T ψ φ εφ h εh) (α : Fin L → ℂ) {c : Fin N → ℝ → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) {s : ℝ} (hs : 0 < s) (X : R3) :
    HasDerivAt (fun τ ↦ Ufn (fun l ↦ orbitFn w η hϖ k T ψ (εφ l) (φ l))
        (fun i ↦ orbitFn w η hϖ k T ψ (εh i) (h i)) α c τ X)
      (LE P (Ufn (fun l ↦ orbitFn w η hϖ k T ψ (εφ l) (φ l))
        (fun i ↦ orbitFn w η hϖ k T ψ (εh i) (h i)) α c s) X +
        ∑ i, c i s • ((h i : radialTest) : R3 → St5) X) s := by
  have hcc : ∀ i, Continuous (c i) := fun i ↦ (hc i).continuous
  have hk2 : 2 ≤ k := by have := D.hk; omega
  set f := forceC (w := w) (η := η) (hϖ := hϖ) (k := k) h c
  have hf : ContDiff ℝ 1 f :=
    ContDiff.sum fun i _ ↦ ((hc i).of_le (by exact_mod_cast le_top)).smul contDiff_const
  set x0 : T.generator.domain := ⟨ofRad (∑ l, α l • φ l), ofRad_mem_domain P D.hT _⟩
  obtain ⟨hdom, hder⟩ := T.mild_classical x0 hf hs.le
  have hder' := (hder.hasDerivAt (Ici_mem_nhds hs))
  set L := (evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X).restrictScalars ℝ
  have hL := L.hasFDerivAt.comp_hasDerivAt s hder'
  have hev : (fun τ ↦ Ufn (fun l ↦ orbitFn w η hϖ k T ψ (εφ l) (φ l))
      (fun i ↦ orbitFn w η hϖ k T ψ (εh i) (h i)) α c τ X) =ᶠ[𝓝 s]
      (L ∘ T.mild (x0 : XC (w.par η ϖ hϖ) (2 * k)) f) := by
    filter_upwards [Ioi_mem_nhds hs] with τ hτ
    rw [← repr_Yc D α hcc τ, Yc_eq_mild D α hcc (le_of_lt hτ)]
    rfl
  refine (hL.congr_of_eventuallyEq hev).congr_deriv ?_
  have hU : repr (T.mild (x0 : XC (w.par η ϖ hϖ) (2 * k)) f s) =
      Ufn (fun l ↦ orbitFn w η hϖ k T ψ (εφ l) (φ l))
        (fun i ↦ orbitFn w η hϖ k T ψ (εh i) (h i)) α c s := by
    rw [← repr_Yc D α hcc s, Yc_eq_mild D α hcc hs.le]
  change evalC w η hϖ k _ X (T.generator ⟨_, hdom⟩ + f s) = _
  rw [map_add]
  congr 1
  · change repr (T.generator ⟨_, hdom⟩) X = _
    rw [repr_generator D.hk D.hT, hU]
  · simp only [f, forceC, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e := ((evalC w η hϖ k (Fin.elim0 : Fin 0 → Fin 3) X).restrictScalars ℝ).map_smul
      (c i s) (ofRad (h i) : XC (w.par η ϖ hϖ) (2 * k))
    change evalC w η hϖ k _ X (c i s • ofRad (h i)) = _
    refine e.trans ?_
    change c i s • repr (ofRad (h i)) X = _
    rw [repr_ofRad hk2]

end KineticTheory.Landau.Implosion.A2
