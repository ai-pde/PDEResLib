import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Semigroup.GenEigen
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.FiniteSpeedLE

/-!
# Semigroup of `L_E`: consistency across `X^n_η`, (4.33) and Proposition 4.9

Part of `LinearStability/Semigroup.lean`. Consistency of `e^{sL_E}` across the spaces
(`incl_generator`, `intertwine_of_generator`), (4.33) `unstable_smooth`, and Proposition 4.9
`far_field_decay` (far-field data).
-/

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

local instance (p : XPar) (n : ℕ) : ContinuousSMul ℂ (XC p n) :=
  IsBoundedSMul.continuousSMul

/-! ### Consistency across the spaces `X^n_η` -/

section Consistency

/-- Product rule for `s ↦ B s (u s)` (as in `C0Semigroup.eq_of_generator_eq`). -/
theorem hasDerivWithinAt_clm_apply' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {B : ℝ → X →L[ℂ] X} {u : ℝ → X} {s₀ C : ℝ}
    {I : Set ℝ} {b u' : X} (hB : HasDerivWithinAt (fun s => B s (u s₀)) b I s₀)
    (hu : HasDerivWithinAt u u' I s₀) (hbd : ∀ᶠ s in 𝓝[I] s₀, ‖B s‖ ≤ C)
    (hc : Tendsto (fun s => B s u') (𝓝[I] s₀) (𝓝 (B s₀ u'))) :
    HasDerivWithinAt (fun s => B s (u s)) (b + B s₀ u') I s₀ := by
  rw [hasDerivWithinAt_iff_isLittleO] at hB hu ⊢
  have h2 : (fun s => B s (u s - u s₀ - (s - s₀) • u')) =o[𝓝[I] s₀] fun s => s - s₀ :=
    (Asymptotics.IsBigO.of_bound C
      (hbd.mono fun s hs => (B s).le_of_opNorm_le hs _)).trans_isLittleO hu
  have hz : (fun s => B s u' - B s₀ u') =o[𝓝[I] s₀] (fun _ => (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using hc.sub_const (B s₀ u')
  have h3 : (fun s => (s - s₀) • (B s u' - B s₀ u')) =o[𝓝[I] s₀] fun s => s - s₀ := by
    simpa using (Asymptotics.isBigO_refl (fun s => s - s₀) _).smul_isLittleO hz
  refine ((hB.add h2).add h3).congr_left fun s => ?_
  simp only [_root_.map_sub, ContinuousLinearMap.map_smul_of_tower]
  module

/-- **Intertwining**: if `ι A_F ⊆ A_H ι`, then `ι T_F(t) = T_H(t) ι`. -/
theorem intertwine_of_generator {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (TX : C0Semigroup ℂ H) (TY : C0Semigroup ℂ F) (ι : F →L[ℂ] H)
    (hgen : ∀ y : TY.generator.domain, ∃ h : ι y ∈ TX.generator.domain,
      TX.generator ⟨ι y, h⟩ = ι (TY.generator y)) {t : ℝ} (ht : 0 ≤ t) (y : F) :
    TX t (ι y) = ι (TY t y) := by
  obtain ⟨MS, ωS, -, hωS, hS⟩ := TX.exists_isBound
  have key : ∀ x ∈ TY.generator.domain, TX t (ι x) = ι (TY t x) := by
    intro x hx
    have hcont : ContinuousOn (fun s => TX (t - s) (ι (TY s x))) (Icc 0 t) := by
      refine TX.continuousOn_uncurry.comp (f := fun s => (t - s, ι (TY s x))) ?_ ?_
      · exact (continuousOn_const.sub continuousOn_id).prodMk
          (ι.continuous.comp_continuousOn ((TY.continuousOn_apply x).mono Icc_subset_Ici_self))
      · intro s hs
        exact ⟨show 0 ≤ t - s by linarith [hs.2], mem_univ _⟩
    have hderiv : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt (fun s => TX (t - s) (ι (TY s x))) 0 (Ici s) s := by
      intro s hs
      have hts : 0 < t - s := sub_pos.2 hs.2
      have hyT : TY s x ∈ TY.generator.domain := TY.apply_mem_domain hx hs.1
      obtain ⟨hιd, hιe⟩ := hgen ⟨TY s x, hyT⟩
      have hB : HasDerivWithinAt (fun r => TX (t - r) (ι (TY s x)))
          (-(TX (t - s) (TX.generator ⟨ι (TY s x), hιd⟩))) (Ici s) s :=
        ((TX.hasDerivAt_apply ⟨ι (TY s x), hιd⟩ hts).comp_const_sub t s).hasDerivWithinAt
      have hu0 : HasDerivWithinAt (fun r => TY r x) (TY s (TY.generator ⟨x, hx⟩)) (Ici s) s :=
        (TY.hasDerivWithinAt_apply ⟨x, hx⟩ hs.1).mono (Ici_subset_Ici.2 hs.1)
      have hu := ((ι.restrictScalars ℝ).hasFDerivAt (x := TY s x)).comp_hasDerivWithinAt s hu0
      have hbd : ∀ᶠ r in 𝓝[Ici s] s, ‖TX (t - r)‖ ≤ MS * Real.exp (ωS * t) := by
        filter_upwards [Icc_mem_nhdsGE hs.2] with r hr
        refine (hS (t - r) (by linarith [hr.2])).trans ?_
        have hM : 0 ≤ MS := hS.nonneg
        gcongr
        nlinarith [hr.1, hs.1]
      have hc : Tendsto (fun r => TX (t - r) (ι (TY s (TY.generator ⟨x, hx⟩)))) (𝓝[Ici s] s)
          (𝓝 (TX (t - s) (ι (TY s (TY.generator ⟨x, hx⟩))))) := by
        have h1 : ContinuousAt (fun r => TX r (ι (TY s (TY.generator ⟨x, hx⟩)))) (t - s) :=
          (TX.continuousOn_apply _).continuousAt (Ici_mem_nhds hts)
        have h2 : ContinuousAt (fun r : ℝ => t - r) s :=
          (continuous_const.sub continuous_id).continuousAt
        exact (h1.comp (f := fun r : ℝ => t - r) h2).tendsto.mono_left nhdsWithin_le_nhds
      have hprod := hasDerivWithinAt_clm_apply' hB hu hbd hc
      have hιe' : TX.generator ⟨ι (TY s x), hιd⟩ = ι (TY s (TY.generator ⟨x, hx⟩)) := by
        rw [← TY.generator_apply_apply ⟨x, hx⟩ hs.1]; exact hιe
      refine hprod.congr_deriv ?_
      rw [hιe', ContinuousLinearMap.coe_restrictScalars', neg_add_cancel]
    have hconst := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht, le_rfl⟩
    simp only [sub_self, sub_zero, C0Semigroup.map_zero_apply] at hconst
    exact hconst.symm
  have heq := Continuous.ext_on TY.dense_domain ((TX t).continuous.comp ι.continuous)
    (ι.continuous.comp (TY t).continuous) key
  exact congrFun heq y

/-- If `∀ W, A (ofRad W) = B (ofRad W)`, then `A` equals `B`. -/
theorem ext_ofRad {p : XPar} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : XC p n →L[ℂ] E) (h : ∀ W, A (ofRad W) = B (ofRad W)) : A = B :=
  ContinuousLinearMap.ext fun x =>
    (denseRange_ofRad p n).induction_on (p := fun x => A x = B x) x
      (isClosed_eq A.continuous B.continuous) h

/-- Assume `p.φ1 = w.field`, `q.φ1 = w.field`, `m ≤ n`, and `q.η ≤ p.η`. Then `w.incl P p q hp hq
hnm hab (ofRad W)` equals `ofRad W`. -/
theorem Phi1Weight.incl_ofRad' {χ : R3 → ℝ} (w : Phi1Weight P χ) (p q : XPar)
    (hp : p.φ1 = w.field) (hq : q.φ1 = w.field) {n m : ℕ} (hnm : m ≤ n) (hab : q.η ≤ p.η)
    (W : radialTest) : w.incl P p q hp hq hnm hab (ofRad W) = ofRad W := by
  simp only [Phi1Weight.incl, incl_ofRad]

/-- An intertwining relation `I A ⊆ B I` with `B` closed extends to the closure of `A`. -/
theorem closure_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (I : E →L[ℂ] F) (A : E →ₗ.[ℂ] E)
    (B : F →ₗ.[ℂ] F) (hB : B.IsClosed)
    (h : ∀ x : A.domain, ∃ hx : I x ∈ B.domain, B ⟨I x, hx⟩ = I (A x))
    (x : A.closure.domain) : ∃ hx : I x ∈ B.domain, B ⟨I x, hx⟩ = I (A.closure x) := by
  have hS : IsClosed {r : E × E | (I r.1, I r.2) ∈ B.graph} :=
    hB.preimage (I.continuous.prodMap I.continuous)
  have hmem := forall_closure_graph hS (fun y => by
    obtain ⟨hy, e⟩ := h y
    exact (B.mem_graph_iff).2 ⟨⟨_, hy⟩, rfl, e⟩) x
  obtain ⟨y, hy1, hy2⟩ := (B.mem_graph_iff).1 hmem
  have hy1' : (y : F) = I x := hy1
  have hy2' : B y = I (A.closure x) := hy2
  refine ⟨hy1' ▸ y.2, ?_⟩
  rw [← hy2']
  congr 1
  exact Subtype.ext hy1'.symm

/-- A map of the `X`-spaces fixing radial test fields intertwines the closures of `L_E`. -/
theorem incl_generator {p q : XPar} {n m : ℕ} (I : XC p n →L[ℂ] XC q m)
    (hI : ∀ W, I (ofRad W) = ofRad W)
    (Tp : C0Semigroup ℂ (XC p n)) (hTp : Tp.generator = (preOpX p n (LERad P)).closure)
    (Tq : C0Semigroup ℂ (XC q m)) (hTq : Tq.generator = (preOpX q m (LERad P)).closure) :
    ∀ x : Tp.generator.domain,
      ∃ h : I x ∈ Tq.generator.domain, Tq.generator ⟨I x, h⟩ = I (Tp.generator x) := by
  have hB : (preOpX q m (LERad P)).closure.IsClosed := hTq ▸ Tq.isClosed_generator
  have hbase : ∀ x : (preOpX p n (LERad P)).domain,
      ∃ hx : I x ∈ (preOpX q m (LERad P)).closure.domain,
        (preOpX q m (LERad P)).closure ⟨I x, hx⟩ = I (preOpX p n (LERad P) x) := by
    rintro ⟨x, W, rfl⟩
    have hle := LinearPMap.le_closure (preOpX q m (LERad P))
    have hd : (ofRad W : XC q m) ∈ (preOpX q m (LERad P)).domain := ⟨W, rfl⟩
    have e1 : I (ofRadL p n W) = ofRad W := hI W
    refine ⟨e1 ▸ hle.1 hd, ?_⟩
    rw [show preOpX p n (LERad P) ⟨ofRadL p n W, ⟨W, rfl⟩⟩ = ofRad (LERad P W) from
      preOpX_apply p n (LERad P) W, hI, ← preOpX_apply q m (LERad P) W]
    exact (hle.2 (x := ⟨_, hd⟩) e1.symm).symm
  rw [hTp, hTq]
  exact closure_intertwine I _ _ hB hbase

/-- The splitting of Proposition 4.7 / §4.3.3 at a level where (4.18) holds. -/
theorem exists_splitting_of_K {p : XPar} {k : ℕ} (TL : C0Semigroup ℂ (XC p (2 * k)))
    (hTL : TL.generator = (preOpX p (2 * k) (LERad P)).closure)
    (K : XC p (2 * k) →L[ℂ] XC p (2 * k)) (hK : IsCompactOperator K) {lam lamS : ℝ}
    (hd : ∀ W : radialTest, RCLike.re ⟪ofRad (LERad P W) - K (ofRad W),
      (ofRad W : XC p (2 * k))⟫_ℂ ≤ -lam * ‖(ofRad W : XC p (2 * k))‖ ^ 2)
    (hlt : lamS < lam) : Nonempty (Splitting TL lamS) := by
  obtain ⟨TD, hgen, hTD, -, -⟩ := semigroup_estimates P TL hTL K hd
  obtain ⟨Q, hQQ, hfin, hcomm, hdom, hdec, -, -⟩ :=
    hyperbolic_decomposition_abstract TL TD K hK hgen hTD hlt
  exact ⟨⟨Q, hQQ, hfin, hcomm, hdom, hdec⟩⟩

end Consistency

/-- **Smoothness of the unstable directions** (§4.3.4, (4.33)): every eigenvector (and generalized
eigenvector) of `L_E` in `X^{2k}_{ℂ,η}` with `Re z > −λ_η` lies in every `X^n_{ℂ,η}`. -/
theorem unstable_smooth {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∀ k : ℕ, k0 ≤ k → ∀ (ϖ : ℝ) (hϖ : 0 < ϖ)
      (T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k))),
      T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure →
      ∀ (z : ℂ), -lamEta P η < z.re → ∀ (j : ℕ) (f : ℕ → T.generator.domain),
        (z • (f 0 : XC (w.par η ϖ hϖ) (2 * k)) - T.generator (f 0) = 0) →
        (∀ i, i < j → z • (f (i + 1) : XC (w.par η ϖ hϖ) (2 * k)) - T.generator (f (i + 1)) =
          f i) →
        ∀ i, i ≤ j → ∀ n : ℕ, ∀ hn : 2 * k ≤ n, ∃ g : XC (w.par η ϖ hϖ) n,
          w.incl P (w.par η ϖ hϖ) (w.par η ϖ hϖ) rfl rfl hn le_rfl g =
            (f i : XC (w.par η ϖ hϖ) (2 * k)) := by
  obtain ⟨k0c, hk0c, hcp⟩ := compact_perturbation P hχ w hr
  obtain ⟨k0g, -, hgen⟩ := exists_c0Semigroup_LE P hχ w hr
  refine ⟨max k0c k0g, le_max_of_le_left hk0c,
    fun η hη k hk ϖ hϖ T hT z hz j f h0 hs i hi n hn => ?_⟩
  obtain ⟨Rη, -, hcpk⟩ := hcp η hη
  have hlam := lamEta_pos P hη.2
  have hlS : (lamEta P η - z.re) / 2 < lamEta P η := by linarith
  have hzS : -((lamEta P η - z.re) / 2) < z.re := by linarith
  -- the level `X = X^{2k}` with the `ϖ` of Proposition 4.6
  obtain ⟨ϖX, hϖX, -, -, -, K0X, -, hKX, -, -, hdX⟩ := hcpk k (le_of_max_le_left hk)
  obtain ⟨TX, hTX, -⟩ := hgen η hη k (le_of_max_le_right hk) ϖX hϖX
  obtain ⟨SX⟩ := exists_splitting_of_K P TX hTX _ hKX hdX hlS
  -- the level `Y = X^{2k'}`, `k' = max k n`
  have hk' : max k0c k0g ≤ max k n := le_trans hk (le_max_left _ _)
  obtain ⟨ϖY, hϖY, -, -, -, K0Y, -, hKY, -, -, hdY⟩ := hcpk (max k n) (le_of_max_le_left hk')
  obtain ⟨TY, hTY, -⟩ := hgen η hη (max k n) (le_of_max_le_right hk') ϖY hϖY
  obtain ⟨SY⟩ := exists_splitting_of_K P TY hTY _ hKY hdY hlS
  -- the inclusions
  have h2k : 2 * k ≤ 2 * max k n := by omega
  have hnk : n ≤ 2 * max k n := by omega
  let ι0 := w.incl P (w.par η ϖ hϖ) (w.par η ϖX hϖX) rfl rfl (le_refl (2 * k)) le_rfl
  let ι := w.incl P (w.par η ϖY hϖY) (w.par η ϖX hϖX) rfl rfl h2k le_rfl
  have hι0 := Phi1Weight.incl_ofRad' P w (w.par η ϖ hϖ) (w.par η ϖX hϖX) rfl rfl
    (le_refl (2 * k)) le_rfl
  have hι := Phi1Weight.incl_ofRad' P w (w.par η ϖY hϖY) (w.par η ϖX hϖX) rfl rfl h2k le_rfl
  -- transport the chain to `X`
  have hg0 := incl_generator P ι0 hι0 T hT TX hTX
  let g : ℕ → TX.generator.domain := fun i => ⟨ι0 (f i), (hg0 (f i)).1⟩
  have hg : ∀ i, TX.generator (g i) = ι0 (T.generator (f i)) := fun i => (hg0 (f i)).2
  have h0' : z • (g 0 : XC (w.par η ϖX hϖX) (2 * k)) - TX.generator (g 0) = 0 := by
    rw [hg]
    change z • ι0 (f 0) - ι0 (T.generator (f 0)) = 0
    rw [← map_smul, ← map_sub, h0, map_zero]
  have hs' : ∀ i, i < j → z • (g (i + 1) : XC (w.par η ϖX hϖX) (2 * k)) -
      TX.generator (g (i + 1)) = g i := by
    intro i hi
    rw [hg]
    change z • ι0 (f (i + 1)) - ι0 (T.generator (f (i + 1))) = ι0 (f i)
    rw [← map_smul, ← map_sub, hs i hi]
  have hYgen := incl_generator P ι hι TY hTY TX hTX
  have hdense : DenseRange ι :=
    (denseRange_ofRad (w.par η ϖX hϖX) (2 * k)).mono (by
      rintro _ ⟨W, rfl⟩; exact ⟨ofRad W, hι W⟩)
  obtain ⟨y, hy⟩ := chain_mem_range TX TY ι hdense hYgen
    (fun t ht y => intertwine_of_generator TX TY ι hYgen ht y) SX SY hzS g j h0' hs' i hi
  -- back to `X^n` with the original `ϖ`
  refine ⟨w.incl P (w.par η ϖY hϖY) (w.par η ϖ hϖ) rfl rfl hnk le_rfl y, ?_⟩
  have c1 : (w.incl P (w.par η ϖ hϖ) (w.par η ϖ hϖ) rfl rfl hn le_rfl).comp
      (w.incl P (w.par η ϖY hϖY) (w.par η ϖ hϖ) rfl rfl hnk le_rfl) =
      (w.incl P (w.par η ϖX hϖX) (w.par η ϖ hϖ) rfl rfl (le_refl (2 * k)) le_rfl).comp ι :=
    ext_ofRad _ _ fun W => by
      simp only [ContinuousLinearMap.comp_apply, ι, Phi1Weight.incl, incl_ofRad]
  have c2 : (w.incl P (w.par η ϖX hϖX) (w.par η ϖ hϖ) rfl rfl (le_refl (2 * k)) le_rfl).comp
      ι0 = ContinuousLinearMap.id ℂ _ :=
    ext_ofRad _ _ fun W => by
      simp only [ContinuousLinearMap.comp_apply, ι0, Phi1Weight.incl, incl_ofRad,
        ContinuousLinearMap.id_apply]
  have e1 := congrArg (fun A : _ →L[ℂ] _ => A y) c1
  have e2 := congrArg (fun A : _ →L[ℂ] _ => A (f i : XC (w.par η ϖ hϖ) (2 * k))) c2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
  rw [e1]
  change _ = (f i : XC (w.par η ϖ hϖ) (2 * k))
  rw [show (ι y : XC (w.par η ϖX hϖX) (2 * k)) = ι0 (f i) from hy, e2]

/-! ### Proposition 4.9: far-field data -/

section FarField

open HyperbolicEquations (pd)

/-- **Finite speed of propagation for `L_E` beyond the sonic point** (the PDE content of
Proposition 4.9; weighted local `L²` estimate with a decreasing radial cutoff `χ`, `χ = 1` on
`B(0, ρ)`, `χ = 0` off `B(0, R)`). For `ρ > ξ*` all characteristic speeds
`c̄_x|X| + Ū ± C̄`, `c̄_x|X| + Ū` are outgoing on `|X| ≥ ρ` (uniqueness of the sonic root (3.2)
and `c̄_x ξ + Ū − C̄ > 0` for large `ξ`), so data vanishing on `B(0, R)` produce a solution
`e^{sL_E}W₀` vanishing on `B(0, ρ)`; membership in `supportedOut` then follows by
approximation (radial dilation and mollification). Isolated helper. -/
theorem LE_finite_propagation {χ : R3 → ℝ} (w : Phi1Weight P χ) {η ϖ : ℝ} (hϖ : 0 < ϖ)
    {k : ℕ} (T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k)))
    (hT : T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure) {ρ R : ℝ}
    (hρ : sonicPt P < ρ) (hρR : ρ < R) (W0 : radialTest)
    (hW0 : ∀ X, ‖X‖ < R → (W0 : R3 → St5) X = 0) {t : ℝ} (ht : 0 ≤ t) :
    T t (ofRad W0) ∈ supportedOut (w.par η ϖ hϖ) (2 * k) ρ := by
  have hs := sonicPt_pos P
  set a := ρ + (R - ρ) / 3
  set b := ρ + 2 * (R - ρ) / 3
  have hρa : ρ < a := by simp only [a]; linarith
  have hab : a < b := by simp only [a, b]; linarith
  have hbR : b < R := by simp only [b]; linarith
  have ha : sonicPt P ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  set θ : R3 → ℝ := fun X => cut2 a b ‖X‖
  have hθ : ContDiff ℝ ∞ θ := contDiff_cut2 a b
  have hθc : HasCompactSupport θ := hasCompactSupport_cut2 ha0 hab
  set S := cutL2 (w.par η ϖ hϖ) (2 * k) hθ hθc
  obtain ⟨om, hom⟩ := exists_integral_LE_cut_le P ha hab
  set A := preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)
  -- the local energy inequality on the core, then on the domain of the generator
  have hcore : ∀ x : A.domain, RCLike.re ⟪S (A x), S (x : XC (w.par η ϖ hϖ) (2 * k))⟫_ℂ ≤
      om * ‖S (x : XC (w.par η ϖ hϖ) (2 * k))‖ ^ 2 := by
    rintro ⟨x, W, rfl⟩
    rw [show A ⟨ofRadL (w.par η ϖ hϖ) (2 * k) W, ⟨W, rfl⟩⟩ = ofRad (LERad P W) from
      preOpX_apply _ _ (LERad P) W]
    change RCLike.re ⟪S (ofRad (LERad P W)), S (ofRad W)⟫_ℂ ≤ om * ‖S (ofRad W)‖ ^ 2
    have hWt : IsTestField (W : R3 → St5) := ⟨W.2.1, W.2.2.1⟩
    have h1 := hom W hWt
    rw [inner_cutL2_ofRad]
    have hn : ‖S (ofRad W)‖ ^ 2 = ∫ X, θ X ^ 2 * ‖(W : R3 → St5) X‖ ^ 2 := by
      change ‖cutL2 (w.par η ϖ hϖ) (2 * k) hθ hθc (ofRad W)‖ ^ 2 = _
      rw [cutL2_ofRad, PDEResLib.norm_toLp_two_eq_sqrt_integral,
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      congr 1; funext X; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hn]
    have hi : Integrable fun X => ((θ X ^ 2 : ℝ) : ℂ) *
        ⟪((LERad P W : radialTest) : R3 → St5) X, (W : R3 → St5) X⟫_ℂ :=
      ((Complex.continuous_ofReal.comp (hθ.continuous.pow 2)).mul
        ((LERad P W).2.1.continuous.inner W.2.1.continuous)).integrable_of_hasCompactSupport
        (W.2.2.1.mono fun X hX h0 => hX (by simp [h0]))
    rw [← integral_re hi]
    refine (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun X => ?_))).trans h1
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul]
    rfl
  have hS : IsClosed {q : XC (w.par η ϖ hϖ) (2 * k) × XC (w.par η ϖ hϖ) (2 * k) |
      RCLike.re ⟪S q.2, S q.1⟫_ℂ ≤ om * ‖S q.1‖ ^ 2} :=
    isClosed_le (RCLike.continuous_re.comp ((S.continuous.comp continuous_snd).inner
      (S.continuous.comp continuous_fst))) (continuous_const.mul
        ((S.continuous.comp continuous_fst).norm.pow 2))
  have hcl := forall_closure_graph hS hcore
  have hd : ∀ x : T.generator.domain, RCLike.re ⟪S (T.generator x), S (x : XC _ _)⟫_ℂ ≤
      om * ‖S (x : XC (w.par η ϖ hϖ) (2 * k))‖ ^ 2 := by
    intro x
    obtain ⟨y, hy, hyx⟩ := exists_apply_eq_of_eq hT x
    have := hcl y
    simp only [Set.mem_setOf_eq] at this
    rwa [hy, hyx] at this
  -- the data vanish on the support of `θ`
  have hmem : (ofRad W0 : XC (w.par η ϖ hϖ) (2 * k)) ∈ T.generator.domain := by
    rw [hT]; exact (LinearPMap.le_closure A).1 ⟨W0, rfl⟩
  have h0 : S (ofRad W0) = 0 := by
    rw [← norm_eq_zero]
    change ‖cutL2 (w.par η ϖ hϖ) (2 * k) hθ hθc (ofRad W0)‖ = 0
    rw [cutL2_ofRad, PDEResLib.norm_toLp_two_eq_sqrt_integral]
    have : ∀ X, ‖θ X • (W0 : R3 → St5) X‖ ^ 2 = 0 := by
      intro X
      by_cases hX : ‖X‖ < R
      · simp [hW0 X hX]
      · simp [θ, cut2_eq_zero ha0 hab (by linarith [not_lt.1 hX])]
    simp [this]
  have hT0 := orbit_map_eq_zero T S hd ⟨_, hmem⟩ h0 ht
  exact mem_supportedOut_of_cutL2_eq_zero P w hϖ k (by linarith) hρa hθ hθc
    (fun X hX => cut2_eq_one ha0 hab (norm_nonneg _) hX) hT0

/-- The partial derivative of `F` in direction `i` agrees with `0` eventually along `𝓝 X`. -/
theorem pd_eventuallyEq_zero {F : R3 → St5} {X : R3} (h : F =ᶠ[𝓝 X] 0) (i : Fin 3) :
    pd i F =ᶠ[𝓝 X] 0 := by
  filter_upwards [h.eventuallyEq_nhds] with Y hY
  simp [pd, hY.fderiv_eq]

/-- The iterated Laplacian of `F` at order `j` agrees with `0` eventually along `𝓝 X`. -/
theorem lapIter_eventuallyEq_zero (j : ℕ) {F : R3 → St5} {X : R3} (h : F =ᶠ[𝓝 X] 0) :
    lapIter j F =ᶠ[𝓝 X] 0 := by
  induction j generalizing F with
  | zero => exact h
  | succ j ih =>
    refine ih ?_
    have h1 : ∀ i : Fin 3, pd i (pd i F) =ᶠ[𝓝 X] 0 := fun i =>
      pd_eventuallyEq_zero (pd_eventuallyEq_zero h i) i
    have h2 : ∀ᶠ Y in 𝓝 X, ∀ i : Fin 3, pd i (pd i F) Y = 0 :=
      Filter.eventually_all.2 fun i => (h1 i).mono fun Y hY => hY
    filter_upwards [h2] with Y hY
    simp [lap_eq, hY]

/-- Fields with disjoint (open) supports are `X^n`-orthogonal. -/
theorem xInner_eq_zero_of_local (φ1 : R3 → ℝ) (η ϖ : ℝ) (n : ℕ) {V W : R3 → St5}
    (h : ∀ X, V =ᶠ[𝓝 X] 0 ∨ W =ᶠ[𝓝 X] 0) : xInner φ1 η ϖ n V W = 0 := by
  have hj : ∀ j X, lapIter j V X = 0 ∨ lapIter j W X = 0 := fun j X =>
    (h X).imp (fun h => (lapIter_eventuallyEq_zero j h).eq_of_nhds)
      (fun h => (lapIter_eventuallyEq_zero j h).eq_of_nhds)
  have hd : ∀ j X i, pd i (lapIter j V) X = 0 ∨ pd i (lapIter j W) X = 0 := fun j X i =>
    (h X).imp (fun h => (pd_eventuallyEq_zero (lapIter_eventuallyEq_zero j h) i).eq_of_nhds)
      (fun h => (pd_eventuallyEq_zero (lapIter_eventuallyEq_zero j h) i).eq_of_nhds)
  have hw : ∀ v u : St5, v = 0 ∨ u = 0 → wInner v u = 0 := by
    rintro v u (rfl | rfl) <;> simp [wInner]
  have hl : l2Inner η V W = 0 := by
    have h0 : ∀ X, wInner (V X) (W X) = 0 := fun X => hw _ _ (hj 0 X)
    simp [l2Inner, h0]
  cases n with
  | zero => exact hl
  | succ n =>
    simp only [xInner, hl, mul_zero, add_zero]
    unfold topInner
    have h1 : ∀ X, wInner (lapIter ((n + 1) / 2) V X) (lapIter ((n + 1) / 2) W X) = 0 :=
      fun X => hw _ _ (hj _ X)
    have h2 : ∀ X i, wInner (pd i (lapIter ((n + 1) / 2) V) X)
        (pd i (lapIter ((n + 1) / 2) W) X) = 0 := fun X i => hw _ _ (hd _ X i)
    split_ifs
    · simp [h1]
    · simp [h2]

/-- A test field supported in `B̄(0, r)` is `X^n`-orthogonal to `supportedOut ρ`, `r < ρ`. -/
theorem inner_ofRad_supportedOut_eq_zero {p : XPar} {n : ℕ} {r ρ : ℝ} (hrρ : r < ρ)
    (h : radialTest) (hh : tsupport (h : R3 → St5) ⊆ Metric.closedBall 0 r) {f : XC p n}
    (hf : f ∈ supportedOut p n ρ) : ⟪(ofRad h : XC p n), f⟫_ℂ = 0 := by
  have hmem : supportedOut p n ρ ≤
      LinearMap.ker (innerSL ℂ (ofRad h : XC p n) : XC p n →ₗ[ℂ] ℂ) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rintro _ ⟨W, hW, rfl⟩
    change ⟪(ofRad h : XC p n), ofRad W⟫_ℂ = 0
    rw [inner_ofRad]
    refine xInner_eq_zero_of_local _ _ _ _ fun X => ?_
    by_cases hX : ‖X‖ < ρ
    · right
      have : Metric.ball (0 : R3) ρ ∈ 𝓝 X := Metric.isOpen_ball.mem_nhds (by simpa using hX)
      filter_upwards [this] with Y hY
      exact hW Y (by simpa using hY)
    · left
      refine notMem_tsupport_iff_eventuallyEq.1 fun hX' => hX ?_
      have := hh hX'
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
  exact hmem hf

/-- `‖e^{sL_E}f‖ ≤ e^{−λs}‖f‖` along a trajectory on which a dissipating perturbation `K`
vanishes. -/
theorem norm_le_of_perturbation_vanishes {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (TL TD : C0Semigroup ℂ H) (K : H →L[ℂ] H)
    (hgen : TD.generator = C0Semigroup.addBounded TL.generator (-K)) {lam : ℝ}
    (hTD : TD.IsBound 1 (-lam)) {x : H} {t : ℝ} (ht : 0 ≤ t)
    (hK : ∀ s : ℝ, 0 ≤ s → s ≤ t → K (TL s x) = 0) :
    ‖TL t x‖ ≤ Real.exp (-lam * t) * ‖x‖ := by
  obtain ⟨TL', hgen', -, hvoc⟩ := C0Semigroup.exists_perturbation TD hTD K
  rw [hgen, addBounded_addBounded_neg] at hgen'
  have heq : ∀ s : ℝ, 0 ≤ s → TL' s = TL s := fun s hs =>
    C0Semigroup.eq_of_generator_eq TL' TL hgen' hs
  have h1 : TL t x = TD t x := by
    rw [← heq t ht, hvoc t ht x]
    have : ∫ s in (0 : ℝ)..t, TD (t - s) (K (TL' s x)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : H)) fun s hs => ?_]
      · simp
      · rw [uIcc_of_le ht] at hs
        simp only
        rw [heq s hs.1, hK s hs.1 hs.2, map_zero]
    rw [this, add_zero]
  rw [h1]
  calc ‖TD t x‖ ≤ ‖TD t‖ * ‖x‖ := (TD t).le_opNorm x
    _ ≤ 1 * Real.exp (-lam * t) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hTD t ht) (norm_nonneg _)
    _ = Real.exp (-lam * t) * ‖x‖ := by ring

end FarField

/-- **Proposition 4.9** (far-field data): if `W₀` vanishes on `B(0, R)` with `R > 4R_η`, then
`e^{sL_E}W₀` vanishes on `B(0, 4R_η)` for all `s ≥ 0` and `‖e^{sL_E}W₀‖_{X^{2k}_η} ≤
e^{−λ_η s}‖W₀‖_{X^{2k}_η}`. Here `R_η` and the space are those of Proposition 4.6. -/
theorem far_field_decay {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∃ Rη : ℝ, sonicPt P < 4 * Rη ∧
      ∀ k : ℕ, k0 ≤ k → ∃ (ϖ : ℝ) (hϖ : 0 < ϖ),
      ∀ T : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k)),
        T.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure →
        ∀ (R : ℝ), 4 * Rη < R → ∀ W0 : radialTest, (∀ X, ‖X‖ < R → (W0 : R3 → St5) X = 0) →
          ∀ t : ℝ, 0 ≤ t →
            T t (ofRad W0) ∈ supportedOut (w.par η ϖ hϖ) (2 * k) (4 * Rη) ∧
            ‖T t (ofRad W0)‖ ≤
              Real.exp (-lamEta P η * t) * ‖(ofRad W0 : XC (w.par η ϖ hϖ) (2 * k))‖ := by
  obtain ⟨k0, hk0, hco⟩ := coercivity_strong_LE P hχ w hr
  refine ⟨k0, hk0, fun η hη => ?_⟩
  obtain ⟨R1, Cη, hR1, hCη, hco2⟩ := hco η hη
  have hlam := lamEta_pos P hη.2
  have hson := sonicPt_pos P
  have hm1 := le_max_left R1 (sonicPt P)
  have hm2 := le_max_right R1 (sonicPt P)
  set Rη := max R1 (sonicPt P) + 1
  have hR1R : 4 * R1 < 4 * Rη := by linarith
  have hsR : sonicPt P < 4 * Rη := by linarith
  refine ⟨Rη, hsR, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ϖ1, hϖ1, hco3⟩ := hco2 k hk
  obtain ⟨ϖ0, -, hE⟩ := exists_mul_integral_closedBall_norm_sq_le P w η hk1 hR1 hCη.le
    (δ := lamEta P η / 4) (by positivity)
  set ϖ := max ϖ1 ϖ0
  have hϖ : 0 < ϖ := lt_of_lt_of_le hϖ1 (le_max_left _ _)
  obtain ⟨-, hLE⟩ := hco3 ϖ (le_max_left _ _)
  obtain ⟨N, _g, h, M, hM, hgh, -, hEhr⟩ := hE ϖ (le_max_right _ _)
  set p := w.par η ϖ hϖ
  refine ⟨ϖ, hϖ, fun T hT R hR W0 hW0 t ht => ?_⟩
  set K : XC p (2 * k) →L[ℂ] XC p (2 * k) := finRankOp M h h
  have hY : ∀ s, 0 ≤ s → T s (ofRad W0) ∈ supportedOut p (2 * k) (4 * Rη) :=
    fun s hs => LE_finite_propagation P w hϖ T hT hsR hR W0 hW0 hs
  refine ⟨hY t ht, ?_⟩
  have hd : ∀ W : radialTest, RCLike.re ⟪ofRad (LERad P W) - K (ofRad W),
      (ofRad W : XC p (2 * k))⟫_ℂ ≤ -lamEta P η * ‖(ofRad W : XC p (2 * k))‖ ^ 2 := by
    intro W
    have hK : RCLike.re ⟪K (ofRad W), (ofRad W : XC p (2 * k))⟫_ℂ =
        M * ∑ i, ‖xInner w.field η ϖ (2 * k) (h i : R3 → St5) W‖ ^ 2 := by
      rw [finRankOp_apply, sum_inner, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, inner_ofRad]
      change RCLike.re (conj ((M : ℂ) * xInner w.field η ϖ (2 * k) (h i : R3 → St5) W) *
        xInner w.field η ϖ (2 * k) (h i : R3 → St5) W) = _
      have e2 : ∀ z : ℂ, conj ((M : ℂ) * z) * z = ((M * ‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']; push_cast; ring
      rw [e2, RCLike.re_to_complex, Complex.ofReal_re]
    rw [inner_sub_left, map_sub, hK, inner_ofRad, norm_ofRad_sq]
    have h1 := hLE W W.2
    have h2 := hEhr W
    change RCLike.re (xInner w.field η ϖ (2 * k) (LE P W) W) -
      M * ∑ i, ‖xInner w.field η ϖ (2 * k) (h i : R3 → St5) W‖ ^ 2 ≤
      -lamEta P η * xNormSq w.field η ϖ (2 * k) W
    nlinarith
  obtain ⟨TD, hgen, hTD, -, -⟩ := semigroup_estimates P T hT K hd
  refine norm_le_of_perturbation_vanishes T TD K hgen hTD ht fun s hs _ => ?_
  rw [finRankOp_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_ofRad_supportedOut_eq_zero hR1R (h i) (hgh i).2.2 (hY s hs), mul_zero, zero_smul]

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
