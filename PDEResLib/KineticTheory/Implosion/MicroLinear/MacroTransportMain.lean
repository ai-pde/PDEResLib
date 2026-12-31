import PDEResLib.KineticTheory.Implosion.MicroLinear.MacroTransportTop

/-!
# (6.8d): the proof of `macro_transport_term_le`

`macro_transport_term_le_mt` is the statement of `macro_transport_term_le` (`MacroForcing.lean`)
under the hypothesis `DDBound` (the statement of `lintegral_dd_bound_le`, proved there).

* `|α| < k`: (P1) `Dab_projMicro_ft_FM_le` and `pair_bound` with `m = |α| + 1 ≤ k`.
* `|α| = k`, `β = 0`: pointwise in `X`, `⟨D_{α,0}P_m[V·∇_X F_M] − V·∇_X D_{α,0}F_M, D_{α,0}g⟩_V =
  ⟨R, D_{α,0}g⟩_V − Σₖᵢₗ (φ₁^{|α|}∂^α∂ₖcᵢ)Aₖᵢₗ⟨D_{α,0}g, Φₗ⟩_V` (`P_M[VₖΦᵢ] = Σₗ AₖᵢₗΦₗ`); the
  first term by (P2) `top_rest_le` and `pair_bound` with `m = k`, the others by `top_ibp_le`.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace MacroTr

open SymCalc PhaseCalc

include Wt in
/-- Assume `0 ≤ s`, `W` is smooth, and `B.Sibling B'`. Then `B'.projMicro s (freeTransport (B'.FM
s W))` is jointly smooth. -/
theorem sm_projMicro_ft_FM {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    Sm (B'.projMicro s (freeTransport (B'.FM s W))) := by
  have hS1 := sm_sum_Gf B Wt hB' hs hW
  have hS2 := sm_sum_PGf B Wt hB' hs hW
  have e : B'.projMicro s (freeTransport (B'.FM s W)) = fun Y U ↦
      (fun X V ↦ ∑ t, mulX (wT W t) (Gf t (B', s)) X V) Y U -
        (fun X V ↦ ∑ t, mulX (wT W t) (B'.projMacro s (Gf t (B', s))) X V) Y U := by
    funext Y U
    simp only [projMicro]
    rw [projMacro_ft_FM B Wt hB' hs hW, ft_FM_sum B' s hW]
  rw [e]
  exact hS1.sub hS2

/-- A continuous function with a Gaussian bound at `X` times `D_{α,β}g(X, ·)` is integrable. -/
theorem integrable_gauss_mul (B' : Background) {s η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (α β : MI) (X : Vel 3) {ψ : Vel 3 → ℝ} (hc : Continuous ψ) (N : ℕ) {d : ℝ}
    (hψ : ∀ W, |ψ W| ≤ d * (bracket (B'.Vring s X W) ^ N * √(B'.M1 s X W))) :
    Integrable (fun V ↦ ψ V * B'.Dab Wt s α β g X V) := by
  obtain ⟨C, hC⟩ := abs_le_of_gauss_bound B' s X N hψ
  have h := integrable_mul_Dab_of_bdd Wt (B' := B') (s := s) hg α β X hc hC 1
  simpa only [one_mul] using h


/-- If `T ⊆ T'`, then `√(∑ q ∈ T, (F q).toReal)` is bounded above by `√(∑ q ∈ T', (F q).toReal)`.
-/
theorem sqrt_sum_mono {T T' : Finset (MI × MI)} (h : T ⊆ T') (F : MI × MI → ℝ≥0∞) :
    √(∑ q ∈ T, (F q).toReal) ≤ √(∑ q ∈ T', (F q).toReal) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- If `q ∈ T`, then `√(F q).toReal` is bounded above by `√(∑ q ∈ T, (F q).toReal)`. -/
theorem sqrt_single_le {T : Finset (MI × MI)} {q : MI × MI} (h : q ∈ T) (F : MI × MI → ℝ≥0∞) :
    √(F q).toReal ≤ √(∑ q ∈ T, (F q).toReal) :=
  Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun q ↦ (F q).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) h)

/-- Pointwise splitting of the difference of the pairings into the remainder `R` and the matrix
terms `m` (step in the proof of `macro_transport_term_le_mt`). -/
private theorem macro_transport_term_le_mt_hpt {B : Background} {Wt : SpatialWeight} {α : MI}
    {η K1 : ℝ}
    (hb1 : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (W : MacroField), ContDiff ℝ ∞ W
    → ∀ (X V : Vel 3), |B'.Dab Wt s α 0 (B'.projMicro s (freeTransport (B'.FM s W))) X V| ≤ K1 *
    (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (2 * (α.abs + MI.abs 0) + 9) * √(B'.M1
    s X V) * √(∑ i, FMAux.En Wt (α.abs + 1) (FMAux.wc W i) X)) {KR : ℝ} {KG : Fin 3 × Fin 5 → ℝ}
    (hKG : ∀ (t : Fin 3 × Fin 5) (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X V : Vel
    3), |B'.Dab Wt s 0 0 (B'.projMacro s (Gf (some t.1, t.2) (B', s))) X V| ≤ KG t * scG Wt (some
    t.1, t.2) (B', s) X * bracket (B'.Vring s X V) ^ (2 * (MI.abs 0 + MI.abs 0) + 9) * √(B'.M1 s X
    V)) {KP : Fin 5 → ℝ}
    (hKP : ∀ (l : Fin 5) (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X V : Vel 3),
    |B'.Dab Wt s 0 0 (B'.basis l s) X V| ≤ KP l * bracket (B'.Vring s X V) ^ (2 * (MI.abs 0 + MI.abs
    0 + 2)) * √(B'.M1 s X V)) {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {W : MacroField} (hW : IsMacroRegular η W) {g : PhaseFn} (hg : IsPhaseRegular η g)
    {Fm : Vel 3 → Vel 3 → ℝ} (hFm_def : Fm = B'.projMicro s (freeTransport (B'.FM s W)))
    (hFm : Sm Fm) {top : Fin 3 → Fin 5 → Vel 3 → ℝ}
    (htop_def : top = fun j i X ↦ Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) {R : PhaseFn}
    (hRd : R = fun X V ↦ B'.Dab Wt s α 0 Fm X V - freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V +
    ∑ j : Fin 3, ∑ i : Fin 5, top j i X * B'.projMacro s (Gf (some j, i) (B', s)) X V)
    (hRc : Continuous fun p : Vel 3 × Vel 3 ↦ R p.1 p.2)
    (hRb : ∀ (X : Vel 3) V, |R X V| ≤ KR * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^
    (2 * α.abs + 9) * √(B'.M1 s X V) * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X))
    {m : Fin 3 → Fin 5 → Fin 5 → Vel 3 → ℝ}
    (hmd : m = fun j i l X ↦ top j i X * pairV (Gf (some j, i) (B', s) X) (B'.basis l s X) * ∫ V,
    B'.Dab Wt s α 0 g X V * B'.basis l s X V) :
    ∀ X : Vel 3, bracket X ^ η * (∫ V, B'.Dab Wt s α 0 Fm X V * B'.Dab Wt s α 0 g X V) - bracket X ^
    η * (∫ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * B'.Dab Wt s α 0 g X V) = bracket X ^
    η * (∫ V, R X V * B'.Dab Wt s α 0 g X V) - ∑ j : Fin 3, ∑ i : Fin 5, ∑ l : Fin 5, bracket X ^ η
    * m j i l X := by
  subst hmd hRd htop_def hFm_def
  set Fm : Vel 3 → Vel 3 → ℝ := B'.projMicro s (freeTransport (B'.FM s W)) with hFm_def
  set top : Fin 3 → Fin 5 → Vel 3 → ℝ :=
    fun j i X ↦ Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X
      with htop_def
  set R : PhaseFn := fun X V ↦
    B'.Dab Wt s α 0 Fm X V - freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X
      V + ∑ j : Fin 3, ∑ i : Fin 5, top j i X * B'.projMacro s (Gf (some j, i) (B', s)) X V with hRd
  set m : Fin 3 → Fin 5 → Fin 5 → Vel 3 → ℝ :=
    fun j i l X ↦ top j i X * pairV (Gf (some j, i) (B', s)
      X) (B'.basis l s X) * ∫ V, B'.Dab Wt s α 0 g X V * B'.basis l s X V with hmd
  intro X
  have hsl : ∀ {h : PhaseFn}, Sm h → Continuous (h X) := fun hS ↦
    hS.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨E, hE⟩ : ∃ E, E = √(∑ i, FMAux.En Wt (α.abs + 1) (FMAux.wc W i) X) := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E, E = √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) := ⟨_, rfl⟩
  have iF : Integrable fun V ↦ B'.Dab Wt s α 0 Fm X V * B'.Dab Wt s α 0 g X V :=
    integrable_gauss_mul Wt B' hg α 0 X (hsl (FMAux.sm_Dab B' Wt s α 0 hFm))
      (2 * (α.abs + MI.abs 0) + 9) (d := K1 * (B'.Cs s X * (bracket X)⁻¹) * E) fun V ↦
        (hb1 B' hB' s hs W hW.1 X V).trans (le_of_eq (by rw [hE]; ring))
  have hRcX : Continuous (R X) := by
    have hslice : Continuous (fun V : Vel 3 ↦ (X, V)) := continuous_const.prodMk continuous_id
    have h := hRc.comp hslice
    simpa only [Function.comp_def] using h
  have iR : Integrable fun V ↦ R X V * B'.Dab Wt s α 0 g X V :=
    integrable_gauss_mul Wt B' hg α 0 X hRcX
      (2 * α.abs + 9) (d := KR * (B'.Cs s X * (bracket X)⁻¹) * E0) fun V ↦
        (hRb X V).trans (le_of_eq (by rw [hE0]; ring))
  have iP : ∀ (j : Fin 3) (i : Fin 5), Integrable fun V ↦
      B'.projMacro s (Gf (some j, i) (B', s)) X V * B'.Dab Wt s α 0 g X V := by
    intro j i
    refine integrable_gauss_mul Wt B' hg α 0 X (hsl (sm_projMacro_Gf B Wt _ hB' hs))
      (2 * (MI.abs 0 + MI.abs 0) + 9) (d := KG (j, i) * scG Wt (some j, i) (B', s) X)
      fun V ↦ ?_
    have h := hKG (j, i) B' hB' s hs X V
    rw [Background.FMAux.Dab_zero B' Wt s] at h
    exact h.trans (le_of_eq (by ring))
  have iΦ : ∀ l : Fin 5, Integrable fun V ↦ B'.basis l s X V * B'.Dab Wt s α 0 g X V := by
    intro l
    refine integrable_gauss_mul Wt B' hg α 0 X (hsl (FMAux.sm_basis B' l s))
      (2 * (MI.abs 0 + MI.abs 0 + 2)) (d := KP l) fun V ↦ ?_
    have h := hKP l B' hB' s hs X V
    rw [Background.FMAux.Dab_zero B' Wt s] at h
    exact h.trans (le_of_eq (by ring))
  -- `∫ P_M[VₖΦᵢ] D_{α,0}g = Σₗ Aₖᵢₗ ∫ D_{α,0}g Φₗ`
  have hPG : ∀ (j : Fin 3) (i : Fin 5),
      ∫ V, B'.projMacro s (Gf (some j, i) (B', s)) X V * B'.Dab Wt s α 0 g X V =
        ∑ l : Fin 5, pairV (Gf (some j, i) (B', s) X) (B'.basis l s X) *
          ∫ V, B'.Dab Wt s α 0 g X V * B'.basis l s X V := by
    intro j i
    simp only [projMacro, Finset.sum_mul]
    rw [integral_finsetSum _ fun l _ ↦ ((iΦ l).const_mul
      (pairV (Gf (some j, i) (B', s) X) (B'.basis l s X))).congr
      (Filter.Eventually.of_forall fun V ↦ by ring)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
  have hv : ∀ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * B'.Dab Wt s α 0 g X V =
      (B'.Dab Wt s α 0 Fm X V * B'.Dab Wt s α 0 g X V - R X V * B'.Dab Wt s α 0 g X V) +
      ∑ j : Fin 3, ∑ i : Fin 5, top j i X *
        (B'.projMacro s (Gf (some j, i) (B', s)) X V * B'.Dab Wt s α 0 g X V) := by
    intro V
    have eR : freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V = B'.Dab Wt s α 0 Fm X V -
        R X V + ∑ j : Fin 3, ∑ i : Fin 5, top j i X *
          B'.projMacro s (Gf (some j, i) (B', s)) X V := by
      simp only [hRd]; ring
    rw [eR, add_mul, sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have iS : Integrable fun V ↦ ∑ j : Fin 3, ∑ i : Fin 5, top j i X *
      (B'.projMacro s (Gf (some j, i) (B', s)) X V * B'.Dab Wt s α 0 g X V) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
      (iP j i).const_mul _
  have iFR : Integrable fun V ↦ B'.Dab Wt s α 0 Fm X V * B'.Dab Wt s α 0 g X V -
      R X V * B'.Dab Wt s α 0 g X V := iF.sub iR
  rw [integral_congr_ae (Filter.Eventually.of_forall hv), integral_add iFR iS,
    integral_sub iF iR, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
      (iP j i).const_mul _]
  simp_rw [integral_finsetSum _ fun i _ ↦ (iP _ i).const_mul _, integral_const_mul, hPG]
  rw [mul_add, mul_sub]
  simp only [hmd, Finset.mul_sum]
  ring_nf

/-- **(6.8d), the `(α, β)` term**: the statement of `macro_transport_term_le`, under `DDBound`. -/
theorem macro_transport_term_le_mt (hQ : TransportAdmissible Q B.r) (k : ℕ) (α β : MI)
    (hk : α.abs + β.abs ≤ k) (η : ℝ) (Hdd : DDBound B Q Wt η) :
    ∃ A : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W → ∀ g,
      IsPhaseRegular η g → B'.projMicro s g = g →
      |(∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s α β (B'.projMicro s (freeTransport (B'.FM s W))) X V *
          B'.Dab Wt s α β g X V) -
        (if α.abs = k ∧ β = 0 then ∫ X, bracket X ^ η * ∫ V,
          freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * B'.Dab Wt s α 0 g X V else 0)| ≤
        A * √(∑ q ∈ miPairs (min (α.abs + β.abs + 1) k),
          (YNormSq η (B'.Dab Wt s q.1 q.2 (B'.FM s W))).toReal) *
          √(∑ q ∈ miPairs (α.abs + β.abs),
            (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) := by
  by_cases htop : α.abs = k ∧ β = 0
  swap
  · -- `|α| < k`
    have hα : α.abs + 1 ≤ k := by
      by_contra h
      have hβ : β.abs = 0 := by omega
      exact htop ⟨by omega, FMAux.MI_eq_zero hβ⟩
    obtain ⟨K, hK0, hb⟩ := Dab_projMicro_ft_FM_le B Wt α β
    obtain ⟨C, hC0, hpair⟩ := pair_bound B Q Wt Hdd (α.abs + 1) (2 * (α.abs + β.abs) + 9)
    refine ⟨C * K, fun B' hB' s hs W hW g hg hm ↦ ?_⟩
    rw [ite_eq_right htop, sub_zero]
    obtain ⟨-, h⟩ := hpair B' hB' s hs W hW _ (B'.isPhaseRegular_Dab Wt hg hs α β) _ K hK0
      (SpAux.continuous_Dab B' Wt s α β (sm_projMicro_ft_FM B Wt hB' hs hW.1))
      (hb B' hB' s hs W hW.1)
    refine h.trans ?_
    have h1 := sqrt_sum_mono (T := miPairs (α.abs + 1))
      (T' := miPairs (min (α.abs + β.abs + 1) k)) (fun q hq ↦ mem_miPairs_iff_ml.2
        ((mem_miPairs_iff_ml.1 hq).trans (by omega)))
      (fun q ↦ YNormSq η (B'.Dab Wt s q.1 q.2 (B'.FM s W)))
    have h2 := sqrt_single_le (T := miPairs (α.abs + β.abs)) (q := (α, β))
      (mem_miPairs_iff_ml.2 le_rfl) (fun q ↦ B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g))
    have := mul_nonneg hC0 hK0
    gcongr
  -- `|α| = k`, `β = 0`
  obtain ⟨hαk, rfl⟩ := htop
  have hz : MI.abs 0 = 0 := FMAux.miabs_zero
  obtain ⟨K1, hK1, hb1⟩ := Dab_projMicro_ft_FM_le B Wt α 0
  obtain ⟨C1, -, hp1⟩ := pair_bound B Q Wt Hdd (α.abs + 1) (2 * (α.abs + MI.abs 0) + 9)
  obtain ⟨KR, hKR, hR⟩ := top_rest_le B Wt α
  obtain ⟨CR, hCR, hpR⟩ := pair_bound B Q Wt Hdd α.abs (2 * α.abs + 9)
  choose Cm hCm0 hCm using fun t : Fin 3 × Fin 5 × Fin 5 ↦
    top_ibp_le B Q Wt hQ α t.1 t.2.1 t.2.2 η
  choose KG hKG0 hKG using fun t : Fin 3 × Fin 5 ↦ Dab_projMacro_Gf_le B Wt (some t.1, t.2) 0 0
  choose KP hKP0 hKP using fun l : Fin 5 ↦ FMAux.Dab_basis_le B Wt l 0 0
  refine ⟨CR * KR + ∑ t, Cm t, fun B' hB' s hs W hW g hg hm ↦ ?_⟩
  rw [ite_eq_left ⟨hαk, rfl⟩]
  have hmin : min (α.abs + MI.abs 0 + 1) k = α.abs := by rw [hz]; omega
  rw [hmin, hz, add_zero]
  set Fm := B'.projMicro s (freeTransport (B'.FM s W)) with hFmd
  have hFm : Sm Fm := sm_projMicro_ft_FM B Wt hB' hs hW.1
  have hgD : IsPhaseRegular η (B'.Dab Wt s α 0 g) := B'.isPhaseRegular_Dab Wt hg hs α 0
  have hFMS : Sm (B'.FM s W) := FMAux.sm_FM B' s hW.1
  have hvS : Sm (freeTransport (B'.Dab Wt s α 0 (B'.FM s W))) :=
    sm_freeTransport_ml (FMAux.sm_Dab B' Wt s α 0 hFMS)
  set top : Fin 3 → Fin 5 → Vel 3 → ℝ := fun j i X ↦
    Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X with htop
  have htopc : ∀ j i, Continuous (top j i) := fun j i ↦
    (Wt.contDiff.continuous.pow _).mul (contDiff_dXL (contDiff_wT hW.1 _) _).continuous
  set R : PhaseFn := fun X V ↦ B'.Dab Wt s α 0 Fm X V -
    freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V +
    ∑ j : Fin 3, ∑ i : Fin 5, top j i X * B'.projMacro s (Gf (some j, i) (B', s)) X V with hRd
  have hRc : Continuous fun p : Vel 3 × Vel 3 ↦ R p.1 p.2 := by
    simp only [hRd]
    refine ((SpAux.continuous_Dab B' Wt s α 0 hFm).sub hvS.continuous).add
      (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦
        ((htopc j i).comp continuous_fst).mul (sm_projMacro_Gf B Wt _ hB' hs).continuous)
  have hRb : ∀ (X : Vel 3) V, |R X V| ≤ KR * (B'.Cs s X * (bracket X)⁻¹) *
      bracket (B'.Vring s X V) ^ (2 * α.abs + 9) * √(B'.M1 s X V) *
        √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) := hR B' hB' s hs W hW.1
  obtain ⟨Ia, -⟩ := hp1 B' hB' s hs W hW _ hgD (B'.Dab Wt s α 0 Fm) K1 hK1
    (SpAux.continuous_Dab B' Wt s α 0 hFm) (hb1 B' hB' s hs W hW.1)
  obtain ⟨Ir, hIr⟩ := hpR B' hB' s hs W hW _ hgD R KR hKR hRc hRb
  set m : Fin 3 → Fin 5 → Fin 5 → Vel 3 → ℝ := fun j i l X ↦ top j i X *
    pairV (Gf (some j, i) (B', s) X) (B'.basis l s X) *
      ∫ V, B'.Dab Wt s α 0 g X V * B'.basis l s X V with hmd
  have Im : ∀ j i l, Integrable fun X ↦ bracket X ^ η * m j i l X := fun j i l ↦
    (hCm (j, i, l) B' hB' s hs W hW g hg hm).1
  -- pointwise in `X`
  have hpt : ∀ X : Vel 3, bracket X ^ η * (∫ V, B'.Dab Wt s α 0 Fm X V * B'.Dab Wt s α 0 g X V) -
      bracket X ^ η * (∫ V, freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * B'.Dab Wt s α 0 g X V)
      = bracket X ^ η * (∫ V, R X V * B'.Dab Wt s α 0 g X V) - ∑ j : Fin 3, ∑ i : Fin 5, ∑ l : Fin
      5, bracket X ^ η * m j i l X := macro_transport_term_le_mt_hpt hb1 hKG hKP hB' hs hW hg rfl
      hFm rfl hRd hRc hRb hmd
  have Ib : Integrable fun X ↦ bracket X ^ η * (∫ V,
      freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V *
      B'.Dab Wt s α 0 g X V) := by
    have h := (Ia.sub Ir).add (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
        Im j i l)
    refine h.congr (Filter.Eventually.of_forall fun X ↦ ?_)
    have := hpt X
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith
  have ImS : Integrable fun X ↦ ∑ j : Fin 3, ∑ i : Fin 5, ∑ l : Fin 5, bracket X ^ η * m j i l X :=
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ Im j i l
  rw [← integral_sub Ia Ib, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub Ir ImS, integral_finsetSum _ fun j _ ↦ integrable_finsetSum Finset.univ
      fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ Im j i l]
  simp_rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum Finset.univ
      fun l _ ↦ Im _ i l, integral_finsetSum _ fun l _ ↦ Im _ _ l]
  set SY := √(∑ p ∈ miPairs α.abs, (YNormSq η (B'.Dab Wt s p.1 p.2 (B'.FM s W))).toReal)
  set SL := √(∑ q ∈ miPairs α.abs, (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal)
  have hSY : 0 ≤ SY := Real.sqrt_nonneg _
  have hSL : 0 ≤ SL := Real.sqrt_nonneg _
  have h1 : |∫ X, bracket X ^ η * ∫ V, R X V * B'.Dab Wt s α 0 g X V| ≤ CR * KR * SY * SL := by
    refine hIr.trans ?_
    have h2 := sqrt_single_le (T := miPairs α.abs) (q := (α, 0))
      (mem_miPairs_iff_ml.2 (by simp [hz])) (fun q ↦ B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g))
    have := mul_nonneg hCR hKR
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h2 : ∀ j i l, |∫ X, bracket X ^ η * m j i l X| ≤ Cm (j, i, l) * SY * SL := fun j i l ↦
    (hCm (j, i, l) B' hB' s hs W hW g hg hm).2
  calc |(∫ X, bracket X ^ η * ∫ V, R X V * B'.Dab Wt s α 0 g X V) -
        ∑ j : Fin 3, ∑ i : Fin 5, ∑ l : Fin 5, ∫ X, bracket X ^ η * m j i l X|
      ≤ |∫ X, bracket X ^ η * ∫ V, R X V * B'.Dab Wt s α 0 g X V| +
        ∑ j : Fin 3, ∑ i : Fin 5, ∑ l : Fin 5, |∫ X, bracket X ^ η * m j i l X| := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ CR * KR * SY * SL + ∑ j : Fin 3, ∑ i : Fin 5, ∑ l : Fin 5, Cm (j, i, l) * SY * SL :=
        add_le_add h1 (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun l _ ↦ h2 j i l)
    _ = _ := by
        rw [Fintype.sum_prod_type, add_mul, add_mul]
        simp only [Fintype.sum_prod_type, Finset.sum_mul]

end MacroTr

end Background

end KineticTheory.Implosion
