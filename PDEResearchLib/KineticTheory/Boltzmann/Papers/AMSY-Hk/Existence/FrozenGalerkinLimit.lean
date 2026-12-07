import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedViscousBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidUniformBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GalerkinModes

/-! # Constructing the bounded frozen solution of Lemma 7.1 -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The weighted jet space `WeightedJet s m k`. -/
local notation "J[" s "," m "," k "]" => WeightedJet s m k
/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `[s, m₀, k]`. -/
local instance instFrozenGalerkinRealNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup Y[s, m₀, k] := (WeightedJet.realSubmodule s m₀ k).normedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `[s, m₀, k]`. -/
local instance instFrozenGalerkinRealInner (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ Y[s, m₀, k] := WeightedJet.realSubmoduleInnerProductSpace s m₀ k

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous removal of the spatial projection and velocity
viscosity retains the forward energy of Lemma 7.1. -/
theorem exists_frozen_galerkin_limit {K : CollisionKernel 3}
    {s γ T lam k α β δ C D : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ)))
    (Q : ProjectedVelocityCollision K m₀ k)
    (hlam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (hT : 0 < T) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hβ : 0 < β) (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D)
    (hC : CollisionEnergyDissipationBound K hs₀.le γ k δ α β C m₀)
    (g : ℝ → J[0, m₀, k]) (G : ℝ → J[s, m₀, k + γ / 2])
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hG : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hgG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameTopCoeffs (G t) ∧
      (g t).IsReal ∧ (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (f₀ : J[0, m₀, k]) (hf₀ : f₀.IsReal) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
    (∀ (g : J[0, m₀, k]) (G U : J[s, m₀, k + γ / 2]),
      g.SameTopCoeffs G → G.IsReal → ∀ (A : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P →
        (∑ n ∈ A, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
          g.perturbation (fun _ => stdMaxwellian 3)).re ≤
          α / 2 * (E U).energy + α / 256 * (E G).energy + D * g.energy) →
    let r (t : ℝ) := 2 * C * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2)
    let b (t : ℝ) := α / 256 * (E (G t)).energy + D * (g t).energy
    let M := Real.exp (∫ τ in 0..T, r τ) * (f₀.energy / 2 + ∫ τ in 0..T, b τ)
    let ν := volume.restrict (Ioo 0 T)
    ∃ (f : ℝ → J[0, m₀, k]) (F : ℝ → J[s, m₀, k + γ / 2]),
      FrozenWeakEquation K T g f f₀ ∧ MemLp f ⊤ ν ∧ MemLp F 2 ν ∧ (∀ t, (f t).IsReal) ∧
      (∀ᵐ t ∂ν, (f t).SameTopCoeffs (F t) ∧ (f t).energy / 2 ≤ M) ∧
      (∫ t, α / 2 * (E (F t)).energy + β * (F t).energy ∂ν) ≤ M := by
  intro E hSource r b M ν
  have hlow : k ≤ k + γ / 2 := le_add_of_nonneg_right (by positivity)
  have hhigh : k + γ / 2 ≤ k + 3 * m₀ := add_le_add (le_refl k) hm
  have hw₀ : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s), commonWeight_le m₀ k none]
  let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
    (by norm_num) (le_add_of_nonneg_right (by positivity))
  let J := realPhaseInclusion m₀ hs.le hhigh
  let L := realPhaseInclusion m₀ hs₀.le hlow
  have hfamily (j : ℕ) := exists_projected_viscous_with_energy_bound
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hm (galerkinModes j)
    (fun _ hn => neg_mem_galerkinModes hn) (zero_mem_galerkinModes j) hr Q hlam
    hT (galerkinViscosity_pos j) hδ hα hβ.le hC₀ hD₀ hC g G hg hG hgG f₀ hf₀
    (fun g G U hg hG P hP => hSource g G U hg hG (galerkinModes j) P hP)
  choose v hv hVE hVD hEq using hfamily
  let V (j : ℕ) (t : ℝ) := J (v j t).val
  have hV (j : ℕ) : MemLp (V j) 2 ν := by
    let A := (realFiniteFourierSpace 1 m₀ (k + 3 * m₀) (galerkinModes j)).subtypeL
    exact (J.comp A).comp_memLp' (hv j)
  let u (j : ℕ) := (hV j).toLp (V j)
  have hU (j : ℕ) : (fun t => timeL2Value (E := Y[s, m₀, k + γ / 2]) (u j) t) =ᵐ[ν] V j :=
    (hV j).coeFn_toLp
  have hL (j : ℕ) : ∀ᵐ t ∂ν,
      (timeL2Value (E := Y[0, m₀, k]) (L.compLpL 2 ν (u j)) t).val = I (v j t).val.val := by
    filter_upwards [hU j, L.coeFn_compLpL (u j)] with t ht hLt
    have h : (L.compLpL 2 ν (u j) t).val = (L (V j t)).val :=
      congrArg Subtype.val (hLt.trans (congrArg L ht))
    exact h.trans (WeightedJet.inclusion_comp_apply hs₀.le hs.le hlow hhigh _)
  have hM : 0 ≤ M := by
    have he := (hVE 0)
    have hν : ν ≠ 0 := by
      intro hh
      have h := congrArg (fun m : Measure ℝ => m univ) hh
      simp [ν, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le.mpr hT] at h
    letI : NeBot (ae ν) := ae_neBot.mpr hν
    obtain ⟨t, ht⟩ := he.exists
    exact (div_nonneg (adjoint_energy_nonneg _) (by norm_num)).trans ht
  refine frozen_weak_limit_with_energy (lam := lam) hK hk hkin hs₀.le hs hγ.le hγ₁ hw₀
    (div_nonneg hα (by norm_num)) hβ hM g f₀ hg tendsto_galerkinViscosity u ?_ ?_ ?_
  · intro j
    filter_upwards [hU j, hVE j] with t ht hEt
    change u j t = V j t at ht
    rw [ht]
    have hj : (L (V j t)).val = I (v j t).val.val :=
      WeightedJet.inclusion_comp_apply hs₀.le hs.le hlow hhigh (v j t).val.val
    exact (congrArg (fun f : J[0, m₀, k] => f.energy / 2) hj).le.trans hEt
  · intro j
    refine le_trans ?_ (hVD j)
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hU j] with t ht
    change u j t = V j t at ht
    rw [ht]
    rfl
  · intro n
    filter_upwards [eventually_mem_galerkinModes n] with j hj φ η hη hηT
    have hEq' := hEq j n hj φ η hη hηT
    refine (integral_congr_ae ((hL j).mono fun t ht => congrArg (fun x : J[0, m₀, k] =>
      separatedAdjointResidual K (galerkinViscosity j) lam (g t) x n φ (η t) (deriv η t))
        ht)).trans hEq'

end KineticTheory.Boltzmann.AMSY
