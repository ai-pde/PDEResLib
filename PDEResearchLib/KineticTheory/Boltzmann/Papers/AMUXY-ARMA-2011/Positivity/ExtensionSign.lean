import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.WeightedSignApproximation

/-! # The Section 5 collision sign on the continuous velocity extension -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

private theorem tendsto_bilinear_apply {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] H →L[ℝ] ℝ) {f : ℕ → E} {g : ℕ → H} {x : E} {y : H}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun n => B (f n) (g n)) atTop (𝓝 (B x y)) :=
  (((B.continuous.comp continuous_fst).clm_apply continuous_snd).tendsto (x, y)).comp
    (hf.prodMk_nhds hg)

private theorem extension_disjoint_sign_le_zero
    {K : CollisionKernel 3} {s γ ρ κ T t w z : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (ht : t ∈ Icc 0 T)
    (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s z h) =
      modifiedWeakCollision K ρ κ t f g h)
    (u : L²) (hu : 0 ≤ᵐ[volume] (u : V → ℝ))
    (P N : S) (hNc : HasCompactSupport (N : V → ℝ))
    (hSign : ∀ v, 0 ≤ P v ∧ N v ≤ 0 ∧ P v * N v = 0) :
    Γ u (jH s w P) (jH s z N) ≤ 0 := by
  let f (v : V) := max (u v) 0
  have hm : Measurable f := (Lp.stronglyMeasurable u).measurable.max measurable_const
  have hfu : (u : V → ℝ) =ᵐ[volume] f := hu.mono fun v hv => (max_eq_left hv).symm
  have hf₂ : MemLp f 2 volume := (Lp.memLp u).ae_eq hfu
  have he : hf₂.toLp f = u := Lp.ext (hf₂.coeFn_toLp.trans hfu.symm)
  let j := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp
    ((show DenseRange j from SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top) u)
  choose F hF using ha
  have hFu : Tendsto (fun n => (F n).toLp 2 volume) atTop (𝓝 (hf₂.toLp f)) :=
    he.symm ▸ hlim.congr (fun n => (hF n).symm)
  have hCut := tendsto_modifiedCutoffWeakCollision_eq_extension hK hβ hκ hT₀ hT ht Γ hΓ
    hm P.continuous.measurable hf₂ (P.memLp 2 volume) (jH s w P) N hNc F (fun _ => P)
    hFu tendsto_const_nhds (by simpa only [sub_self, eLpNorm_zero] using tendsto_const_nhds)
  rw [he] at hCut
  exact le_of_tendsto hCut (Eventually.of_forall fun η =>
    modifiedCutoffWeakCollision_disjoint_sign_le_zero (K.angularTruncation η)
      ρ κ t (fun _ => le_max_right _ _) (fun v => (hSign v).1) (fun v => (hSign v).2.1)
      (fun v => (hSign v).2.2))

/-- The positive-to-negative pairing is nonpositive on the continuous
collision extension at either branch's polynomial weights. -/
theorem exists_modified_extension_sign_parts_le_zero
    {K : CollisionKernel 3} {s γ ρ κ T t w z W r b M : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (ht : t ∈ Icc 0 T)
    (hb : 0 ≤ b) (hγ : s + γ / 2 ≤ b) (hr : 0 ≤ r) (hW : 0 ≤ W)
    (hrW : γ / 2 - -r = W) (hw : w ≤ W) (hz : z ≤ W)
    (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s z h) =
      modifiedWeakCollision K ρ κ t f g h)
    (u : L²) (hu : 0 ≤ᵐ[volume] (u : V → ℝ))
    {g : V → ℝ} (hg : Measurable g)
    (hG : WeightedVelocitySobolevBound s b (fun v => bracket v ^ r * g v) M) :
    ∃ (up un : L²) (U Z : Hᵣ s W), (up : V → ℝ) =ᵐ[volume] (fun v => max (g v) 0) ∧
      (un : V → ℝ) =ᵐ[volume] (fun v => min (g v) 0) ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp up : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      Z.1.toDistribution = ((LpComplexification.ofRealLp un : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      Γ u (velocitySobolevInclusion le_rfl hw U) (velocitySobolevInclusion le_rfl hz Z) ≤ 0 := by
  obtain ⟨P, N, up, un, U, Z, hNc, hSign, hup, hun, hU, hZ, hP, hN⟩ :=
    exists_weighted_compact_sign_approximation hK hb hγ hr hW hrW hg hG
  let Lw := velocitySobolevInclusion (a := s) le_rfl hw
  let Lz := velocitySobolevInclusion (a := s) le_rfl hz
  have hP' : Tendsto (fun n => jH s w (P n)) atTop (𝓝 (Lw U)) :=
    ((Lw.continuous.tendsto U).comp hP).congr fun n =>
      velocitySobolevInclusion_ofRealSchwartz le_rfl hw (P n)
  have hN' : Tendsto (fun n => jH s z (N n)) atTop (𝓝 (Lz Z)) :=
    ((Lz.continuous.tendsto Z).comp hN).congr fun n =>
      velocitySobolevInclusion_ofRealSchwartz le_rfl hz (N n)
  have hlim : Tendsto (fun n => Γ u (jH s w (P n)) (jH s z (N n))) atTop
      (𝓝 (Γ u (Lw U) (Lz Z))) :=
    tendsto_bilinear_apply (Γ u) hP' hN'
  have hsign (n : ℕ) : Γ u (jH s w (P n)) (jH s z (N n)) ≤ 0 :=
    extension_disjoint_sign_le_zero hK hβ hκ hT₀ hT ht Γ hΓ u hu (P n) (N n) (hNc n) (hSign n)
  exact ⟨up, un, U, Z, hup, hun, hU, hZ, le_of_tendsto hlim (Eventually.of_forall hsign)⟩

end KineticTheory.Boltzmann.AMUXY.ARMA
