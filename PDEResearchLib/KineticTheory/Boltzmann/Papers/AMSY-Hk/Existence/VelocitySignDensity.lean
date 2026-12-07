import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.SignPartVelocity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.NegativePartApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.SmoothSignParts

/-! # Simultaneous smooth approximation of a velocity field's sign parts -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The real Euclidean space of dimension `3`. -/
local notation "V" => EuclideanSpace ℝ (Fin 3)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- If `0 ≤ s`, then `(BesselPotentialSpace.toL2 ℂ hs (J s w φ).val.toBessel : V → ℂ)` agrees with
the map `fun x => (bracket x ^ w * φ x : ℝ)` almost everywhere with respect to `volume`. -/
theorem weightedVelocityProfile_ofSchwartz (s w : ℝ) (hs : 0 ≤ s) (φ : S) :
    (BesselPotentialSpace.toL2 ℂ hs (J s w φ).val.toBessel : V → ℂ) =ᵐ[volume]
      fun x => (bracket x ^ w * φ x : ℝ) := by
  let ψ := φ.postcompCLM Complex.ofRealCLM
  let z := (weightedSchwartzCLM w φ).postcompCLM Complex.ofRealCLM
  have hz : SchwartzMap.smulLeftCLM ℂ (bracketWeight w) ψ = z := by
    ext x
    rw [smulLeftCLM_bracketWeight_apply]
    simp only [ψ, z, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      weightedSchwartzCLM_apply, Complex.real_smul, Complex.ofReal_mul]
  change (BesselPotentialSpace.toL2 ℂ hs
    (WeightedBesselPotentialSpace.ofSchwartz ψ : H s w 2).toBessel : V → ℂ) =ᵐ[volume] _
  rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz, hz, BesselPotentialSpace.toL2_ofSchwartz]
  filter_upwards [z.coeFn_toLp 2] with x hx
  simpa only [z, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    weightedSchwartzCLM_apply] using hx

/-- `bracket x ^ w * weightedSchwartzCLM (-w) φ x` equals `φ x`. -/
private theorem weightedSchwartz_apply_negWeight (w : ℝ) (φ : S) (x : V) :
    bracket x ^ w * weightedSchwartzCLM (-w) φ x = φ x := by
  rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos _), add_neg_cancel,
    Real.rpow_zero, one_mul]

/-- Assume `∀ n, 0 < ε n`, `ε` converges to `0` at infinity, and `q` converges to `r` at infinity.
Then the map `fun n => smoothPosPart (ε n) (q n)` converges to `max r 0` at infinity. -/
private theorem tendsto_smoothPosPart_of_tendsto {q ε : ℕ → ℝ} {r : ℝ}
    (hε : ∀ n, 0 < ε n) (hεt : Tendsto ε atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 r)) :
    Tendsto (fun n => smoothPosPart (ε n) (q n)) atTop (𝓝 (max r 0)) := by
  have hqt := hq.max (tendsto_const_nhds (x := (0 : ℝ)))
  have he : Tendsto (fun n => smoothPosPart (ε n) (q n) - max (q n) 0) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => 2 * ε n)
    · exact fun n => smoothPosPart_error_le (hε n) (q n)
    · simpa only [mul_zero] using hεt.const_mul 2
  simpa only [sub_add_cancel, zero_add] using he.add hqt

/-- The weighted Schwartz profiles converge to the real representative in the
fractional-difference seminorm. -/
private theorem weighted_profiles_converge_to_real_part {s w : ℝ}
    (hs₀ : 0 < s) (hs : s < 1) (U : Hᵣ s w) (F : V → ℝ)
    (hF : MemLp F 2 volume) (hRep : (BesselPotentialSpace.toL2 ℂ hs₀.le U.val.toBessel : V → ℂ)
      =ᵐ[volume] fun v => (F v : ℂ)) :
    ∃ f : ℕ → S,
      (∀ᵐ v ∂volume, Tendsto (fun n => weightedSchwartzCLM w (f n) v) atTop (𝓝 (F v))) ∧
      Tendsto (fun n => eLpNorm (fun v => weightedSchwartzCLM w (f n) v - F v) 2 volume)
        atTop (𝓝 0) ∧
      Tendsto (fun n => fracDiffENorm volume univ 2 s
        (fun v => weightedSchwartzCLM w (f n) v - F v)) atTop (𝓝 0) := by
  obtain ⟨y, hy, hyt⟩ := mem_closure_iff_seq_limit.mp
    ((WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) s w) U)
  choose f hf using hy
  let fₙ (n : ℕ) := weightedSchwartzCLM w (f n)
  have hY : Tendsto (fun n => (J s w (f n)).val) atTop (𝓝 U.val) :=
    (continuous_subtype_val.tendsto U).comp (hyt.congr fun n => (hf n).symm)
  have hfRep (n : ℕ) := weightedVelocityProfile_ofSchwartz s w hs₀.le (f n)
  have hFₙ (n : ℕ) : MemLp (fₙ n) 2 volume := (fₙ n).memLp 2 volume
  have hf' (n : ℕ) :
      (BesselPotentialSpace.toL2 ℂ hs₀.le (J s w (f n)).val.toBessel : V → ℂ)
        =ᵐ[volume] fun v => (fₙ n v : ℂ) :=
    (hfRep n).mono fun v hv => hv.trans (congrArg Complex.ofReal
      (weightedSchwartzCLM_apply w (f n) v).symm)
  obtain ⟨hL, hS⟩ := tendsto_real_velocity_profiles_of_weightedBessel hs₀ hs
    (fun n => (J s w (f n)).val) U.val (fun n => fₙ n) F hFₙ hF hf' hRep hY
  have hm := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hFₙ n).1) hF.1 hL
  obtain ⟨ns, hns, hp⟩ := hm.exists_seq_tendsto_ae
  exact ⟨f ∘ ns, hp, hL.comp hns.tendsto_atTop, hS.comp hns.tendsto_atTop⟩

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth approximations of the positive parts converge to the positive part of the limiting
profile in the indicated velocity seminorms. -/
private theorem limits_of_smoothPosPart_profiles {s : ℝ} {f : ℕ → V → ℝ} {F : V → ℝ}
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεt : Tendsto ε atTop (𝓝 0))
    (hf : ∀ n, AEStronglyMeasurable (f n) volume) (hF : MemLp F 2 volume)
    (hFs : fracDiffENorm volume univ 2 s F ≠ ⊤)
    (hfae : ∀ᵐ v ∂volume, Tendsto (fun n => f n v) atTop (𝓝 (F v)))
    (hL : Tendsto (fun n => eLpNorm (f n - F) 2 volume) atTop (𝓝 0))
    (hS : Tendsto (fun n => fracDiffENorm volume univ 2 s (f n - F)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun v => smoothPosPart (ε n) (f n v) - max (F v) 0)
      2 volume) atTop (𝓝 0) ∧
    Tendsto (fun n => fracDiffENorm volume univ 2 s
      (fun v => smoothPosPart (ε n) (f n v) - max (F v) 0)) atTop (𝓝 0) := by
  have hp (n : ℕ) : LipschitzWith 1 (smoothPosPart (ε n)) := lipschitzWith_smoothPosPart (hε n)
  have hq : LipschitzWith 1 (fun r : ℝ => max r 0) := LipschitzWith.id.max_const _
  have hpoint : ∀ᵐ v ∂volume,
      Tendsto (fun n => smoothPosPart (ε n) (f n v)) atTop (𝓝 (max (F v) 0)) :=
    hfae.mono fun _ ht => tendsto_smoothPosPart_of_tendsto hε hεt ht
  have h0 (n : ℕ) : smoothPosPart (ε n) 0 = 0 :=
    smoothPosPart_eq_zero (hε n) (hε n).le
  constructor
  · exact tendsto_eLpNorm_comp_of_ae_approximation (X := V) (ν := volume)
      (f := f) (g := F) (p := smoothPosPart ∘ ε) (q := fun r => max r 0)
      hp hq h0 (max_self (0 : ℝ)) hpoint hf hF hL
  · exact tendsto_fracDiffENorm_comp_of_ae_approximation (d := 3) (s := s)
      (f := f) (g := F) (p := smoothPosPart ∘ ε) (q := fun r => max r 0)
      hp hq hpoint hf hF.1 hFs hS

set_option maxHeartbeats 480000 in
/-- The positive velocity part has a weighted Sobolev representative whose weighted $L^2$
realization is the positive part of the limiting profile. -/
private theorem exists_smooth_positive_velocity_limit {s w : ℝ}
    (hs₀ : 0 < s) (hs : s < 1) {f : ℕ → S} {F : V → ℝ} {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hεt : Tendsto ε atTop (𝓝 0))
    (hF : MemLp (fun v => bracket v ^ w * F v) 2 volume)
    (hFs : fracDiffENorm volume univ 2 s (fun v => bracket v ^ w * F v) ≠ ⊤)
    (hfae : ∀ᵐ v ∂volume,
      Tendsto (fun n => weightedSchwartzCLM w (f n) v) atTop (𝓝 (bracket v ^ w * F v)))
    (hL : Tendsto (fun n => eLpNorm (fun v => weightedSchwartzCLM w (f n) v -
      bracket v ^ w * F v) 2 volume) atTop (𝓝 0))
    (hS : Tendsto (fun n => fracDiffENorm volume univ 2 s
      (fun v => weightedSchwartzCLM w (f n) v - bracket v ^ w * F v)) atTop (𝓝 0)) :
    let p (n : ℕ) := weightedSchwartzCLM (-w)
      (smoothPositiveSchwartz (hε n) (weightedSchwartzCLM w (f n)))
    ∃ U : Hᵣ s w, Tendsto (fun n => J s w (p n)) atTop (𝓝 U) ∧
      (BesselPotentialSpace.toL2 ℂ hs₀.le U.val.toBessel : V → ℂ) =ᵐ[volume]
        (fun v => (bracket v ^ w * max (F v) 0 : ℝ)) := by
  intro p
  let Fw (v : V) := bracket v ^ w * F v
  let Fp (v : V) := max (Fw v) 0
  let fw (n : ℕ) := weightedSchwartzCLM w (f n)
  have hEq (v : V) : bracket v ^ w * max (F v) 0 = Fp v := by
    rw [mul_max_of_nonneg _ _ (bracket_rpow_nonneg _ _), mul_zero]
  have hFp : MemLp Fp 2 volume := hF.pos_part
  have hFs' : fracDiffENorm volume univ 2 s Fp ≠ ⊤ := by
    have hLip : LipschitzWith 1 (fun x : ℝ => max x 0) := LipschitzWith.id.max_const _
    have hFin : fracDiffENorm volume univ 2 s Fw ≠ ⊤ := hFs
    refine ne_top_of_le_ne_top hFin
      ((fracDiffENorm_le_mul_of_norm_sub_le (f := Fp) (g := Fw) (C := 1) ?_).trans_eq (one_mul _))
    intro x y
    simpa only [Fp, NNReal.coe_one, one_mul, id_eq] using hLip.norm_sub_le (Fw x) (Fw y)
  obtain ⟨U, hU⟩ := exists_real_weightedBessel_of_fracDiff (w := w) hs₀ hs
    (F := fun v => max (F v) 0) (by simpa only [hEq] using hFp) (by simpa only [hEq] using hFs')
  obtain ⟨hpL, hpS⟩ := limits_of_smoothPosPart_profiles hε hεt
    (fun n => (fw n).continuous.aestronglyMeasurable) hF hFs hfae hL hS
  have hpEq (n : ℕ) (v : V) : bracket v ^ w * p n v = smoothPosPart (ε n) (fw n v) := by
    rw [show p n = weightedSchwartzCLM (-w) (smoothPositiveSchwartz (hε n) (fw n)) from rfl,
      weightedSchwartz_apply_negWeight, smoothPositiveSchwartz_apply]
  have h' : Tendsto (fun n => (J s w (p n)).val) atTop (𝓝 U.val) := by
    refine tendsto_weightedBessel_of_real_velocity_profiles hs₀ hs
      (fun n => (J s w (p n)).val) U.val (fun n v => bracket v ^ w * p n v) Fp
      (fun n => by simpa only [← weightedSchwartzCLM_apply] using
        (weightedSchwartzCLM w (p n)).memLp 2 volume)
      hFp (fun n => weightedVelocityProfile_ofSchwartz s w hs₀.le (p n))
      (by simpa only [hEq] using hU) ?_ ?_
    · have hfun (n : ℕ) : (fun v => bracket v ^ w * p n v) - Fp =
          fun v => smoothPosPart (ε n) (fw n v) - Fp v := by
        funext v
        exact congrArg (· - Fp v) (hpEq n v)
      simpa only [hfun, Fp, Fw, fw] using hpL
    · have hfun (n : ℕ) : (fun v => bracket v ^ w * p n v) - Fp =
          fun v => smoothPosPart (ε n) (fw n v) - Fp v := by
        funext v
        exact congrArg (· - Fp v) (hpEq n v)
      simpa only [hfun, Fp, Fw, fw] using hpS
  exact ⟨U, Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr h', hU⟩

/-- Both real sign parts have simultaneous Schwartz approximations
with disjoint signs in the high velocity weight of the collision form. -/
theorem exists_disjoint_schwartz_of_signed_velocity_parts {s w : ℝ}
    (hs₀ : 0 < s) (hs : s < 1) (u : Hᵣ s w) (F : V → ℝ)
    (hF : MemLp (fun v => bracket v ^ w * F v) 2 volume)
    (hRep : (BesselPotentialSpace.toL2 ℂ hs₀.le u.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (bracket v ^ w * F v : ℝ)) :
    ∃ (P Q : Hᵣ s w) (p q : ℕ → S),
      (∀ n v, 0 ≤ p n v ∧ q n v ≤ 0 ∧ p n v * q n v = 0) ∧
      Tendsto (fun n => J s w (p n)) atTop (𝓝 P) ∧
      Tendsto (fun n => J s w (q n)) atTop (𝓝 Q) ∧
      ((BesselPotentialSpace.toL2 ℂ hs₀.le P.val.toBessel : V → ℂ) =ᵐ[volume]
        fun v => (bracket v ^ w * max (F v) 0 : ℝ)) ∧
      ((BesselPotentialSpace.toL2 ℂ hs₀.le Q.val.toBessel : V → ℂ) =ᵐ[volume]
        fun v => (bracket v ^ w * min (F v) 0 : ℝ)) := by
  obtain ⟨_, _, hFn⟩ := weightedBessel_norm_sq_le_fracDiff (b := w) hs₀ hs
  have hFs := (hFn hF u.val hRep).1
  obtain ⟨f, hfae, hL, hS⟩ := weighted_profiles_converge_to_real_part hs₀ hs u _ hF hRep
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨P, hP, hPre⟩ := exists_smooth_positive_velocity_limit (f := f) (F := F)
    hs₀ hs hε hεt hF hFs hfae hL hS
  have he (n : ℕ) (v : V) : weightedSchwartzCLM w (-f n) v - bracket v ^ w * (-F v) =
      -(weightedSchwartzCLM w (f n) v - bracket v ^ w * F v) := by
    simp only [map_neg, neg_apply, mul_neg]; ring
  have hFneg : MemLp (fun v => bracket v ^ w * (-F v)) 2 volume := by
    exact hF.neg.ae_eq (ae_of_all _ fun v => (mul_neg _ _).symm)
  have hFsneg : fracDiffENorm volume univ 2 s (fun v => bracket v ^ w * (-F v)) ≠ ⊤ := by
    simpa only [mul_neg, ← Pi.neg_def, fracDiffENorm_neg] using hFs
  obtain ⟨Q, hQ, hQre⟩ := exists_smooth_positive_velocity_limit
    (f := fun n => -f n) (F := fun v => -F v) hs₀ hs hε hεt hFneg hFsneg
      (hfae.mono fun _ hv => by simpa only [map_neg, neg_apply, mul_neg] using hv.neg)
      (by simpa only [he, ← Pi.neg_def, eLpNorm_neg] using hL)
      (by simpa only [he, ← Pi.neg_def, fracDiffENorm_neg] using hS)
  let p (n : ℕ) := weightedSchwartzCLM (-w)
    (smoothPositiveSchwartz (hε n) (weightedSchwartzCLM w (f n)))
  let q₀ (n : ℕ) := weightedSchwartzCLM (-w)
    (smoothPositiveSchwartz (hε n) (weightedSchwartzCLM w (-f n)))
  refine ⟨P, -Q, p, fun n => -q₀ n, ?_, hP, ?_, hPre, ?_⟩
  · intro n v
    let p₁ := smoothPositiveSchwartz (hε n) (weightedSchwartzCLM w (f n)) v
    let q₁ := smoothPositiveSchwartz (hε n) (weightedSchwartzCLM w (-f n)) v
    obtain ⟨hp, _, hpq⟩ := smoothSchwartzSignParts (hε n) (weightedSchwartzCLM w (f n)) v
    have hp₁ : 0 ≤ p₁ := hp
    have hq₁ : 0 ≤ q₁ := smoothPosPart_nonneg (hε n) _
    have hpq₁ : p₁ * -q₁ = 0 := by
      simpa only [p₁, q₁, map_neg, neg_apply] using hpq
    have hw := bracket_rpow_nonneg v (-w)
    have hp' : p n v = bracket v ^ (-w) * p₁ := weightedSchwartzCLM_apply _ _ _
    have hq' : (-q₀ n) v = -(bracket v ^ (-w) * q₁) := by
      rw [neg_apply]
      exact congrArg Neg.neg (weightedSchwartzCLM_apply _ _ _)
    rw [hp', hq']
    refine ⟨mul_nonneg hw hp₁, neg_nonpos.mpr (mul_nonneg hw hq₁), ?_⟩
    calc _ = (bracket v ^ (-w)) ^ 2 * (p₁ * -q₁) := by ring
      _ = 0 := by rw [hpq₁, mul_zero]
  · simpa only [q₀, map_neg] using hQ.neg
  · change (BesselPotentialSpace.toL2 ℂ hs₀.le
      (WeightedBesselPotentialSpace.toBesselₗ V ℂ s w 2 (-(Q.val))) : V → ℂ) =ᵐ[volume] _
    rw [map_neg, map_neg]
    change (-(BesselPotentialSpace.toL2 ℂ hs₀.le Q.val.toBessel) : Lp ℂ 2 volume) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_neg (BesselPotentialSpace.toL2 ℂ hs₀.le Q.val.toBessel), hQre]
      with v hv hq
    rw [hv, Pi.neg_apply, hq, ← Complex.ofReal_neg, ← mul_neg]
    have hmin : -max (-F v) 0 = min (F v) 0 := by
      rcases le_total (F v) 0 with h | h
      · rw [max_eq_left (neg_nonneg.mpr h), neg_neg, min_eq_left h]
      · rw [max_eq_right (neg_nonpos.mpr h), neg_zero, min_eq_right h]
    rw [hmin]

end KineticTheory.Boltzmann.AMSY
