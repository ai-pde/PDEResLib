import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.HolderClasses
import PDEResLib.EllipticRegularity.Parabolic.Schauder.ClassicalSolutions
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderTwoBound

/-!
# Bounds in the parabolic Hölder class of the order `2 + α`

The predicate `ParabolicHolderTwoBound α M u S` bounds `u`, `Du`, `D²u` and `∂ₜu` on a set `S` of
the space-time and their `α`-Hölder seminorms for the parabolic distance. It is stable under sums,
pointwise limits of the derivatives, and changes of the space variables of class `C^{2,α}`. On
`J × S`, with a set `J` of times, the bounds follow from bounds near the points of a compact set in
space, which are uniform in time.

## Main definitions

* `ParabolicHolderTwoBound α M u S`: the bounds in `C^{2+α,1+α/2}`.

## Main results

* `IsC21On.comp_space`: changes of the space variables preserve the class `C^{2,1}`.
* `exists_parabolicHolderTwoBound_comp`: the bounds after a change of the space variables.
* `exists_parabolicHolderBound_of_cover`, `exists_parabolicHolderTwoBound_of_cover`: patching.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {α M N : ℝ} {u v : ℝ × E → F}
  {S T U : Set (ℝ × E)}

/-- The function `u` and its derivatives `Du`, `D²u` and `∂ₜu` are bounded by `M` and `α`-Hölder
with the factor `M` for the parabolic distance on `S`. -/
structure ParabolicHolderTwoBound (α M : ℝ) (u : ℝ × E → F) (S : Set (ℝ × E)) : Prop where
  /-- The bound of the function. -/
  zero : ParabolicHolderBound α M u S
  /-- The bound of the spatial differential. -/
  one : ParabolicHolderBound α M (spaceFDeriv u) S
  /-- The bound of the second spatial differential. -/
  two : ParabolicHolderBound α M (spaceFDeriv (spaceFDeriv u)) S
  /-- The bound of the time derivative. -/
  time : ParabolicHolderBound α M (timeDeriv u) S

/-- The bounds pass to smaller sets and larger constants. -/
theorem ParabolicHolderTwoBound.mono (h : ParabolicHolderTwoBound α M u S) (hTS : T ⊆ S)
    (hMN : M ≤ N) : ParabolicHolderTwoBound α N u T :=
  ⟨HolderBound.mono (X := ParabolicSpace E) h.zero hTS hMN,
    HolderBound.mono (X := ParabolicSpace E) h.one hTS hMN,
    HolderBound.mono (X := ParabolicSpace E) h.two hTS hMN,
    HolderBound.mono (X := ParabolicSpace E) h.time hTS hMN⟩

/-- Functions which agree on an open set have the same bounds. -/
theorem ParabolicHolderTwoBound.congr (h : ParabolicHolderTwoBound α M u U) (hU : IsOpen U)
    (hvu : EqOn v u U) : ParabolicHolderTwoBound α M v U :=
  have h1 := spaceFDeriv_congr hU hvu
  ⟨HolderBound.congr (X := ParabolicSpace E) h.zero hvu,
    HolderBound.congr (X := ParabolicSpace E) h.one h1,
    HolderBound.congr (X := ParabolicSpace E) h.two (spaceFDeriv_congr hU h1),
    HolderBound.congr (X := ParabolicSpace E) h.time (timeDeriv_congr hU hvu)⟩

/-- The derivatives of the zero function. -/
theorem derivatives_zero : (timeDeriv fun _ : ℝ × E ↦ (0 : F)) = (fun _ ↦ 0) ∧
    (spaceFDeriv fun _ : ℝ × E ↦ (0 : F)) = (fun _ ↦ 0) ∧
    spaceFDeriv (spaceFDeriv fun _ : ℝ × E ↦ (0 : F)) = fun _ ↦ 0 := by
  have h1 : (spaceFDeriv fun _ : ℝ × E ↦ (0 : F)) = fun _ ↦ 0 :=
    funext fun z ↦ fderiv_const_apply _
  refine ⟨funext fun z ↦ deriv_const _ _, h1, ?_⟩
  rw [h1]
  exact funext fun z ↦ fderiv_const_apply _

omit [NormedSpace ℝ E] in
/-- Constant functions of norm zero. -/
private theorem holderBound_const_zero {G : Type*} [NormedAddCommGroup G] {v : G} (hv : ‖v‖ = 0)
    (S : Set (ℝ × E)) : ParabolicHolderBound α 0 (fun _ : ℝ × E ↦ v) S :=
  HolderBound.mono (X := ParabolicSpace E) (holderBound_const v) Subset.rfl hv.le

/-- The bounds of the zero function. -/
theorem parabolicHolderTwoBound_zero (S : Set (ℝ × E)) :
    ParabolicHolderTwoBound α 0 (fun _ : ℝ × E ↦ (0 : F)) S := by
  obtain ⟨h1, h2, h3⟩ := derivatives_zero (E := E) (F := F)
  refine ⟨holderBound_const_zero norm_zero S, ?_, ?_, ?_⟩
  · rw [h2]
    exact holderBound_const_zero ContinuousLinearMap.opNorm_zero S
  · rw [h3]
    exact holderBound_const_zero ContinuousLinearMap.opNorm_zero S
  · rw [h1]
    exact holderBound_const_zero norm_zero S

/-- Bounds of the function and its derivatives with different constants. -/
theorem ParabolicHolderTwoBound.exists_of_bounds {M₀ M₁ M₂ M₃ : ℝ}
    (h0 : ParabolicHolderBound α M₀ u S) (h1 : ParabolicHolderBound α M₁ (spaceFDeriv u) S)
    (h2 : ParabolicHolderBound α M₂ (spaceFDeriv (spaceFDeriv u)) S)
    (h3 : ParabolicHolderBound α M₃ (timeDeriv u) S) :
    ∃ K, ParabolicHolderTwoBound α K u S := by
  have k0 := HolderBound.nonneg (X := ParabolicSpace E) h0
  have k1 := HolderBound.nonneg (X := ParabolicSpace E) h1
  have k2 := HolderBound.nonneg (X := ParabolicSpace E) h2
  have k3 := HolderBound.nonneg (X := ParabolicSpace E) h3
  exact ⟨M₀ + M₁ + M₂ + M₃,
    HolderBound.mono (X := ParabolicSpace E) h0 Subset.rfl (by linarith),
    HolderBound.mono (X := ParabolicSpace E) h1 Subset.rfl (by linarith),
    HolderBound.mono (X := ParabolicSpace E) h2 Subset.rfl (by linarith),
    HolderBound.mono (X := ParabolicSpace E) h3 Subset.rfl (by linarith)⟩

/-- **The bounds of linear combinations.** -/
theorem ParabolicHolderTwoBound.add_smul (hU : IsOpen U) (hu : IsC21On u U) (hv : IsC21On v U)
    (h : ParabolicHolderTwoBound α M u U) (h' : ParabolicHolderTwoBound α N v U) (k : ℝ) :
    ParabolicHolderTwoBound α (M + |k| * N) (fun z ↦ u z + k • v z) U := by
  obtain ⟨-, h1, h2, h3⟩ := hu.add_smul hU hv k
  exact ⟨HolderBound.add (X := ParabolicSpace E) h.zero
      (HolderBound.const_smul (X := ParabolicSpace E) h'.zero k),
    HolderBound.congr (X := ParabolicSpace E) (HolderBound.add (X := ParabolicSpace E) h.one
      (HolderBound.const_smul (X := ParabolicSpace E) h'.one k)) h2,
    HolderBound.congr (X := ParabolicSpace E) (HolderBound.add (X := ParabolicSpace E) h.two
      (HolderBound.const_smul (X := ParabolicSpace E) h'.two k)) h3,
    HolderBound.congr (X := ParabolicSpace E) (HolderBound.add (X := ParabolicSpace E) h.time
      (HolderBound.const_smul (X := ParabolicSpace E) h'.time k)) h1⟩

/-- Parabolic Hölder bounds on an open set give continuity. -/
theorem ParabolicHolderBound.continuousOn {E G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup G] {w : ℝ × E → G} {U : Set (ℝ × E)} (hw : ParabolicHolderBound α M w U)
    (hα : 0 < α) (hU : IsOpen U) : ContinuousOn w U :=
  LocParabolicHolderOn.continuousOn (HolderBound.locHolderOn (X := ParabolicSpace E) hw hU) hα

/-- Functions with bounds in `C^{2+α,1+α/2}` whose derivatives exist are of class `C^{2,1}`. -/
theorem ParabolicHolderTwoBound.isC21On {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : ℝ × E → G} {U : Set (ℝ × E)} (hw : ParabolicHolderTwoBound α M w U) (hα : 0 < α)
    (hU : IsOpen U) (ht : ∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ w (s, z.2)) z.1)
    (hx : ∀ z ∈ U, ContDiffAt ℝ 2 (fun y ↦ w (z.1, y)) z.2) : IsC21On w U where
  differentiableAt_time := ht
  differentiableAt_space z hz := (hx z hz).differentiableAt two_ne_zero
  differentiableAt_spaceFDeriv z hz :=
    ((hx z hz).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  continuousOn := ParabolicHolderBound.continuousOn hw.zero hα hU
  continuousOn_timeDeriv := ParabolicHolderBound.continuousOn hw.time hα hU
  continuousOn_spaceFDeriv := ParabolicHolderBound.continuousOn hw.one hα hU
  continuousOn_spaceFDeriv_two := ParabolicHolderBound.continuousOn hw.two hα hU

omit [NormedSpace ℝ E] in
/-- Hölder functions of the space variables are Hölder functions in space-time. -/
theorem _root_.PDEResLib.HolderBound.comp_snd {G : Type*} [NormedAddCommGroup G] {g : E → G}
    {B : Set E} (h : HolderBound α M g B) (hα : 0 ≤ α) (J : Set ℝ) :
    ParabolicHolderBound α M (fun z : ℝ × E ↦ g z.2) (J ×ˢ B) := by
  refine ⟨h.nonneg, fun z hz ↦ h.norm_le _ hz.2, fun y hy z hz ↦ ?_⟩
  refine (h.norm_sub_le _ hy.2 _ hz.2).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  exact Real.rpow_le_rpow dist_nonneg (le_max_right _ _) hα

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- Changes of the space variables are Lipschitz for the parabolic distance. -/
theorem parabolicDist_comp_space_le {Φ : E → E'} {B : Set E} {L : ℝ} (hL : 0 ≤ L)
    (hΦL : ∀ x ∈ B, ∀ y ∈ B, dist (Φ x) (Φ y) ≤ L * dist x y) {y z : ℝ × E} (hy : y.2 ∈ B)
    (hz : z.2 ∈ B) :
    parabolicDist (y.1, Φ y.2) (z.1, Φ z.2) ≤ (1 + L) * parabolicDist y z := by
  have h0 := parabolicDist_nonneg y z
  refine max_le ?_ ?_
  · have h1 : √|y.1 - z.1| ≤ parabolicDist y z := le_max_left _ _
    exact h1.trans (le_mul_of_one_le_left h0 (by linarith))
  · have h1 : dist y.2 z.2 ≤ parabolicDist y z := le_max_right _ _
    exact (hΦL _ hy _ hz).trans (mul_le_mul (by linarith) h1 dist_nonneg (by linarith))

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- The bound after a Lipschitz change of the space variables. -/
theorem ParabolicHolderBound.comp_space {G : Type*} [NormedAddCommGroup G] {g : ℝ × E' → G}
    {J : Set ℝ} {B : Set E} {B' : Set E'} {Φ : E → E'} (h : ParabolicHolderBound α M g (J ×ˢ B'))
    (hα : 0 ≤ α) (hmaps : MapsTo Φ B B') {L : ℝ} (hL : 0 ≤ L)
    (hΦL : ∀ x ∈ B, ∀ y ∈ B, dist (Φ x) (Φ y) ≤ L * dist x y) :
    ParabolicHolderBound α ((1 + (1 + L) ^ α) * M) (fun z ↦ g (z.1, Φ z.2)) (J ×ˢ B) :=
  HolderBound.comp_of_lipschitz (X := ParabolicSpace E') (Y := ParabolicSpace E)
    (k := fun z : ℝ × E ↦ (z.1, Φ z.2)) h hα
    (fun (z : ℝ × E) (hz : z ∈ J ×ˢ B) ↦ (⟨hz.1, hmaps hz.2⟩ : (z.1, Φ z.2) ∈ J ×ˢ B'))
    (by positivity) fun (_ : ℝ × E) hy (_ : ℝ × E) hz ↦
      parabolicDist_comp_space_le hL hΦL (mem_prod.1 hy).2 (mem_prod.1 hz).2

/-- The derivatives after a change of the space variables. -/
theorem spaceFDeriv_comp_space {w : ℝ × E' → F} {W : Set (ℝ × E')} {Φ : E → E'} {B : Set E}
    (hw : IsC21On w W) (hW : IsOpen W) (hB : IsOpen B) (hΦ : ContDiffOn ℝ 2 Φ B) {z : ℝ × E}
    (hz : (z.1, Φ z.2) ∈ W) (hzB : z.2 ∈ B) :
    spaceFDeriv (fun z : ℝ × E ↦ w (z.1, Φ z.2)) z =
        (spaceFDeriv w (z.1, Φ z.2)).comp (fderiv ℝ Φ z.2) ∧
      spaceFDeriv (spaceFDeriv fun z : ℝ × E ↦ w (z.1, Φ z.2)) z =
        (ContinuousLinearMap.compL ℝ E E' F (spaceFDeriv w (z.1, Φ z.2))).comp
          (fderiv ℝ (fderiv ℝ Φ) z.2) +
        ((ContinuousLinearMap.compL ℝ E E' F).flip (fderiv ℝ Φ z.2)).comp
          ((spaceFDeriv (spaceFDeriv w) (z.1, Φ z.2)).comp (fderiv ℝ Φ z.2)) := by
  have h1 : ContDiffAt ℝ 2 (fun x ↦ w (z.1, x)) (Φ z.2) :=
    hw.contDiffAt_slice hW (z := (z.1, Φ z.2)) hz
  have h2 : ContDiffAt ℝ 2 Φ z.2 := hΦ.contDiffAt (hB.mem_nhds hzB)
  exact ⟨fderiv_comp z.2 (h1.differentiableAt two_ne_zero) (h2.differentiableAt two_ne_zero),
    fderiv_fderiv_comp h1 h2⟩

/-- Continuity of the expression for the second differential of a composition. -/
private theorem continuousOn_comp_formula {X : Type*} [TopologicalSpace X] {A : Set X}
    {P : X → E' →L[ℝ] F} {Q : X → E →L[ℝ] E →L[ℝ] E'} {R : X → E' →L[ℝ] E' →L[ℝ] F}
    {L : X → E →L[ℝ] E'} (hP : ContinuousOn P A) (hQ : ContinuousOn Q A) (hR : ContinuousOn R A)
    (hL : ContinuousOn L A) :
    ContinuousOn (fun x ↦ (ContinuousLinearMap.compL ℝ E E' F (P x)).comp (Q x) +
      ((ContinuousLinearMap.compL ℝ E E' F).flip (L x)).comp ((R x).comp (L x))) A :=
  (((ContinuousLinearMap.compL ℝ E E' F).continuous.comp_continuousOn hP).clm_comp hQ).add
    (((ContinuousLinearMap.compL ℝ E E' F).flip.continuous.comp_continuousOn hL).clm_comp
      (hR.clm_comp hL))

/-- **Changes of the space variables preserve the class `C^{2,1}`.** -/
theorem IsC21On.comp_space {w : ℝ × E' → F} {W : Set (ℝ × E')} {J : Set ℝ} {Φ : E → E'} {B : Set E}
    (hw : IsC21On w W) (hW : IsOpen W) (hB : IsOpen B) (hΦ : ContDiffOn ℝ 2 Φ B)
    (hmaps : ∀ z ∈ J ×ˢ B, (z.1, Φ z.2) ∈ W) :
    IsC21On (fun z : ℝ × E ↦ w (z.1, Φ z.2)) (J ×ˢ B) := by
  have hd : ∀ z ∈ J ×ˢ B, ContDiffAt ℝ 2 (fun x ↦ w (z.1, Φ x)) z.2 := fun z hz ↦
    (hw.contDiffAt_slice hW (hmaps z hz)).comp z.2 (hΦ.contDiffAt (hB.mem_nhds hz.2))
  have hk : ContinuousOn (fun z : ℝ × E ↦ (z.1, Φ z.2)) (J ×ˢ B) :=
    continuousOn_fst.prodMk (hΦ.continuousOn.comp continuousOn_snd fun z hz ↦ hz.2)
  have h1 : ContinuousOn (fun z : ℝ × E ↦ fderiv ℝ Φ z.2) (J ×ˢ B) :=
    (hΦ.continuousOn_fderiv_of_isOpen hB one_le_two).comp continuousOn_snd fun z hz ↦ hz.2
  have h2 : ContinuousOn (fun z : ℝ × E ↦ fderiv ℝ (fderiv ℝ Φ) z.2) (J ×ˢ B) :=
    ((hΦ.fderiv_of_isOpen hB (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hB le_rfl).comp
      continuousOn_snd fun z hz ↦ hz.2
  have g1 : ContinuousOn (fun z : ℝ × E ↦ spaceFDeriv w (z.1, Φ z.2)) (J ×ˢ B) :=
    hw.continuousOn_spaceFDeriv.comp hk hmaps
  have g2 : ContinuousOn (fun z : ℝ × E ↦ spaceFDeriv (spaceFDeriv w) (z.1, Φ z.2)) (J ×ˢ B) :=
    hw.continuousOn_spaceFDeriv_two.comp hk hmaps
  have g3 : ContinuousOn (fun z : ℝ × E ↦ timeDeriv w (z.1, Φ z.2)) (J ×ˢ B) :=
    hw.continuousOn_timeDeriv.comp hk hmaps
  have hf := fun z (hz : z ∈ J ×ˢ B) ↦ spaceFDeriv_comp_space hw hW hB hΦ (hmaps z hz) hz.2
  have g4 := (g1.clm_comp h1).congr fun z hz ↦ (hf z hz).1
  have g5 := (continuousOn_comp_formula g1 h2 g2 h1).congr fun z hz ↦ (hf z hz).2
  exact {
    differentiableAt_time := fun z hz ↦ hw.differentiableAt_time (z.1, Φ z.2) (hmaps z hz)
    differentiableAt_space := fun z hz ↦ (hd z hz).differentiableAt two_ne_zero
    differentiableAt_spaceFDeriv := fun z hz ↦
      ((hd z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    continuousOn := hw.continuousOn.comp hk hmaps
    continuousOn_timeDeriv := g3
    continuousOn_spaceFDeriv := g4
    continuousOn_spaceFDeriv_two := g5 }

/-- **The bounds after a change of the space variables** of class `C^{2,α}`. The constant depends on
the bounds of the map only. -/
theorem exists_parabolicHolderTwoBound_comp (hα : 0 ≤ α) {Φ : E → E'} {B : Set E} {B' : Set E'}
    (hB : IsOpen B) (hB' : IsOpen B') (hmaps : MapsTo Φ B B') (hΦ : ContDiffOn ℝ 2 Φ B)
    (hΦM : HolderTwoBound α M Φ B) {L : ℝ} (hL : 0 ≤ L)
    (hΦL : ∀ x ∈ B, ∀ y ∈ B, dist (Φ x) (Φ y) ≤ L * dist x y) :
    ∃ C, 0 ≤ C ∧ ∀ (I J : Set ℝ) (w : ℝ × E' → F) (N : ℝ), IsOpen J → I ⊆ J →
      IsC21On w (J ×ˢ B') → ParabolicHolderTwoBound α N w (I ×ˢ B') →
        ParabolicHolderTwoBound α (C * N) (fun z ↦ w (z.1, Φ z.2)) (I ×ˢ B) := by
  have hM := hΦM.zero.nonneg
  set K := 1 + (1 + L) ^ α with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + 2 * K * M + (2 * M + 3 * M ^ 2) * K, by positivity, fun I J w N hJ hIJ hw hN ↦ ?_⟩
  have hN0 := hN.zero.nonneg
  have e0 := ParabolicHolderBound.comp_space hN.zero hα hmaps hL hΦL
  have e1 := ParabolicHolderBound.comp_space hN.one hα hmaps hL hΦL
  have e2 := ParabolicHolderBound.comp_space hN.two hα hmaps hL hΦL
  have e3 := ParabolicHolderBound.comp_space hN.time hα hmaps hL hΦL
  have hW : IsOpen (J ×ˢ B') := hJ.prod hB'
  have hd := fun z (hz : z ∈ I ×ˢ B) ↦
    spaceFDeriv_comp_space hw hW hB hΦ (z := z) ⟨hIJ hz.1, hmaps hz.2⟩ hz.2
  have hle : K * N ≤ (K + 2 * K * M + (2 * M + 3 * M ^ 2) * K) * N := by
    have : 0 ≤ (2 * K * M + (2 * M + 3 * M ^ 2) * K) * N := by positivity
    linarith
  refine ⟨HolderBound.mono (X := ParabolicSpace E) e0 Subset.rfl hle, ?_, ?_,
    HolderBound.mono (X := ParabolicSpace E) e3 Subset.rfl hle⟩
  · refine HolderBound.mono (X := ParabolicSpace E) (HolderBound.congr (X := ParabolicSpace E)
      (HolderBound.comp_clm (X := ParabolicSpace E) e1 (hΦM.one.comp_snd hα I))
      fun z hz ↦ (hd z hz).1) Subset.rfl ?_
    have : 0 ≤ (K + (2 * M + 3 * M ^ 2) * K) * N := by positivity
    linarith
  · refine HolderBound.mono (X := ParabolicSpace E) (HolderBound.of_apply_apply_eq
      (X := ParabolicSpace E) e1 (hΦM.two.comp_snd hα I) e2 (hΦM.one.comp_snd hα I)
      fun z hz v w ↦ by rw [(hd z hz).2]; rfl) Subset.rfl ?_
    have : 0 ≤ (K + 2 * K * M) * N := by positivity
    linarith

omit [NormedSpace ℝ E] in
/-- **Patching of parabolic Hölder bounds.** Let `V x` be neighborhoods of the points `x` of a
compact set `K` in space. If `f` has the bounds `C x * N` on `(t − ρ x, t] × (V x ∩ B)` for all
times `t ∈ J`, then `f` has the bound `C₀ * N` on `J × B`, `B ⊆ K`, where `C₀` does not depend on
`f`, `N` and `J`. -/
theorem exists_parabolicHolderBound_of_cover {G : Type*} [NormedAddCommGroup G] {K B : Set E}
    (hK : IsCompact K) (hBK : B ⊆ K) (hα : 0 ≤ α) {V : E → Set E} (hV : ∀ x ∈ K, V x ∈ 𝓝 x)
    {ρ : E → ℝ} (hρ : ∀ x ∈ K, 0 < ρ x) (C : E → ℝ) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ (J : Set ℝ) (f : ℝ × E → G) (N : ℝ), 0 ≤ N →
      (∀ x ∈ K, ∀ t ∈ J, ParabolicHolderBound α (C x * N) f (Ioc (t - ρ x) t ×ˢ (V x ∩ B))) →
        ParabolicHolderBound α (C₀ * N) f (J ×ˢ B) := by
  obtain ⟨s, hsK, hs⟩ := hK.elim_nhds_subcover (fun x ↦ interior (V x))
    fun x hx ↦ interior_mem_nhds.2 (hV x hx)
  obtain ⟨δ₀, hδ₀, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun x : s ↦ interior (V x)) hK
    (fun x ↦ isOpen_interior) (hs.trans (iUnion₂_subset fun i hi ↦
      subset_iUnion (fun x : s ↦ interior (V x)) ⟨i, hi⟩))
  obtain ⟨δ, hδ, hδδ₀, hδρ⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ i ∈ s, δ ^ 2 ≤ ρ i := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ s, δ ^ 2 ≤ ρ i := by
      refine (Finset.eventually_all s).2 fun i hi ↦ ?_
      have h2 : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun δ : ℝ ↦ δ ^ 2 := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact h2.eventually_le_const (hρ i (hsK i hi))
    obtain ⟨δ, ⟨h2, h3⟩, h4⟩ :=
      (((eventually_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0).and h1).and
        (nhdsWithin_le_nhds (Iic_mem_nhds hδ₀))).exists
    exact ⟨δ, h2, h4, h3⟩
  set C₁ := ∑ x ∈ s, |C x| with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun x _ ↦ abs_nonneg _
  have hle : ∀ x ∈ s, C x ≤ C₁ := fun x hx ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun x ↦ |C x|) (fun x _ ↦ abs_nonneg _) hx)
  refine ⟨(1 + 2 * (δ ^ α)⁻¹) * C₁, by positivity, fun J f N hN h ↦ ?_⟩
  have hloc : ∀ x ∈ B, ∃ i ∈ s, ball x δ ⊆ V i := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hleb x (hBK hx)
    exact ⟨i, i.2, (ball_subset_ball hδδ₀).trans (hi.trans interior_subset)⟩
  have key : ∀ y ∈ J ×ˢ B, ∀ z ∈ J ×ˢ B, y.1 ≤ z.1 → parabolicDist y z < δ →
      ‖f y - f z‖ ≤ C₁ * N * parabolicDist y z ^ α := fun y hy z hz hyz hd ↦ by
    obtain ⟨i, hi, hiV⟩ := hloc z.2 hz.2
    have h1 : |y.1 - z.1| < ρ i := by
      refine (abs_sub_le_sq_parabolicDist y z).trans_lt (lt_of_lt_of_le ?_ (hδρ i hi))
      have := parabolicDist_nonneg y z
      gcongr
    have h2 := neg_abs_le (y.1 - z.1)
    have h3 : dist y.2 z.2 < δ := (le_max_right _ _).trans_lt hd
    refine ((h i (hsK i hi) z.1 hz.1).norm_sub_le y ⟨⟨by linarith, hyz⟩, hiV h3, hy.2⟩ z
      ⟨⟨by linarith [hρ i (hsK i hi)], le_rfl⟩, hiV (mem_ball_self hδ), hz.2⟩).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle i hi) hN)
      (Real.rpow_nonneg (parabolicDist_nonneg y z) _)
  rw [mul_assoc]
  rcases hα.eq_or_lt with rfl | hα
  · have h0 : ∀ z ∈ J ×ˢ B, ‖f z‖ ≤ C₁ * N := fun z hz ↦ by
      obtain ⟨i, hi, hiV⟩ := hloc z.2 hz.2
      exact ((h i (hsK i hi) z.1 hz.1).norm_le z ⟨⟨by linarith [hρ i (hsK i hi)], le_rfl⟩,
        hiV (mem_ball_self hδ), hz.2⟩).trans (mul_le_mul_of_nonneg_right (hle i hi) hN)
    have h1 : 0 ≤ C₁ * N := by positivity
    refine ⟨by positivity, fun z hz ↦ (h0 z hz).trans ?_, fun y hy z hz ↦ ?_⟩
    · rw [Real.rpow_zero, inv_one]
      linarith
    · rw [Real.rpow_zero, Real.rpow_zero, inv_one, mul_one]
      exact (norm_sub_le _ _).trans (by linarith [h0 y hy, h0 z hz])
  refine holderBound_of_local (X := ParabolicSpace E) hδ hα (by positivity) (fun z hz ↦ ?_)
    fun y hy z hz hyz ↦ ?_
  · obtain ⟨i, hi, hiV⟩ := hloc z.2 hz.2
    exact ((h i (hsK i hi) z.1 hz.1).norm_le z ⟨⟨by linarith [hρ i (hsK i hi)], le_rfl⟩,
      hiV (mem_ball_self hδ), hz.2⟩).trans (mul_le_mul_of_nonneg_right (hle i hi) hN)
  · rcases le_total y.1 z.1 with h1 | h1
    · exact key y hy z hz h1 hyz
    · rw [norm_sub_rev, dist_comm]
      rw [dist_comm] at hyz
      exact key z hz y hy h1 hyz

/-- **Patching of the bounds in `C^{2+α,1+α/2}`**, with uniform constants. -/
theorem exists_parabolicHolderTwoBound_of_cover {K B : Set E} (hK : IsCompact K) (hBK : B ⊆ K)
    (hα : 0 ≤ α) {V : E → Set E} (hV : ∀ x ∈ K, V x ∈ 𝓝 x) {ρ : E → ℝ} (hρ : ∀ x ∈ K, 0 < ρ x)
    (C : E → ℝ) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ (J : Set ℝ) (u : ℝ × E → F) (N : ℝ), 0 ≤ N →
      (∀ x ∈ K, ∀ t ∈ J, ParabolicHolderTwoBound α (C x * N) u (Ioc (t - ρ x) t ×ˢ (V x ∩ B))) →
        ParabolicHolderTwoBound α (C₀ * N) u (J ×ˢ B) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_parabolicHolderBound_of_cover (G := F) hK hBK hα hV hρ C
  obtain ⟨C₂, hC₂, h2⟩ := exists_parabolicHolderBound_of_cover (G := E →L[ℝ] F) hK hBK hα hV hρ C
  obtain ⟨C₃, hC₃, h3⟩ :=
    exists_parabolicHolderBound_of_cover (G := E →L[ℝ] E →L[ℝ] F) hK hBK hα hV hρ C
  refine ⟨C₁ + C₂ + C₃, by positivity, fun J u N hN h ↦ ?_⟩
  have e1 : C₁ * N ≤ (C₁ + C₂ + C₃) * N := by gcongr; linarith
  have e2 : C₂ * N ≤ (C₁ + C₂ + C₃) * N := by gcongr; linarith
  have e3 : C₃ * N ≤ (C₁ + C₂ + C₃) * N := by gcongr; linarith
  exact ⟨HolderBound.mono (X := ParabolicSpace E) (h1 J _ N hN fun x hx t ht ↦ (h x hx t ht).zero)
      Subset.rfl e1,
    HolderBound.mono (X := ParabolicSpace E) (h2 J _ N hN fun x hx t ht ↦ (h x hx t ht).one)
      Subset.rfl e2,
    HolderBound.mono (X := ParabolicSpace E) (h3 J _ N hN fun x hx t ht ↦ (h x hx t ht).two)
      Subset.rfl e3,
    HolderBound.mono (X := ParabolicSpace E) (h1 J _ N hN fun x hx t ht ↦ (h x hx t ht).time)
      Subset.rfl e1⟩

end EllipticRegularity.Parabolic
