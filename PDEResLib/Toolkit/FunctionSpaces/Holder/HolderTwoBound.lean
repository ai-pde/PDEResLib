import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBoundPatching

/-!
# Uniform bounds in `C^{2,α}` up to the boundary

The predicate `HolderTwoBound α M f S` says that `f`, `Df` and `D²f` are bounded by `M` and
`α`-Hölder with the factor `M` on the set `S`. For an open set `S` this is a bound of the norm of
`f` in `C^{2,α}` of the closure of `S`, up to a factor.

## Main definitions

* `HolderTwoBound α M f S`: the bound.

## Main results

* `exists_holderTwoBound_comp`: composition with a map in `C^{2,α}`, with uniform constants.
* `exists_holderTwoBound_of_cover`: patching, with uniform constants.
* `ContDiffHolderOn.exists_holderTwoBound`: functions in `C^{2,α}_loc` on bounded sets.
* `contDiffHolderOn_two_comp`: compositions of maps in `C^{2,α}_loc`.
* `exists_lipschitz_of_isBounded`: `C¹` maps are Lipschitz on bounded sets.
-/

open Metric Set Filter Bornology
open scoped Topology

namespace PDEResLib

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {α M N : ℝ} {f g : E → F}
  {S T : Set E}

/-- The function `f` and its first two differentials are bounded by `M` and `α`-Hölder with the
factor `M` on `S`. -/
structure HolderTwoBound (α M : ℝ) (f : E → F) (S : Set E) : Prop where
  /-- The bound of the function. -/
  zero : HolderBound α M f S
  /-- The bound of the differential. -/
  one : HolderBound α M (fderiv ℝ f) S
  /-- The bound of the second differential. -/
  two : HolderBound α M (fderiv ℝ (fderiv ℝ f)) S

/-- The bounds pass to smaller sets and larger constants. -/
theorem HolderTwoBound.mono (h : HolderTwoBound α M f S) (hTS : T ⊆ S) (hMN : M ≤ N) :
    HolderTwoBound α N f T := ⟨h.zero.mono hTS hMN, h.one.mono hTS hMN, h.two.mono hTS hMN⟩

/-- Functions which agree on an open set have the same bounds. -/
theorem HolderTwoBound.congr (h : HolderTwoBound α M f S) (hS : IsOpen S) (hfg : EqOn g f S) :
    HolderTwoBound α M g S := by
  have h1 : ∀ x ∈ S, g =ᶠ[𝓝 x] f := fun x hx ↦ hfg.eventuallyEq_of_mem (hS.mem_nhds hx)
  exact ⟨h.zero.congr hfg, h.one.congr fun x hx ↦ (h1 x hx).fderiv_eq,
    h.two.congr fun x hx ↦ (h1 x hx).fderiv.fderiv_eq⟩

/-- The second differential of a sum. -/
theorem fderiv_fderiv_add {g : E → F} {x : E} (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S)
    (hg : ContDiffOn ℝ 2 g S) (hx : x ∈ S) : fderiv ℝ (fderiv ℝ fun x ↦ f x + g x) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have hd : ∀ {k : E → F}, ContDiffOn ℝ 2 k S → ∀ y ∈ S, DifferentiableAt ℝ k y ∧
      DifferentiableAt ℝ (fderiv ℝ k) y := fun hk y hy ↦ by
    have h4 := hk.contDiffAt (hS.mem_nhds hy)
    exact ⟨h4.differentiableAt two_ne_zero,
      (h4.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero⟩
  have h1 : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun x ↦ f x + g x) y = fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact fderiv_fun_add (hd hf y hy).1 (hd hg y hy).1
  exact (Filter.EventuallyEq.fderiv_eq h1).trans (fderiv_fun_add (hd hf x hx).2 (hd hg x hx).2)

/-- The differential of a multiple. -/
theorem fderiv_const_smul_fun (c : ℝ) (f : E → F) :
    (fderiv ℝ fun x ↦ c • f x) = fun x ↦ c • fderiv ℝ f x := fderiv_const_smul_field c

/-- The second differential of a multiple. -/
theorem fderiv_fderiv_const_smul (c : ℝ) (f : E → F) (x : E) :
    fderiv ℝ (fderiv ℝ fun x ↦ c • f x) x = c • fderiv ℝ (fderiv ℝ f) x := by
  rw [fderiv_const_smul_fun]
  exact congrFun (fderiv_const_smul_fun c (fderiv ℝ f)) x

/-- The bounds of a sum. -/
theorem HolderTwoBound.add {g : E → F} {N : ℝ} (hS : IsOpen S) (hfc : ContDiffOn ℝ 2 f S)
    (hgc : ContDiffOn ℝ 2 g S) (hf : HolderTwoBound α M f S) (hg : HolderTwoBound α N g S) :
    HolderTwoBound α (M + N) (fun x ↦ f x + g x) S :=
  ⟨hf.zero.add hg.zero, (hf.one.add hg.one).congr fun _ hx ↦ fderiv_fun_add
      ((hfc.contDiffAt (hS.mem_nhds hx)).differentiableAt two_ne_zero)
      ((hgc.contDiffAt (hS.mem_nhds hx)).differentiableAt two_ne_zero),
    (hf.two.add hg.two).congr fun _ hx ↦ fderiv_fderiv_add hS hfc hgc hx⟩

/-- The bounds of a multiple. -/
theorem HolderTwoBound.const_smul (hf : HolderTwoBound α M f S) (c : ℝ) :
    HolderTwoBound α (|c| * M) (fun x ↦ c • f x) S :=
  ⟨hf.zero.const_smul c, (hf.one.const_smul c).congr fun x _ ↦
      congrFun (fderiv_const_smul_fun c f) x,
    (hf.two.const_smul c).congr fun x _ ↦ fderiv_fderiv_const_smul c f x⟩

/-- **Patching of the bounds in `C^{2,α}`**, with uniform constants. -/
theorem exists_holderTwoBound_of_cover {K : Set E} (hK : IsCompact K) (hSK : S ⊆ K) (hα : 0 ≤ α)
    {V : E → Set E} (hV : ∀ x ∈ K, V x ∈ 𝓝 x) (C : E → ℝ) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ (f : E → F) (N : ℝ), 0 ≤ N →
      (∀ x ∈ K, HolderTwoBound α (C x * N) f (V x ∩ S)) → HolderTwoBound α (C₀ * N) f S := by
  obtain ⟨C₀, h0, hC₀⟩ := exists_holderBound_of_cover (F := F) hK hSK hα hV C
  obtain ⟨C₁, h1, hC₁⟩ := exists_holderBound_of_cover (F := E →L[ℝ] F) hK hSK hα hV C
  obtain ⟨C₂, h2, hC₂⟩ := exists_holderBound_of_cover (F := E →L[ℝ] E →L[ℝ] F) hK hSK hα hV C
  refine ⟨C₀ + C₁ + C₂, by positivity, fun f N hN h ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hC₀ f N hN fun x hx ↦ (h x hx).zero).mono Subset.rfl (by gcongr; linarith)
  · exact (hC₁ _ N hN fun x hx ↦ (h x hx).one).mono Subset.rfl (by gcongr; linarith)
  · exact (hC₂ _ N hN fun x hx ↦ (h x hx).two).mono Subset.rfl (by gcongr; linarith)

/-- `C¹` maps are Lipschitz on bounded sets. -/
theorem exists_lipschitz_of_isBounded [ProperSpace E] {Φ : E → E'} (hΦ : ContDiff ℝ 1 Φ)
    (hS : IsBounded S) : ∃ L, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, dist (Φ x) (Φ y) ≤ L * dist x y := by
  obtain ⟨r, hr⟩ := hS.subset_closedBall 0
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (hΦ.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max L 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hΦ.differentiable one_ne_zero z) (fun z hz ↦ (hL z hz).trans (le_max_left _ _))
    (hr hy) (hr hx)

/-- Functions in `C^{2,α}_loc` have bounds in `C^{2,α}` on bounded sets. -/
theorem ContDiffHolderOn.exists_holderTwoBound [ProperSpace E] (hf : ContDiffHolderOn 2 α f univ)
    (hα : 0 < α) (hα1 : α ≤ 1) (hS : IsBounded S) : ∃ M, HolderTwoBound α M f S := by
  have h2 := (contDiffHolderOn_two_iff isOpen_univ hα).1 hf
  have h1 := (contDiffHolderOn_one_iff isOpen_univ hα).1 (hf.of_succ isOpen_univ hα1)
  have h0 := (contDiffHolderOn_zero_iff hα).1 (hf.of_le isOpen_univ hα1 (Nat.zero_le 2))
  obtain ⟨M₀, h0⟩ := h0.exists_holderBound_of_isBounded hα hS
  obtain ⟨M₁, h1⟩ := h1.2.exists_holderBound_of_isBounded hα hS
  obtain ⟨M₂, h2⟩ := h2.2.exists_holderBound_of_isBounded hα hS
  have a0 := h0.nonneg
  have a1 := h1.nonneg
  have a2 := h2.nonneg
  exact ⟨M₀ + M₁ + M₂, h0.mono Subset.rfl (by linarith), h1.mono Subset.rfl (by linarith),
    h2.mono Subset.rfl (by linarith)⟩

/-- The second differential of a composition. -/
theorem fderiv_fderiv_comp {f : E' → F} {Φ : E → E'} {x : E} (hf : ContDiffAt ℝ 2 f (Φ x))
    (hΦ : ContDiffAt ℝ 2 Φ x) : fderiv ℝ (fderiv ℝ (f ∘ Φ)) x =
      (ContinuousLinearMap.compL ℝ E E' F (fderiv ℝ f (Φ x))).comp (fderiv ℝ (fderiv ℝ Φ) x) +
        ((ContinuousLinearMap.compL ℝ E E' F).flip (fderiv ℝ Φ x)).comp
          ((fderiv ℝ (fderiv ℝ f) (Φ x)).comp (fderiv ℝ Φ x)) := by
  have h1 : ∀ᶠ y in 𝓝 x, fderiv ℝ (f ∘ Φ) y = (fderiv ℝ f (Φ y)).comp (fderiv ℝ Φ y) := by
    filter_upwards [hΦ.continuousAt.eventually (hf.eventually (by simp)), hΦ.eventually (by simp)]
      with y hy hy'
    exact fderiv_comp y (hy.differentiableAt two_ne_zero) (hy'.differentiableAt two_ne_zero)
  have h2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 := ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [Filter.EventuallyEq.fderiv_eq h1]
  exact ((h2.comp x (hΦ.differentiableAt two_ne_zero).hasFDerivAt).clm_comp h3).fderiv

/-- The second differential of a composition, applied to vectors. -/
theorem fderiv_fderiv_comp_apply {f : E' → F} {Φ : E → E'} {x : E} (hf : ContDiffAt ℝ 2 f (Φ x))
    (hΦ : ContDiffAt ℝ 2 Φ x) (v w : E) : fderiv ℝ (fderiv ℝ (f ∘ Φ)) x v w =
      fderiv ℝ f (Φ x) (fderiv ℝ (fderiv ℝ Φ) x v w) +
        fderiv ℝ (fderiv ℝ f) (Φ x) (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) := by
  rw [fderiv_fderiv_comp hf hΦ]
  rfl

/-- The bound of a composition of operator-valued functions. -/
theorem HolderBound.comp_clm {X : Type*} [PseudoMetricSpace X] {S : Set X} {P : X → E' →L[ℝ] F}
    {T : X → E →L[ℝ] E'} (hP : HolderBound α M P S) (hT : HolderBound α N T S) :
    HolderBound α (2 * (M * N)) (fun x ↦ (P x).comp (T x)) S :=
  hP.bilin_of_opNorm_le_one (ContinuousLinearMap.norm_compL_le ℝ E E' F) hT

/-- The bound of a function `G` with values in the bilinear maps which is given by
`G(v, w) = P (Q(v, w)) + R(T v, T w)`. -/
theorem HolderBound.of_apply_apply_eq {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {P : X → E' →L[ℝ] F} {Q : X → E →L[ℝ] E →L[ℝ] E'} {R : X → E' →L[ℝ] E' →L[ℝ] F}
    {T : X → E →L[ℝ] E'} {G : X → E →L[ℝ] E →L[ℝ] F} (hP : HolderBound α N P S)
    (hQ : HolderBound α M Q S) (hR : HolderBound α N R S) (hT : HolderBound α M T S)
    (hG : ∀ x ∈ S, ∀ v w, G x v w = P x (Q x v w) + R x (T x v) (T x w)) :
    HolderBound α ((2 * M + 3 * M ^ 2) * N) G S := by
  have hN := hP.nonneg
  have hM := hQ.nonneg
  have hb1 : ∀ {A : E' →L[ℝ] F} {B : E →L[ℝ] E →L[ℝ] E'} {a b : ℝ} (v w : E), 0 ≤ a → ‖A‖ ≤ a →
      ‖B‖ ≤ b → ‖A (B v w)‖ ≤ a * b * (‖v‖ * ‖w‖) := fun v w ha hA hB ↦ by
    calc _ ≤ _ := ContinuousLinearMap.le_of_opNorm_le_of_le _ hA
          (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hB le_rfl le_rfl)
      _ = _ := by ring
  have hb2 : ∀ {A : E' →L[ℝ] E' →L[ℝ] F} {B C : E →L[ℝ] E'} {a b c : ℝ} (v w : E), 0 ≤ a →
      0 ≤ b → ‖A‖ ≤ a → ‖B‖ ≤ b → ‖C‖ ≤ c → ‖A (B v) (C w)‖ ≤ a * b * c * (‖v‖ * ‖w‖) :=
    fun v w ha hb hA hB hC ↦ by
      calc _ ≤ _ := ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hA
            (ContinuousLinearMap.le_of_opNorm_le _ hB v)
            (ContinuousLinearMap.le_of_opNorm_le _ hC w)
        _ = _ := by ring
  refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
    rw [hG x hx]
    refine (norm_add_le _ _).trans ((add_le_add
      (hb1 v w hN (hP.norm_le x hx) (hQ.norm_le x hx))
      (hb2 v w hN hM (hR.norm_le x hx) (hT.norm_le x hx) (hT.norm_le x hx))).trans ?_)
    have : 0 ≤ (N * M + 2 * (N * M * M)) * (‖v‖ * ‖w‖) := by positivity
    linarith
  · set D := dist x y ^ α with hD
    have hD0 : 0 ≤ D := by positivity
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
    have h1 : (G x - G y) v w = P x ((Q x - Q y) v w) + (P x - P y) (Q y v w) +
        (R x (T x v) ((T x - T y) w) + R x ((T x - T y) v) (T y w) +
          (R x - R y) (T y v) (T y w)) := by
      simp only [sub_apply, hG x hx, hG y hy, map_sub]
      abel
    rw [h1]
    have t1 := hb1 v w hN (hP.norm_le x hx) (hQ.norm_sub_le x hx y hy)
    have t2 := hb1 v w (by positivity) (hP.norm_sub_le x hx y hy) (hQ.norm_le y hy)
    have t3 := hb2 v w hN hM (hR.norm_le x hx) (hT.norm_le x hx) (hT.norm_sub_le x hx y hy)
    have t4 := hb2 v w hN (by positivity) (hR.norm_le x hx) (hT.norm_sub_le x hx y hy)
      (hT.norm_le y hy)
    have t5 := hb2 v w (by positivity) hM (hR.norm_sub_le x hx y hy) (hT.norm_le y hy)
      (hT.norm_le y hy)
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2))
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t3 t4))
        t5))).trans_eq ?_)
    linarith

/-- **Composition with a map in `C^{2,α}`.** The constant depends on the bounds of the map only. -/
theorem exists_holderTwoBound_comp (hα : 0 ≤ α) {Φ : E → E'} {T : Set E'} (hS : IsOpen S)
    (hT : IsOpen T) (hmaps : MapsTo Φ S T) (hΦ : ContDiffOn ℝ 2 Φ S) (hΦM : HolderTwoBound α M Φ S)
    {L : ℝ} (hL : 0 ≤ L) (hΦL : ∀ x ∈ S, ∀ y ∈ S, dist (Φ x) (Φ y) ≤ L * dist x y) :
    ∃ C, 0 ≤ C ∧ ∀ (f : E' → F) (N : ℝ), ContDiffOn ℝ 2 f T → HolderTwoBound α N f T →
      HolderTwoBound α (C * N) (f ∘ Φ) S := by
  have hM := hΦM.zero.nonneg
  set K := 1 + L ^ α with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + 2 * K * M + (2 * M + 3 * M ^ 2) * K, by positivity, fun f N hf hN ↦ ?_⟩
  have hN0 := hN.zero.nonneg
  have e0 := hN.zero.comp_of_lipschitz hα hmaps hL hΦL
  have e1 := hN.one.comp_of_lipschitz hα hmaps hL hΦL
  have e2 := hN.two.comp_of_lipschitz hα hmaps hL hΦL
  have hfa : ∀ x ∈ S, ContDiffAt ℝ 2 f (Φ x) := fun x hx ↦
    hf.contDiffAt (hT.mem_nhds (hmaps hx))
  have hΦa : ∀ x ∈ S, ContDiffAt ℝ 2 Φ x := fun x hx ↦ hΦ.contDiffAt (hS.mem_nhds hx)
  refine ⟨e0.mono Subset.rfl ?_, ?_, ?_⟩
  · have : 0 ≤ (2 * K * M + (2 * M + 3 * M ^ 2) * K) * N := by positivity
    linarith
  · refine ((e1.comp_clm hΦM.one).congr fun x hx ↦ fderiv_comp x
      ((hfa x hx).differentiableAt two_ne_zero)
      ((hΦa x hx).differentiableAt two_ne_zero)).mono Subset.rfl ?_
    have : 0 ≤ (K + (2 * M + 3 * M ^ 2) * K) * N := by positivity
    linarith
  · refine (HolderBound.of_apply_apply_eq e1 hΦM.two e2 hΦM.one fun x hx v w ↦
      fderiv_fderiv_comp_apply (hfa x hx) (hΦa x hx) v w).mono Subset.rfl ?_
    have : 0 ≤ (K + 2 * K * M) * N := by positivity
    linarith

/-- Compositions of maps in `C^{2,α}_loc`. -/
theorem contDiffHolderOn_two_comp [ProperSpace E] [ProperSpace E'] (hα : 0 < α)
    (hα1 : α ≤ 1) {f : E' → F} {Φ : E → E'} (hf : ContDiffHolderOn 2 α f univ)
    (hΦ : ContDiffHolderOn 2 α Φ univ) : ContDiffHolderOn 2 α (f ∘ Φ) univ := by
  have hf1 : ContDiff ℝ 2 f := contDiffOn_univ.1 hf.1
  have hΦ1 : ContDiff ℝ 2 Φ := contDiffOn_univ.1 hΦ.1
  refine (contDiffHolderOn_two_iff isOpen_univ hα).2 ⟨(hf1.comp hΦ1).contDiffOn, fun x _ ↦ ?_⟩
  have hb : IsBounded (Φ '' ball x 1) :=
    ((isCompact_closedBall x 1).image hΦ1.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  obtain ⟨r, hr⟩ := hb.subset_ball 0
  obtain ⟨M, hM⟩ := hΦ.exists_holderTwoBound hα hα1 (isBounded_ball (x := x) (r := 1))
  obtain ⟨N, hN⟩ := hf.exists_holderTwoBound hα hα1 (isBounded_ball (x := (0 : E')) (r := r))
  obtain ⟨L, hL, hΦL⟩ := exists_lipschitz_of_isBounded (hΦ1.of_le one_le_two)
    (isBounded_ball (x := x) (r := 1))
  obtain ⟨C, -, hC⟩ := exists_holderTwoBound_comp (F := F) hα.le isOpen_ball isOpen_ball
    (mapsTo_iff_image_subset.2 hr) hΦ1.contDiffOn hM hL hΦL
  exact (hC f N hf1.contDiffOn hN).two.locHolderOn isOpen_ball x (mem_ball_self one_pos)

end PDEResLib
