import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Smooth cutoffs, global `Cⁿ` extensions of `Cⁿ(Ō)` functions, and derivatives along a direction

Problem statements say "`u ∈ Cⁿ(Ω̄)`" for a bounded domain `Ω`; in the extension convention this
means `u` is `Cⁿ` on an open neighbourhood `O ⊇ closure Ω`. Many Mathlib lemmas about
`iteratedFDeriv` are stated for globally `Cⁿ` functions, so we record:

* `exists_smooth_cutoff` — a `C^∞` cutoff equal to `1` on a compact `K` and supported in an open
  `O ⊇ K` (the `C^∞` version of the `C¹` cutoff of the divergence-theorem file);
* `contDiff_smul_of_tsupport_subset`, `contDiff_cutoff_mul_of_contDiffOn` — `φ • u` is
  globally `Cⁿ` for `φ ∈ Cⁿ` with `tsupport φ ⊆ O` and `u ∈ Cⁿ(O)` (vector-valued `u`, resp.
  real-valued `u`);
* `exists_contDiff_eqOn_nhds_of_contDiffOn` — **global extension**: `u ∈ Cⁿ(O)` agrees with a
  globally `Cⁿ` function on an open neighbourhood of a compact `K ⊆ O`;
* `iteratedFDeriv_eq_of_eqOn_isOpen` — functions agreeing on an open set have the same iterated
  derivatives there;
* `iteratedFDeriv_succ_apply_const`, `iteratedFDeriv_two_apply_const`,
  `iteratedFDeriv_four_apply_const` — the `n`-th derivative along a fixed direction `e`
  (`iteratedFDeriv ℝ n f x (fun _ => e)`) as nested directional derivatives
  `∂ₑ(∂ₑ(⋯ f))`, for globally `Cⁿ` functions.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A `C^k` cutoff supported in an open set `O` times a function `C^k` on `O` is `C^k`. -/
theorem contDiff_smul_of_tsupport_subset {k : WithTop ℕ∞} {ψ : E → ℝ}
    (hψ : ContDiff ℝ k ψ) {O : Set E} (hO : IsOpen O) (hψO : tsupport ψ ⊆ O) {φ : E → F}
    (hφ : ContDiffOn ℝ k φ O) : ContDiff ℝ k fun x => ψ x • φ x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ O
  · exact hψ.contDiffAt.smul (hφ.contDiffAt (hO.mem_nhds hx))
  · have : (fun x => ψ x • φ x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h => hx (hψO h)] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact contDiffAt_const.congr_of_eventuallyEq this

variable [FiniteDimensional ℝ E]

/-- **A `C^∞` cutoff** equal to `1` on the compact set `K`, supported in the open set `O ⊇ K`,
with values in `[0,1]`. -/
theorem exists_smooth_cutoff {K O : Set E} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O ∧
      EqOn φ 1 K ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  have hdisj : Disjoint (interior L)ᶜ K :=
    Set.disjoint_left.mpr fun x hx hxK => hx (hKL hxK)
  obtain ⟨f, hf0, hf1, hf01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, E)
      isOpen_interior.isClosed_compl hK.isClosed hdisj
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, ?_, hf1, hf01⟩
  · refine HasCompactSupport.intro hL fun x hx => ?_
    have hmem : x ∈ (interior L)ᶜ := fun hint => hx (interior_subset hint)
    simpa using hf0 hmem
  · refine subset_trans (closure_minimal ?_ hL.isClosed) hLO
    intro x hx
    by_contra hxL
    have hmem : x ∈ (interior L)ᶜ := fun hint => hxL (interior_subset hint)
    exact hx (by simpa using hf0 hmem)

omit [FiniteDimensional ℝ E] in
/-- The product of a `Cⁿ` function supported in the open set `O` with a function which is `Cⁿ`
on `O` is globally `Cⁿ`. -/
theorem contDiff_cutoff_mul_of_contDiffOn {n : WithTop ℕ∞} {φ u : E → ℝ} {O : Set E}
    (hO : IsOpen O) (hφ : ContDiff ℝ n φ) (hφO : tsupport φ ⊆ O) (hu : ContDiffOn ℝ n u O) :
    ContDiff ℝ n (fun y => φ y * u y) :=
  contDiff_smul_of_tsupport_subset hφ hO hφO hu

/-- **Global `Cⁿ` extension**: a function which is `Cⁿ` on an open set `O` containing a compact
set `K` coincides with a globally `Cⁿ` function on an open neighbourhood of `K`. -/
theorem exists_contDiff_eqOn_nhds_of_contDiffOn {n : ℕ∞} {u : E → ℝ} {K O : Set E}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hu : ContDiffOn ℝ n u O) :
    ∃ (v : E → ℝ) (W : Set E), ContDiff ℝ n v ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧ EqOn v u W := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨φ, hφ, -, hφO, hφ1, -⟩ := exists_smooth_cutoff hL hO hLO
  refine ⟨fun y => φ y * u y, interior L, ?_, isOpen_interior, hKL,
    interior_subset.trans hLO, fun y hy => ?_⟩
  · exact contDiff_cutoff_mul_of_contDiffOn hO (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hφO hu
  · show φ y * u y = u y
    rw [hφ1 (interior_subset hy), Pi.one_apply, one_mul]

omit [FiniteDimensional ℝ E] in
/-- Functions agreeing on an open set have the same iterated derivatives on it. -/
theorem iteratedFDeriv_eq_of_eqOn_isOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {W : Set E} (hW : IsOpen W) (h : EqOn f g W) (n : ℕ) {x : E} (hx : x ∈ W) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have hev : f =ᶠ[𝓝 x] g := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact h hy
  exact (hev.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds

omit [FiniteDimensional ℝ E] in
/-- **Peeling one derivative along a fixed direction**: for `f ∈ C^{n+1}`,
`∂ₑ^{n+1} f = ∂ₑ^{n} (∂ₑ f)` where `∂ₑ^{k} f x = iteratedFDeriv ℝ k f x (fun _ => e)`. -/
theorem iteratedFDeriv_succ_apply_const {f : E → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f)
    (x e : E) :
    iteratedFDeriv ℝ (n + 1) f x (fun _ => e)
      = iteratedFDeriv ℝ n (fun y => fderiv ℝ f y e) x (fun _ => e) := by
  rw [iteratedFDeriv_succ_apply_right]
  have hc : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right le_rfl
  rw [iteratedFDeriv_clm_apply_const_apply hc le_rfl]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The second derivative along `e` of a `C²` function as a nested directional derivative. -/
theorem iteratedFDeriv_two_apply_const {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x e : E) :
    iteratedFDeriv ℝ 2 f x (fun _ => e) = fderiv ℝ (fun y => fderiv ℝ f y e) x e := by
  rw [iteratedFDeriv_succ_apply_const hf, iteratedFDeriv_one_apply]

omit [FiniteDimensional ℝ E] in
/-- The fourth derivative along `e` of a `C⁴` function as four nested directional derivatives. -/
theorem iteratedFDeriv_four_apply_const {f : E → ℝ} (hf : ContDiff ℝ 4 f) (x e : E) :
    iteratedFDeriv ℝ 4 f x (fun _ => e)
      = fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ f w e) z e) y e) x e := by
  have h3 : ContDiff ℝ 3 (fun y => fderiv ℝ f y e) :=
    (hf.fderiv_right (m := 3) le_rfl).clm_apply contDiff_const
  have h2 : ContDiff ℝ 2 (fun z => fderiv ℝ (fun y => fderiv ℝ f y e) z e) :=
    (h3.fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
  rw [iteratedFDeriv_succ_apply_const hf, iteratedFDeriv_succ_apply_const h3,
    iteratedFDeriv_two_apply_const h2]

omit [FiniteDimensional ℝ E] in
/-- A directional derivative of a `C^{n+1}` function is `Cⁿ`. -/
theorem contDiff_fderiv_apply {f : E → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f) (e : E) :
    ContDiff ℝ n (fun y => fderiv ℝ f y e) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

end PDEResLib
