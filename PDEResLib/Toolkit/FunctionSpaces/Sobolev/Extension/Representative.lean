import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.CkDomain
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.Smooth

/-!
# `C^N` representatives up to the boundary on `C^k` domains

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 1` with an additive Haar
measure `μ`, `F` a finite-dimensional real normed space, `2 ≤ p ≤ ∞`, and `Ω` a bounded open set
with `C^k` boundary. If `n + 2N < 2k`, every `f ∈ W^{k,p}(Ω; F)` agrees a.e. on `Ω` with a
function of class `C^N` on the whole space `E`: extend `f` to `W^{k,p}(E)`
(`HasCkBoundary.exists_extension_memWkp`) and take the smooth representative of the extension
(`MemWkp.exists_contDiffOn_ae_eq`). In particular `C^N` up to the boundary, on a neighbourhood
of `closure Ω`, and near every boundary point.

## Main results

* `PDEResLib.HasCkBoundary.exists_contDiff_ae_eq`: the global `C^N` representative.
* `PDEResLib.MemWkp.exists_contDiffOn_ae_eq_of_halfSpace`: the flat model: for `U` invariant
  under the scaled reflections of order `k`, every `f ∈ W^{k,p}(U ∩ {ℓ > 0})` agrees a.e. with a
  function of class `C^N` on `U` (up to the flat boundary).
* `PDEResLib.HasCkBoundary.exists_contDiffOn_nhds_ae_eq`: a representative of class `C^N` on an
  open neighbourhood of `closure Ω`, and `PDEResLib.HasCkBoundary.exists_local_contDiffOn_ae_eq`:
  near every frontier point.
-/

open MeasureTheory Set Bornology TopologicalSpace Module
open scoped ENNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens E}

/-- **`C^N` representatives on `C^k` domains**: for a bounded open `Ω` with `C^k` boundary,
`n = dim E ≥ 1`, `2 ≤ p`, and `n + 2N < 2k`, every `f ∈ W^{k,p}(Ω; F)` agrees a.e. on `Ω` with a
function of class `C^N` on `E`. -/
theorem HasCkBoundary.exists_contDiff_ae_eq {k N : ℕ} (hC : HasCkBoundary k (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {p : ℝ≥0∞} (hp : 2 ≤ p) (hn : 0 < finrank ℝ E)
    (hk : finrank ℝ E + 2 * N < 2 * k) {f : E → F} (hf : MemWkp μ Ω p k f) :
    ∃ g : E → F, ContDiff ℝ N g ∧ f =ᵐ[μ.restrict Ω] g := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp
  obtain ⟨T, -, -, -, hTΩ, -, -, -, hTW⟩ :=
    hC.exists_extension_memWkp μ F hb isOpen_univ (subset_univ _)
  obtain ⟨g, hg, hTg, -⟩ := (hTW p hp1 k le_rfl f hf).exists_contDiffOn_ae_eq hp hn hk
  refine ⟨g, contDiffOn_univ.1 (by simpa using hg), ?_⟩
  rw [restrict_top_eq] at hTg
  filter_upwards [ae_restrict_of_ae hTg, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [← hx, hTΩ f x hxΩ]

/-- A representative of class `C^N` on an open neighbourhood of `closure Ω` (here: on `E`). -/
theorem HasCkBoundary.exists_contDiffOn_nhds_ae_eq {k N : ℕ} (hC : HasCkBoundary k (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {p : ℝ≥0∞} (hp : 2 ≤ p) (hn : 0 < finrank ℝ E)
    (hk : finrank ℝ E + 2 * N < 2 * k) {f : E → F} (hf : MemWkp μ Ω p k f) :
    ∃ g : E → F, (∃ O : Set E, IsOpen O ∧ closure (Ω : Set E) ⊆ O ∧ ContDiffOn ℝ N g O) ∧
      f =ᵐ[μ.restrict Ω] g := by
  obtain ⟨g, hg, hfg⟩ := hC.exists_contDiff_ae_eq hb hp hn hk hf
  exact ⟨g, ⟨univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩, hfg⟩

/-- **Local `C^N` representatives at the boundary**: near every frontier point `x`, `f` agrees
a.e. on `Ω ∩ W` with a function of class `C^N` on an open neighbourhood `W` of `x`. -/
theorem HasCkBoundary.exists_local_contDiffOn_ae_eq {k N : ℕ}
    (hC : HasCkBoundary k (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hn : 0 < finrank ℝ E) (hk : finrank ℝ E + 2 * N < 2 * k) {f : E → F}
    (hf : MemWkp μ Ω p k f) :
    ∀ x ∈ frontier (Ω : Set E), ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ g : E → F,
      ContDiffOn ℝ N g W ∧ f =ᵐ[μ.restrict ((Ω : Set E) ∩ W)] g := by
  obtain ⟨g, hg, hfg⟩ := hC.exists_contDiff_ae_eq hb hp hn hk hf
  exact fun x _ => ⟨univ, isOpen_univ, mem_univ x, g, hg.contDiffOn, by simpa using hfg⟩

/-- **`C^N` representatives up to a flat boundary**: for `ℓ v = 1`, an open `U` with
`Rⱼ U ⊆ U` for the scaled reflections of order `k`, `n = dim E ≥ 1`, `2 ≤ p` and
`n + 2N < 2k`, every `f ∈ W^{k,p}(U ∩ {ℓ > 0}; F)` agrees a.e. on `U ∩ {ℓ > 0}` with a function
of class `C^N` on `U`. -/
theorem MemWkp.exists_contDiffOn_ae_eq_of_halfSpace {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1)
    {U : Opens E} {k N : ℕ} (hU : ∀ j : Fin k, MapsTo (flatScale ℓ v (babichScale j)) U U)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hn : 0 < finrank ℝ E) (hk : finrank ℝ E + 2 * N < 2 * k)
    {f : E → F} (hf : MemWkp μ (U ⊓ openHalfSpace ℓ) p k f) :
    ∃ g : E → F, ContDiffOn ℝ N g U ∧
      f =ᵐ[μ.restrict (U ⊓ openHalfSpace ℓ : Opens E)] g := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp
  obtain ⟨g, hg, hEg, -⟩ :=
    (hf.babichExtension hv le_rfl hU hp1).exists_contDiffOn_ae_eq hp hn hk
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (show
      ((U ⊓ openHalfSpace ℓ : Opens E) : Set E) ⊆ U from inter_subset_left) hEg,
    ae_restrict_mem (U ⊓ openHalfSpace ℓ).isOpen.measurableSet] with x hx hxU
  rw [← hx, babichExtension_of_pos k f hxU.2]

end PDEResLib
