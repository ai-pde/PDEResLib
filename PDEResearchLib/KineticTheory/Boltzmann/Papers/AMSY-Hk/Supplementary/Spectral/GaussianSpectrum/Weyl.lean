import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.RelativeCompact
import PDEResearchLib.Toolkit.FunctionalAnalysis.Compactness.SequentialCompactOperator
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Perturbation.Bounded

/-!
# Weyl's theorem for relatively compact perturbations

Alonso–Morimoto–Sun–Yang (AMSY) §4.1 localizes spectra twice by a relatively compact
perturbation: Corollary 4.1 ("Weyl's theorem for stability of essential spectrum under relative
compact perturbations") for `L(µ) = K - Λ` on `L²_v`, and Proposition 4.5 (Kato, Thm IV.5.35)
for `L(µ) - v·∇ₓ = K + L(µ)_D` on `L²_{x,v}`. Both use the same statement, proved here for a
partial linear map `B` on a complex Banach space and a bounded `K`:

  if `K` is `B`-compact and `Ω ⊆ ρ(B)` is open and connected and contains a point that is not an
  eigenvalue of `B + K`, then `σ(B + K) ∩ Ω` consists of countably many isolated eigenvalues with
  finite-rank Riesz projections.

In particular the essential spectrum of `B + K` does not meet `Ω`. The analytic Fredholm
argument is `Spectral.spectrum_relativePerturbation_discrete` (Toolkit); this file packages it
for `B + K` (`C0Semigroup.addBounded`) and names the spectral sets.

The essential spectrum is taken in the sense of Browder: the spectrum minus the isolated
eigenvalues of finite algebraic multiplicity (finite-rank Riesz projection). For self-adjoint
operators this is the usual essential spectrum.

## Main definitions

* `Spectral.discreteSpectrum A`: isolated eigenvalues with finite-rank Riesz projections;
* `Spectral.essentialSpectrum A`: `σ(A) \ discreteSpectrum A`;
* `Spectral.IsRelativelyCompact B K`: `K` is compact on the graph of `B`.

## Main results

* `Spectral.isRelativelyCompact_of_forall`: the sequential criterion;
* `Spectral.spectrum_addBounded_inter_subset_discreteSpectrum`: **Weyl's theorem** in the form
  above;
* `Spectral.essentialSpectrum_addBounded_inter_eq_empty`: the essential spectrum of `B + K` does
  not meet `Ω`.
-/

open Set Metric Filter Topology C0Semigroup

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The **discrete spectrum**: eigenvalues `z` isolated in the spectrum whose Riesz projection
has finite rank. -/
def discreteSpectrum (A : X →ₗ.[ℂ] X) : Set ℂ :=
  {z | HasEigenvalue A z ∧ ∃ r > 0, closedBall z r \ {z} ⊆ resolventSet A ∧
    FiniteDimensional ℂ (LinearMap.range (rieszProjClosed A z r).toLinearMap)}

/-- The **essential spectrum** (Browder): the spectrum minus the discrete spectrum. -/
def essentialSpectrum (A : X →ₗ.[ℂ] X) : Set ℂ :=
  spectrum A \ discreteSpectrum A

/-- The first projection on the graph of `B`. -/
def graphFst (B : X →ₗ.[ℂ] X) : B.graph →L[ℂ] X :=
  (ContinuousLinearMap.fst ℂ X X).comp B.graph.subtypeL

/-- `K` is **relatively compact with respect to `B`** (`B`-compact): `K` is a compact operator on
the graph of `B` with the graph norm, i.e. it maps sequences with `xₙ` and `B xₙ` bounded to
sequences with a convergent subsequence. -/
def IsRelativelyCompact (B : X →ₗ.[ℂ] X) (K : X →L[ℂ] X) : Prop :=
  IsCompactOperator (K.comp (graphFst B))

omit [CompleteSpace X] in
/-- **Sequential criterion** for relative compactness. -/
theorem isRelativelyCompact_of_forall {B : X →ₗ.[ℂ] X} {K : X →L[ℂ] X}
    (h : ∀ (x : ℕ → B.domain) (M : ℝ), (∀ n, ‖(x n : X)‖ ≤ M) → (∀ n, ‖B (x n)‖ ≤ M) →
      ∃ (m : ℕ → ℕ) (y : X), StrictMono m ∧ Tendsto (fun j => K (x (m j))) atTop (𝓝 y)) :
    IsRelativelyCompact B K := by
  refine CompactOperator.isCompactOperator_of_exists_subseq_tendsto _ fun p M hp => ?_
  choose x hx using fun n => (B.mem_graph_iff).1 (p n).2
  have h1 (n : ℕ) : ((p n : X × X)).1 = (x n : X) := (hx n).1.symm
  have h2 (n : ℕ) : ((p n : X × X)).2 = B (x n) := (hx n).2.symm
  have hb1 (n : ℕ) : ‖(x n : X)‖ ≤ M := by
    rw [← h1]
    exact (norm_fst_le _).trans ((Submodule.norm_coe (p n)).le.trans (hp n))
  have hb2 (n : ℕ) : ‖B (x n)‖ ≤ M := by
    rw [← h2]
    exact (norm_snd_le _).trans ((Submodule.norm_coe (p n)).le.trans (hp n))
  obtain ⟨m, y, hm, hy⟩ := h x M hb1 hb2
  refine ⟨m, y, hm, hy.congr fun j => ?_⟩
  change K (x (m j) : X) = K ((p (m j) : X × X).1)
  rw [h1]

omit [CompleteSpace X] in
/-- The perturbation of `exists_compact_factor_of_graph` is `B + K`. -/
private theorem relativePerturbation_eq_addBounded {B : X →ₗ.[ℂ] X} {K : X →L[ℂ] X} {w : ℂ}
    {C : X →L[ℂ] X}
    (hC : ∀ x : B.domain, relativePerturbation B w C ⟨x, x.property⟩ =
      B x + (K.comp (graphFst B)) ⟨(x, B x), (LinearPMap.mem_graph_iff' B).mpr ⟨x, rfl⟩⟩) :
    relativePerturbation B w C = addBounded B K := by
  refine LinearPMap.ext rfl fun x hx _ => ?_
  exact (hC ⟨x, hx⟩).trans rfl

/-- **Weyl's theorem** (relatively compact perturbations, AMSY Cor. 4.1 and Prop. 4.5). Let `K` be
`B`-compact and `Ω ⊆ ρ(B)` open and preconnected, containing a point that is not an eigenvalue of
`B + K`. Then `σ(B + K) ∩ Ω` is countable and consists of isolated eigenvalues with finite-rank
Riesz projections. -/
theorem spectrum_addBounded_inter_subset_discreteSpectrum {B : X →ₗ.[ℂ] X} {K : X →L[ℂ] X}
    (hK : IsRelativelyCompact B K) {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hΩ : Ω ⊆ resolventSet B) (hreg : ∃ z ∈ Ω, ¬ HasEigenvalue (addBounded B K) z) :
    (spectrum (addBounded B K) ∩ Ω).Countable ∧
      spectrum (addBounded B K) ∩ Ω ⊆ discreteSpectrum (addBounded B K) := by
  obtain ⟨w, hwΩ, -⟩ := id hreg
  obtain ⟨C, hCc, hC⟩ := exists_compact_factor_of_graph B (hΩ hwΩ) (K.comp (graphFst B)) hK
  have he := relativePerturbation_eq_addBounded hC
  have hreg' : ∃ z ∈ Ω, ¬ HasEigenvalue (relativePerturbation B w C) z := by
    rw [he]
    exact hreg
  have hd := spectrum_relativePerturbation_discrete B w C ho hc hΩ hCc hreg'
  rw [he] at hd
  refine ⟨hd.1, fun z hz => ?_⟩
  obtain ⟨hev, r, hr, -, hball, hfin⟩ := hd.2 z hz
  exact ⟨hev, r, hr, hball, hfin⟩

/-- **Weyl's theorem**, essential-spectrum form: under the hypotheses of
`spectrum_addBounded_inter_subset_discreteSpectrum`, the essential spectrum of `B + K` does not
meet `Ω`. -/
theorem essentialSpectrum_addBounded_inter_eq_empty {B : X →ₗ.[ℂ] X} {K : X →L[ℂ] X}
    (hK : IsRelativelyCompact B K) {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hΩ : Ω ⊆ resolventSet B) (hreg : ∃ z ∈ Ω, ¬ HasEigenvalue (addBounded B K) z) :
    essentialSpectrum (addBounded B K) ∩ Ω = ∅ := by
  have hd := spectrum_addBounded_inter_subset_discreteSpectrum hK ho hc hΩ hreg
  refine eq_empty_iff_forall_notMem.2 fun z hz => hz.1.2 (hd.2 ⟨hz.1.1, hz.2⟩)

omit [CompleteSpace X] in
/-- An eigenvalue is in the spectrum, so a point of the resolvent set is not an eigenvalue. -/
theorem not_hasEigenvalue_of_mem_resolventSet {A : X →ₗ.[ℂ] X} {z : ℂ}
    (hz : z ∈ resolventSet A) : ¬ HasEigenvalue A z :=
  fun h => h.mem_spectrum hz

omit [CompleteSpace X] in
/-- **Resolvent from a lower bound and surjectivity**: if `‖(z - A) x‖ ≥ δ ‖x‖` on `D(A)` and
`z - A` is onto, then `z ∈ ρ(A)` and `‖R(z)‖ ≤ δ⁻¹`. -/
theorem mem_resolventSet_of_forall {A : X →ₗ.[ℂ] X} {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x : A.domain, δ * ‖(x : X)‖ ≤ ‖z • (x : X) - A x‖)
    (hsurj : ∀ y : X, ∃ x : A.domain, z • (x : X) - A x = y) :
    z ∈ resolventSet A ∧ ‖resolvent A z‖ ≤ δ⁻¹ := by
  let S : A.domain →ₗ[ℂ] X := z • A.domain.subtype - A.toFun
  have hS (x : A.domain) : S x = z • (x : X) - A x := rfl
  have hinj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).2 fun x hx => ?_
    have h1 := hlow x
    rw [← hS, hx, norm_zero] at h1
    exact Subtype.ext (norm_eq_zero.1 (le_antisymm
      (nonpos_of_mul_nonpos_right h1 hδ) (norm_nonneg _)))
  have hsur : Function.Surjective S := fun y => (hsurj y).imp fun x hx => (hS x).trans hx
  let e := LinearEquiv.ofBijective S ⟨hinj, hsur⟩
  let R₀ : X →ₗ[ℂ] X := A.domain.subtype ∘ₗ e.symm.toLinearMap
  have hR₀ (y : X) : ‖R₀ y‖ ≤ δ⁻¹ * ‖y‖ := by
    have h1 := hlow (e.symm y)
    have h2 : S (e.symm y) = y := e.apply_symm_apply y
    rw [← hS, h2] at h1
    rw [le_inv_mul_iff₀ hδ]
    exact h1
  let R : X →L[ℂ] X := R₀.mkContinuous δ⁻¹ hR₀
  have hRa : HasResolventAt A z R := by
    refine ⟨fun y => ⟨(e.symm y).2, ?_⟩, fun x => ?_⟩
    · exact (hS (e.symm y)).symm.trans (e.apply_symm_apply y)
    · change ((e.symm (S x) : A.domain) : X) = x
      rw [show e.symm (S x) = x from e.symm_apply_apply x]
  refine ⟨⟨R, hRa⟩, ?_⟩
  rw [hRa.resolvent_eq]
  exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 hδ.le) _

end Spectral
