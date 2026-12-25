import PDE.FunctionSpaces.SobolevSpace.BoundedDomainSmoothElements

/-!
# Smooth and constant functions as elements of `W^{1,p}(U)`, `U` bounded, any `p`

`Sobolev.smoothClass` realises a `C¹` function as an element of `H¹(U) = W^{1,2}(U)` for bounded
`U`. Here we provide the same construction for an arbitrary exponent `p`
(`Sobolev.smoothClassP`, `Sobolev.constClassP`), with the identification of the weak derivatives
with the classical partial derivatives (`smoothClassP_weakDeriv`, `constClassP_weakDeriv`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- A continuous function is in `L^p(U)` for every `p` when `U` is bounded. -/
theorem contClass_memLp' (hb : Bornology.IsBounded U) (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ}
    (hφ : Continuous φ) :
    MemLp ((contClass (U := U) hφ : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  haveI : IsFiniteMeasure (μU d U) := ⟨measure_lt_top_of_isBounded hb⟩
  refine (memLp_congr_ae (contClass_coe hφ)).mpr ?_
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  refine MemLp.of_bound hφ.aestronglyMeasurable M ?_
  exact ae_mono (Measure.restrict_mono subset_closure le_rfl)
    ((ae_restrict_iff' hb.isCompact_closure.isClosed.measurableSet).mpr
      (ae_of_all _ (fun x hx => hM x hx)))

/-- The `C¹` function `φ` as an element of `W^{1,p}(U)` (`U` bounded open, any `p`). -/
noncomputable def smoothClassP (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) : WkpU d 1 p U hU :=
  ⟨contClass (U := U) hφ.continuous, by
    refine ⟨contClass_memLp' hb p hφ.continuous, ?_⟩
    rintro ⟨nv, hpos⟩ hn s
    have h1 : nv = 1 := by
      have h2 : nv ≤ 1 := hn
      omega
    subst h1
    refine ⟨⟨contClass (U := U) (continuous_derivAlong hφ s), isWeakMultiDerivU_contClass hU hφ s⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU s (contClass (U := U) hφ.continuous)
      ⟨contClass (U := U) (continuous_derivAlong hφ s), isWeakMultiDerivU_contClass hU hφ s⟩
      (contClass (U := U) (continuous_derivAlong hφ s)) (isWeakMultiDerivU_contClass hU hφ s)
    exact (memLp_congr_ae huniq).mpr (contClass_memLp' hb p (continuous_derivAlong hφ s))⟩

theorem smoothClassP_coe (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) : ⇑(smoothClassP hU hb p hφ) =ᵐ[μU d U] φ :=
  contClass_coe hφ.continuous

theorem smoothClassP_weakDeriv (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    (WkpU.weakDeriv (smoothClassP hU hb p hφ) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have huniq := WeakmultiderivU_unique hU (fun _ => i)
    (contClass (U := U) hφ.continuous)
    (WkpU.hasWeakDeriv (smoothClassP hU hb p hφ) 1 le_rfl (fun _ => i))
    (contClass (U := U) (continuous_derivAlong hφ (fun _ => i)))
    (isWeakMultiDerivU_contClass hU hφ (fun _ => i))
  refine huniq.trans ((contClass_coe _).trans (ae_of_all _ fun x => ?_))
  rw [derivAlong_eq_partialDeriv]
  rfl

/-- The constant function `c` as an element of `W^{1,p}(U)` (`U` bounded open, any `p`). -/
noncomputable def constClassP (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞) (c : ℝ) :
    WkpU d 1 p U hU :=
  smoothClassP hU hb p (contDiff_const (c := c))

theorem constClassP_coe (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞) (c : ℝ) :
    ⇑(constClassP hU hb p c) =ᵐ[μU d U] fun _ => c :=
  smoothClassP_coe hU hb p _

theorem constClassP_weakDeriv (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞) (c : ℝ)
    (i : Fin d) :
    (WkpU.weakDeriv (constClassP hU hb p c) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun _ => 0 := by
  filter_upwards [smoothClassP_weakDeriv hU hb p (contDiff_const (c := c)) i] with x hx
  have hx' : (WkpU.weakDeriv (constClassP hU hb p c) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x
      = fderiv ℝ (fun _ : Fin d → ℝ => c) x (Pi.single i 1) := hx
  rw [hx']
  simp

/-! ## A first-order membership criterion for `W^{1,p}(U)` -/

/-- **Membership criterion for `W^{1,p}(U)`**: an `L^p(U)` class `f ∈ L¹_loc(U)` whose first-order
weak derivatives `∂ᵢf = gᵢ` exist and lie in `L^p(U)` belongs to `W^{1,p}(U)`. -/
theorem mem_WkpU_one_of_weakDerivs {hU : IsOpen U} {p : ℝ≥0∞} (f : Lp_locU d 1 U)
    (hf : MemLp (f : (Fin d → ℝ) → ℝ) p (μU d U)) (g : Fin d → Lp_locU d 1 U)
    (hg : ∀ i, IsWeakMultiDerivU U (fun _ : Fin 1 => i) f (g i))
    (hgp : ∀ i, MemLp ((g i : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) p (μU d U)) :
    f ∈ WkpU d 1 p U hU := by
  refine ⟨hf, ?_⟩
  rintro ⟨nv, hpos⟩ hn s
  have h1 : nv = 1 := by
    have h2 : nv ≤ 1 := hn
    omega
  subst h1
  have hs : s = fun _ => s ⟨0, hpos⟩ := funext fun j => congrArg s (Fin.ext (by
    have := j.2
    simp only [PNat.mk_coe] at this
    omega))
  rw [hs]
  refine ⟨⟨g (s ⟨0, hpos⟩), hg _⟩, ?_⟩
  have huniq := WeakmultiderivU_unique hU (fun _ => s ⟨0, hpos⟩) f ⟨g (s ⟨0, hpos⟩), hg _⟩
    (g (s ⟨0, hpos⟩)) (hg _)
  exact (memLp_congr_ae huniq).mpr (hgp _)

/-- For `u ∈ W^{1,p}(U)` with `∂ᵢu = g` weakly, the canonical weak derivative is a.e. `g`. -/
theorem WkpU.weakDeriv_ae_eq_of_isWeakMultiDerivU {hU : IsOpen U} {p : ℝ≥0∞}
    (u : WkpU d 1 p U hU) (i : Fin d) {g : Lp_locU d 1 U}
    (hg : IsWeakMultiDerivU U (fun _ : Fin 1 => i) u.val g) :
    (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] ((g : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) :=
  WeakmultiderivU_unique hU (fun _ => i) u.val (WkpU.hasWeakDeriv u 1 le_rfl (fun _ => i)) g hg

end Sobolev
