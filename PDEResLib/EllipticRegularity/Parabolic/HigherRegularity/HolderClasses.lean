import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.ParabolicSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Parabolic Hölder classes of all orders

The local class `ParabolicHolderOn α k u U` on an open set `U` of the space-time: all derivatives
of `u` of the parabolic order at most `k` exist and are locally `α`-Hölder for the parabolic
distance. A derivative in space has the order `1` and a derivative in time has the order `2`. For
`k = 2` this is the class `C^{2+α,1+α/2}_loc`.

For `k = 1` there is no condition on the time differences of `u` of the order `(1 + α)/2`; in the
regularity theory this makes the assumptions on the coefficients weaker.

## Main definitions

* `ParabolicHolderOn α k u U`: the class.

## Main results

* `ParabolicHolderOn.of_le`: the classes decrease with `k`.
* `ParabolicHolderOn.add`, `ParabolicHolderOn.bilin`: sums and products.
* `ParabolicHolderOn.spaceFDeriv`: the spatial differential loses one order.
* `ContDiffOn.parabolicHolderOn`: functions of class `C^{k+1}` in space-time belong to the class.
* `ParabolicHolderOn.contDiffOn`: the class of the order `2n` is contained in `C^n`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter I.
-/

open Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {α : ℝ} {k : ℕ} {u v : ℝ × E → F} {U V : Set (ℝ × E)} {z : ℝ × E}

/-! ### Rules for the derivatives -/

omit [NormedSpace ℝ E] in
/-- The slice of an open set in space is a neighbourhood. -/
theorem slice_space_mem_nhds (hU : IsOpen U) (hz : z ∈ U) : ∀ᶠ y in 𝓝 z.2, (z.1, y) ∈ U :=
  (hU.preimage (f := fun y : E ↦ (z.1, y)) (by fun_prop)).mem_nhds hz

omit [NormedSpace ℝ E] in
/-- The slice of an open set in time is a neighbourhood. -/
theorem slice_time_mem_nhds (hU : IsOpen U) (hz : z ∈ U) : ∀ᶠ s in 𝓝 z.1, (s, z.2) ∈ U :=
  (hU.preimage (f := fun s : ℝ ↦ (s, z.2)) (by fun_prop)).mem_nhds hz

omit [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The slices in space of functions which agree on an open set. -/
theorem eventuallyEq_slice_space (hU : IsOpen U) (h : EqOn v u U) (hz : z ∈ U) :
    (fun y ↦ v (z.1, y)) =ᶠ[𝓝 z.2] fun y ↦ u (z.1, y) :=
  (slice_space_mem_nhds hU hz).mono fun _ hy ↦ h hy

omit [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The slices in time of functions which agree on an open set. -/
theorem eventuallyEq_slice_time (hU : IsOpen U) (h : EqOn v u U) (hz : z ∈ U) :
    (fun s ↦ v (s, z.2)) =ᶠ[𝓝 z.1] fun s ↦ u (s, z.2) :=
  (slice_time_mem_nhds hU hz).mono fun _ hs ↦ h hs

/-- Spatial differentials of functions which agree on an open set. -/
theorem spaceFDeriv_congr (hU : IsOpen U) (h : EqOn v u U) :
    EqOn (spaceFDeriv v) (spaceFDeriv u) U :=
  fun _ hz ↦ (eventuallyEq_slice_space hU h hz).fderiv_eq

omit [NormedSpace ℝ E] in
/-- Time derivatives of functions which agree on an open set. -/
theorem timeDeriv_congr (hU : IsOpen U) (h : EqOn v u U) :
    EqOn (timeDeriv v) (timeDeriv u) U :=
  fun _ hz ↦ (eventuallyEq_slice_time hU h hz).deriv_eq

/-! ### The classes -/

/-- The **local parabolic Hölder class of the order `k + α`**: the derivatives of the parabolic
order at most `k` exist on `U` and are locally `α`-Hölder for the parabolic distance. -/
def ParabolicHolderOn (α : ℝ) : ℕ → (ℝ × E → F) → Set (ℝ × E) → Prop
  | 0, u, U => LocParabolicHolderOn α u U
  | 1, u, U => LocParabolicHolderOn α u U ∧
      (∀ z ∈ U, DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2) ∧
        ∀ a : E, LocParabolicHolderOn α (fun z ↦ spaceFDeriv u z a) U
  | k + 2, u, U => LocParabolicHolderOn α u U ∧
      (∀ z ∈ U, DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2) ∧
        (∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ u (s, z.2)) z.1) ∧
          (∀ a : E, ParabolicHolderOn α (k + 1) (fun z ↦ spaceFDeriv u z a) U) ∧
            ParabolicHolderOn α k (timeDeriv u) U

/-- Functions in the classes are locally Hölder continuous. -/
theorem ParabolicHolderOn.locHolder (h : ParabolicHolderOn α k u U) :
    LocParabolicHolderOn α u U :=
  match k, h with
  | 0, h => h
  | 1, h => h.1
  | _ + 2, h => h.1

/-- Functions in the classes of positive order are differentiable in space. -/
theorem ParabolicHolderOn.differentiableAt_space (h : ParabolicHolderOn α (k + 1) u U) :
    ∀ z ∈ U, DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2 :=
  match k, h with
  | 0, h => h.2.1
  | _ + 1, h => h.2.1

/-- Functions in the classes of order at least two are differentiable in time. -/
theorem ParabolicHolderOn.differentiableAt_time (h : ParabolicHolderOn α (k + 2) u U) :
    ∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ u (s, z.2)) z.1 := h.2.2.1

/-- A directional derivative in space loses one order. -/
theorem ParabolicHolderOn.spaceFDeriv_apply (h : ParabolicHolderOn α (k + 1) u U) (a : E) :
    ParabolicHolderOn α k (fun z ↦ spaceFDeriv u z a) U :=
  match k, h with
  | 0, h => h.2.2 a
  | _ + 1, h => h.2.2.2.1 a

/-- The derivative in time loses two orders. -/
theorem ParabolicHolderOn.timeDeriv (h : ParabolicHolderOn α (k + 2) u U) :
    ParabolicHolderOn α k (timeDeriv u) U := h.2.2.2.2

/-- The classes decrease with `k`. -/
theorem ParabolicHolderOn.of_succ : ∀ {k : ℕ} {u : ℝ × E → F},
    ParabolicHolderOn α (k + 1) u U → ParabolicHolderOn α k u U
  | 0, _, h => h.1
  | 1, _, h => ⟨h.1, h.2.1, fun a ↦ (h.2.2.2.1 a).1⟩
  | _ + 2, _, h => ⟨h.1, h.2.1, h.2.2.1, fun a ↦ (h.2.2.2.1 a).of_succ, h.2.2.2.2.of_succ⟩

/-- The classes decrease with the order. -/
theorem ParabolicHolderOn.of_le {m : ℕ} (h : ParabolicHolderOn α k u U) (hm : m ≤ k) :
    ParabolicHolderOn α m u U := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- Restriction to a smaller set. -/
theorem ParabolicHolderOn.mono (hVU : V ⊆ U) : ∀ {k : ℕ} {u : ℝ × E → F},
    ParabolicHolderOn α k u U → ParabolicHolderOn α k u V
  | 0, _, h => LocHolderOn.mono (X := ParabolicSpace E) h hVU
  | 1, _, h => ⟨LocHolderOn.mono (X := ParabolicSpace E) h.1 hVU, fun z hz ↦ h.2.1 z (hVU hz),
      fun a ↦ LocHolderOn.mono (X := ParabolicSpace E) (h.2.2 a) hVU⟩
  | _ + 2, _, h => ⟨LocHolderOn.mono (X := ParabolicSpace E) h.1 hVU,
      fun z hz ↦ h.2.1 z (hVU hz), fun z hz ↦ h.2.2.1 z (hVU hz),
      fun a ↦ (h.2.2.2.1 a).mono hVU, h.2.2.2.2.mono hVU⟩

/-- Membership in the classes is a local property. -/
theorem ParabolicHolderOn.of_locally : ∀ {k : ℕ} {u : ℝ × E → F},
    (∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ ParabolicHolderOn α k u V) → ParabolicHolderOn α k u U
  | 0, _, h => fun z hz ↦ by
      obtain ⟨V, -, hzV, hV⟩ := h z hz
      exact hV z hzV
  | 1, _, h => by
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun a z hz ↦ ?_⟩ <;> obtain ⟨V, -, hzV, hV⟩ := h z hz
      exacts [hV.1 z hzV, hV.2.1 z hzV, hV.2.2 a z hzV]
  | _ + 2, _, h => by
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun a ↦ .of_locally fun z hz ↦ ?_,
        .of_locally fun z hz ↦ ?_⟩ <;> obtain ⟨V, hVo, hzV, hV⟩ := h z hz
      exacts [hV.1 z hzV, hV.2.1 z hzV, hV.2.2.1 z hzV, ⟨V, hVo, hzV, hV.2.2.2.1 a⟩,
        ⟨V, hVo, hzV, hV.2.2.2.2⟩]

/-- Functions which agree on an open set belong to the same classes. -/
theorem ParabolicHolderOn.congr (hU : IsOpen U) : ∀ {k : ℕ} {u v : ℝ × E → F},
    ParabolicHolderOn α k u U → EqOn v u U → ParabolicHolderOn α k v U
  | 0, _, _, h, huv => LocHolderOn.congr (X := ParabolicSpace E) h hU huv
  | 1, _, _, h, huv => ⟨LocHolderOn.congr (X := ParabolicSpace E) h.1 hU huv,
      fun z hz ↦ (h.2.1 z hz).congr_of_eventuallyEq (eventuallyEq_slice_space hU huv hz),
      fun a ↦ LocHolderOn.congr (X := ParabolicSpace E) (h.2.2 a) hU fun _ hz ↦
        congrArg (fun L : E →L[ℝ] _ ↦ L a) (spaceFDeriv_congr hU huv hz)⟩
  | _ + 2, _, _, h, huv => ⟨LocHolderOn.congr (X := ParabolicSpace E) h.1 hU huv,
      fun z hz ↦ (h.2.1 z hz).congr_of_eventuallyEq (eventuallyEq_slice_space hU huv hz),
      fun z hz ↦ (h.2.2.1 z hz).congr_of_eventuallyEq (eventuallyEq_slice_time hU huv hz),
      fun a ↦ (h.2.2.2.1 a).congr hU fun _ hz ↦
        congrArg (fun L : E →L[ℝ] _ ↦ L a) (spaceFDeriv_congr hU huv hz),
      h.2.2.2.2.congr hU (timeDeriv_congr hU huv)⟩

/-! ### Algebra -/

/-- The sum of two functions in the class. -/
theorem ParabolicHolderOn.add (hU : IsOpen U) : ∀ {k : ℕ} {u v : ℝ × E → F},
    ParabolicHolderOn α k u U → ParabolicHolderOn α k v U →
      ParabolicHolderOn α k (fun z ↦ u z + v z) U
  | 0, _, _, hu, hv => LocHolderOn.add (X := ParabolicSpace E) hu hv
  | 1, _, _, hu, hv => ⟨LocHolderOn.add (X := ParabolicSpace E) hu.1 hv.1,
      fun z hz ↦ (hu.2.1 z hz).add (hv.2.1 z hz),
      fun a ↦ LocHolderOn.congr (X := ParabolicSpace E)
        (LocHolderOn.add (X := ParabolicSpace E) (hu.2.2 a) (hv.2.2 a)) hU fun z hz ↦
          congrArg (fun L : E →L[ℝ] _ ↦ L a) (fderiv_fun_add (hu.2.1 z hz) (hv.2.1 z hz))⟩
  | _ + 2, _, _, hu, hv => ⟨LocHolderOn.add (X := ParabolicSpace E) hu.1 hv.1,
      fun z hz ↦ (hu.2.1 z hz).add (hv.2.1 z hz),
      fun z hz ↦ (hu.2.2.1 z hz).add (hv.2.2.1 z hz),
      fun a ↦ ((hu.2.2.2.1 a).add hU (hv.2.2.2.1 a)).congr hU fun z hz ↦
        congrArg (fun L : E →L[ℝ] _ ↦ L a) (fderiv_fun_add (hu.2.1 z hz) (hv.2.1 z hz)),
      (hu.2.2.2.2.add hU hv.2.2.2.2).congr hU fun z hz ↦
        deriv_fun_add (hu.2.2.1 z hz) (hv.2.2.1 z hz)⟩

/-- The image of a function in the class under a continuous linear map. -/
theorem ParabolicHolderOn.clm_comp (hU : IsOpen U) (L : F →L[ℝ] G) : ∀ {k : ℕ} {u : ℝ × E → F},
    ParabolicHolderOn α k u U → ParabolicHolderOn α k (fun z ↦ L (u z)) U
  | 0, _, hu => LocHolderOn.clm_comp (X := ParabolicSpace E) L hu
  | 1, _, hu => ⟨LocHolderOn.clm_comp (X := ParabolicSpace E) L hu.1,
      fun z hz ↦ L.differentiableAt.comp z.2 (hu.2.1 z hz),
      fun a ↦ LocHolderOn.congr (X := ParabolicSpace E)
        (LocHolderOn.clm_comp (X := ParabolicSpace E) L (hu.2.2 a)) hU fun z hz ↦
          congrArg (fun L : E →L[ℝ] _ ↦ L a)
            (L.hasFDerivAt.comp z.2 (hu.2.1 z hz).hasFDerivAt).fderiv⟩
  | _ + 2, _, hu => ⟨LocHolderOn.clm_comp (X := ParabolicSpace E) L hu.1,
      fun z hz ↦ L.differentiableAt.comp z.2 (hu.2.1 z hz),
      fun z hz ↦ L.differentiableAt.comp z.1 (hu.2.2.1 z hz),
      fun a ↦ ((hu.2.2.2.1 a).clm_comp hU L).congr hU fun z hz ↦
        congrArg (fun L : E →L[ℝ] _ ↦ L a)
          (L.hasFDerivAt.comp z.2 (hu.2.1 z hz).hasFDerivAt).fderiv,
      (hu.2.2.2.2.clm_comp hU L).congr hU fun z hz ↦
        (L.hasFDerivAt.comp_hasDerivAt z.1 (hu.2.2.1 z hz).hasDerivAt).deriv⟩

/-- The difference of two functions in the class. -/
theorem ParabolicHolderOn.sub (hU : IsOpen U) (hu : ParabolicHolderOn α k u U)
    (hv : ParabolicHolderOn α k v U) : ParabolicHolderOn α k (fun z ↦ u z - v z) U := by
  simpa [sub_eq_add_neg] using hu.add hU (hv.clm_comp hU (-ContinuousLinearMap.id ℝ F))

/-- The derivative of a product in a direction of the space. -/
theorem spaceFDeriv_bilin (B : F →L[ℝ] G →L[ℝ] H) {u : ℝ × E → F} {v : ℝ × E → G}
    (hu : DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2)
    (hv : DifferentiableAt ℝ (fun y ↦ v (z.1, y)) z.2) (a : E) :
    spaceFDeriv (fun z ↦ B (u z) (v z)) z a =
      B (u z) (spaceFDeriv v z a) + B (spaceFDeriv u z a) (v z) := by
  have h := (B.hasFDerivAt_of_bilinear hu.hasFDerivAt hv.hasFDerivAt).fderiv
  exact (congrArg (fun L : E →L[ℝ] H ↦ L a) h).trans (by simp [spaceFDeriv])

/-- The product rule for functions of one variable. -/
theorem hasDerivAt_bilin (B : F →L[ℝ] G →L[ℝ] H) {p : ℝ → F} {q : ℝ → G} {p' : F} {q' : G} {t : ℝ}
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ B (p s) (q s)) (B (p t) q' + B p' (q t)) t := by
  simpa using (B.hasFDerivAt_of_bilinear hp.hasFDerivAt hq.hasFDerivAt).hasDerivAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The time derivative of a product. -/
theorem timeDeriv_bilin (B : F →L[ℝ] G →L[ℝ] H) {u : ℝ × E → F} {v : ℝ × E → G}
    (hu : DifferentiableAt ℝ (fun s ↦ u (s, z.2)) z.1)
    (hv : DifferentiableAt ℝ (fun s ↦ v (s, z.2)) z.1) :
    timeDeriv (fun z ↦ B (u z) (v z)) z = B (u z) (timeDeriv v z) + B (timeDeriv u z) (v z) :=
  (hasDerivAt_bilin B hu.hasDerivAt hv.hasDerivAt).deriv

/-- Products of functions in the class by continuous bilinear maps. -/
theorem ParabolicHolderOn.bilin (hU : IsOpen U) (hα : 0 < α) (B : F →L[ℝ] G →L[ℝ] H) :
    ∀ {k : ℕ} {u : ℝ × E → F} {v : ℝ × E → G}, ParabolicHolderOn α k u U →
      ParabolicHolderOn α k v U → ParabolicHolderOn α k (fun z ↦ B (u z) (v z)) U
  | 0, _, _, hu, hv => LocHolderOn.bilin (X := ParabolicSpace E) B hα hu hv
  | 1, _, _, hu, hv => ⟨LocHolderOn.bilin (X := ParabolicSpace E) B hα hu.1 hv.1,
      fun z hz ↦ (B.hasFDerivAt_of_bilinear (hu.2.1 z hz).hasFDerivAt
        (hv.2.1 z hz).hasFDerivAt).differentiableAt,
      fun a ↦ LocHolderOn.congr (X := ParabolicSpace E)
        (LocHolderOn.add (X := ParabolicSpace E)
          (LocHolderOn.bilin (X := ParabolicSpace E) B hα hu.1 (hv.2.2 a))
          (LocHolderOn.bilin (X := ParabolicSpace E) B hα (hu.2.2 a) hv.1)) hU
          fun z hz ↦ spaceFDeriv_bilin B (hu.2.1 z hz) (hv.2.1 z hz) a⟩
  | _ + 2, _, _, hu, hv => ⟨LocHolderOn.bilin (X := ParabolicSpace E) B hα hu.1 hv.1,
      fun z hz ↦ (B.hasFDerivAt_of_bilinear (hu.2.1 z hz).hasFDerivAt
        (hv.2.1 z hz).hasFDerivAt).differentiableAt,
      fun z hz ↦ (hasDerivAt_bilin B (hu.2.2.1 z hz).hasDerivAt
        (hv.2.2.1 z hz).hasDerivAt).differentiableAt,
      fun a ↦ ((hu.of_succ.bilin hU hα B (hv.2.2.2.1 a)).add hU
        ((hu.2.2.2.1 a).bilin hU hα B hv.of_succ)).congr hU
          fun z hz ↦ spaceFDeriv_bilin B (hu.2.1 z hz) (hv.2.1 z hz) a,
      ((hu.of_succ.of_succ.bilin hU hα B hv.2.2.2.2).add hU
        (hu.2.2.2.2.bilin hU hα B hv.of_succ.of_succ)).congr hU
          fun z hz ↦ timeDeriv_bilin B (hu.2.2.1 z hz) (hv.2.2.1 z hz)⟩

/-- Constant functions belong to all classes. -/
theorem parabolicHolderOn_const (c : F) : ∀ k, ParabolicHolderOn α k (fun _ : ℝ × E ↦ c) U := by
  have h0 : ∀ c : F, LocParabolicHolderOn α (fun _ : ℝ × E ↦ c) U := fun c z _ ↦
    ⟨0, le_rfl, univ, univ_mem, by simp⟩
  have h1 : ∀ (c : F) (a : E),
      (fun z : ℝ × E ↦ Parabolic.spaceFDeriv (fun _ ↦ c) z a) = fun _ ↦ 0 := fun c a ↦
    funext fun z ↦ by simp [Parabolic.spaceFDeriv]
  have h2 : ∀ c : F, Parabolic.timeDeriv (fun _ : ℝ × E ↦ c) = fun _ ↦ 0 := fun c ↦
    funext fun z ↦ by simp [Parabolic.timeDeriv]
  intro k
  induction k using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    match k with
    | 0 => exact h0 c
    | 1 => exact ⟨h0 c, fun _ _ ↦ by fun_prop, fun a ↦ by rw [h1]; exact h0 0⟩
    | k + 2 =>
      refine ⟨h0 c, fun _ _ ↦ by fun_prop, fun _ _ ↦ by fun_prop, fun a ↦ ?_, ?_⟩
      · rw [h1]
        exact ih (k + 1) (by omega) 0
      · rw [h2]
        exact ih k (by omega) 0

/-- Finite sums of functions in the class. -/
theorem ParabolicHolderOn.sum {ι : Type*} (hU : IsOpen U) {f : ι → ℝ × E → F} (s : Finset ι)
    (h : ∀ i, ParabolicHolderOn α k (f i) U) :
    ParabolicHolderOn α k (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using parabolicHolderOn_const 0 k
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i).add hU ih

/-- A function with values in the continuous linear maps on a space of finite dimension is in the
class if its values at every vector are. -/
theorem ParabolicHolderOn.of_clm_apply [FiniteDimensional ℝ G] (hU : IsOpen U)
    {f : ℝ × E → G →L[ℝ] F} (h : ∀ a, ParabolicHolderOn α k (fun z ↦ f z a) U) :
    ParabolicHolderOn α k f U := by
  set b := Module.finBasis ℝ G
  set c : Fin (Module.finrank ℝ G) → G →L[ℝ] ℝ := fun i ↦
    LinearMap.toContinuousLinearMap (b.coord i)
  refine (ParabolicHolderOn.sum hU Finset.univ fun i ↦ (h (b i)).clm_comp hU
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ G F (c i))).congr hU fun z _ ↦ ?_
  ext a
  have h1 : f z a = ∑ i, b.repr a i • f z (b i) := by
    conv_lhs => rw [← b.sum_repr a]
    simp only [map_sum, map_smul]
  simpa [c, sum_apply] using h1

/-- **The spatial differential loses one order.** -/
theorem ParabolicHolderOn.spaceFDeriv [FiniteDimensional ℝ E] (hU : IsOpen U)
    (h : ParabolicHolderOn α (k + 1) u U) : ParabolicHolderOn α k (spaceFDeriv u) U :=
  .of_clm_apply hU h.spaceFDeriv_apply

/-! ### The relation to differentiability in space-time -/

/-- `C¹` functions are locally Hölder for the parabolic distance. -/
theorem _root_.ContDiffOn.locParabolicHolderOn (hu : ContDiffOn ℝ 1 u U) (hU : IsOpen U)
    (hα1 : α ≤ 1) : LocParabolicHolderOn α u U := fun z hz ↦ by
  obtain ⟨K, N, hN, hK⟩ := (hu.contDiffAt (hU.mem_nhds hz)).exists_lipschitzOnWith
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hN
  obtain ⟨r, ⟨hr, -, hrV⟩, hr1⟩ := ((eventually_parabolicBall_subset hVo hzV).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine ⟨K, K.2, parabolicBall z r, (isOpen_parabolicBall z r).mem_nhds
    (mem_parabolicBall_self z hr), fun y hy w hw ↦ ?_⟩
  have h1 : parabolicDist y w ≤ 1 := by
    have h2 := (mem_parabolicBall hr).1 hy
    have h3 := (mem_parabolicBall hr).1 hw
    linarith [parabolicDist_triangle y z w, parabolicDist_comm w z, hr1.2]
  have h4 : dist (α := ℝ × E) y w ≤ parabolicDist y w := by
    refine max_le ((abs_sub_le_sq_parabolicDist y w).trans
      (by nlinarith [parabolicDist_nonneg (E := E) y w])) (le_max_right _ _)
  have h5 : parabolicDist y w ≤ parabolicDist y w ^ α := by
    calc parabolicDist y w = parabolicDist y w ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge_of_imp (parabolicDist_nonneg _ _) h1 hα1
          fun _ h ↦ absurd h one_ne_zero
  rw [← dist_eq_norm]
  exact (hK.dist_le_mul y (hV (hrV hy)) w (hV (hrV hw))).trans
    (mul_le_mul_of_nonneg_left (h4.trans h5) K.2)

/-- **Functions of class `C^{k+1}` in space-time belong to the class of the order `k + α`**,
`α ≤ 1`. -/
theorem _root_.ContDiffOn.parabolicHolderOn (hU : IsOpen U) (hα1 : α ≤ 1) :
    ∀ {k : ℕ} {u : ℝ × E → F}, ContDiffOn ℝ (k + 1 : ℕ) u U → ParabolicHolderOn α k u U := by
  have hd : ∀ {k : ℕ} {u : ℝ × E → F}, ContDiffOn ℝ (k + 1 + 1 : ℕ) u U → ∀ a : E,
      ContDiffOn ℝ (k + 1 : ℕ) (fun z ↦ Parabolic.spaceFDeriv u z a) U := fun hu a z hz ↦
    ((contDiffAt_spaceFDeriv (hu.contDiffAt (hU.mem_nhds hz)) (by norm_cast)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hs : ∀ {k : ℕ} {u : ℝ × E → F}, ContDiffOn ℝ (k + 1 : ℕ) u U → ∀ z ∈ U,
      DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2 := fun hu z hz ↦
    (contDiffAt_slice (hu.contDiffAt (hU.mem_nhds hz))).differentiableAt (by simp)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hu
    have h0 : LocParabolicHolderOn α u U :=
      (hu.of_le (by exact_mod_cast Nat.le_add_left 1 k)).locParabolicHolderOn hU hα1
    match k with
    | 0 => exact h0
    | 1 => exact ⟨h0, hs hu, fun a ↦ (hd hu a).locParabolicHolderOn hU hα1⟩
    | k + 2 =>
      refine ⟨h0, hs hu, fun z hz ↦ (contDiffAt_slice_time
        (hu.contDiffAt (hU.mem_nhds hz))).differentiableAt (by simp),
        fun a ↦ ih (k + 1) (by omega) (hd hu a), ih k (by omega) fun z hz ↦ ?_⟩
      exact (contDiffAt_timeDeriv (m := (k + 1 : ℕ)) (hu.contDiffAt (hU.mem_nhds hz))
        (by norm_cast; omega)).contDiffWithinAt

/-- **The class of the order `2n + α` is contained in `C^n`.** -/
theorem ParabolicHolderOn.contDiffOn [FiniteDimensional ℝ E] (hU : IsOpen U) (hα : 0 < α) :
    ∀ {n : ℕ} {u : ℝ × E → F}, ParabolicHolderOn α (2 * n) u U → ContDiffOn ℝ n u U := by
  intro n
  induction n with
  | zero => exact fun h ↦ contDiffOn_zero.2 (h.locHolder.continuousOn hα)
  | succ n ih =>
    intro u h
    have h2 : ParabolicHolderOn α (2 * n + 2) u U := h
    have h3 : ContDiffOn ℝ n (Parabolic.timeDeriv u) U := ih h2.timeDeriv
    have h4 : ∀ a, ContDiffOn ℝ n (fun z ↦ Parabolic.spaceFDeriv u z a) U := fun a ↦
      ih (h2.spaceFDeriv_apply a).of_succ
    have h5 : ContDiffOn ℝ n (Parabolic.spaceFDeriv u) U := contDiffOn_clm_apply.2 h4
    set D : ℝ × E → ℝ × E →L[ℝ] F := fun z ↦
      ((ContinuousLinearMap.toSpanSingleton ℝ (Parabolic.timeDeriv u z)).coprod
        (Parabolic.spaceFDeriv u z)) with hD
    have h6 : ∀ z ∈ U, HasFDerivAt u (D z) z := fun z hz ↦ by
      refine (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := z) (f := fun s y ↦ u (s, y))
        (f₁ := fun s y ↦ ContinuousLinearMap.toSpanSingleton ℝ (Parabolic.timeDeriv u (s, y)))
        (f₂ := fun s y ↦ Parabolic.spaceFDeriv u (s, y)) ?_ ?_ ?_ ?_).hasFDerivAt
      · filter_upwards [hU.mem_nhds hz] with w hw
        exact (h2.differentiableAt_time w hw).hasDerivAt.hasFDerivAt
      · filter_upwards [hU.mem_nhds hz] with w hw
        exact (h2.differentiableAt_space w hw).hasFDerivAt
      · exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).continuous.continuousAt
          (x := Parabolic.timeDeriv u z)).comp
            (h3.continuousOn.continuousAt (hU.mem_nhds hz))
      · exact h5.continuousOn.continuousAt (hU.mem_nhds hz)
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun z hz ↦ (h6 z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h7 : D = fun z ↦ (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)
        (Parabolic.timeDeriv u z)).comp (ContinuousLinearMap.fst ℝ ℝ E) +
          (Parabolic.spaceFDeriv u z).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
      funext z
      ext <;> simp [hD]
    refine ContDiffOn.congr ?_ fun z hz ↦ (h6 z hz).fderiv
    rw [h7]
    have h8 : ContDiffOn ℝ n (fun z ↦ ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)
        (Parabolic.timeDeriv u z)) U :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).contDiff.comp_contDiffOn h3
    have h9 := h8.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ E))
    have h10 := h5.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E))
    exact h9.add h10

end EllipticRegularity.Parabolic
