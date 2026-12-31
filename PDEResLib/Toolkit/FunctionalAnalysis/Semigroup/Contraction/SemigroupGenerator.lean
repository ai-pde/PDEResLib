import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Contraction.ContractionSemigroup
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.ClosedOperatorIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The infinitesimal generator of a contraction semigroup (Evans §7.4.1)

Let `S : ℝ → (X →L[ℝ] X)` be a contraction semigroup (`ContractionSemigroup.IsContractionSemigroup`)
on a normed space `X`. Its **generator** `A` is the (unbounded) operator

* `D(A) = { u ∈ X : lim_{h ↓ 0} (S(h) u − u) / h exists }` (`generatorDomain`, a subspace),
* `A u = lim_{h ↓ 0} (S(h) u − u) / h` for `u ∈ D(A)` (`generator`, a linear map `D(A) →ₗ[ℝ] X`).

The limit relation `(S(h) u − u) / h → v` (`h ↓ 0`) is `HasGeneratorAt S u v`; limits are unique,
so `generator` is characterised by `hasGeneratorAt_generator` / `generator_eq_of_hasGeneratorAt`.

Main results (Evans §7.4.1, Theorem 1):

* `IsContractionSemigroup.hasGeneratorAt_apply`: `S(t) D(A) ⊆ D(A)` and `A S(t) u = S(t) A u`
  (`generator_apply_semigroup`);
* `IsContractionSemigroup.hasDerivWithinAt_Ioi`: `t ↦ S(t) u` has right derivative `S(t) A u`;
* `IsContractionSemigroup.sub_eq_integral`: `S(t) u − u = ∫₀ᵗ S(s) A u ds` for `u ∈ D(A)`;
* `IsContractionSemigroup.isClosedOperator_generator`: **`A` is a closed operator** (its graph is
  closed; the proof passes the identity `S(t) u − u = ∫₀ᵗ S(s) A u ds` to the closure of the graph
  and divides by `t ↓ 0`).
-/

open Filter Topology Set MeasureTheory intervalIntegral

namespace ContractionSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `(S(h) u − u) / h → v` as `h ↓ 0`: `u ∈ D(A)` with `A u = v`. -/
def HasGeneratorAt (S : ℝ → X →L[ℝ] X) (u v : X) : Prop :=
  Tendsto (fun h : ℝ ↦ h⁻¹ • (S h u - u)) (𝓝[>] 0) (𝓝 v)

namespace HasGeneratorAt

variable {S : ℝ → X →L[ℝ] X}

/-- The value of the generator at a point is unique. -/
theorem unique {u v v' : X} (h : HasGeneratorAt S u v) (h' : HasGeneratorAt S u v') : v = v' :=
  tendsto_nhds_unique h h'

/-- The generator of `S` takes `0` to `0`. -/
theorem zero : HasGeneratorAt S 0 0 := by
  have : (fun h : ℝ ↦ h⁻¹ • (S h 0 - 0)) = fun _ ↦ 0 := by
    funext h; simp
  unfold HasGeneratorAt; rw [this]; exact tendsto_const_nhds

/-- If the generator of `S` takes `u` to `v` and the generator of `S` takes `u'` to `v'`, then the
generator of `S` takes `u + u'` to `v + v'`. -/
theorem add {u v u' v' : X} (h : HasGeneratorAt S u v) (h' : HasGeneratorAt S u' v') :
    HasGeneratorAt S (u + u') (v + v') := by
  have := Filter.Tendsto.add h h'
  refine this.congr fun r ↦ ?_
  simp only [map_add, smul_sub, smul_add]
  abel

/-- If the generator of `S` takes `u` to `v`, then the generator of `S` takes `c • u` to `c • v`.
-/
theorem smul {u v : X} (c : ℝ) (h : HasGeneratorAt S u v) : HasGeneratorAt S (c • u) (c • v) := by
  have := Filter.Tendsto.const_smul h c
  refine this.congr fun r ↦ ?_
  simp only [map_smul, smul_sub, smul_comm r⁻¹ c]

/-- The generator relation is compatible with differences. -/
theorem sub {u v u' v' : X} (h : HasGeneratorAt S u v) (h' : HasGeneratorAt S u' v') :
    HasGeneratorAt S (u - u') (v - v') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

end HasGeneratorAt

/-- The domain `D(A)` of the generator: those `u` for which `(S(h) u − u)/h` converges as `h ↓ 0`.
-/
def generatorDomain (S : ℝ → X →L[ℝ] X) : Submodule ℝ X where
  carrier := {u | ∃ v, HasGeneratorAt S u v}
  zero_mem' := ⟨0, HasGeneratorAt.zero⟩
  add_mem' := fun ⟨v, hv⟩ ⟨v', hv'⟩ ↦ ⟨v + v', hv.add hv'⟩
  smul_mem' := fun c _ ⟨v, hv⟩ ↦ ⟨c • v, hv.smul c⟩

/-- A point is in the domain exactly when the generator has a value there. -/
theorem mem_generatorDomain_iff {S : ℝ → X →L[ℝ] X} {u : X} :
    u ∈ generatorDomain S ↔ ∃ v, HasGeneratorAt S u v := Iff.rfl

/-- The value `A u` of the generator on all of `X` (junk value `0` off `D(A)`). -/
noncomputable def generatorFun (S : ℝ → X →L[ℝ] X) (u : X) : X :=
  haveI : Nonempty X := ⟨0⟩
  limUnder (𝓝[>] (0 : ℝ)) (fun h : ℝ ↦ h⁻¹ • (S h u - u))

/-- On the domain, the generator function gives the value of the generator. -/
theorem hasGeneratorAt_generatorFun {S : ℝ → X →L[ℝ] X} {u : X} (hu : u ∈ generatorDomain S) :
    HasGeneratorAt S u (generatorFun S u) := by
  have : Nonempty X := ⟨0⟩
  exact tendsto_nhds_limUnder hu

/-- The generator function equals any value of the generator. -/
theorem generatorFun_eq_of_hasGeneratorAt {S : ℝ → X →L[ℝ] X} {u v : X} (h : HasGeneratorAt S u v) :
    generatorFun S u = v :=
  (hasGeneratorAt_generatorFun ⟨v, h⟩).unique h

/-- The **generator** `A : D(A) → X`, `A u = lim_{h ↓ 0} (S(h) u − u)/h`. -/
noncomputable def generator (S : ℝ → X →L[ℝ] X) : generatorDomain S →ₗ[ℝ] X where
  toFun u := generatorFun S u
  map_add' u u' := generatorFun_eq_of_hasGeneratorAt
    ((hasGeneratorAt_generatorFun u.property).add (hasGeneratorAt_generatorFun u'.property))
  map_smul' c u :=
    generatorFun_eq_of_hasGeneratorAt ((hasGeneratorAt_generatorFun u.property).smul c)

/-- The generator as a linear map has the values of the generator function. -/
theorem generator_apply (S : ℝ → X →L[ℝ] X) (u : generatorDomain S) :
    generator S u = generatorFun S u := rfl

/-- The defining property of the generator: `(S(h) u − u)/h → A u` as `h ↓ 0` for `u ∈ D(A)`. -/
theorem hasGeneratorAt_generator {S : ℝ → X →L[ℝ] X} (u : generatorDomain S) :
    HasGeneratorAt S u (generator S u) :=
  hasGeneratorAt_generatorFun u.property

/-- The generator as a linear map equals any value of the generator. -/
theorem generator_eq_of_hasGeneratorAt {S : ℝ → X →L[ℝ] X} {u v : X} (h : HasGeneratorAt S u v) :
    generator S ⟨u, ⟨v, h⟩⟩ = v :=
  generatorFun_eq_of_hasGeneratorAt h

namespace IsContractionSemigroup

variable {S : ℝ → X →L[ℝ] X}

/-- `S(t) D(A) ⊆ D(A)` and `A S(t) u = S(t) A u` (`t ≥ 0`), in `HasGeneratorAt` form. -/
theorem hasGeneratorAt_apply (hS : IsContractionSemigroup S) {u v : X} (h : HasGeneratorAt S u v)
    {t : ℝ} (ht : 0 ≤ t) : HasGeneratorAt S (S t u) (S t v) := by
  have hc : Tendsto (fun r : ℝ ↦ S t (r⁻¹ • (S r u - u))) (𝓝[>] 0) (𝓝 (S t v)) :=
    ((S t).continuous.tendsto v).comp h
  refine hc.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
  have hr' : 0 ≤ r := le_of_lt hr
  rw [map_smul, map_sub]
  congr 2
  have h1 : S (r + t) = (S r).comp (S t) := hS.map_add r t hr' ht
  have h2 : S (t + r) = (S t).comp (S r) := hS.map_add t r ht hr'
  rw [add_comm] at h1
  rw [h1] at h2
  exact (congrArg (fun T : X →L[ℝ] X ↦ T u) h2).symm

/-- `S(t) u ∈ D(A)` for `u ∈ D(A)`, `t ≥ 0`. -/
theorem apply_mem_generatorDomain (hS : IsContractionSemigroup S) {u : X}
    (hu : u ∈ generatorDomain S) {t : ℝ} (ht : 0 ≤ t) : S t u ∈ generatorDomain S :=
  let ⟨v, hv⟩ := hu
  ⟨S t v, hS.hasGeneratorAt_apply hv ht⟩

/-- `A S(t) u = S(t) A u` for `u ∈ D(A)`, `t ≥ 0`. -/
theorem generator_apply_semigroup (hS : IsContractionSemigroup S) (u : generatorDomain S) {t : ℝ}
    (ht : 0 ≤ t) :
    generator S ⟨S t u, hS.apply_mem_generatorDomain u.property ht⟩ = S t (generator S u) :=
  generator_eq_of_hasGeneratorAt (hS.hasGeneratorAt_apply (hasGeneratorAt_generator u) ht)

/-- Right derivative of `t ↦ S(t) u` at `t ≥ 0` is `S(t) A u`. -/
theorem hasDerivWithinAt_Ioi (hS : IsContractionSemigroup S) {u v : X} (h : HasGeneratorAt S u v)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ S s u) (S t v) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have hsub : Tendsto (fun s : ℝ ↦ s - t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun s hs ↦ mem_Ioi.2 (sub_pos.2 hs))
    exact ((continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)).mono_left
      nhdsWithin_le_nhds
  have := (hS.hasGeneratorAt_apply h ht).comp hsub
  refine this.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  simp only [Function.comp, slope_def_module]
  congr 2
  have h1 : S (s - t + t) = (S (s - t)).comp (S t) := hS.map_add _ _ (sub_nonneg.2 (le_of_lt hs)) ht
  rw [sub_add_cancel] at h1
  exact (congrArg (fun T : X →L[ℝ] X ↦ T u) h1).symm

/-- `s ↦ S(s) w` is interval integrable on `[0, t]` (`t ≥ 0`). -/
theorem intervalIntegrable (hS : IsContractionSemigroup S) {t : ℝ} (ht : 0 ≤ t) (w : X) :
    IntervalIntegrable (fun s ↦ S s w) volume 0 t :=
  ((hS.continuousOn w).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable

section Complete

variable [CompleteSpace X]

/-- **`S(t) u − u = ∫₀ᵗ S(s) A u ds`** for `u ∈ D(A)`, `A u = v`, `t ≥ 0`. -/
theorem sub_eq_integral (hS : IsContractionSemigroup S) {u v : X} (h : HasGeneratorAt S u v)
    {t : ℝ} (ht : 0 ≤ t) : S t u - u = ∫ s in (0:ℝ)..t, S s v := by
  have := integral_eq_sub_of_hasDeriv_right (f := fun s ↦ S s u) (f' := fun s ↦ S s v) (a := 0)
    (b := t) ((hS.continuousOn u).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
    (fun x hx ↦ hS.hasDerivWithinAt_Ioi h (le_of_lt (by simpa [ht] using hx.1)))
    (hS.intervalIntegrable ht v)
  rw [this, hS.apply_zero]

/-- The bounded operator `∫₀ᵗ S(s) ds : X → X`, `w ↦ ∫₀ᵗ S(s) w ds` (`t ≥ 0`), with norm `≤ t`. -/
noncomputable def integralOp (hS : IsContractionSemigroup S) {t : ℝ} (ht : 0 ≤ t) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ s in (0:ℝ)..t, S s w
      map_add' := fun w w' ↦ by
        change (∫ s in (0:ℝ)..t, S s (w + w')) = (∫ s in (0:ℝ)..t, S s w) + ∫ s in (0:ℝ)..t, S s w'
        rw [← intervalIntegral.integral_add (hS.intervalIntegrable ht w)
          (hS.intervalIntegrable ht w')]
        exact integral_congr fun s _ ↦ (S s).map_add w w'
      map_smul' := fun c w ↦ by
        change (∫ s in (0:ℝ)..t, S s (c • w)) = c • ∫ s in (0:ℝ)..t, S s w
        rw [← intervalIntegral.integral_smul]
        exact integral_congr fun s _ ↦ (S s).map_smul c w }
    t (fun w ↦ by
      have := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ‖w‖)
        (f := fun s ↦ S s w) (fun s hs ↦ by
          rw [uIoc_of_le ht] at hs
          exact hS.norm_apply_le (le_of_lt hs.1) w)
      simpa [abs_of_nonneg ht, mul_comm] using this)

omit [CompleteSpace X] in
/-- The integral operator is `w ↦ ∫₀ᵗ S s w ds`. -/
theorem integralOp_apply (hS : IsContractionSemigroup S) {t : ℝ} (ht : 0 ≤ t) (w : X) :
    hS.integralOp ht w = ∫ s in (0:ℝ)..t, S s w := rfl

/-- `(1/t) ∫₀ᵗ S(s) w ds → w` as `t ↓ 0`. -/
theorem tendsto_inv_smul_integral (hS : IsContractionSemigroup S) (w : X) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ s in (0:ℝ)..t, S s w) (𝓝[>] 0) (𝓝 w) := by
  have hd : HasDerivWithinAt (fun r : ℝ ↦ ∫ s in (0:ℝ)..r, S s w) (S 0 w) (Ici 0) 0 :=
    integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0) (hS.intervalIntegrable le_rfl w)
      (((hS.continuousOn w).mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0)
      ((hS.continuousOn w 0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self)
  rw [hS.apply_zero] at hd
  have hd' := (hd.mono Ioi_subset_Ici_self)
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hd'
  refine hd'.congr' (eventually_nhdsWithin_of_forall fun r _ ↦ ?_)
  simp [slope_def_module, integral_same]

/-- **The generator of a contraction semigroup is a closed operator** (Evans §7.4.1, Theorem 1). -/
theorem isClosedOperator_generator (hS : IsContractionSemigroup S) :
    ClosedOperator.IsClosedOperator (generatorDomain S) (generator S) := by
  refine isClosed_of_closure_subset fun q hq ↦ ?_
  -- the identity `S(t) x − x = ∫₀ᵗ S(s) y ds` holds on the graph, hence on its closure
  have key : ∀ t (ht : 0 ≤ t), S t q.1 - q.1 = hS.integralOp ht q.2 := by
    intro t ht
    have hcl : IsClosed {p : X × X | S t p.1 - p.1 = hS.integralOp ht p.2} :=
      isClosed_eq (((S t).continuous.comp continuous_fst).sub continuous_fst)
        ((hS.integralOp ht).continuous.comp continuous_snd)
    refine hcl.closure_subset_iff.2 (fun p hp ↦ ?_) hq
    obtain ⟨hp1, hA⟩ := ClosedOperator.mem_graph_iff.mp hp
    change S t p.1 - p.1 = hS.integralOp ht p.2
    rw [← hA, integralOp_apply]
    exact hS.sub_eq_integral (hasGeneratorAt_generator ⟨p.1, hp1⟩) ht
  have hgen : HasGeneratorAt S q.1 q.2 := by
    refine (hS.tendsto_inv_smul_integral q.2).congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
    change r⁻¹ • ∫ s in (0:ℝ)..r, S s q.2 = r⁻¹ • (S r q.1 - q.1)
    rw [key r (le_of_lt hr), integralOp_apply]
  exact ClosedOperator.mem_graph_iff.mpr ⟨⟨q.2, hgen⟩, generator_eq_of_hasGeneratorAt hgen⟩

end Complete

end IsContractionSemigroup

end ContractionSemigroup
