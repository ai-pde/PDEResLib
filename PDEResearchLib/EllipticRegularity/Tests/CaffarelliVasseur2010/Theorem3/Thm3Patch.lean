import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem3.Thm3Energy
import PDEResearchLib.Toolkit.FunctionSpaces.BMO.Basic

/-!
# Theorem 3, helpers: patching local Hölder representatives

Generic step: if every point `q = (τ, x₀)`, `τ ≥ t₀`, has a local representative `G q`, Hölder on the
cylinder `Z q = [τ − t₀/4, τ] × (x₀ + B_{t₀/4})` (uniform constants) and equal to `θ(t)` a.e. on
`x₀ + B_{t₀/4}` at each time of `Z q`, then `g(p) = G p p` is a global Hölder representative on
`[t₀, ∞) × ℝᴺ` (`patch_holder`). Two local representatives agree on the overlap of their cylinders:
they are continuous in `x` and agree a.e. (`Measure.eqOn_open_of_ae_eq`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A Hölder function is continuous. -/
theorem continuousOn_of_holder_metric {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {U : Set X} {C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (h : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ C * dist x y ^ α) :
    ContinuousOn f U := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  set δ := (ε / (C + 1)) ^ α⁻¹ with hδ
  have hεC : 0 < ε / (C + 1) := by positivity
  refine ⟨δ, by positivity, fun a ha hab => ?_⟩
  rw [Real.dist_eq]
  calc |f a - f b| ≤ C * dist a b ^ α := h a ha b hb
    _ ≤ C * δ ^ α := by gcongr
    _ = C * (ε / (C + 1)) := by rw [hδ, Real.rpow_inv_rpow hεC.le hα.ne']
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

theorem abs_apply_le_norm' (x : E) (i : Fin N) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- The cylinder `Z q = [τ − t₀/4, τ] × (x₀ + B_{t₀/4})` of the base point `q = (τ, x₀)`. -/
def patchCyl (t₀ : ℝ) (q : ℝ × E) : Set (ℝ × E) :=
  Icc (q.1 - t₀ / 4) q.1 ×ˢ BMO.cube q.2 (t₀ / 4)

theorem mem_patchCyl_self {t₀ : ℝ} (ht₀ : 0 < t₀) (q : ℝ × E) : q ∈ patchCyl t₀ q :=
  ⟨⟨by linarith, le_rfl⟩, by
    simp only [BMO.cube, mem_setOf_eq, sub_self, abs_zero]; exact fun _ => by positivity⟩

/-- `|x| ≤ N |x|_∞`-type bound: `|x − y| ≤ N ρ` on a cube of radius `ρ`. -/
theorem norm_sub_le_of_mem_cube {c x : E} {ρ : ℝ} (hx : x ∈ BMO.cube c ρ) : ‖x - c‖ ≤ N * ρ := by
  refine (norm_le_sum_abs _).trans ?_
  calc ∑ j, |(x - c) j| ≤ ∑ _j : Fin N, ρ := Finset.sum_le_sum fun j _ => by
        rw [PiLp.sub_apply]; exact (hx j).le
    _ = N * ρ := by simp

/-- The patching data: local Hölder representatives with uniform constants. -/
structure PatchData (θ : ℝ → E → ℝ) (t₀ M₁ C α : ℝ) (G : ℝ × E → ℝ × E → ℝ) : Prop where
  holder : ∀ q : ℝ × E, t₀ ≤ q.1 → ∀ p ∈ patchCyl t₀ q, ∀ p' ∈ patchCyl t₀ q,
    |G q p - G q p'| ≤ C * M₁ * (dist p p' / (t₀ / 2)) ^ α
  ae_eq : ∀ q : ℝ × E, t₀ ≤ q.1 → ∀ t ∈ Icc (q.1 - t₀ / 4) q.1,
    ∀ᵐ x ∂(volume.restrict (BMO.cube q.2 (t₀ / 4))), θ t x = G q (t, x)
  bdd : ∀ t, t₀ / 2 ≤ t → ∀ᵐ x, |θ t x| ≤ M₁

section PatchData

variable {θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {t₀ M₁ C α : ℝ}
  {G : ℝ × EuclideanSpace ℝ (Fin N) → ℝ × EuclideanSpace ℝ (Fin N) → ℝ}

/-- Two local representatives agree on the overlap of their cylinders. -/
theorem PatchData.agree (hP : PatchData θ t₀ M₁ C α G) (ht₀ : 0 < t₀) (hC : 0 ≤ C * M₁)
    (hα : 0 < α) {q q' p : ℝ × EuclideanSpace ℝ (Fin N)} (hq : t₀ ≤ q.1) (hq' : t₀ ≤ q'.1)
    (hp : p ∈ patchCyl t₀ q) (hp' : p ∈ patchCyl t₀ q') : G q p = G q' p := by
  set t := p.1
  set U := BMO.cube q.2 (t₀ / 4) ∩ BMO.cube q'.2 (t₀ / 4)
  have hU : IsOpen U := (BMO.isOpen_cube _ _).inter (BMO.isOpen_cube _ _)
  have hcont : ∀ q₁ : ℝ × EuclideanSpace ℝ (Fin N), t₀ ≤ q₁.1 → t ∈ Icc (q₁.1 - t₀ / 4) q₁.1 →
      ContinuousOn (fun x => G q₁ (t, x)) (BMO.cube q₁.2 (t₀ / 4)) := by
    intro q₁ hq₁ ht
    refine continuousOn_of_holder_metric (C := C * M₁ * (t₀ / 2)⁻¹ ^ α) (by positivity) hα
      fun x hx y hy => ?_
    have h := hP.holder q₁ hq₁ (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, div_eq_mul_inv,
      Real.mul_rpow dist_nonneg (by positivity)] at h
    linarith
  have hae : (fun x => G q (t, x)) =ᵐ[volume.restrict U] fun x => G q' (t, x) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left (s := BMO.cube q.2 (t₀ / 4)) (t := BMO.cube q'.2 (t₀ / 4)))
      (hP.ae_eq q hq t hp.1)
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right (s := BMO.cube q.2 (t₀ / 4)) (t := BMO.cube q'.2 (t₀ / 4)))
      (hP.ae_eq q' hq' t hp'.1)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [← hx1, ← hx2]
  have := Measure.eqOn_open_of_ae_eq hae hU ((hcont q hq hp.1).mono inter_subset_left)
    ((hcont q' hq' hp'.1).mono inter_subset_right) ⟨hp.2, hp'.2⟩
  exact this

/-- `|G p p| ≤ M₁ + C M₁ (N/2)^α`. -/
theorem PatchData.abs_self_le (hP : PatchData θ t₀ M₁ C α G) (ht₀ : 0 < t₀) (hCM : 0 ≤ C * M₁)
    (hα : 0 < α) {p : ℝ × EuclideanSpace ℝ (Fin N)} (hp : t₀ ≤ p.1) :
    |G p p| ≤ M₁ + C * M₁ * (N / 2 : ℝ) ^ α := by
  have h1 := hP.ae_eq p hp p.1 ⟨by linarith, le_rfl⟩
  have h2 := ae_restrict_of_ae (μ := volume) (s := BMO.cube p.2 (t₀ / 4)) (hP.bdd p.1 (by linarith))
  haveI := ae_restrict_neBot.2 (BMO.volume_cube_pos p.2 (by positivity : 0 < t₀ / 4)).ne'
  have h3 : ∀ᵐ x ∂(volume.restrict (BMO.cube p.2 (t₀ / 4))), x ∈ BMO.cube p.2 (t₀ / 4) :=
    ae_restrict_mem (BMO.measurableSet_cube _ _)
  obtain ⟨x, hx1, hx2, hx3⟩ := (h1.and (h2.and h3)).exists
  have hpx : (p.1, x) ∈ patchCyl t₀ p := ⟨⟨by linarith, le_rfl⟩, hx3⟩
  have hh := hP.holder p hp p (mem_patchCyl_self ht₀ p) _ hpx
  have hd : dist p (p.1, x) ≤ N * (t₀ / 4) := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]
    exact norm_sub_le_of_mem_cube hx3
  have hd' : dist p (p.1, x) / (t₀ / 2) ≤ N / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hpow : (dist p (p.1, x) / (t₀ / 2)) ^ α ≤ (N / 2 : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hd' hα.le
  rw [← hx1] at hh
  calc |G p p| ≤ |θ p.1 x| + |G p p - θ p.1 x| := by
        have := abs_add_le (θ p.1 x) (G p p - θ p.1 x); simpa using this
    _ ≤ M₁ + C * M₁ * (N / 2 : ℝ) ^ α := by
        gcongr
        exact hh.trans (mul_le_mul_of_nonneg_left hpow hCM)

/-- **Patching**: the global Hölder representative. -/
theorem PatchData.holder_global (hP : PatchData θ t₀ M₁ C α G) (ht₀ : 0 < t₀) (hC : 0 ≤ C)
    (hM₁ : 0 ≤ M₁) (hα : 0 < α) :
    ∃ C' : ℝ, 0 < C' ∧
      (∀ p ∈ Ici t₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
        ∀ q ∈ Ici t₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
          |G p p - G q q| ≤ C' * dist p q ^ α) ∧
      ∀ t, t₀ ≤ t → θ t =ᵐ[volume] fun x => G (t, x) (t, x) := by
  have hCM : 0 ≤ C * M₁ := mul_nonneg hC hM₁
  set M₃ := M₁ + C * M₁ * (N / 2 : ℝ) ^ α with hM₃
  have hM₃0 : 0 ≤ M₃ := by positivity
  set C' := C * M₁ * (t₀ / 2)⁻¹ ^ α + 2 * M₃ * (4 / t₀) ^ α + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  -- the Hölder estimate, `p` not later than `q`
  have key : ∀ p q : ℝ × EuclideanSpace ℝ (Fin N), t₀ ≤ p.1 → t₀ ≤ q.1 → p.1 ≤ q.1 →
      |G p p - G q q| ≤ C' * dist p q ^ α := by
    intro p q hp hq hpq
    set d := dist p q
    have hd0 : 0 ≤ d := dist_nonneg
    by_cases hnear : d < t₀ / 4
    · have hd1 : |p.1 - q.1| ≤ d := by
        rw [show d = dist p q from rfl, Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hd2 : ‖p.2 - q.2‖ ≤ d := by
        rw [show d = dist p q from rfl, Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
      have hpZ : p ∈ patchCyl t₀ q := by
        refine ⟨⟨by linarith [abs_le.1 hd1], hpq⟩, fun i => ?_⟩
        have := abs_apply_le_norm' (p.2 - q.2) i
        rw [PiLp.sub_apply] at this; linarith
      rw [hP.agree ht₀ hCM hα hp hq (mem_patchCyl_self ht₀ p) hpZ]
      have h := hP.holder q hq p hpZ q (mem_patchCyl_self ht₀ q)
      rw [div_eq_mul_inv, Real.mul_rpow hd0 (by positivity)] at h
      calc |G q p - G q q| ≤ C * M₁ * (d ^ α * (t₀ / 2)⁻¹ ^ α) := h
        _ = C * M₁ * (t₀ / 2)⁻¹ ^ α * d ^ α := by ring
        _ ≤ C' * d ^ α := by
            gcongr
            rw [hC']; nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 4 / t₀ by positivity) α]
    · push_neg at hnear
      have hg : |G p p - G q q| ≤ 2 * M₃ := by
        have h1 := hP.abs_self_le ht₀ hCM hα hp
        have h2 := hP.abs_self_le ht₀ hCM hα hq
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      have h1 : 1 ≤ (4 / t₀ * d) ^ α := Real.one_le_rpow (by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht₀]; linarith) hα.le
      rw [Real.mul_rpow (by positivity) hd0] at h1
      calc |G p p - G q q| ≤ 2 * M₃ := hg
        _ ≤ 2 * M₃ * ((4 / t₀) ^ α * d ^ α) := le_mul_of_one_le_right (by positivity) h1
        _ = 2 * M₃ * (4 / t₀) ^ α * d ^ α := by ring
        _ ≤ C' * d ^ α := by
            gcongr
            rw [hC']; nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (t₀ / 2)⁻¹ by positivity) α]
  refine ⟨C', hC'0, fun p hp q hq => ?_, fun t ht => ?_⟩
  · rcases le_total p.1 q.1 with h | h
    · exact key p q hp.1 hq.1 h
    · rw [abs_sub_comm, dist_comm]; exact key q p hq.1 hp.1 h
  · -- a countable cover of `ℝᴺ` by cubes of radius `t₀/4`
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x₀ : EuclideanSpace ℝ (Fin N) => BMO.cube x₀ (t₀ / 4)) (fun _ => BMO.isOpen_cube _ _)
    have hloc : ∀ x₀ : EuclideanSpace ℝ (Fin N), volume {x | x ∈ BMO.cube x₀ (t₀ / 4) ∧
        θ t x ≠ G (t, x) (t, x)} = 0 := by
      intro x₀
      have h := hP.ae_eq (t, x₀) ht t ⟨by simp only; linarith, le_rfl⟩
      rw [ae_restrict_iff' (BMO.measurableSet_cube _ _)] at h
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
      intro hb
      apply hx.2
      rw [hb hx.1]
      exact hP.agree ht₀ hCM hα (q := (t, x₀)) (q' := (t, x)) ht ht
        ⟨⟨by simp only; linarith, le_rfl⟩, hx.1⟩ (mem_patchCyl_self ht₀ _)
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) ((measure_biUnion_null_iff hTc).2
      (fun x₀ _ => hloc x₀))
    have hxU : x ∈ ⋃ x₀ : EuclideanSpace ℝ (Fin N), BMO.cube x₀ (t₀ / 4) :=
      Set.mem_iUnion.2 ⟨x, (mem_patchCyl_self (N := N) ht₀ (t, x)).2⟩
    rw [← hTU] at hxU
    obtain ⟨x₀, hx₀T, hxx₀⟩ := Set.mem_iUnion₂.1 hxU
    exact Set.mem_iUnion₂.2 ⟨x₀, hx₀T, hxx₀, hx⟩

end PatchData

end CaffarelliVasseur2010
