import PDEResLib.EllipticRegularity.Parabolic.Energy.Setting
import PDEResLib.EllipticRegularity.Parabolic.Euclidean.Sobolev
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.Setting

/-!
# The Euclidean parabolic energy setting

`euclideanParabolic d` — the parabolic energy setting (`ParabolicEnergySetting`) over the Euclidean
balls `B_r(x) = ball x r` of `ℝᵈ = EuclideanSpace ℝ (Fin d)` (`euclideanBallFamily d`), with
`ν = d`. Admissible pairs on `Q_r(z) = (z₁ − r², z₁] × B_r(z₂)` (`euclideanParabolicAdm`) are
measurable `(u, g)`, `g ≥ 0`, with `u, g ∈ L²(Q_r)` and almost every time slice `(u(s), g(s))` an
admissible pair of `W^{1,2}(B_r)` (`euclideanAdm d 2`): `u ∈ L²(I; W^{1,2}(B))` with `g = |∇ₓu|`,
the Euclidean length of the weak spatial gradient.

* the parabolic localized Sobolev inequality, with a constant independent of the height `θ`, is
  `exists_parabolic_lintegral_max_sub_sq_le_of_memWkp` (`Parabolic/Euclidean/Sobolev.lean`);
* the isoperimetric inequality holds on every admissible time slice by the elliptic one
  (`(euclideanEnergy d 2 _).isoperimetric`, De Giorgi's inequality).

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter II.
-/

open MeasureTheory Metric TopologicalSpace PDEResLib Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ+}

/-- **Admissible pairs** on `Q_r(z)`: measurable `(u, g)`, `g ≥ 0`, `u, g ∈ L²(Q_r(z))`, whose time
slices on `(z₁ − r², z₁]` are a.e. admissible pairs `(v, |Dv|)` of `W^{1,2}(B_r(z₂))`. -/
def euclideanParabolicAdm (d : ℕ+) (z : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set ((ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)) :=
  {ug | Measurable ug.1 ∧ Measurable ug.2 ∧ (∀ y, 0 ≤ ug.2 y) ∧
    ∫⁻ y in parabolicCyl (euclideanBallFamily d) z r, ENNReal.ofReal (ug.1 y ^ 2)
      ∂(volume.prod volume) < ⊤ ∧
    ∫⁻ y in parabolicCyl (euclideanBallFamily d) z r, ENNReal.ofReal (ug.2 y ^ 2)
      ∂(volume.prod volume) < ⊤ ∧
    ∀ᵐ s ∂(volume.restrict (Ioc (z.1 - max r 0 ^ 2) z.1)),
      ((fun x ↦ ug.1 (s, x)), (fun x ↦ ug.2 (s, x))) ∈ euclideanAdm d 2 z.2 r}

/-- `∫_s (a f + b)² < ∞` if `∫_s f² < ∞` and `μ(s) < ∞`. -/
theorem setLIntegral_affine_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : μ s < ⊤) {f : α → ℝ} (hf : ∫⁻ y in s, ENNReal.ofReal (f y ^ 2) ∂μ < ⊤) (a b : ℝ) :
    ∫⁻ y in s, ENNReal.ofReal ((a * f y + b) ^ 2) ∂μ < ⊤ := by
  have hpt : ∀ y, ENNReal.ofReal ((a * f y + b) ^ 2) ≤
      ENNReal.ofReal (2 * a ^ 2) * ENNReal.ofReal (f y ^ 2) + ENNReal.ofReal (2 * b ^ 2) :=
        fun y ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [add_sq_le (a := a * f y) (b := b)]
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_const]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs⟩

/-- Cylinders have finite measure. -/
theorem volume_parabolicCyl_lt_top (z : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (volume.prod volume) (parabolicCyl (euclideanBallFamily d) z r) < ⊤ := by
  rw [measure_parabolicCyl]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((euclideanBallFamily d).measure_ball_lt_top _ _)

/-- Admissible pairs restrict to smaller nonempty cylinders. -/
theorem euclideanParabolicAdm_restrict {z z' : ℝ × EuclideanSpace ℝ (Fin d)} {r r' : ℝ}
    (hr' : 0 < r')
    (h : parabolicCyl (euclideanBallFamily d) z' r' ⊆ parabolicCyl (euclideanBallFamily d) z r) :
    euclideanParabolicAdm d z r ⊆ euclideanParabolicAdm d z' r' := by
  rintro ⟨u, g⟩ ⟨hu, hg, hg0, hu2, hg2, hsl⟩
  obtain ⟨hr, hB, ht, hz⟩ := parabolicCyl_subset_aux _ hr' h
  refine ⟨hu, hg, hg0, (lintegral_mono_set h).trans_lt hu2, (lintegral_mono_set h).trans_lt hg2, ?_⟩
  rw [max_eq_left hr.le] at hsl
  rw [max_eq_left hr'.le]
  exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ht hz) hsl).mono fun s hs ↦
    euclideanAdm_restrict (p := 2) hB hs

/-- Admissible pairs are closed under `(u, g) ↦ (a u + b, a g)`, `a ≥ 0`. -/
theorem euclideanParabolicAdm_affine {z : ℝ × EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    ∀ ug ∈ euclideanParabolicAdm d z r, ∀ a b : ℝ, 0 ≤ a →
      ((fun y ↦ a * ug.1 y + b), (fun y ↦ a * ug.2 y)) ∈ euclideanParabolicAdm d z r := by
  rintro ⟨u, g⟩ ⟨hu, hg, hg0, hu2, hg2, hsl⟩ a b ha
  have hQ := volume_parabolicCyl_lt_top z r
  refine ⟨(hu.const_mul a).add_const b, hg.const_mul a, fun y ↦ mul_nonneg ha (hg0 y),
    setLIntegral_affine_sq_lt_top hQ hu2 a b, ?_, ?_⟩
  · simpa using setLIntegral_affine_sq_lt_top hQ hg2 a 0
  · exact hsl.mono fun s hs ↦ euclideanAdm_affine _ hs a b ha

/-- Admissible pairs are closed under `(u, g) ↦ (−u, g)`. -/
theorem euclideanParabolicAdm_neg {z : ℝ × EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    ∀ ug ∈ euclideanParabolicAdm d z r,
      ((fun y ↦ -ug.1 y), ug.2) ∈ euclideanParabolicAdm d z r := by
  rintro ⟨u, g⟩ ⟨hu, hg, hg0, hu2, hg2, hsl⟩
  exact ⟨hu.neg, hg, hg0, by simpa using hu2, hg2, hsl.mono fun s hs ↦ euclideanAdm_neg _ hs⟩

/-- `|(t − θr², t] × B_r(x)| / |B_r(x)| = θ r²`. -/
theorem volume_cyl_div_volume_ball (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    (volume.prod volume) (Ioc (t - θ * r ^ 2) t ×ˢ ball x r) / volume (ball x r) =
      ENNReal.ofReal (θ * r ^ 2) := by
  rw [Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel]
  exact ENNReal.mul_div_cancel_right (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

/-- **The Euclidean parabolic energy setting**: Euclidean balls in space, admissible pairs
`u ∈ L²(I; W^{1,2}(B))`, `g = |∇ₓu|` (`euclideanParabolicAdm`), `ν = d`. -/
def euclideanParabolic (d : ℕ+) : ParabolicEnergySetting (EuclideanSpace ℝ (Fin d)) volume where
  spatial := euclideanBallFamily d
  nu := d
  one_le_nu := Nat.one_le_cast.mpr d.pos
  adm := euclideanParabolicAdm d
  adm_restrict _ _ _ _ hr' h := euclideanParabolicAdm_restrict hr' h
  adm_affine _ _ := euclideanParabolicAdm_affine
  adm_neg _ _ := euclideanParabolicAdm_neg
  measurable_fst _ _ _ h := h.1
  measurable_snd _ _ _ h := h.2.1
  snd_nonneg _ _ _ h := h.2.2.1
  lintegral_lt_top _ _ _ h := h.2.2.2.1
  sobolevConst := fun _ ↦ Classical.choose (exists_parabolic_lintegral_max_sub_sq_le_of_memWkp d)
  sobolev := by
    obtain ⟨-, hS⟩ := Classical.choose_spec (exists_parabolic_lintegral_max_sub_sq_le_of_memWkp d)
    rintro z r hr θ hθ hθ1 ⟨u, g⟩ ⟨hu, hg, -, -, -, hsl⟩ ρ hρ hρr k
    rw [max_eq_left hr.le] at hsl
    have hsl' : ∀ᵐ s ∂(volume.restrict (Ioc (z.1 - θ * r ^ 2) z.1)),
        MemWkp volume ⟨ball z.2 r, isOpen_ball⟩ 2 1 (fun x ↦ u (s, x)) ∧
        (fun x ↦ ‖weakFDeriv volume ⟨ball z.2 r, isOpen_ball⟩ (fun x ↦ u (s, x)) x‖)
          =ᵐ[volume.restrict (ball z.2 r)] (fun x ↦ g (s, x)) := by
      refine (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left (by
        nlinarith [sq_nonneg r])) hsl).mono fun s hs ↦ ?_
      exact ⟨by simpa using hs.1, hs.2.1⟩
    have h := hS z.1 z.2 r θ hr hθ u g hu hg hsl' ρ hρ hρr k
    simp only [euclideanBallFamily_ball]
    rw [volume_cyl_div_volume_ball z.1 z.2 hr θ]
    exact h
  isoConst := (euclideanEnergy d 2 one_lt_two).isoConst
  isoperimetric := by
    rintro z r hr ⟨u, g⟩ ⟨-, -, -, -, -, hsl⟩
    rw [max_eq_left hr.le] at hsl
    filter_upwards [hsl] with s hs k h hkh hZ
    exact (euclideanEnergy d 2 one_lt_two).isoperimetric z.2 r hr _ hs k h hkh hZ

end EllipticRegularity
