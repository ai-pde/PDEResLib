import PDEResLib.EllipticRegularity.Elliptic.Energy.Oscillation
import PDEResLib.EllipticRegularity.Elliptic.Energy.Class
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.Sobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Isoperimetric

/-!
# The Euclidean energy setting and De Giorgi's theorems in `ℝᵈ`

* `euclideanBallFamily d` — Euclidean balls `B_r(x) = ball x r` (empty for `r ≤ 0`) in
  `ℝᵈ = EuclideanSpace ℝ (Fin d)`, with Lebesgue measure: doubling with `C_D = 2ᵈ`, engulfing by
  the triangle inequality;
* `euclideanEnergy d p hp` — the energy setting (`EnergySetting`) of `W^{1,p}`, `p > 1`: admissible
  pairs on `B_r(x)` are `(u, g)` with `u ∈ W^{1,p}(B_r(x))` and `g = |Du|` a.e. on `B_r(x)`
  (`|Du| = ‖weakFDeriv volume B_r(x) u‖`), `g ≥ 0`; the Sobolev gain is `ν = d`. Its localized
  Sobolev inequality is `exists_lintegral_max_sub_rpow_le_of_memWkp`
  (`Elliptic/Euclidean/Sobolev.lean`) and its isoperimetric inequality is De
  Giorgi's (`PDEResLib.exists_isoperimetric_of_subset`, rewritten with `|B_r|^{1−1/d} ∼ r^{d−1}`:
  `exists_isoperimetric_pair`).

The abstract theorems (`Elliptic/Energy/Boundedness.lean`,
`Elliptic/Energy/Oscillation.lean`) then give, for the De Giorgi classes `DG_p` of
`Elliptic/Energy/Class.lean`:

* `ae_le_add_of_memDeGiorgiPlus` — local boundedness `u ≤ k + C (⨍_{B_R} (u − k)₊ᵖ)^{1/p}` in
  `B_{R/2}` for `u ∈ W^{1,p}(B_R) ∩ DG⁺_p(B_R)`;
* `ae_abs_le_of_memDeGiorgi` — `|u| ≤ C (⨍_{B_R} |u|ᵖ)^{1/p}` in `B_{R/2}` for
  `u ∈ W^{1,p}(B_R) ∩ DG_p(B_R)`;
* `exists_holder_deGiorgi` — Hölder continuity for `u` in `DG_p` on `B_2`.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
-/

open MeasureTheory Metric TopologicalSpace PDEResLib
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ+}

/-! ### The ball family -/

/-- **Euclidean balls** `B_r(x)` (empty for `r ≤ 0`) with Lebesgue measure: a doubling
(`C_D = 2ᵈ`), engulfing ball family. -/
def euclideanBallFamily (d : ℕ+) : BallFamily (EuclideanSpace ℝ (Fin d)) volume where
  ball x r := ball x r
  measurableSet_ball _ _ := measurableSet_ball
  ball_mono _ _ _ h := ball_subset_ball h
  measure_ball_pos x _ hr := measure_ball_pos volume x hr
  measure_ball_lt_top _ _ := measure_ball_lt_top
  doublingConst := 2 ^ (d : ℕ)
  measure_ball_two_mul_le x r hr := by
    rw [Measure.addHaar_ball_of_pos volume x (by positivity),
      Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), mul_pow]
  ball_subset_ball x z R r hz hr := by
    intro y hy
    rw [mem_ball] at hz hy ⊢
    linarith [dist_triangle y z x]

/-- The balls of the Euclidean ball family are the ordinary open metric balls. -/
@[simp] theorem euclideanBallFamily_ball (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (euclideanBallFamily d).ball x r = ball x r := rfl

/-! ### Admissible pairs -/

/-- **Admissible pairs** on `B_r(x)`: `(u, g)` with `u ∈ W^{1,p}(B_r(x))` and `g = |Du|` a.e. on
`B_r(x)`, with `g ≥ 0` everywhere. -/
def euclideanAdm (d : ℕ+) (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set ((EuclideanSpace ℝ (Fin d) → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ)) :=
  {ug | MemWkp volume ⟨ball x r, isOpen_ball⟩ (ENNReal.ofReal p) 1 ug.1 ∧
    (fun y ↦ ‖weakFDeriv volume ⟨ball x r, isOpen_ball⟩ ug.1 y‖) =ᵐ[volume.restrict (ball x r)]
      ug.2 ∧ ∀ y, 0 ≤ ug.2 y}

variable {p : ℝ}

/-- Admissible pairs restrict to smaller balls. -/
theorem euclideanAdm_restrict {x x' : EuclideanSpace ℝ (Fin d)} {r r' : ℝ}
    (h : ball x' r' ⊆ ball x r) : euclideanAdm d p x r ⊆ euclideanAdm d p x' r' := by
  rintro ⟨u, g⟩ ⟨hu, hg, hg0⟩
  set B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x r, isOpen_ball⟩
  set B' : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x' r', isOpen_ball⟩
  have hBB : B' ≤ B := h
  refine ⟨hu.mono_set hBB, ?_, hg0⟩
  filter_upwards [((hu.hasWeakFDeriv_weakFDeriv le_rfl).mono hBB).weakFDeriv_ae_eq,
    ae_restrict_of_ae_restrict_of_subset h hg] with y h1 h2
  rw [h1, h2]

/-- Admissible pairs are closed under `(u, g) ↦ (a u + b, a g)`, `a ≥ 0`. -/
theorem euclideanAdm_affine {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    ∀ ug ∈ euclideanAdm d p x r, ∀ a b : ℝ, 0 ≤ a →
      ((fun y ↦ a * ug.1 y + b), (fun y ↦ a * ug.2 y)) ∈ euclideanAdm d p x r := by
  rintro ⟨u, g⟩ ⟨hu, hg, hg0⟩ a b ha
  set B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x r, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hc : MemWkp volume B (ENNReal.ofReal p) 1 fun _ ↦ b :=
    memWkp_one_iff.2 ⟨memLp_const b, 0, hasWeakFDeriv_const b,
      MemLp.zero (ε := EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)⟩
  have hD : HasWeakFDeriv volume B (fun y ↦ a * u y + b)
      fun y ↦ a • weakFDeriv volume B u (id y) :=
    ((((hu.hasWeakFDeriv_weakFDeriv le_rfl).const_smul a).add
      (hasWeakFDeriv_const (μ := volume) (Ω := B) b))).congr_ae
      (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ by simp)
  have hgrad := norm_weakFDeriv_ae_eq_of_hasWeakFDeriv _ u a id hD
  simp only [id, abs_of_nonneg ha] at hgrad
  refine ⟨((hu.const_smul a).add hc).congr_ae (ae_of_all _ fun _ ↦ rfl), ?_,
    fun y ↦ mul_nonneg ha (hg0 y)⟩
  filter_upwards [hgrad, hg] with y h1 h2
  rw [h1, h2]

/-- Admissible pairs are closed under `(u, g) ↦ (−u, g)`. -/
theorem euclideanAdm_neg {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    ∀ ug ∈ euclideanAdm d p x r, ((fun y ↦ -ug.1 y), ug.2) ∈ euclideanAdm d p x r := by
  rintro ⟨u, g⟩ ⟨hu, hg, hg0⟩
  set B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x r, isOpen_ball⟩
  have hD : HasWeakFDeriv volume B (fun y ↦ -u y)
      fun y ↦ (-1 : ℝ) • weakFDeriv volume B u (id y) :=
    (hu.hasWeakFDeriv_weakFDeriv le_rfl).neg.congr_ae (ae_of_all _ fun _ ↦ rfl)
      (ae_of_all _ fun _ ↦ by simp)
  have hgrad := norm_weakFDeriv_ae_eq_of_hasWeakFDeriv _ u (-1) id hD
  simp only [id, abs_neg, abs_one, one_mul] at hgrad
  exact ⟨hu.neg, hgrad.trans hg, hg0⟩

/-- The first component of an admissible pair is in `Lᵖ` on the ball. -/
theorem euclideanAdm_lintegral_lt_top (hp : 0 < p) {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    ∀ ug ∈ euclideanAdm d p x r, ∫⁻ y in ball x r, ENNReal.ofReal (|ug.1 y| ^ p) < ⊤ := by
  rintro ⟨u, g⟩ ⟨hu, -, -⟩
  have hm : AEStronglyMeasurable u (volume.restrict (ball x r)) := hu.memLp.aestronglyMeasurable
  have hn := eLpNorm_norm (p := ENNReal.ofReal p) (μ := volume.restrict (ball x r)) u hm
  simp only [Real.norm_eq_abs] at hn
  dsimp only
  have habs : AEStronglyMeasurable (fun y ↦ |u y|) (volume.restrict (ball x r)) :=
    hm.norm
  rw [← eLpNorm_ofReal_rpow hp habs (fun y ↦ abs_nonneg _), hn]
  exact ENNReal.rpow_lt_top_of_nonneg hp.le hu.memLp.eLpNorm_ne_top

/-! ### The isoperimetric inequality for pairs -/

/-- **De Giorgi's isoperimetric inequality for admissible pairs**, normalized by the measure of the
ball: for `(u, g)` agreeing a.e. on `B_r(x₀) ⊆ Ω` with `(v, |Dv|)`, `v ∈ W^{1,p}(Ω)`, and `k < h`,
`(h − k) |B_r ∩ {u ≥ h}| |B_r ∩ {u ≤ k}|^{1−1/d} ≤ C r |B_r|^{1−1/d} ∫_{B_r ∩ {k<u<h}} g`
(`PDEResLib.exists_isoperimetric_of_subset` with `rᵈ = r · (|B_r|/|B_1|)^{1−1/d}`). -/
theorem exists_isoperimetric_pair (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))}, ball x₀ r ⊆ Ω →
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, MemWkp volume Ω (ENNReal.ofReal p) 1 v →
      ∀ u g : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ᵐ y ∂volume.restrict (ball x₀ r), v y = u y) →
      (∀ᵐ y ∂volume.restrict (ball x₀ r), ‖weakFDeriv volume Ω v y‖ = g y) →
      ∀ k h : ℝ, k < h → volume {y | y ∈ ball x₀ r ∧ u y ≤ k} ≠ 0 →
        ENNReal.ofReal (h - k) * volume {y | y ∈ ball x₀ r ∧ h ≤ u y} *
            volume {y | y ∈ ball x₀ r ∧ u y ≤ k} ^ (1 - 1 / (d : ℝ)) ≤
          ENNReal.ofReal (C * r) * volume (ball x₀ r) ^ (1 - 1 / (d : ℝ)) *
            ∫⁻ y in ball x₀ r ∩ {y | k < u y ∧ u y < h}, ENNReal.ofReal (g y) := by
  obtain ⟨C', hC', hI⟩ := exists_isoperimetric_of_subset
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (by simp)
  set V₁ := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV₁t : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hV₁ : 0 < V₁ := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' hV₁t
  set a := 1 - 1 / (d : ℝ)
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast d.pos.ne'
  refine ⟨C' * V₁ ^ (-a), by positivity, ?_⟩
  intro x₀ r hr Ω hBΩ v hv u g hvu hvg k h hkh hZ
  set B := ball x₀ r
  have hB : MeasurableSet B := measurableSet_ball
  have hvu' := (ae_restrict_iff' hB).1 hvu
  have hm : ∀ P : ℝ → Prop, volume (B ∩ {y | P (v y)}) = volume (B ∩ {y | P (u y)}) :=
    fun P ↦ measure_congr <| by
      filter_upwards [hvu'] with y hy
      change (y ∈ B ∧ P (v y)) ↔ (y ∈ B ∧ P (u y))
      exact ⟨fun h' ↦ ⟨h'.1, hy h'.1 ▸ h'.2⟩, fun h' ↦ ⟨h'.1, (hy h'.1).symm ▸ h'.2⟩⟩
  have hiso := hI x₀ r hr Ω hBΩ (ENNReal.ofReal p) (ENNReal.one_le_ofReal.2 hp) v hv k h hkh
    (by rw [hm (· ≤ k)]; exact hZ)
  have hint : ∫⁻ y in B ∩ {y | k < v y ∧ v y < h}, ‖weakFDeriv volume Ω v y‖ₑ =
      ∫⁻ y in B ∩ {y | k < u y ∧ u y < h}, ENNReal.ofReal (g y) := by
    rw [Measure.restrict_congr_set (show (B ∩ {y | k < v y ∧ v y < h} : Set _) =ᵐ[volume]
      (B ∩ {y | k < u y ∧ u y < h} : Set _) from by
        filter_upwards [hvu'] with y hy
        change (y ∈ B ∧ (k < v y ∧ v y < h)) ↔ (y ∈ B ∧ (k < u y ∧ u y < h))
        exact ⟨fun h' ↦ ⟨h'.1, hy h'.1 ▸ h'.2⟩,
          fun h' ↦ ⟨h'.1, (hy h'.1).symm ▸ h'.2⟩⟩)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hvg] with y hy
    rw [← ofReal_norm, hy]
  rw [hm (· ≤ k), hm (h ≤ ·), hint, finrank_euclideanSpace_fin] at hiso
  refine hiso.trans_eq ?_
  -- `C' rᵈ = C r |B_r|^{1−1/d}` with `|B_r| = rᵈ |B_1|`
  have hvol : volume B ^ a = ENNReal.ofReal ((r ^ (d : ℕ) * V₁) ^ a) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal hV₁t, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr d.pos) (by positivity)))]
  change _ = ENNReal.ofReal (C' * V₁ ^ (-a) * r) * volume B ^ a * _
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.mul_rpow (by positivity) hV₁.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
    show ((d : ℕ) : ℝ) * a = ((d : ℕ) : ℝ) - 1 by simp only [a]; field_simp,
    Real.rpow_sub_one hr.ne', Real.rpow_neg hV₁.le]
  have : 0 < V₁ ^ a := Real.rpow_pos_of_pos hV₁ a
  field_simp

/-! ### The Euclidean energy setting -/

/-- **The Euclidean energy setting** of `W^{1,p}`, `p > 1`: Euclidean balls, admissible pairs
`(u, |Du|)` (`euclideanAdm`), Sobolev gain `ν = d`. -/
def euclideanEnergy (d : ℕ+) (p : ℝ) (hp : 1 < p) :
    EnergySetting (EuclideanSpace ℝ (Fin d)) volume where
  toBallFamily := euclideanBallFamily d
  p := p
  one_lt_p := hp
  nu := d
  one_le_nu := Nat.one_le_cast.mpr d.pos
  adm := euclideanAdm d p
  adm_restrict _ _ _ _ _ h := euclideanAdm_restrict h
  adm_affine _ _ := euclideanAdm_affine
  adm_neg _ _ := euclideanAdm_neg
  aemeasurable_fst := by
    rintro x r ⟨u, g⟩ ⟨hu, -, -⟩
    exact hu.aestronglyMeasurable.aemeasurable
  aemeasurable_snd := by
    rintro x r ⟨u, g⟩ ⟨hu, hg, -⟩
    exact ((hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable.norm.aemeasurable).congr hg
  snd_nonneg := by
    rintro x r ⟨u, g⟩ ⟨-, -, hg0⟩
    exact hg0
  lintegral_lt_top _ _ := euclideanAdm_lintegral_lt_top (by linarith)
  sobolevConst := Classical.choose (exists_lintegral_max_sub_rpow_le_of_memWkp (d := d) hp.le)
  sobolev := by
    obtain ⟨-, hS⟩ := Classical.choose_spec
        (exists_lintegral_max_sub_rpow_le_of_memWkp (d := d) hp.le)
    rintro x r hr ⟨u, g⟩ ⟨hu, hg, -⟩ ρ hρ hρr k
    exact hS x r hr u hu u g (ae_of_all _ fun _ ↦ rfl) hg ρ hρ hρr k
  isoConst := Classical.choose (exists_isoperimetric_pair (d := d) hp.le)
  isoperimetric := by
    obtain ⟨-, hI⟩ := Classical.choose_spec (exists_isoperimetric_pair (d := d) hp.le)
    rintro x r hr ⟨u, g⟩ ⟨hu, hg, -⟩ k h hkh hZ
    exact hI x r hr subset_rfl u hu u g (ae_of_all _ fun _ ↦ rfl) hg k h hkh hZ

variable {hp : 1 < p}

/-- The balls in the Euclidean energy setting are open metric balls. -/
@[simp] theorem euclideanEnergy_ball (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (euclideanEnergy d p hp).ball x r = ball x r := rfl

/-- The energy exponent of the Euclidean setting is the chosen exponent `p`. -/
@[simp] theorem euclideanEnergy_p : (euclideanEnergy d p hp).p = p := rfl

/-- The Caccioppoli inequalities on `B_R(x)` (`CaccPlus`) give `DG⁺` of the Euclidean energy
setting. -/
theorem memDGPlus_euclideanEnergy {γ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {u g : EuclideanSpace ℝ (Fin d) → ℝ} (h : CaccPlus p γ (ball x R) u g) :
    MemDGPlus (euclideanEnergy d p hp) γ x R u g := by
  intro x₀ r hsub ρ hρ hρr k
  exact h x₀ r hsub ρ hρ hρr k

/-- An element of `W^{1,p}(B_R(x))` gives an admissible pair `(u, |Du|)` on `B_R(x)`. -/
theorem mem_euclideanAdm {x : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemWkp volume ⟨ball x R, isOpen_ball⟩ (ENNReal.ofReal p) 1 u) :
    (u, fun y ↦ ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ u y‖) ∈ euclideanAdm d p x R :=
  ⟨hu, ae_of_all _ fun _ ↦ rfl, fun _ ↦ norm_nonneg _⟩

/-! ### De Giorgi's theorems in `ℝᵈ` -/

/-- **Local boundedness for `DG⁺_p`.** -/
theorem ae_le_add_of_memDeGiorgiPlus (d : ℕ+) {p γ : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p) 1 u →
      MemDeGiorgiPlus p γ ⟨ball x₀ R, isOpen_ball⟩ u → ∀ k : ℝ,
        ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
          u y ≤ k + C * ((⨍⁻ y' in ball x₀ R,
            ENNReal.ofReal (max (u y' - k) 0 ^ p) ∂volume) ^ (1 / p)).toReal := by
  obtain ⟨C, hC, h⟩ := ae_le_add_of_memDGPlus (euclideanEnergy d p hp) hγ
  exact ⟨C, hC, fun x₀ R hR u hu hDG k ↦
    h x₀ R hR _ _ (mem_euclideanAdm hu) (memDGPlus_euclideanEnergy (memDeGiorgiPlus_iff.1 hDG)) k⟩

/-- **Local boundedness for `DG_p`**: `|u| ≤ C (⨍_{B_R} |u|ᵖ)^{1/p}` in `B_{R/2}`. -/
theorem ae_abs_le_of_memDeGiorgi (d : ℕ+) {p γ : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p) 1 u →
      MemDeGiorgi p γ ⟨ball x₀ R, isOpen_ball⟩ u →
        ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
          |u y| ≤ C * ((⨍⁻ y' in ball x₀ R,
            ENNReal.ofReal (|u y'| ^ p) ∂volume) ^ (1 / p)).toReal := by
  obtain ⟨C, hC, h⟩ := ae_abs_le_of_mem_dgClass (euclideanEnergy d p hp) hγ
  refine ⟨C, hC, fun x₀ R hR u hu hDG ↦ h x₀ R hR _ ⟨_, mem_euclideanAdm hu, ?_, ?_⟩⟩
  · exact memDGPlus_euclideanEnergy (memDeGiorgiPlus_iff.1 hDG.1)
  · exact memDGMinus_iff_memDGPlus_neg.mpr
      (memDGPlus_euclideanEnergy (memDeGiorgiMinus_iff.1 hDG.2))

/-- **Hölder continuity for De Giorgi classes**: for `u` in `DG_p` on `B_2` with `|u| ≤ M` in `B_1`,
`u` is within `C r^α M` of a constant on every `B_r(z)`, `z ∈ B_{1/2}`, `r ≤ 1/2`. -/
theorem exists_holder_deGiorgi (d : ℕ+) {p γ : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ u ∈ deGiorgiClass (d := d) p γ 0 1, ∀ M : ℝ,
      (∀ᵐ y ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1), |u y| ≤ M) →
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ r, 0 < r → r ≤ 1 / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball z r), |u y - c| ≤ C * r ^ α * M := by
  obtain ⟨α, C, hα, hC, h⟩ := exists_holder_dgClass (euclideanEnergy d p hp) hγ
  refine ⟨α, C, hα, hC, fun u ⟨hu, hDG⟩ M hM z hz r hr hr2 ↦ ?_⟩
  -- restrict the `DG_p(B_2)` function to `B_1`
  have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ ball 0 (2 * 1) :=
    ball_subset_ball (by norm_num)
  have hmem : u ∈ dgClass (euclideanEnergy d p hp) γ 0 1 :=
    ⟨_, euclideanAdm_restrict hsub (mem_euclideanAdm hu),
      memDGPlus_euclideanEnergy ((memDeGiorgiPlus_iff.1 hDG.1).mono hsub),
      memDGMinus_iff_memDGPlus_neg.mpr
        (memDGPlus_euclideanEnergy ((memDeGiorgiMinus_iff.1 hDG.2).mono hsub))⟩
  have := h 0 1 one_pos u hmem M (by simpa using hM) z (by simpa using hz) r hr hr2
  simpa using this

end EllipticRegularity
