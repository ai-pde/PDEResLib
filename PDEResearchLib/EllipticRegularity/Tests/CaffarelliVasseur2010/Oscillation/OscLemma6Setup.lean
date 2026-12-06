import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscEnergy

/-!
# Lemma 6, setup: levels, cutoffs, initial bounds and propagation (§4 of the paper)

First half of the De Giorgi iteration of `Oscillation/OscLemma6.lean` (see there for the
overview): the levels `C_k`, radii, cutoffs `η_k` and time intervals `I_k`; inequality (9)
averaged in time (`energy_avg`, Steps 4/6); the trace bound in `L^{2+2/N}`
(`lintegral_trace_rpow_le`, Step 7); the initial bounds (`init_step`, `support_init`, Step 4);
the induction hypotheses `P11a`, `P11b`, `P12`, `P14`; and the propagation of the support
property (`propagation`, Step 5, `poissonExt_le_add_of_box` with `sideBarrier`s).
-/

open MeasureTheory Filter Topology PDEResLib Real
open scoped ENNReal

open PDEResLib.Laplace (halfSpacePoissonConst poissonExtension poissonExtension_const_mul
  poissonExtension_nonneg upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### Levels, radii, cutoffs, time intervals -/

/-- `C_k = 2 − λ(1 + 2^{−k})`. -/
def lvC (lam : ℝ) (k : ℕ) : ℝ := 2 - lam * (1 + (1 / 2 : ℝ) ^ k)

/-- `ρ_k = 2 + 2^{−k}`; `η_k = 1` on `B_{ρ_{k+1}}`. -/
def rad (k : ℕ) : ℝ := 2 + (1 / 2 : ℝ) ^ k

/-- `σ_k = 2 + 3·2^{−k−2}`; `η_k` is supported in `[−σ_k, σ_k]ᴺ`. -/
def srad (k : ℕ) : ℝ := 2 + 3 * (1 / 2 : ℝ) ^ (k + 2)

/-- The box cutoff `η_k(x) ψ(z)`. -/
def ηB (N : ℕ) (k : ℕ) : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ℝ :=
  boxCut (rad (k + 1)) (srad k)

/-- A bound for `‖∇η_k‖`. -/
def gradBd (N : ℕ) (k : ℕ) : ℝ := (N + 1) * stBound * 2 ^ (k + 2)

/-- `I_k = [−1 − 2^{−k}, 0]`. -/
def Ik (k : ℕ) : Set ℝ := Set.Icc (-1 - (1 / 2 : ℝ) ^ k) 0

/-- The trace `g_k(t) = η_k (u(t) − C_k)₊`. -/
def gk (N : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ) (k : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ηB N k (pt x 0) * max (u t x - lvC lam k) 0

theorem lvC_succ (lam : ℝ) (k : ℕ) : lvC lam (k + 1) = lvC lam k + lam * (1 / 2 : ℝ) ^ (k + 1) := by
  simp only [lvC, pow_succ]; ring

theorem lvC_le_lvC_succ {lam : ℝ} (h : 0 ≤ lam) (k : ℕ) : lvC lam k ≤ lvC lam (k + 1) := by
  rw [lvC_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]

theorem lvC_mono {lam : ℝ} (h : 0 ≤ lam) : Monotone (lvC lam) :=
  monotone_nat_of_le_succ (lvC_le_lvC_succ h)

theorem lvC_le {lam : ℝ} (h : 0 ≤ lam) (k : ℕ) : lvC lam k ≤ 2 - lam := by
  simp only [lvC]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

theorem lvC_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (k : ℕ) : 0 ≤ lvC lam k := by
  simp only [lvC]
  have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)
  nlinarith

theorem lvC_zero (lam : ℝ) : lvC lam 0 = 2 - 2 * lam := by simp [lvC]; ring

theorem srad_lt_rad (k : ℕ) : srad k < rad k := by
  simp only [srad, rad, pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

theorem rad_succ_lt_srad (k : ℕ) : rad (k + 1) < srad k := by
  simp only [srad, rad, pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

theorem srad_succ_lt_rad_succ (k : ℕ) : srad (k + 1) < rad (k + 1) := srad_lt_rad (k + 1)

theorem rad_pos (k : ℕ) : 0 < rad k := by
  simp only [rad]; positivity

theorem two_le_rad (k : ℕ) : 2 ≤ rad k := by
  simp only [rad]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

theorem srad_le_three (k : ℕ) : srad k ≤ 3 := by
  simp only [srad, pow_succ]
  have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)
  nlinarith

theorem rad_le_three (k : ℕ) : rad k ≤ 3 := by
  simp only [rad]
  linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]

theorem srad_antitone : Antitone srad := by
  refine antitone_nat_of_succ_le fun k => ?_
  simp only [srad, pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

theorem rad_antitone : Antitone rad := by
  refine antitone_nat_of_succ_le fun k => ?_
  simp only [rad, pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

/-- `σ_{k+1} = ρ_{k+1} − 2^{−k−3}`: the distance from the support of `η_{k+1}` to the sides of
the comparison box `B_{ρ_{k+1}}`. -/
theorem srad_succ_eq (k : ℕ) : srad (k + 1) = rad (k + 1) - (1 / 2 : ℝ) ^ (k + 3) := by
  simp only [srad, rad, pow_succ]; ring

theorem Ik_antitone : Antitone Ik := by
  refine antitone_nat_of_succ_le fun k t ht => ?_
  simp only [Ik, Set.mem_Icc, pow_succ] at ht ⊢
  constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

theorem Ik_subset_Ioc (k : ℕ) : Ik k ⊆ Set.Ioc (-4) 0 := fun t ht => by
  simp only [Ik, Set.mem_Icc] at ht
  have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)
  exact ⟨by linarith, ht.2⟩

theorem Ioc_subset_Ik (k : ℕ) : Set.Ioc (-1 - (1 / 2 : ℝ) ^ k) 0 ⊆ Ik k := Set.Ioc_subset_Icc_self

/-! ### The cutoffs -/

theorem isBoxCutoff_ηB (k : ℕ) : IsBoxCutoff 4 (ηB N k) :=
  isBoxCutoff_boxCut (rad_pos _) (rad_succ_lt_srad k) (by linarith [srad_le_three k]) (by norm_num)

theorem ηB_pt_zero (k : ℕ) (x : E) : ηB N k (pt x 0) = cubeCut (rad (k + 1)) (srad k) x :=
  boxCut_pt_zero _ _ _

theorem ηB_nonneg (k : ℕ) (p : P) : 0 ≤ ηB N k p := boxCut_nonneg _ _ _

theorem ηB_le_one (k : ℕ) (p : P) : ηB N k p ≤ 1 := boxCut_le_one _ _ _

theorem ηB_eq_one (k : ℕ) {p : P} (hx : ∀ i, |(WithLp.ofLp p).1 i| ≤ rad (k + 1))
    (hz : |(WithLp.ofLp p).2| ≤ 1) : ηB N k p = 1 :=
  boxCut_eq_one (rad_succ_lt_srad k) hx hz

theorem ηB_pt_zero_eq_one (k : ℕ) {x : E} (hx : ∀ i, |x i| ≤ rad (k + 1)) : ηB N k (pt x 0) = 1 :=
  ηB_eq_one k (p := pt x 0) hx (by simp [pt])

theorem mem_of_ηB_ne_zero (k : ℕ) {p : P} (h : ηB N k p ≠ 0) :
    (∀ i, |(WithLp.ofLp p).1 i| ≤ srad k) ∧ |(WithLp.ofLp p).2| ≤ 2 :=
  mem_of_boxCut_ne_zero (rad_succ_lt_srad k) h

theorem norm_fderiv_ηB_le (k : ℕ) (p : P) : ‖fderiv ℝ (ηB N k) p‖ ≤ gradBd N k := by
  refine (norm_fderiv_boxCut_le (rad_pos _) (rad_succ_lt_srad k) p).trans ?_
  have hd : srad k - rad (k + 1) = (1 / 2 : ℝ) ^ (k + 2) := by
    simp only [srad, rad, pow_succ]; ring
  rw [hd, gradBd]
  have h2 : (1 / 2 : ℝ) ^ (k + 2) = (2 ^ (k + 2))⁻¹ := by rw [one_div, inv_pow]
  rw [h2, div_inv_eq_mul]
  have : 1 ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
  nlinarith [stBound_nonneg, Nat.cast_nonneg (α := ℝ) N,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) stBound_nonneg]

theorem one_le_gradBd (k : ℕ) : 0 ≤ gradBd N k := by
  unfold gradBd; have := stBound_nonneg; positivity

theorem gradBd_mono {k k' : ℕ} (hk : k ≤ k') : gradBd N k ≤ gradBd N k' := by
  unfold gradBd
  have := stBound_nonneg
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)

/-- `η_k ≤ 1_{[−σ_k, σ_k]ᴺ}` on the bottom, and `η_k ≤ η_{k−1}`-type nesting: the support cube
`[−σ_k, σ_k]ᴺ` of `η_k` lies in `B_{ρ_k}` where `η_{k−1} = 1`. -/
theorem srad_le_rad_pred (k : ℕ) : srad (k + 1) ≤ rad (k + 1) := (srad_lt_rad (k + 1)).le

/-! ### The Chebyshev bound at consecutive levels -/

/-- `s₊² ≤ δ⁻¹ (s + δ)₊^{2+2/N}` for `0 < δ ≤ 1` (`δ^{2/N} ≥ δ`). -/
theorem ofReal_max_sq_le_rpow (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (s : ℝ) :
    ENNReal.ofReal (max s 0 ^ 2) ≤
      ENNReal.ofReal δ⁻¹ * ‖max (s + δ) 0‖ₑ ^ (2 + 2 / (N : ℝ)) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs]; simp
  have hv : 0 < s + δ := by linarith
  rw [max_eq_left hs.le, max_eq_left hv.le, Real.enorm_eq_ofReal_abs, abs_of_pos hv,
    ENNReal.ofReal_rpow_of_nonneg hv.le (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN' : (2 : ℝ) / N ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hN
  have h1 : (s + δ) ^ (2 + 2 / (N : ℝ)) = (s + δ) ^ 2 * (s + δ) ^ (2 / (N : ℝ)) := by
    rw [Real.rpow_add hv, Real.rpow_two]
  have h2 : δ ≤ (s + δ) ^ (2 / (N : ℝ)) := by
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ ^ (2 / (N : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hN'
      _ ≤ (s + δ) ^ (2 / (N : ℝ)) := Real.rpow_le_rpow hδ0.le (by linarith) (by positivity)
  rw [h1]
  have h3 : s ^ 2 * δ ≤ (s + δ) ^ 2 * (s + δ) ^ (2 / (N : ℝ)) :=
    calc s ^ 2 * δ ≤ (s + δ) ^ 2 * δ := by gcongr; linarith
      _ ≤ (s + δ) ^ 2 * (s + δ) ^ (2 / (N : ℝ)) := by gcongr
  calc s ^ 2 = δ⁻¹ * (s ^ 2 * δ) := by field_simp
    _ ≤ δ⁻¹ * ((s + δ) ^ 2 * (s + δ) ^ (2 / (N : ℝ))) := by gcongr

/-! ### `MemLp` of the traces -/

/-- `η(x) (aθ(x) + c − K)₊ ∈ L²` for `θ ∈ L²` and a bounded cutoff `η` vanishing outside a
bounded measurable set `S`. -/
theorem memLp_cutoff_mul_max {θ : E → ℝ} (hθ : MemLp θ 2) (hθm : Measurable θ) {η : E → ℝ}
    (hηm : Measurable η) (hη1 : ∀ x, |η x| ≤ 1) {S : Set E} (hS : MeasurableSet S)
    (hSv : volume S ≠ ⊤) (hη0 : ∀ x, η x ≠ 0 → x ∈ S) (a c K : ℝ) :
    MemLp (fun x => η x * max (a * θ x + c - K) 0) 2 := by
  have hb : MemLp (fun x => |a| * |θ x| + S.indicator (fun _ => |c - K|) x) 2 := by
    refine (hθ.abs.const_mul |a|).add ?_
    exact memLp_indicator_const 2 hS _ (Or.inr hSv)
  refine hb.of_le ?_ (Eventually.of_forall fun x => ?_)
  · exact ((hηm.mul (((hθm.const_mul a).add_const c |>.sub_const K).max
      measurable_const))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have h1 : |max (a * θ x + c - K) 0| ≤ |a| * |θ x| + |c - K| := by
        rw [abs_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (by positivity)
        calc a * θ x + c - K = a * θ x + (c - K) := by ring
          _ ≤ |a * θ x| + |c - K| := add_le_add (le_abs_self _) (le_abs_self _)
          _ = |a| * |θ x| + |c - K| := by rw [abs_mul]
      have h2 : |η x| * |max (a * θ x + c - K) 0| ≤ 1 * |max (a * θ x + c - K) 0| :=
        mul_le_mul_of_nonneg_right (hη1 x) (abs_nonneg _)
      rw [abs_of_nonneg (by positivity : 0 ≤ |a| * |θ x| + |c - K|)]
      linarith
    · have : η x = 0 := by by_contra h; exact hx (hη0 x h)
      rw [this, abs_zero, zero_mul]
      rw [Set.indicator_of_notMem hx, add_zero, abs_of_nonneg (by positivity)]
      positivity

/-- The trace `g_k(t) = η_k (u(t) − C_k)₊` is in `L²` for `u = aθ + c`. -/
theorem memLp_gk {a c : ℝ} {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hL2 : ∀ t, MemLp (θ t) 2) (lam : ℝ) (k : ℕ) (t : ℝ) :
    MemLp (gk N (aff a c θ) lam k t) 2 := by
  have hθt : Measurable (θ t) := hθm.comp (measurable_const.prodMk measurable_id)
  have hηm : Measurable fun x : E => ηB N k (pt x 0) :=
    (contDiff_boxCut (rad_pos _) (rad_succ_lt_srad k)).continuous.measurable.comp
      (by unfold pt; fun_prop)
  refine memLp_cutoff_mul_max (hL2 t) hθt hηm (fun x => ?_)
    (S := {x : E | ∀ i, |x i| ≤ srad k}) ?_ ?_ (fun x hx => (mem_of_ηB_ne_zero k hx).1) a c (lvC lam
        k)
  · rw [abs_of_nonneg (ηB_nonneg k _)]; exact ηB_le_one k _
  · have : {x : E | ∀ i, |x i| ≤ srad k} = ⋂ i, {x : E | |x i| ≤ srad k} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  · refine ne_of_lt (lt_of_le_of_lt (measure_mono (fun x hx => ?_)) (BMO.volume_cube_ne_top (0 : E)
      4).lt_top)
    exact mem_cube_zero_iff.2 fun i => (hx i).trans_lt (by linarith [srad_le_three k])

/-! ### Inequality (9) averaged over `t₁` -/

/-- **Boundary gradient term**: `∫_{t∈J} ∫_x |∇η(x,0)|² (u − K)₊² ≤ L² ∫∫_{Q_R} u₊²` for a box
cutoff `η` of `box R` with `‖∇η‖ ≤ L`, `K ≥ 0`, `J ⊆ (−R, 0]`. -/
theorem lintegral_bc_le_cyl {u : ℝ → E → ℝ} (hu : Measurable (Function.uncurry u)) {η : P → ℝ}
    {R : ℝ} (hη : IsBoxCutoff R η) {L : ℝ} (hL : ∀ p, ‖fderiv ℝ η p‖ ≤ L) {K : ℝ} (hK : 0 ≤ K)
    {J : Set ℝ} (hJm : MeasurableSet J) (hJ : J ⊆ Set.Ioc (-R) 0) :
    ∫⁻ t in J, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (u t x - K) 0 ^ 2) ≤
      ENNReal.ofReal (L ^ 2) * ∫⁻ q in cyl (N := N) R, ENNReal.ofReal (max (u q.1 q.2) 0 ^ 2) := by
  have hpt : ∀ t x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (u t x - K) 0 ^ 2) ≤
      ENNReal.ofReal (L ^ 2) * (BMO.cube 0 R).indicator
        (fun x => ENNReal.ofReal (max (u t x - K) 0 ^ 2)) x := by
    intro t x
    by_cases hx : x ∈ BMO.cube (0 : E) R
    · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (sq_nonneg L)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hL _) 2) (sq_nonneg _))
    · have : fderiv ℝ η (pt x 0) = 0 := by
        refine fderiv_of_notMem_tsupport ℝ fun h => hx ?_
        exact (hη.2.2 h).1
      simp [this]
  calc ∫⁻ t in J, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (u t x - K) 0 ^ 2)
      ≤ ∫⁻ t in J, ∫⁻ x, ENNReal.ofReal (L ^ 2) * (BMO.cube 0 R).indicator
          (fun x => ENNReal.ofReal (max (u t x - K) 0 ^ 2)) x :=
        lintegral_mono fun t => lintegral_mono fun x => hpt t x
    _ = ENNReal.ofReal (L ^ 2) * ∫⁻ t in J, ∫⁻ x in BMO.cube 0 R,
          ENNReal.ofReal (max (u t x - K) 0 ^ 2) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator (BMO.measurableSet_cube (0 : E) R)]
    _ ≤ _ := by
        gcongr
        exact lintegral_bottom_le_cyl hu hK hJm hJ (BMO.measurableSet_cube 0 R) le_rfl

/-- **(9) averaged over `t₁ ∈ (α, β)`** (`−4 ≤ α < β ≤ 0`): for every `t ∈ [β, 0]`,
`∫_{(β,0]} ∫_{z>0} |∇(η(U − K)₊)|² + ∫ η² (u(t) − K)₊² ≤ (β−α)⁻¹ 2∫_{(α,β)} ∫ η² (u(t₁) − K)₊²
+ 2Φ (bc + cut)` with `bc`, `cut` over `(α, 0]`. -/
theorem energy_avg {Φ : ℝ} {u : ℝ → E → ℝ} {U : ℝ → P → ℝ} (hE : LocalEnergyExt Φ u U (-4) 0 4)
    {η : P → ℝ} (hη : IsBoxCutoff 4 η) (K : ℝ) {α β : ℝ} (hα : -4 ≤ α) (hαβ : α < β) (hβ : β ≤ 0) :
    ∀ t ∈ Set.Icc β 0,
      (∫⁻ s in Set.Ioc β 0, ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (U s) K p)) +
        ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (u t x - K) 0 ^ 2) ≤
      ENNReal.ofReal (β - α)⁻¹ * (2 * ∫⁻ t₁ in Set.Ioo α β, ∫⁻ x,
          ENNReal.ofReal (η (pt x 0) ^ 2 * max (u t₁ x - K) 0 ^ 2)) +
        2 * (ENNReal.ofReal Φ * ((∫⁻ s in Set.Ioc α 0, ∫⁻ x,
            ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (u s x - K) 0 ^ 2)) +
          ∫⁻ s in Set.Ioc α 0, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (cutoffGradSq η (U s) K p))) := by
  intro t ht
  set R := ENNReal.ofReal Φ * ((∫⁻ s in Set.Ioc α 0, ∫⁻ x,
    ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (u s x - K) 0 ^ 2)) +
    ∫⁻ s in Set.Ioc α 0, ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (U s) K p))
  set bot : ℝ → ℝ≥0∞ := fun s => ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (u s x - K) 0 ^ 2)
  set G := ∫⁻ s in Set.Ioc β 0, ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (U s) K p)
  have hJ : Set.Ioo α β ⊆ Set.Ioo (-4) 0 := Set.Ioo_subset_Ioo hα hβ
  have key : ∀ᵐ t₁ ∂(volume.restrict (Set.Ioo α β)), G + bot t ≤ 2 * bot t₁ + 2 * R := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ (hE K η hη),
      ae_restrict_mem measurableSet_Ioo] with t₁ h1 ht₁
    have hR : ∀ t₂, t₂ ≤ 0 → ENNReal.ofReal Φ * ((∫⁻ s in Set.Ioc t₁ t₂, ∫⁻ x,
        ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (u s x - K) 0 ^ 2)) +
        ∫⁻ s in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
          ENNReal.ofReal (cutoffGradSq η (U s) K p)) ≤ R := by
      intro t₂ ht₂
      have hsub : Set.Ioc t₁ t₂ ⊆ Set.Ioc α 0 := Set.Ioc_subset_Ioc ht₁.1.le ht₂
      exact mul_le_mul' le_rfl (add_le_add (lintegral_mono_set hsub) (lintegral_mono_set hsub))
    -- `t₂ = 0`: the gradient term
    have hG : G ≤ bot t₁ + R := by
      have h0 := h1 0 (by linarith [ht₁.2]) le_rfl
      calc G ≤ ∫⁻ s in Set.Ioc t₁ 0, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (truncGradSq η (U s) K p) :=
            lintegral_mono_set (Set.Ioc_subset_Ioc_left ht₁.2.le)
        _ ≤ _ := le_add_right le_rfl
        _ ≤ bot t₁ + _ := h0
        _ ≤ bot t₁ + R := add_le_add le_rfl (hR 0 le_rfl)
    -- `t₂ = t`: the boundary term
    have hB : bot t ≤ bot t₁ + R := by
      have h0 := h1 t (by linarith [ht₁.2, ht.1]) ht.2
      calc bot t ≤ _ := le_add_left le_rfl
        _ ≤ bot t₁ + _ := h0
        _ ≤ bot t₁ + R := add_le_add le_rfl (hR t ht.2)
    calc G + bot t ≤ (bot t₁ + R) + (bot t₁ + R) := add_le_add hG hB
      _ = 2 * bot t₁ + 2 * R := by ring
  have hv : volume (Set.Ioo α β) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hv' : volume (Set.Ioo α β) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have := le_of_ae_le_restrict hv hv' key
  rwa [Real.volume_Ioo, ← ENNReal.ofReal_inv_of_pos (by linarith)] at this

/-! ### Step 7: the trace in `L^{2+2/N}` -/

/-- `t ↦ ∫_{z>0} |∇η|² (U(t) − K)₊²` is measurable. -/
theorem measurable_cutoff_time {U : ℝ → P → ℝ} (hU : Measurable (Function.uncurry U)) (η : P → ℝ)
    (K : ℝ) : Measurable fun t => ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (cutoffGradSq η (U t) K p) := by
  refine Measurable.lintegral_prod_right' (f := fun q : ℝ × P =>
    ENNReal.ofReal (cutoffGradSq η (U q.1) K q.2)) ?_
  unfold cutoffGradSq
  exact ((((measurable_fderiv ℝ η).comp measurable_snd).norm.pow_const 2).mul
    (((hU.sub_const K).max measurable_const).pow_const 2)).ennreal_ofReal

/-- Shifting the level: `truncGradSq η (aΘ + c) K = truncGradSq η (aΘ) (K − c)`. -/
theorem truncGradSq_add_const (η F : P → ℝ) (c K : ℝ) (p : P) :
    truncGradSq η (fun q => F q + c) K p = truncGradSq η F (K - c) p := by
  unfold truncGradSq
  rw [fderiv_add_const, show F p + c - K = F p - (K - c) by ring]
  by_cases hK : K - c < F p
  · rw [if_pos (by linarith), if_pos hK]
  · rw [if_neg (by linarith), if_neg hK]

theorem cutoffGradSq_add_const (η F : P → ℝ) (c K : ℝ) (p : P) :
    cutoffGradSq η (fun q => F q + c) K p = cutoffGradSq η F (K - c) p := by
  unfold cutoffGradSq
  rw [show F p + c - K = F p - (K - c) by ring]

/-- **Step 7**: with `CT` the constant of `eLpNorm_trunc_sq_le`, if `∫ (η(u(t) − K)₊)² ≤ B` on
`I`, then `∫_I ∫ |η (u − K)₊|^{2+2/N} ≤ B^{1/N} CT (∫_I ∫_{z>0} |∇(η(U−K)₊)|² + ∫_I cut)`. -/
theorem lintegral_trace_rpow_le (hN : 2 ≤ N) {CT : ℝ}
    (hCT : ∀ θ₀ : E → ℝ, MemLp θ₀ 2 volume → ∀ η : P → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      ∀ k : ℝ, eLpNorm (fun x => η (pt x 0) * max (θ₀ x - k) 0) (traceExp N) volume ^ 2 ≤
        ENNReal.ofReal CT *
          ((∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (poissonExtension θ₀) k p)) +
            ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension θ₀) k p)))
    {a c : ℝ} (ha : 0 < a) {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hL2 : ∀ t, MemLp (θ t) 2) {η : P → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (K : ℝ) {I : Set ℝ} (hI : MeasurableSet I) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hsup : ∀ t ∈ I, ∫⁻ x, ENNReal.ofReal ((η (pt x 0) * max (aff a c θ t x - K) 0) ^ 2) ≤ B) :
    ∫⁻ t in I, ∫⁻ x, ‖η (pt x 0) * max (aff a c θ t x - K) 0‖ₑ ^ (2 + 2 / (N : ℝ)) ≤
      B ^ (1 / (N : ℝ)) * ENNReal.ofReal CT *
        ((∫⁻ t in I, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (truncGradSq η (affExt a c θ t) K p)) +
          ∫⁻ t in I, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (cutoffGradSq η (affExt a c θ t) K p)) := by
  have hθt : ∀ t, Measurable (θ t) := fun t => hθm.comp (measurable_const.prodMk measurable_id)
  have hηm : Measurable fun x : E => η (pt x 0) :=
    hη.continuous.measurable.comp (by unfold pt; fun_prop)
  -- the pointwise-in-time bound
  have hpt : ∀ t ∈ I, ∫⁻ x, ‖η (pt x 0) * max (aff a c θ t x - K) 0‖ₑ ^ (2 + 2 / (N : ℝ)) ≤
      B ^ (1 / (N : ℝ)) * ENNReal.ofReal CT *
        ((∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (affExt a c θ t) K p)) +
          ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (affExt a c θ t) K p)) := by
    intro t ht
    have hf : AEMeasurable fun x => η (pt x 0) * max (aff a c θ t x - K) 0 :=
      (hηm.mul ((((hθt t).const_mul a).add_const c |>.sub_const K).max
          measurable_const)).aemeasurable
    have h1 := lintegral_rpow_le_interp hN hf
    have hθ' : MemLp (fun x => a * θ t x) 2 := (hL2 t).const_mul a
    have h2 := hCT (fun x => a * θ t x) hθ' η hη hηc (K - c)
    have e1 : (fun x => η (pt x 0) * max (a * θ t x - (K - c)) 0) =
        fun x => η (pt x 0) * max (aff a c θ t x - K) 0 := by
      funext x; simp only [aff]; ring_nf
    have e2 : poissonExtension (fun x => a * θ t x) = fun p => a * poissonExtension (θ t) p :=
      funext fun p => poissonExtension_const_mul a (θ t) p
    have e3 : ∀ p, truncGradSq η (poissonExtension fun x => a * θ t x) (K - c) p =
        truncGradSq η (affExt a c θ t) K p := fun p => by
      rw [e2, show affExt a c θ t = fun q => (fun q => a * poissonExtension (θ t) q) q + c from rfl,
        truncGradSq_add_const]
    have e4 : ∀ p, cutoffGradSq η (poissonExtension fun x => a * θ t x) (K - c) p =
        cutoffGradSq η (affExt a c θ t) K p := fun p => by
      rw [e2, show affExt a c θ t = fun q => (fun q => a * poissonExtension (θ t) q) q + c from rfl,
        cutoffGradSq_add_const]
    simp_rw [e1, e3, e4] at h2
    have h3 : (∫⁻ x, ‖η (pt x 0) * max (aff a c θ t x - K) 0‖ₑ ^ (2 : ℝ)) ^ (1 / (N : ℝ)) ≤
        B ^ (1 / (N : ℝ)) := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      simp_rw [enorm_rpow_two_eq]; exact hsup t ht
    calc _ ≤ _ := h1
      _ ≤ B ^ (1 / (N : ℝ)) * (ENNReal.ofReal CT * _) := mul_le_mul h3 h2 bot_le bot_le
      _ = _ := by ring
  have hmc := measurable_cutoff_time (measurable_affExt (a := a) (c := c) hθm) η K
  calc ∫⁻ t in I, ∫⁻ x, ‖η (pt x 0) * max (aff a c θ t x - K) 0‖ₑ ^ (2 + 2 / (N : ℝ))
      ≤ ∫⁻ t in I, B ^ (1 / (N : ℝ)) * ENNReal.ofReal CT *
        ((∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (affExt a c θ t) K p)) +
          ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (affExt a c θ t) K p)) :=
        lintegral_mono_ae ((ae_restrict_mem hI).mono fun t ht => hpt t ht)
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (by positivity) hB) ENNReal.ofReal_ne_top), lintegral_add_right' _ hmc.aemeasurable]

/-! ### Step 4: the initial bounds -/

/-- **Initial energy bound**: for a box cutoff `η` of `box 4` with `‖∇η‖ ≤ L`, a level `K ≥ 0`,
and `∫∫_{Q*₄} U₊² + ∫∫_{Q₄} u₊² ≤ ε₀`: for every `t ∈ [−2, 0]`,
`∫_{(−2,0]} ∫_{z>0} |∇(η(U − K)₊)|² + ∫ η² (u(t) − K)₊² ≤ (1 + 4 max(Φ,0) L²) ε₀`. -/
theorem init_bound {Φ : ℝ} {u : ℝ → E → ℝ} {U : ℝ → P → ℝ} (hu : Measurable (Function.uncurry u))
    (hU : Measurable (Function.uncurry U)) (hE : LocalEnergyExt Φ u U (-4) 0 4) {η : P → ℝ}
    (hη : IsBoxCutoff 4 η) {L : ℝ} (hL : ∀ p, ‖fderiv ℝ η p‖ ≤ L) (hη1 : ∀ p, |η p| ≤ 1) {K : ℝ}
    (hK : 0 ≤ K) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hsmall : (∫⁻ q in cylStar (N := N) 4, ENNReal.ofReal (max (U q.1 q.2) 0 ^ 2)) +
      (∫⁻ q in cyl (N := N) 4, ENNReal.ofReal (max (u q.1 q.2) 0 ^ 2)) ≤ ENNReal.ofReal ε₀) :
    ∀ t ∈ Set.Icc (-2 : ℝ) 0,
      (∫⁻ s in Set.Ioc (-2 : ℝ) 0, ∫⁻ p in upperHalfSpace E,
          ENNReal.ofReal (truncGradSq η (U s) K p)) +
        ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (u t x - K) 0 ^ 2) ≤
      ENNReal.ofReal ((1 + 4 * max Φ 0 * L ^ 2) * ε₀) := by
  intro t ht
  have h := energy_avg hE hη K (α := -4) (β := -2) le_rfl (by norm_num) (by norm_num) t ht
  set S₁ := ∫⁻ q in cylStar (N := N) 4, ENNReal.ofReal (max (U q.1 q.2) 0 ^ 2)
  set S₂ := ∫⁻ q in cyl (N := N) 4, ENNReal.ofReal (max (u q.1 q.2) 0 ^ 2)
  have hS₁ : S₁ ≤ ENNReal.ofReal ε₀ := le_trans le_self_add hsmall
  have hS₂ : S₂ ≤ ENNReal.ofReal ε₀ := le_trans le_add_self hsmall
  have hΦ : ENNReal.ofReal Φ ≤ ENNReal.ofReal (max Φ 0) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  -- the three terms
  have hA : ∫⁻ t₁ in Set.Ioo (-4 : ℝ) (-2), ∫⁻ x,
      ENNReal.ofReal (η (pt x 0) ^ 2 * max (u t₁ x - K) 0 ^ 2) ≤ S₂ := by
    calc _ ≤ ∫⁻ t₁ in Set.Ioo (-4 : ℝ) (-2), ∫⁻ x in BMO.cube 0 4,
          ENNReal.ofReal (max (u t₁ x - K) 0 ^ 2) := by
          refine lintegral_mono fun t₁ => ?_
          refine lintegral_cutoff_sq_le (BMO.measurableSet_cube 0 4) (fun x => hη1 _)
            (fun x hx => ?_) _
          exact (hη.2.2 (subset_tsupport _ hx)).1
      _ ≤ S₂ := lintegral_bottom_le_cyl hu hK measurableSet_Ioo
          (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right (by norm_num)))
          (BMO.measurableSet_cube 0 4) le_rfl
  have hbc := lintegral_bc_le_cyl hu hη hL hK (J := Set.Ioc (-4 : ℝ) 0) measurableSet_Ioc le_rfl
  have hcut := lintegral_cutoff_le_cylStar hU hη hL hK (J := Set.Ioc (-4 : ℝ) 0) measurableSet_Ioc
    le_rfl
  refine h.trans ?_
  calc ENNReal.ofReal (-2 - -4)⁻¹ * (2 * ∫⁻ t₁ in Set.Ioo (-4 : ℝ) (-2), ∫⁻ x,
          ENNReal.ofReal (η (pt x 0) ^ 2 * max (u t₁ x - K) 0 ^ 2)) +
        2 * (ENNReal.ofReal Φ * ((∫⁻ s in Set.Ioc (-4 : ℝ) 0, ∫⁻ x,
            ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (u s x - K) 0 ^ 2)) +
          ∫⁻ s in Set.Ioc (-4 : ℝ) 0, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (cutoffGradSq η (U s) K p)))
      ≤ ENNReal.ofReal (2 : ℝ)⁻¹ * (2 * ENNReal.ofReal ε₀) +
        2 * (ENNReal.ofReal (max Φ 0) * (ENNReal.ofReal (L ^ 2) * ENNReal.ofReal ε₀ +
          ENNReal.ofReal (L ^ 2) * ENNReal.ofReal ε₀)) := by
        rw [show (-2 : ℝ) - -4 = 2 by norm_num]
        gcongr
        · exact hA.trans hS₂
        · exact hbc.trans (by gcongr)
        · exact hcut.trans (by gcongr)
    _ = ENNReal.ofReal ((1 + 4 * max Φ 0 * L ^ 2) * ε₀) := by
        rw [← ENNReal.ofReal_ofNat 2]
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
        congr 1; ring

/-- The cube cutoff `1` on `B_{7/2}`, supported in `B_{15/4}`, used in Step 4. -/
def η₇ (N : ℕ) : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ℝ := boxCut (7 / 2) (15 / 4)

theorem isBoxCutoff_η₇ : IsBoxCutoff 4 (η₇ N) :=
  isBoxCutoff_boxCut (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem norm_fderiv_η₇_le (p : P) : ‖fderiv ℝ (η₇ N) p‖ ≤ (4 * N + 1) * stBound := by
  refine (norm_fderiv_boxCut_le (by norm_num) (by norm_num) p).trans (le_of_eq ?_)
  rw [show (15 / 4 : ℝ) - 7 / 2 = 1 / 4 by norm_num]; ring

theorem η₇_pt_zero_eq_one {x : E} (hx : x ∈ BMO.cube (0 : E) (7 / 2)) : η₇ N (pt x 0) = 1 :=
  boxCut_eq_one (by norm_num) (p := pt x 0) (fun i => (mem_cube_zero_iff.1 hx i).le) (by simp [pt])

/-- **Step 4, the support property at `k = 0`**: if `∫_{B_{7/2}} u(t)₊² ≤ B` for `t ∈ [−2, 0]`
and `√(c_N h₀^{−N}) √B ≤ 2λ` with `2λ = boxBarrierLow N (7/2) (7/2) 3 2`, then
`U ≤ 2 − 2λ` on `[−2, 0] × [−3, 3]ᴺ × [h₀, 2]`. -/
theorem support_init (hN0 : 0 < N) {a c : ℝ} (ha : 0 < a) {θ : ℝ → E → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hL2 : ∀ t, MemLp (θ t) 2)
    (hle : ∀ q ∈ cylStar (N := N) 4, a * ext θ q + c ≤ 2) {lam : ℝ}
    (hlam : 2 * lam = boxBarrierLow N (7 / 2) (7 / 2) 3 2) {B : ℝ} (hB : 0 ≤ B)
    (hbot : ∀ t ∈ Set.Icc (-2 : ℝ) 0,
      ∫⁻ x in BMO.cube (0 : E) (7 / 2), ENNReal.ofReal (max (aff a c θ t x) 0 ^ 2)
          ≤ ENNReal.ofReal B)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (hsmall : √(halfSpacePoissonConst N / h₀ ^ N) * √B ≤ 2 * lam) :
    ∀ t ∈ Set.Icc (-2 : ℝ) 0, ∀ p : P, (∀ i, |(WithLp.ofLp p).1 i| ≤ 3) →
      h₀ ≤ (WithLp.ofLp p).2 → (WithLp.ofLp p).2 ≤ 2 → affExt a c θ t p ≤ 2 - 2 * lam := by
  intro t ht p hx hz1 hz2
  have hθt : Measurable (θ t) := hθm.comp (measurable_const.prodMk measurable_id)
  have hθ' : MemLp (fun x => a * θ t x) 2 := (hL2 t).const_mul a
  set Q := BMO.cube (0 : E) (7 / 2)
  have hQm : MeasurableSet Q := BMO.measurableSet_cube 0 _
  set g : E → ℝ := fun x => Q.indicator (fun _ => (1 : ℝ)) x * max (a * θ t x + c - 0) 0
  have hg : MemLp g 2 :=
    memLp_cutoff_mul_max (hL2 t) hθt (measurable_const.indicator hQm)
      (fun x => by by_cases hx : x ∈ Q <;> simp [hx]) hQm (BMO.volume_cube_ne_top 0 _)
      (fun x hx => by by_contra h; simp [h] at hx) a c 0
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (by by_cases hx : x ∈ Q <;> simp [hx]) (le_max_right _ _)
  set V : P → ℝ := (fun _ => 2 - c) + (-2 : ℝ) • boxBarrier N (7 / 2) (7 / 2)
  have hV : ∀ p, V p = 2 - c - 2 * boxBarrier N (7 / 2) (7 / 2) p := fun p => by
    simp [V]; ring
  have hVh : ∀ p, InnerProductSpace.HarmonicAt V p := fun p =>
    (InnerProductSpace.harmonicAt_const _).add (harmonicAt_boxBarrier _ _ p).const_smul
  -- `U ≤ 2` on the box
  have hU2 : ∀ q : P, (∀ i, |(WithLp.ofLp q).1 i| ≤ 7 / 2) → 0 < (WithLp.ofLp q).2 →
      (WithLp.ofLp q).2 ≤ 7 / 2 → poissonExtension (fun x => a * θ t x) q ≤ 2 - c := by
    intro q hqx hqz hqz'
    rw [poissonExtension_const_mul]
    have := hle (t, q) ⟨⟨by linarith [ht.1], ht.2⟩, ⟨mem_cube_zero_iff.2 fun i =>
      (hqx i).trans_lt (by norm_num), by rw [abs_of_pos hqz]; linarith⟩, hqz⟩
    simp only [ext] at this; linarith
  have key := poissonExt_le_add_of_box hθ' hg hg0 (ρ := 7 / 2) (δ := 7 / 2) (M := 2 - c)
    (κ := -c) (V := V) hVh ?_ ?_ ?_ ?_ ?_ p ⟨mem_cube_zero_iff.2 fun i => (hx i).trans_lt
      (by norm_num), by linarith, by linarith⟩
  · -- conclusion
    have hβ := boxBarrier_ge hN0 (a := 7 / 2) (h := 7 / 2) (a' := 3) (h' := 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hx hz2
    have hgB : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ≤ ENNReal.ofReal B := by
      refine le_trans (le_of_eq ?_) (hbot t ht)
      rw [← lintegral_indicator hQm]
      refine lintegral_congr fun x => ?_
      by_cases hxQ : x ∈ Q
      · simp [g, hxQ, aff]
      · simp [g, hxQ]
    have hgs := abs_poissonExt_le_sqrt hg hB hgB (z := (WithLp.ofLp p).2) (by linarith)
      (WithLp.ofLp p).1
    rw [show pt (WithLp.ofLp p).1 (WithLp.ofLp p).2 = p from rfl] at hgs
    have hk0 : 0 ≤ halfSpacePoissonConst N / h₀ ^ N := kernelConst_div_nonneg hh₀
    have hk : 0 ≤ halfSpacePoissonConst N := by
      have := kernelConst_div_nonneg (N := N) one_pos; simpa using this
    have hmono : halfSpacePoissonConst N / (WithLp.ofLp
        p).2 ^ N ≤ halfSpacePoissonConst N / h₀ ^ N :=
      div_le_div_of_nonneg_left hk (pow_pos hh₀ N) (pow_le_pow_left₀ hh₀.le hz1 N)
    have hgp : poissonExtension g p ≤ 2 * lam := by
      calc poissonExtension g p ≤ |poissonExtension g p| := le_abs_self _
        _ ≤ √(halfSpacePoissonConst N / (WithLp.ofLp p).2 ^ N) * √B := hgs
        _ ≤ √(halfSpacePoissonConst N / h₀ ^ N) * √B := by gcongr
        _ ≤ 2 * lam := hsmall
    show a * poissonExtension (θ t) p + c ≤ 2 - 2 * lam
    rw [hV, poissonExtension_const_mul] at key
    linarith
  · -- lateral and top faces
    intro q hq hz
    have hqK := closure_openBox_subset _ _ (frontier_subset_closure hq)
    have hqU : q ∉ openBox N (7 / 2) (7 / 2) := by
      rw [(isOpen_openBox _ _).frontier_eq] at hq; exact hq.2
    have hβ0 : boxBarrier N (7 / 2) (7 / 2) q = 0 := by
      by_cases hqx : (WithLp.ofLp q).1 ∈ BMO.cube (0 : E) (7 / 2)
      · have hzh : (WithLp.ofLp q).2 = 7 / 2 := by
          by_contra hne
          exact hqU ⟨hqx, hz, lt_of_le_of_ne hqK.2.2 hne⟩
        exact boxBarrier_eq_zero_of_top hzh
      · rw [mem_cube_zero_iff] at hqx; push Not at hqx
        obtain ⟨i, hi⟩ := hqx
        exact boxBarrier_eq_zero_of_abs_eq (by norm_num) (le_antisymm (hqK.1 i) hi)
    rw [hV, hβ0, mul_zero, sub_zero]
    exact hU2 q hqK.1 hz hqK.2.2
  · intro q hq
    exact hU2 q (fun i => (mem_cube_zero_iff.1 hq.1 i).le) hq.2.1 hq.2.2.le
  · -- bottom edges
    intro x hx ⟨i, hi⟩
    rw [hV, boxBarrier_eq_zero_of_abs_eq (p := pt x 0) (by norm_num) hi, mul_zero, sub_zero]
  · -- bottom
    intro x hx
    rw [hV]
    have := (boxBarrier_mem_Icc hN0 (a := 7 / 2) (h := 7 / 2) (p := pt x 0) (by norm_num)
      (by norm_num) (fun i => (mem_cube_zero_iff.1 hx i).le) (by show (0 : ℝ) ≤ 0; exact le_rfl)
      (by show (0 : ℝ) ≤ 7 / 2; norm_num)).2
    linarith
  · -- trace
    filter_upwards [ae_restrict_mem hQm] with x hxQ
    show a * θ t x ≤ Q.indicator (fun _ => (1 : ℝ)) x * max (a * θ t x + c - 0) 0 + -c
    rw [Set.indicator_of_mem (show x ∈ Q from hxQ), one_mul, sub_zero]
    linarith [le_max_left (a * θ t x + c) 0]

/-! ### The induction hypothesis -/

/-- (11a): `∫ (η_k (u(t) − C_k)₊)² ≤ μ^{N max(k,K₀)}` for `t ∈ I_k`. -/
def P11a (N : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (lam μ : ℝ) (K₀ k : ℕ) : Prop :=
  ∀ t ∈ Ik k, ∫⁻ x, ENNReal.ofReal (ηB N k (pt x 0) ^ 2 * max (u t x - lvC lam k) 0 ^ 2) ≤
    ENNReal.ofReal (μ ^ (N * max k K₀))

/-- (11b): `∫_{I_k} ∫_{z>0} |∇(η_k (U − C_k)₊)|² ≤ μ^{N max(k,K₀)}`. -/
def P11b (N : ℕ) (U : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ℝ) (lam μ : ℝ) (K₀ k : ℕ) :
    Prop :=
  ∫⁻ t in Set.Ioc (-1 - (1 / 2 : ℝ) ^ k) 0, ∫⁻ p in upperHalfSpace (EuclideanSpace ℝ (Fin N)),
    ENNReal.ofReal (truncGradSq (ηB N k) (U t) (lvC lam k) p) ≤ ENNReal.ofReal (μ ^ (N * max k K₀))

/-- (12): `U ≤ C_k` on `I_k × [−σ_k, σ_k]ᴺ × [δ^{k+1}, 2]`. -/
def P12 (N : ℕ) (U : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ℝ) (lam δ : ℝ) (k : ℕ) :
    Prop :=
  ∀ t ∈ Ik k, ∀ p : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ), (∀ i, |(WithLp.ofLp p).1 i| ≤ srad k) →
    δ ^ (k + 1) ≤ (WithLp.ofLp p).2 → (WithLp.ofLp p).2 ≤ 2 → U t p ≤ lvC lam k

/-- (14): `(U − C_{k+1})₊ ≤ (η_k (u − C_k)₊)*` on `I_k × [−σ_{k+1}, σ_{k+1}]ᴺ × (0, 2]`. -/
def P14 (N : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (U : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ℝ) (lam : ℝ) (k : ℕ) : Prop :=
  ∀ t ∈ Ik k, ∀ p : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ),
    (∀ i, |(WithLp.ofLp p).1 i| ≤ srad (k + 1)) → 0 < (WithLp.ofLp p).2 → (WithLp.ofLp p).2 ≤ 2 →
    max (U t p - lvC lam (k + 1)) 0 ≤ poissonExtension (gk N u lam k t) p

/-! ### The lateral barrier of the comparison box -/

/-- `Σᵢ 2√2 (b⁺ᵢ + b⁻ᵢ)` with `b^±ᵢ = exp(α(±xᵢ − s)) cos(α(z − h/2))`, `α = π/2h`: harmonic,
`≥ 0` on the slab `0 ≤ z ≤ h`, `≥ 2` on the faces `|xᵢ| = s`, and `≤ 4√2 N e^{−αd}` on
`|xᵢ| ≤ s − d`. -/
def sideSum (N : ℕ) (h s : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)) : ℝ :=
  ∑ i : Fin N, 2 * √2 * (sideBarrier N i 1 (π / (2 * h)) s (h / 2) p +
    sideBarrier N i (-1) (π / (2 * h)) s (h / 2) p)

theorem harmonicAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → P → ℝ} {p : P}
    (hf : ∀ i ∈ s, InnerProductSpace.HarmonicAt (f i) p) :
    InnerProductSpace.HarmonicAt (fun q => ∑ i ∈ s, f i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InnerProductSpace.harmonicAt_const (F := P) (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem
        hi))

theorem harmonicAt_sideSum (h s : ℝ) (p : P) : InnerProductSpace.HarmonicAt (sideSum N h s) p := by
  refine harmonicAt_finset_sum Finset.univ fun i _ => ?_
  have := ((harmonicAt_sideBarrier i (σ := 1) (by norm_num) (π / (2 * h)) s (h / 2) p).add
    (harmonicAt_sideBarrier i (σ := -1) (by norm_num) (π / (2 * h)) s (h / 2) p)).const_smul
    (c := 2 * √2)
  exact this

/-- `√2/2 ≤ cos(α(z − h/2)) ≤ 1` for `0 ≤ z ≤ h`. -/
theorem cos_slab_bounds {h z : ℝ} (hh : 0 < h) (hz0 : 0 ≤ z) (hzh : z ≤ h) :
    √2 / 2 ≤ cos (π / (2 * h) * (z - h / 2)) ∧ cos (π / (2 * h) * (z - h / 2)) ≤ 1 := by
  refine ⟨?_, cos_le_one _⟩
  have habs : |π / (2 * h) * (z - h / 2)| ≤ π / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / (2 * h))]
    have : |z - h / 2| ≤ h / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    calc π / (2 * h) * |z - h / 2| ≤ π / (2 * h) * (h / 2) := by gcongr
      _ = π / 4 := by field_simp; ring
  rw [← Real.cos_abs, ← Real.cos_pi_div_four]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs

theorem sideBarrier_nonneg {h s : ℝ} (hh : 0 < h) (i : Fin N) (σ : ℝ) {p : P}
    (hz0 : 0 ≤ (WithLp.ofLp p).2) (hzh : (WithLp.ofLp p).2 ≤ h) :
    0 ≤ sideBarrier N i σ (π / (2 * h)) s (h / 2) p :=
  mul_nonneg (exp_pos _).le (by linarith [(cos_slab_bounds hh hz0 hzh).1, Real.sqrt_nonneg 2])

theorem sideSum_nonneg {h s : ℝ} (hh : 0 < h) {p : P} (hz0 : 0 ≤ (WithLp.ofLp p).2)
    (hzh : (WithLp.ofLp p).2 ≤ h) : 0 ≤ sideSum N h s p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
    (add_nonneg (sideBarrier_nonneg hh i 1 hz0 hzh) (sideBarrier_nonneg hh i (-1) hz0 hzh))

/-- On a face `|xᵢ| = s` of the slab, `2√2 (b⁺ᵢ + b⁻ᵢ) ≥ 2`, hence `sideSum ≥ 2`. -/
theorem two_le_sideSum {h s : ℝ} (hh : 0 < h) {p : P} (hz0 : 0 ≤ (WithLp.ofLp p).2)
    (hzh : (WithLp.ofLp p).2 ≤ h) {i : Fin N} (hi : |(WithLp.ofLp p).1 i| = s) :
    2 ≤ sideSum N h s p := by
  have hc := (cos_slab_bounds hh hz0 hzh).1
  have hterm : 2 ≤ 2 * √2 * (sideBarrier N i 1 (π / (2 * h)) s (h / 2) p +
      sideBarrier N i (-1) (π / (2 * h)) s (h / 2) p) := by
    have h2 : (2 : ℝ) = 2 * √2 * (√2 / 2) := by
      rw [show 2 * √2 * (√2 / 2) = √2 * √2 by ring, Real.mul_self_sqrt (by norm_num)]
    rcases abs_eq (by linarith [abs_nonneg ((WithLp.ofLp p).1 i)] : (0 : ℝ) ≤ s) |>.1 hi
      with hx | hx
    · have : sideBarrier N i 1 (π / (2 * h)) s (h / 2) p = cos (π / (2 * h) * ((WithLp.ofLp p).2 - h
        / 2)) := by
        unfold sideBarrier; rw [one_mul, hx, sub_self, mul_zero, Real.exp_zero, one_mul]
      have h0 := sideBarrier_nonneg hh i (-1) (s := s) hz0 hzh
      calc (2 : ℝ) = 2 * √2 * (√2 / 2) := h2
        _ ≤ 2 * √2 * (sideBarrier N i 1 (π / (2 * h)) s (h / 2) p + 0) := by
            rw [this, add_zero]; gcongr
        _ ≤ _ := by gcongr
    · have : sideBarrier N i (-1) (π / (2 * h)) s (h / 2) p = cos (π / (2 * h) * ((WithLp.ofLp p).2
        - h / 2)) := by
        unfold sideBarrier
        rw [neg_one_mul, hx, neg_neg, sub_self, mul_zero, Real.exp_zero, one_mul]
      have h0 := sideBarrier_nonneg hh i 1 (s := s) hz0 hzh
      calc (2 : ℝ) = 2 * √2 * (√2 / 2) := h2
        _ ≤ 2 * √2 * (0 + sideBarrier N i (-1) (π / (2 * h)) s (h / 2) p) := by
            rw [this, zero_add]; gcongr
        _ ≤ _ := by gcongr
  calc (2 : ℝ) ≤ _ := hterm
    _ ≤ sideSum N h s p := Finset.single_le_sum (f := fun i => 2 * √2 *
        (sideBarrier N i 1 (π / (2 * h)) s (h / 2) p + sideBarrier N i (-1) (π / (2 * h)) s (h / 2)
            p))
        (fun j _ => mul_nonneg (by positivity) (add_nonneg (sideBarrier_nonneg hh j 1 hz0 hzh)
          (sideBarrier_nonneg hh j (-1) hz0 hzh))) (Finset.mem_univ i)

/-- Away from the faces, `sideSum ≤ 4√2 N e^{−αd}` on `|xᵢ| ≤ s − d`, `0 ≤ z ≤ h`. -/
theorem sideSum_le {h s d : ℝ} (hh : 0 < h) {p : P} (hz0 : 0 ≤ (WithLp.ofLp p).2)
    (hzh : (WithLp.ofLp p).2 ≤ h) (hx : ∀ i, |(WithLp.ofLp p).1 i| ≤ s - d) :
    sideSum N h s p ≤ 4 * √2 * N * exp (-(π / (2 * h) * d)) := by
  have hc := (cos_slab_bounds hh hz0 hzh).2
  have hc0 : 0 ≤ cos (π / (2 * h) * ((WithLp.ofLp p).2 - h / 2)) := by
    linarith [(cos_slab_bounds hh hz0 hzh).1, Real.sqrt_nonneg 2]
  have hb : ∀ (i : Fin N) (σ : ℝ), σ ^ 2 = 1 → sideBarrier N i σ (π / (2 * h)) s (h / 2) p ≤
      exp (-(π / (2 * h) * d)) := by
    intro i σ hσ
    have hσ' : σ * (WithLp.ofLp p).1 i ≤ |(WithLp.ofLp p).1 i| := by
      have hσ' : σ * σ = 1 := by rw [pow_two] at hσ; exact hσ
      rcases mul_self_eq_one_iff.1 hσ' with h1 | h1
      · rw [h1, one_mul]; exact le_abs_self _
      · rw [h1, neg_one_mul]; exact neg_le_abs _
    have hα : 0 ≤ π / (2 * h) := by positivity
    calc sideBarrier N i σ (π / (2 * h)) s (h / 2) p
        ≤ exp (π / (2 * h) * (σ * (WithLp.ofLp p).1 i - s)) * 1 := by
          unfold sideBarrier; gcongr
      _ ≤ exp (-(π / (2 * h) * d)) := by
          rw [mul_one]
          refine Real.exp_le_exp.2 ?_
          have := hx i
          nlinarith
  calc sideSum N h s p ≤ ∑ _i : Fin N, 2 * √2 * (exp (-(π / (2 * h) * d)) +
      exp (-(π / (2 * h) * d))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        gcongr
        · exact hb i 1 (by norm_num)
        · exact hb i (-1) (by norm_num)
    _ = 4 * √2 * N * exp (-(π / (2 * h) * d)) := by simp; ring

/-! ### Step 5: propagation of the support property -/

/-- **Step 5**: from (11a) and (12) at `k`, the comparison on `B_{ρ_{k+1}} × (0, δ^{k+1})` with
the lateral barrier and the Poisson integral of `g_k = η_k (u − C_k)₊` gives (14) at `k` and (12)
at `k + 1`. Numerical input: `4√2 N e^{−π 2^{−k−3}/2δ^{k+1}} ≤ λ 2^{−k−2}` and
`√(c_N δ^{−(k+2)N}) √(μ^{N max(k,K₀)}) ≤ λ 2^{−k−2}`. -/
theorem propagation (hN0 : 0 < N) {a c : ℝ} (ha : 0 < a) {θ : ℝ → E → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hL2 : ∀ t, MemLp (θ t) 2)
    (hle : ∀ q ∈ cylStar (N := N) 4, a * ext θ q + c ≤ 2) {lam δ μ : ℝ} {K₀ : ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hμ0 : 0 ≤ μ)
    (hN1 : ∀ k : ℕ, 4 * √2 * N * exp (-(π / (2 * δ ^ (k + 1)) * (1 / 2 : ℝ) ^ (k + 3))) ≤
      lam * (1 / 2 : ℝ) ^ (k + 2))
    (hN2 : ∀ k : ℕ, √(halfSpacePoissonConst N / (δ ^ (k + 2)) ^ N) * √(μ ^ (N * max k K₀)) ≤
      lam * (1 / 2 : ℝ) ^ (k + 2))
    (k : ℕ) (h11a : P11a N (aff a c θ) lam μ K₀ k) (h12 : P12 N (affExt a c θ) lam δ k) :
    P12 N (affExt a c θ) lam δ (k + 1) ∧ P14 N (aff a c θ) (affExt a c θ) lam k := by
  set h : ℝ := δ ^ (k + 1) with hh_def
  have hh : 0 < h := by positivity
  have hh1 : h ≤ 1 := pow_le_one₀ hδ0.le hδ1
  set ρ : ℝ := rad (k + 1)
  have hρ : 0 < ρ := rad_pos _
  have hρ3 : ρ ≤ 3 := rad_le_three _
  have hlvC0 := lvC_nonneg hlam0.le (by linarith) k
  -- the comparison at a time `t ∈ I_k`
  have key : ∀ t ∈ Ik k, ∀ p ∈ openBox N ρ h,
      affExt a c θ t p - lvC lam k ≤
        poissonExtension (gk N (aff a c θ) lam k t) p + sideSum N h ρ p := by
    intro t ht
    have hθ' : MemLp (fun x => a * θ t x) 2 := (hL2 t).const_mul a
    have hg := memLp_gk (a := a) (c := c) hθm hL2 lam k t
    have hg0 : ∀ x, 0 ≤ gk N (aff a c θ) lam k t x := fun x =>
      mul_nonneg (ηB_nonneg k _) (le_max_right _ _)
    set V : P → ℝ := fun p => (lvC lam k - c) + sideSum N h ρ p
    have hVh : ∀ p, InnerProductSpace.HarmonicAt V p := fun p =>
      (InnerProductSpace.harmonicAt_const _).add (harmonicAt_sideSum h ρ p)
    have hU2 : ∀ q : P, (∀ i, |(WithLp.ofLp q).1 i| ≤ ρ) → 0 < (WithLp.ofLp q).2 →
        (WithLp.ofLp q).2 ≤ h → poissonExtension (fun x => a * θ t x) q ≤ 2 - c := by
      intro q hqx hqz hqz'
      rw [poissonExtension_const_mul]
      have ht' := Ik_subset_Ioc k ht
      have := hle (t, q) ⟨ht', ⟨mem_cube_zero_iff.2 fun i => (hqx i).trans_lt (by linarith),
        by rw [abs_of_pos hqz]; linarith⟩, hqz⟩
      simp only [ext] at this; linarith
    have hcomp := poissonExt_le_add_of_box hθ' hg hg0 (ρ := ρ) (δ := h) (M := 2 - c)
      (κ := lvC lam k - c) (V := V) hVh ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have := hcomp p hp
      rw [poissonExtension_const_mul] at this
      show a * poissonExtension (θ t) p + c - lvC lam k ≤ _
      simp only [V] at this; linarith
    · -- lateral and top faces
      intro q hq hz
      have hqK := closure_openBox_subset _ _ (frontier_subset_closure hq)
      have hqU : q ∉ openBox N ρ h := by
        rw [(isOpen_openBox _ _).frontier_eq] at hq; exact hq.2
      have hs0 := sideSum_nonneg (N := N) (s := ρ) hh hz.le hqK.2.2
      by_cases hqx : (WithLp.ofLp q).1 ∈ BMO.cube (0 : E) ρ
      · -- top: `z = h`, use (12) at `k`
        have hzh : (WithLp.ofLp q).2 = h := by
          by_contra hne
          exact hqU ⟨hqx, hz, lt_of_le_of_ne hqK.2.2 hne⟩
        have h12q := h12 t ht q (fun i => (hqK.1 i).trans (rad_succ_lt_srad k).le)
          (by rw [hzh]) (by rw [hzh]; linarith)
        show poissonExtension (fun x => a * θ t x) q ≤ lvC lam k - c + sideSum N h ρ q
        rw [poissonExtension_const_mul]
        simp only [affExt] at h12q; linarith
      · -- lateral: `|xᵢ| = ρ`, the barrier is `≥ 2`
        rw [mem_cube_zero_iff] at hqx; push Not at hqx
        obtain ⟨i, hi⟩ := hqx
        have hi' : |(WithLp.ofLp q).1 i| = ρ := le_antisymm (hqK.1 i) hi
        have h2 := two_le_sideSum (N := N) hh hz.le hqK.2.2 hi'
        show poissonExtension (fun x => a * θ t x) q ≤ lvC lam k - c + sideSum N h ρ q
        linarith [hU2 q hqK.1 hz hqK.2.2]
    · intro q hq
      exact hU2 q (fun i => (mem_cube_zero_iff.1 hq.1 i).le) hq.2.1 hq.2.2.le
    · -- bottom edges
      intro x hx ⟨i, hi⟩
      show 2 - c ≤ lvC lam k - c + sideSum N h ρ (pt x 0)
      have := two_le_sideSum (N := N) (s := ρ) hh (p := pt x 0) (by show (0 : ℝ) ≤ 0; exact le_rfl)
        (by show (0 : ℝ) ≤ h; exact hh.le) hi
      linarith
    · -- bottom
      intro x hx
      show lvC lam k - c ≤ lvC lam k - c + sideSum N h ρ (pt x 0)
      have := sideSum_nonneg (N := N) (s := ρ) hh (p := pt x 0) (by show (0 : ℝ) ≤ 0; exact le_rfl)
        (by show (0 : ℝ) ≤ h; exact hh.le)
      linarith
    · -- trace
      filter_upwards [ae_restrict_mem (BMO.measurableSet_cube (0 : E) ρ)] with x hx
      show a * θ t x ≤ ηB N k (pt x 0) * max (aff a c θ t x - lvC lam k) 0 + (lvC lam k - c)
      rw [ηB_pt_zero_eq_one k fun i => (mem_cube_zero_iff.1 hx i).le, one_mul]
      simp only [aff]
      linarith [le_max_left (a * θ t x + c - lvC lam k) 0]
  -- the barrier on the inner cube
  have hbar : ∀ p : P, (∀ i, |(WithLp.ofLp p).1 i| ≤ srad (k + 1)) → 0 ≤ (WithLp.ofLp p).2 →
      (WithLp.ofLp p).2 ≤ h → sideSum N h ρ p ≤ lam * (1 / 2 : ℝ) ^ (k + 2) := by
    intro p hx hz0 hzh
    refine (sideSum_le hh hz0 hzh (d := (1 / 2 : ℝ) ^ (k + 3)) fun i => ?_).trans (hN1 k)
    rw [← srad_succ_eq]; exact hx i
  -- (14) at `k`
  have h14 : P14 N (aff a c θ) (affExt a c θ) lam k := by
    intro t ht p hx hz0 hz2
    have hg0 : 0 ≤ poissonExtension (gk N (aff a c θ) lam k t) p :=
      poissonExtension_nonneg (fun x => mul_nonneg (ηB_nonneg k _) (le_max_right _ _)) p
    refine max_le ?_ hg0
    by_cases hzh : (WithLp.ofLp p).2 < h
    · have hp : p ∈ openBox N ρ h :=
        ⟨mem_cube_zero_iff.2 fun i => (hx i).trans_lt (srad_succ_lt_rad_succ k), hz0, hzh⟩
      have h1 := key t ht p hp
      have h2 := hbar p hx hz0.le hzh.le
      rw [lvC_succ]
      have : lam * (1 / 2 : ℝ) ^ (k + 2) ≤ lam * (1 / 2 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          hlam0.le
      linarith
    · push Not at hzh
      have := h12 t ht p (fun i => (hx i).trans (srad_antitone (Nat.le_succ k))) hzh hz2
      linarith [lvC_le_lvC_succ hlam0.le k]
  refine ⟨?_, h14⟩
  -- (12) at `k + 1`
  intro t ht p hx hz1 hz2
  have ht' : t ∈ Ik k := Ik_antitone (Nat.le_succ k) ht
  by_cases hzh : (WithLp.ofLp p).2 < h
  · have hz0 : 0 < (WithLp.ofLp p).2 := lt_of_lt_of_le (by positivity) hz1
    have hp : p ∈ openBox N ρ h :=
      ⟨mem_cube_zero_iff.2 fun i => (hx i).trans_lt (srad_succ_lt_rad_succ k), hz0, hzh⟩
    have h1 := key t ht' p hp
    have h2 := hbar p hx hz0.le hzh.le
    -- the Poisson integral of `g_k` is small for `z ≥ δ^{k+2}`
    have hgB : ∫⁻ x, ENNReal.ofReal (gk N (aff a c θ) lam k t x ^ 2) ≤
        ENNReal.ofReal (μ ^ (N * max k K₀)) := by
      refine le_trans (le_of_eq ?_) (h11a t ht')
      congr 1; funext x; simp only [gk]; ring
    have hgs := abs_poissonExt_le_sqrt (memLp_gk (a := a) (c := c) hθm hL2 lam k t)
      (by positivity) hgB hz0 (WithLp.ofLp p).1
    rw [show pt (WithLp.ofLp p).1 (WithLp.ofLp p).2 = p from rfl] at hgs
    have hk : 0 ≤ halfSpacePoissonConst N := by
      have := kernelConst_div_nonneg (N := N) one_pos; simpa using this
    have hmono : halfSpacePoissonConst N / (WithLp.ofLp p).2 ^ N ≤ halfSpacePoissonConst N / (δ ^
        (k + 2)) ^ N :=
      div_le_div_of_nonneg_left hk (by positivity) (pow_le_pow_left₀ (by positivity) hz1 N)
    have hgp : poissonExtension (gk N (aff a c θ) lam k t) p ≤ lam * (1 / 2 : ℝ) ^ (k + 2) := by
      calc poissonExtension (gk N (aff a c θ) lam k t) p ≤ |poissonExtension (gk N (aff a c θ) lam k
          t) p| :=
            le_abs_self _
        _ ≤ √(halfSpacePoissonConst N / (WithLp.ofLp p).2 ^ N) * √(μ ^ (N * max k K₀)) := hgs
        _ ≤ √(halfSpacePoissonConst N / (δ ^ (k + 2)) ^ N) * √(μ ^ (N * max k K₀)) := by gcongr
        _ ≤ lam * (1 / 2 : ℝ) ^ (k + 2) := hN2 k
    rw [lvC_succ]
    have : lam * (1 / 2 : ℝ) ^ (k + 2) * 2 = lam * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    linarith
  · push Not at hzh
    have := h12 t ht' p (fun i => (hx i).trans (srad_antitone (Nat.le_succ k))) hzh hz2
    linarith [lvC_le_lvC_succ hlam0.le k]

end CaffarelliVasseur2010
