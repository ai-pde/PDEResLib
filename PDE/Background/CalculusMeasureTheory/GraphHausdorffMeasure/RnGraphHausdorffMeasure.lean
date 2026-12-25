/-
# GeneralizedGraph — the complete formalization in a single file

The area formula for a C¹ graph of `f : ℝᵐ → ℝ` in `ℝᵐ⁺¹`
(an `(n−1)`-dimensional graph in `n` dimensions, `m = n − 1`):

    μHE[m] (Γ_f) = ∫_U √(1 + ‖∇f‖²),

together with surface integration of an arbitrary field:

    ∫_{Γ_f} g dμHE[m] = ∫_U g(z, f z) · √(1 + ‖∇f‖²) dz.

This file is the concatenation of the seven `Build/` modules, in one
namespace `GeneralizedGraphFull`, with zero `sorry`s.  See `Build/` for
the same content split into modules, and `Outline/` for the
sorry-filled skeleton.

Flagship results (search for them below):
* `affine_area`                 — exact area of a tilted hyperplane patch;
* `local_area_estimate`         — the `(1±ε)ᵐ` local sandwich;
* `dyadic_decomposition`        — open set = disjoint dyadic cubes;
* `cube_area`                   — area formula over one cube;
* `area_formula`                — THE main theorem (m ≥ 1);
* `area_formula_of_isometry`    — transported to any isometric copy;
* `area_flat_graph`, `area_affine_graph` — ready-to-use computations;
* `area_formula_measurable`     — area formula for any measurable base set;
* `euclideanHausdorff_graph_eq_map` — the pushforward (surface-measure) identity;
* `surface_lintegral`           — SURFACE INTEGRATION of an arbitrary field.
-/
import PDE.Background.CalculusMeasureTheory.GraphHausdorffMeasure.RnGraphHausdorffMeasureBasic

noncomputable section

open MeasureTheory Measure Module Matrix Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace GeneralizedGraphFull

-- the namespace-level variables of `RnGraphHausdorffMeasureBasic`, in the same order
variable (m : ℕ)
variable {m}
variable (f : EM m → ℝ) (U : Set (EM m))
variable {f U}
variable {m : ℕ} (p : EM m) (c : ℝ)
variable {m : ℕ} (f : EM m → ℝ)
variable {f} {U Q : Set (EM m)} {zQ : EM m} {ε : ℝ}
variable {m : ℕ}


/-! ## Graphs over volume-null bases are area-null -/

/-- On a compact convex subset of `U`, a C¹ function has Lipschitz graph
map (bounded derivative + mean value inequality).  This is the tool for
transporting `μH`-nullness from the base to the graph. -/
lemma exists_lipschitzOnWith_graphMap {U : Set (EM m)} {f : EM m → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {K : Set (EM m)} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKU : K ⊆ U) :
    ∃ L : ℝ≥0, LipschitzOnWith L (graphMap f) K := by
  have hcont : ContinuousOn (fderiv ℝ f) K :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  set C' := max C 0 with hC'def
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hflip : LipschitzOnWith C'.toNNReal f K := by
    refine hKc.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x => fderiv ℝ f x) (fun x hx => ?_) (fun x hx => ?_)
    · exact (((hf.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hKU hx))).hasFDerivAt).hasFDerivWithinAt
    · rw [← norm_toNNReal]
      exact Real.toNNReal_mono ((hC x hx).trans (le_max_left _ _))
  refine ⟨1 + C'.toNNReal, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, graphMap_sub]
  have hfxy : |f x - f y| ≤ C' * ‖x - y‖ := by
    have h := hflip.dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.coe_toNNReal _ hC0, dist_eq_norm] at h
    exact h
  calc ‖(WithLp.toLp 2 (x - y, f x - f y) : EN m)‖
      ≤ ‖x - y‖ + |f x - f y| := norm_toLp_le _ _
    _ ≤ ‖x - y‖ + C' * ‖x - y‖ := by linarith
    _ = ((1 + C'.toNNReal : ℝ≥0) : ℝ) * dist x y := by
        rw [dist_eq_norm]
        push_cast [Real.coe_toNNReal _ hC0]
        ring

/-- **Graphs over volume-null bases are `μHE[m]`-null.**

If `S ⊆ K` has `volume S = 0`, then `μHE[m](Γ_f|_S) = 0`.  Proof:
`volume`-null implies `μH[m]`-null on `ℝᵐ` by *abstract* Haar
uniqueness (mutual absolute continuity of Haar measures — no explicit
normalization constant needed), and the Lipschitz graph map sends
`μH[m]`-null sets to `μH[m]`-null sets.  This is what makes the cube
frontiers (volume-null) negligible for the surface area. -/
lemma graph_null_of_volume_null {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {K S : Set (EM m)} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKU : K ⊆ U) (hSK : S ⊆ K) (hS : volume S = 0) :
    μHE[m] (graph f S) = 0 := by
  have hμHS : μH[(m : ℝ)] S = 0 := by
    have key : (μH[((m : ℕ) : ℝ)] : Measure (EM m))
        = addHaarScalarFactor (μH[((m : ℕ) : ℝ)] : Measure (EM m)) volume • volume :=
      Measure.isAddLeftInvariant_eq_smul _ _
    rw [key, Measure.smul_apply, hS, smul_zero]
  obtain ⟨L, hlip⟩ := exists_lipschitzOnWith_graphMap hU hf hK hKc hKU
  have himg : μH[(m : ℝ)] (graph f S) = 0 := by
    refine le_antisymm ?_ zero_le
    calc μH[(m : ℝ)] (graphMap f '' S)
        ≤ (L : ℝ≥0∞) ^ (m : ℝ) * μH[(m : ℝ)] S :=
          (hlip.mono hSK).hausdorffMeasure_image_le (by positivity)
      _ = 0 := by rw [hμHS, mul_zero]
  rw [Measure.euclideanHausdorffMeasure_def]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [himg, mul_zero]

/-! ## Grid machinery for the Riemann-sum argument -/

/-- Coordinatewise membership in a closed cube. -/
private lemma mem_closedCube_iff {c : EM m} {t : ℝ} {x : EM m} :
    x ∈ closedCube c t ↔
      ∀ l, (c l - t / 2 ≤ x l ∧ x l ≤ c l + t / 2) := by
  unfold closedCube
  rw [Set.mem_setOf_eq]
  refine forall_congr' fun l => ?_
  rw [abs_le]
  constructor
  · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩

/-- Coordinatewise membership in an open cube. -/
private lemma mem_openCube_iff {c : EM m} {t : ℝ} {x : EM m} :
    x ∈ openCube c t ↔
      ∀ l, (c l - t / 2 < x l ∧ x l < c l + t / 2) := by
  unfold openCube
  rw [Set.mem_setOf_eq]
  refine forall_congr' fun l => ?_
  rw [abs_lt]
  constructor
  · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩

/-- 1-D grid selection: any `t ∈ [0, N·h]` lies in some cell
`[i·h, (i+1)·h]` with `i < N`. -/
private lemma exists_grid_index {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 0 < N) {t : ℝ}
    (h1 : 0 ≤ t) (h2 : t ≤ N * h) :
    ∃ i : ℕ, i < N ∧ i * h ≤ t ∧ t ≤ (i + 1) * h := by
  classical
  set i0 : ℤ := ⌊t / h⌋ with hi0
  have hi0nn : 0 ≤ i0 := Int.floor_nonneg.mpr (by positivity)
  have hi0le : i0 ≤ N := by
    have ht : t / h ≤ N := by rw [div_le_iff₀ hh]; linarith
    calc i0 ≤ ⌊(N : ℝ)⌋ := Int.floor_le_floor ht
      _ = N := Int.floor_natCast N
  rcases lt_or_ge i0 N with hlt | hge
  · refine ⟨i0.toNat, by omega, ?_, ?_⟩
    · have hfl : (i0 : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Int.floor_le _)
      have hcast : ((i0.toNat : ℕ) : ℝ) = (i0 : ℝ) := by
        exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_of_nonneg hi0nn)
      rw [hcast]; exact hfl
    · have hfl := Int.lt_floor_add_one (t / h)
      have hfl2 : t < ((i0 : ℝ) + 1) * h := by rw [← div_lt_iff₀ hh]; exact hfl
      have hcast : ((i0.toNat : ℕ) : ℝ) = (i0 : ℝ) := by
        exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_of_nonneg hi0nn)
      rw [hcast]; exact hfl2.le
  · have hi0N : i0 = N := le_antisymm hi0le hge
    have htop : (N : ℝ) ≤ t / h := by
      have hfl := Int.floor_le (t / h)
      rw [hi0] at hi0N
      rw [hi0N] at hfl
      exact_mod_cast hfl
    have hteq : t = N * h := le_antisymm h2 ((le_div_iff₀ hh).mp htop)
    refine ⟨N - 1, by omega, ?_, ?_⟩
    · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have : (1 : ℕ) ≤ N := hN
        push_cast [Nat.cast_sub this]; ring
      rw [hcast, hteq]; nlinarith
    · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        have : (1 : ℕ) ≤ N := hN
        push_cast [Nat.cast_sub this]; ring
      rw [hcast, hteq]

/-- 1-D grid cells with distinct indices have disjoint open interiors. -/
private lemma grid_index_eq {h : ℝ} (hh : 0 < h) {a t : ℝ} {i i' : ℕ}
    (H1 : a + i * h < t) (H2 : t < a + (i + 1) * h)
    (H1' : a + i' * h < t) (H2' : t < a + (i' + 1) * h) : i = i' := by
  have c1 : (i : ℝ) * h < ((i' : ℝ) + 1) * h := by nlinarith
  have c2 : (i' : ℝ) * h < ((i : ℝ) + 1) * h := by nlinarith
  have d1 : (i : ℝ) < (i' : ℝ) + 1 := lt_of_mul_lt_mul_right c1 hh.le
  have d2 : (i' : ℝ) < (i : ℝ) + 1 := lt_of_mul_lt_mul_right c2 hh.le
  have e1 : i < i' + 1 := by exact_mod_cast d1
  have e2 : i' < i + 1 := by exact_mod_cast d2
  omega

/-- The map `a ↦ √(1 + a²)` is 1-Lipschitz on nonnegative reals. -/
private lemma sqrt_one_add_sq_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  wlog hab : b ≤ a generalizing a b with H
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact H hb ha (by linarith)
  set u := Real.sqrt (1 + a ^ 2) with hu
  set v := Real.sqrt (1 + b ^ 2) with hv
  have hu2 : u ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hupos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hvpos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hbv : b ≤ v := by nlinarith
  have hau : a ≤ u := by nlinarith
  have huv : v ≤ u := by rw [hu, hv]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab)
    (by linarith : (0:ℝ) ≤ u + v - (a + b))]

/-- The Jacobian oscillates no more than the derivative. -/
private lemma abs_jac_sub_le {f : EM m → ℝ} {x y : EM m} {ε : ℝ}
    (h : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ ε) : |jac f x - jac f y| ≤ ε := by
  unfold jac
  calc |Real.sqrt (1 + ‖fderiv ℝ f x‖ ^ 2) - Real.sqrt (1 + ‖fderiv ℝ f y‖ ^ 2)|
      ≤ |‖fderiv ℝ f x‖ - ‖fderiv ℝ f y‖| :=
        sqrt_one_add_sq_sub_le (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ := abs_norm_sub_norm_le _ _
    _ ≤ ε := h

/-- Splitting a set-lintegral along a finite tiling by cubes whose open
interiors are pairwise disjoint. -/
private lemma lintegral_grid_split {ι : Type*} [Fintype ι] {R : Set (EM m)}
    (c : ι → EM m) (t : ι → ℝ) (ht : ∀ p, 0 < t p)
    (hdisj : Pairwise fun p q =>
      openCube (c p) (t p) ∩ openCube (c q) (t q) = ∅)
    (hcover : (⋃ p, closedCube (c p) (t p)) = R) (g : EM m → ℝ≥0∞) :
    ∫⁻ z in R, g z = ∑ p, ∫⁻ z in closedCube (c p) (t p), g z := by
  have hfr : ∀ p, volume (closedCube (c p) (t p)
      \ interior (closedCube (c p) (t p))) = 0 :=
    fun p => volume_frontier_closedCube _ (ht p).le
  have hae : ∀ p, (closedCube (c p) (t p) : Set (EM m))
      =ᵐ[volume] interior (closedCube (c p) (t p)) := by
    intro p
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hfr p, by
      rw [Set.sdiff_eq_empty.mpr interior_subset]
      exact measure_empty⟩
  have hdisj' : Pairwise (Function.onFun Disjoint
      fun p => interior (closedCube (c p) (t p))) := by
    intro p q hpq
    apply Set.disjoint_iff_inter_eq_empty.mpr
    apply Set.eq_empty_of_subset_empty
    rw [← hdisj hpq]
    exact Set.inter_subset_inter (interior_closedCube_subset _ (ht p))
      (interior_closedCube_subset _ (ht q))
  have hRae : (R : Set (EM m)) =ᵐ[volume] ⋃ p, interior (closedCube (c p) (t p)) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (measure_iUnion_null hfr)
      intro x hx
      obtain ⟨hxR, hxint⟩ := hx
      rw [← hcover] at hxR
      obtain ⟨-, ⟨p, rfl⟩, hxp⟩ := hxR
      simp only [Set.mem_iUnion, not_exists] at hxint
      exact Set.mem_iUnion.mpr ⟨p, hxp, hxint p⟩
    · rw [Set.sdiff_eq_empty.mpr ?_]
      · exact measure_empty
      · rw [← hcover]
        exact Set.iUnion_mono fun p => interior_subset
  rw [setLIntegral_congr hRae,
    lintegral_iUnion (fun p => isOpen_interior.measurableSet) hdisj', tsum_fintype]
  exact Finset.sum_congr rfl fun p _ => (setLIntegral_congr (hae p)).symm

private lemma le_of_forall_pos_le_add' {a b : ℝ} (h : ∀ η, 0 < η → a ≤ b + η) :
    a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have := h ((a - b) / 2) (by linarith)
  linarith

/-- The center of a closed cube belongs to it. -/
private lemma center_mem_closedCube (c : EM m) {h : ℝ} (hh : 0 ≤ h) :
    c ∈ closedCube c h := by
  intro l
  rw [sub_self, abs_zero]
  exact div_nonneg hh (by norm_num)

/-- The `Nᵐ` grid of closed subcubes of `closedCube z₀ s` (side `s/N`):
the cells sit inside the cube, tile it, and have pairwise disjoint
interiors.  Cells are indexed by lattice points `Fin m → Fin N`. -/
private lemma exists_grid (z₀ : EM m) {s : ℝ} (hs : 0 < s) {N : ℕ}
    (hNpos : 0 < N) :
    ∃ ctr : (Fin m → Fin N) → EM m,
      (∀ p, closedCube (ctr p) (s / N) ⊆ closedCube z₀ s) ∧
      (⋃ p : Fin m → Fin N, closedCube (ctr p) (s / N)) = closedCube z₀ s ∧
      Pairwise fun p q : Fin m → Fin N =>
        openCube (ctr p) (s / N) ∩ openCube (ctr q) (s / N) = ∅ := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  set h := s / N with hh
  have hhpos : 0 < h := by rw [hh]; positivity
  have hNh : (N : ℝ) * h = s := by rw [hh]; field_simp
  set a : Fin m → ℝ := fun l => z₀ l - s / 2 with ha
  set ctr : (Fin m → Fin N) → EM m := fun p =>
    (WithLp.toLp 2 (fun l => a l + ((p l : ℝ) + 1 / 2) * h) : EM m) with hctr
  have hctrl : ∀ (p : Fin m → Fin N) (l : Fin m),
      (ctr p) l = a l + ((p l : ℝ) + 1 / 2) * h := fun p l => rfl
  have hmemQ : ∀ (p : Fin m → Fin N) (x : EM m), x ∈ closedCube (ctr p) h ↔
      ∀ l, (a l + (p l : ℝ) * h ≤ x l ∧ x l ≤ a l + ((p l : ℝ) + 1) * h) := by
    intro p x
    rw [mem_closedCube_iff]
    refine forall_congr' fun l => ?_
    rw [hctrl]
    constructor
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  have hmemQopen : ∀ (p : Fin m → Fin N) (x : EM m), x ∈ openCube (ctr p) h ↔
      ∀ l, (a l + (p l : ℝ) * h < x l ∧ x l < a l + ((p l : ℝ) + 1) * h) := by
    intro p x
    rw [mem_openCube_iff]
    refine forall_congr' fun l => ?_
    rw [hctrl]
    constructor
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  have hmemR : ∀ x : EM m, x ∈ closedCube z₀ s ↔
      ∀ l, (a l ≤ x l ∧ x l ≤ a l + s) := by
    intro x
    rw [mem_closedCube_iff]
    refine forall_congr' fun l => ?_
    rw [ha]
    constructor
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  have hQR : ∀ p : Fin m → Fin N, closedCube (ctr p) h ⊆ closedCube z₀ s := by
    intro p x hx
    rw [hmemQ] at hx
    rw [hmemR]
    intro l
    have hp1 : (p l : ℝ) + 1 ≤ N := by exact_mod_cast (p l).is_lt
    have hm1 : (0 : ℝ) ≤ (p l : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hhpos.le
    have hm3 : ((p l : ℝ) + 1) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right hp1 hhpos.le
    exact ⟨by linarith [(hx l).1], by linarith [(hx l).2, hNh.le, hNh.ge]⟩
  have hcover : (⋃ p : Fin m → Fin N, closedCube (ctr p) h) = closedCube z₀ s := by
    apply Set.Subset.antisymm (Set.iUnion_subset hQR)
    intro x hx
    rw [hmemR] at hx
    choose i hiN hi1 hi2 using fun l => exists_grid_index hhpos hNpos
      (by linarith [(hx l).1] : (0:ℝ) ≤ x l - a l)
      (by rw [hNh]; linarith [(hx l).2] : x l - a l ≤ (N : ℝ) * h)
    refine Set.mem_iUnion.mpr ⟨fun l => ⟨i l, hiN l⟩, ?_⟩
    rw [hmemQ]
    intro l
    constructor
    · show a l + ((⟨i l, hiN l⟩ : Fin N) : ℝ) * h ≤ x l
      linarith [hi1 l]
    · show x l ≤ a l + (((⟨i l, hiN l⟩ : Fin N) : ℝ) + 1) * h
      linarith [hi2 l]
  have hodisj : Pairwise fun p q : Fin m → Fin N =>
      openCube (ctr p) h ∩ openCube (ctr q) h = ∅ := by
    intro p q hpq
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxp, hxq⟩
    rw [hmemQopen] at hxp hxq
    apply hpq
    funext l
    apply Fin.ext
    exact grid_index_eq hhpos (a := a l) (t := x l)
      (hxp l).1 (hxp l).2 (hxq l).1 (hxq l).2
  exact ⟨ctr, hQR, hcover, hodisj⟩

/-- Graphs over two subcubes of `U` with disjoint interiors overlap in a
`μHE[m]`-null set: the overlap lies over the (volume-null) cell
frontiers, and volume-null bases carry area-null graphs. -/
private lemma graph_inter_null {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {c₁ c₂ : EM m} {h : ℝ} (hh : 0 < h)
    (h₁ : closedCube c₁ h ⊆ U) (h₂ : closedCube c₂ h ⊆ U)
    (hdisj : openCube c₁ h ∩ openCube c₂ h = ∅) :
    μHE[m] (graph f (closedCube c₁ h) ∩ graph f (closedCube c₂ h)) = 0 := by
  have hinter : graph f (closedCube c₁ h) ∩ graph f (closedCube c₂ h)
      = graph f (closedCube c₁ h ∩ closedCube c₂ h) := by
    rw [graph, graph, graph, ← Set.image_inter graphMap_injective]
  rw [hinter]
  refine le_antisymm ?_ zero_le
  have hsubfr : closedCube c₁ h ∩ closedCube c₂ h
      ⊆ (closedCube c₁ h \ interior (closedCube c₁ h))
        ∪ (closedCube c₂ h \ interior (closedCube c₂ h)) := by
    rintro x ⟨hxp, hxq⟩
    by_cases hx : x ∈ interior (closedCube c₁ h)
    · refine Or.inr ⟨hxq, fun hx' => ?_⟩
      have hi1 := interior_closedCube_subset _ hh hx
      have hi2 := interior_closedCube_subset _ hh hx'
      rw [Set.eq_empty_iff_forall_notMem] at hdisj
      exact hdisj x ⟨hi1, hi2⟩
    · exact Or.inl ⟨hxp, hx⟩
  calc μHE[m] (graph f (closedCube c₁ h ∩ closedCube c₂ h))
      ≤ μHE[m] (graph f (closedCube c₁ h \ interior (closedCube c₁ h))
        ∪ graph f (closedCube c₂ h \ interior (closedCube c₂ h))) := by
        refine measure_mono ?_
        rw [graph, graph, graph, ← Set.image_union]
        exact Set.image_mono hsubfr
    _ ≤ μHE[m] (graph f (closedCube c₁ h \ interior (closedCube c₁ h)))
        + μHE[m] (graph f (closedCube c₂ h \ interior (closedCube c₂ h))) :=
        measure_union_le _ _
    _ = 0 := by
        rw [graph_null_of_volume_null hU hf (isCompact_closedCube _ hh.le)
            (convex_closedCube _ _) h₁ Set.sdiff_subset
            (volume_frontier_closedCube _ hh.le),
          graph_null_of_volume_null hU hf (isCompact_closedCube _ hh.le)
            (convex_closedCube _ _) h₂ Set.sdiff_subset
            (volume_frontier_closedCube _ hh.le), add_zero]

/-- **The `ε ↓ 0` squeeze.** Two-sided `(1 ± ε)ᵐ` estimates with an
`ε·V` slack, for all `ε ∈ (0,1)`, force `μ = I`.

*This is where the dimension-generic argument genuinely differs from the
planar one.*  With a fixed exponent one can clear `(1±ε)²` by
`nlinarith`; with a symbolic exponent `m` that is impossible, so instead
we take the limit `ε → 0⁺`: the maps `ε ↦ (1+ε)ᵐ(I+εV)` and
`ε ↦ (1−ε)ᵐ I` are continuous with value `I` at `0`, and
`le_of_tendsto_of_tendsto` passes the two-sided bound to `μ = I`. -/
private lemma eq_of_grid_estimates {μ I V : ℝ≥0∞} (hIfin : I ≠ ⊤)
    (hVfin : V ≠ ⊤)
    (key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      μ ≤ ENNReal.ofReal ((1 + ε) ^ m) * (I + ENNReal.ofReal ε * V) ∧
      ENNReal.ofReal ((1 - ε) ^ m) * I ≤ μ + ENNReal.ofReal ε * V) :
    μ = I := by
  have hμfin : μ ≠ ⊤ := by
    have h2 := (key (1 / 2) (by norm_num) (by norm_num)).1
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hIfin,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin⟩)) h2
  set a := μ.toReal with ha
  set b := I.toReal with hb
  set v := V.toReal with hv
  -- Real forms of the two ℝ≥0∞ estimates.
  have hup : ∀ ε : ℝ, 0 < ε → ε < 1 → a ≤ (1 + ε) ^ m * (b + ε * v) := by
    intro ε hε0 hε1
    have hk := (key ε hε0 hε1).1
    have hfin2 : ENNReal.ofReal ((1 + ε) ^ m) * (I + ENNReal.ofReal ε * V) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hIfin,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin⟩)
    have := ENNReal.toReal_mono hfin2 hk
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hIfin
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hε0.le] at this
    exact this
  have hlow : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) ^ m * b ≤ a + ε * v := by
    intro ε hε0 hε1
    have hk := (key ε hε0 hε1).2
    have hfin2 : μ + ENNReal.ofReal ε * V ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hμfin,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin⟩
    have := ENNReal.toReal_mono hfin2 hk
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) m),
      ENNReal.toReal_add hμfin
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hε0.le] at this
    exact this
  -- Eventually along `𝓝[>] 0`, `ε` lies in `(0,1)`.
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0:ℝ) ∈ Iio 1 by norm_num))]
      with ε h1 h2 using ⟨h1, h2⟩
  -- `a ≤ b`: the upper bound's RHS tends to `b`.
  have hab : a ≤ b := by
    have hg : Tendsto (fun ε : ℝ => (1 + ε) ^ m * (b + ε * v)) (𝓝[>] (0:ℝ)) (𝓝 b) := by
      have hcont : ContinuousAt (fun ε : ℝ => (1 + ε) ^ m * (b + ε * v)) 0 := by fun_prop
      have hlim := hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
      simpa using hlim
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hg ?_
    filter_upwards [hev] with ε hε using hup ε hε.1 hε.2
  -- `b ≤ a`: the lower bound's LHS tends to `b`, its RHS to `a`.
  have hba : b ≤ a := by
    have hh1 : Tendsto (fun ε : ℝ => (1 - ε) ^ m * b) (𝓝[>] (0:ℝ)) (𝓝 b) := by
      have hcont : ContinuousAt (fun ε : ℝ => (1 - ε) ^ m * b) 0 := by fun_prop
      have hlim := hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
      simpa using hlim
    have hk1 : Tendsto (fun ε : ℝ => a + ε * v) (𝓝[>] (0:ℝ)) (𝓝 a) := by
      have hcont : ContinuousAt (fun ε : ℝ => a + ε * v) 0 := by fun_prop
      have hlim := hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
      simpa using hlim
    refine le_of_tendsto_of_tendsto hh1 hk1 ?_
    filter_upwards [hev] with ε hε using hlow ε hε.1 hε.2
  have hfinal : a = b := le_antisymm hab hba
  have h1 : μ ≤ I := (ENNReal.toReal_le_toReal hμfin hIfin).mp (le_of_eq hfinal)
  have h2 : I ≤ μ := (ENNReal.toReal_le_toReal hIfin hμfin).mp (le_of_eq hfinal.symm)
  exact le_antisymm h1 h2

/-- The two-sided grid estimate at oscillation scale `ε` (the heart of
the cube area formula): grid at a scale realizing gradient oscillation
`ε` and apply `local_area_estimate` per cell, squeezing the graph area
between `(1 ± ε)ᵐ` multiples of the Riemann sums, which in turn sit
within `ε·V` of the integral. -/
private lemma cube_grid_estimate {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (z₀ : EM m) {s : ℝ} (hs : 0 < s)
    (hsub : closedCube z₀ s ⊆ U) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μHE[m] (graph f (closedCube z₀ s))
      ≤ ENNReal.ofReal ((1 + ε) ^ m)
        * ((∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z))
          + ENNReal.ofReal ε * volume (closedCube z₀ s)) ∧
    ENNReal.ofReal ((1 - ε) ^ m)
        * ∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z)
      ≤ μHE[m] (graph f (closedCube z₀ s))
        + ENNReal.ofReal ε * volume (closedCube z₀ s) := by
  set R := closedCube z₀ s with hRdef
  set I := ∫⁻ z in R, ENNReal.ofReal (jac f z) with hI
  set μ := μHE[m] (graph f R) with hμ
  set V := volume R with hV
  have hRcomp : IsCompact R := isCompact_closedCube z₀ hs.le
  -- Scale from uniform continuity of the derivative on `R`.
  have hcontD : ContinuousOn (fderiv ℝ f) R :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  have hucD := hRcomp.uniformContinuousOn_of_continuous hcontD
  rw [Metric.uniformContinuousOn_iff] at hucD
  obtain ⟨δ, hδ, hδspec⟩ := hucD ε hε0
  -- Grid size: choose `N` so each cell has diameter `< δ`.
  obtain ⟨N, hN⟩ := exists_nat_gt (s * Real.sqrt m / δ)
  have hNpos : 0 < N := by
    have hnn : (0 : ℝ) ≤ s * Real.sqrt m / δ := by positivity
    have : (0 : ℝ) < N := lt_of_le_of_lt hnn hN
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  -- The grid.
  obtain ⟨ctr, hQR, hcover, hodisj⟩ := exists_grid z₀ hs hNpos
  rw [← hRdef] at hcover
  set h := s / N with hh
  have hhpos : 0 < h := by rw [hh]; positivity
  have hctrQ : ∀ p : Fin m → Fin N, ctr p ∈ closedCube (ctr p) h :=
    fun p => center_mem_closedCube _ hhpos.le
  -- Gradient oscillation on each cell.
  have hgrad : ∀ p : Fin m → Fin N, ∀ x ∈ closedCube (ctr p) h,
      ‖fderiv ℝ f x - fderiv ℝ f (ctr p)‖ ≤ ε := by
    intro p x hx
    have hd : dist x (ctr p) ≤ h * Real.sqrt m / 2 :=
      Metric.mem_closedBall.mp (closedCube_subset_closedBall (ctr p) hhpos.le hx)
    have hNδ : s * Real.sqrt m < N * δ := by
      rw [div_lt_iff₀ hδ] at hN; exact hN
    have hdlt : dist x (ctr p) < δ := by
      apply lt_of_le_of_lt hd
      rw [hh, div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hNR hδ]
    have := hδspec x (hQR p hx) (ctr p) (hQR p (hctrQ p)) hdlt
    rw [dist_eq_norm] at this
    exact this.le
  -- Per-cell area estimates and Jacobian oscillation.
  have hcell := fun p : Fin m → Fin N =>
    local_area_estimate hU hf (convex_closedCube _ _) ((hQR p).trans hsub)
      (hctrQ p) ⟨hε0, hε1⟩ (hgrad p) (closedCube (ctr p) h) subset_rfl
  have hJosc : ∀ p : Fin m → Fin N, ∀ x ∈ closedCube (ctr p) h,
      |jac f x - jac f (ctr p)| ≤ ε :=
    fun p x hx => abs_jac_sub_le (hgrad p x hx)
  -- Integral splitting along the grid.
  have hsplit : ∀ g : EM m → ℝ≥0∞,
      ∫⁻ z in R, g z = ∑ p : Fin m → Fin N, ∫⁻ z in closedCube (ctr p) h, g z :=
    fun g => lintegral_grid_split ctr (fun _ => h) (fun _ => hhpos) hodisj hcover g
  have hVsum : V = ∑ p : Fin m → Fin N, volume (closedCube (ctr p) h) := by
    have h1 := hsplit fun _ => 1
    rw [hV]
    simpa [setLIntegral_one] using h1
  have hIsum : I = ∑ p : Fin m → Fin N,
      ∫⁻ z in closedCube (ctr p) h, ENNReal.ofReal (jac f z) := by
    rw [hI]; exact hsplit _
  -- The Riemann sum.
  set S := ∑ p : Fin m → Fin N,
    ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h) with hS
  -- S is squeezed between I ± εV.
  have hSle : S ≤ I + ENNReal.ofReal ε * V := by
    have hstep : ∀ p : Fin m → Fin N,
        ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h)
          ≤ ∫⁻ z in closedCube (ctr p) h,
              (ENNReal.ofReal (jac f z) + ENNReal.ofReal ε) := by
      intro p
      rw [← setLIntegral_const]
      refine setLIntegral_mono'
        (isCompact_closedCube _ hhpos.le).isClosed.measurableSet fun x hx => ?_
      rw [← ENNReal.ofReal_add (jac_pos x).le hε0.le]
      apply ENNReal.ofReal_le_ofReal
      have := (abs_le.mp (hJosc p x hx)).1
      linarith
    calc S ≤ ∑ p : Fin m → Fin N, ∫⁻ z in closedCube (ctr p) h,
          (ENNReal.ofReal (jac f z) + ENNReal.ofReal ε) :=
        Finset.sum_le_sum fun p _ => hstep p
      _ = ∫⁻ z in R, (ENNReal.ofReal (jac f z) + ENNReal.ofReal ε) :=
        (hsplit _).symm
      _ = I + ENNReal.ofReal ε * V := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, hI, hV]
  have hIleS : I ≤ S + ENNReal.ofReal ε * V := by
    have hstep : ∀ p : Fin m → Fin N,
        ∫⁻ z in closedCube (ctr p) h, ENNReal.ofReal (jac f z)
          ≤ ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h)
            + ENNReal.ofReal ε * volume (closedCube (ctr p) h) := by
      intro p
      calc ∫⁻ z in closedCube (ctr p) h, ENNReal.ofReal (jac f z)
          ≤ ∫⁻ _z in closedCube (ctr p) h,
              (ENNReal.ofReal (jac f (ctr p)) + ENNReal.ofReal ε) := by
            refine setLIntegral_mono'
              (isCompact_closedCube _ hhpos.le).isClosed.measurableSet fun x hx => ?_
            rw [← ENNReal.ofReal_add (jac_pos (ctr p)).le hε0.le]
            apply ENNReal.ofReal_le_ofReal
            have := (abs_le.mp (hJosc p x hx)).2
            linarith
        _ = ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h)
            + ENNReal.ofReal ε * volume (closedCube (ctr p) h) := by
            rw [setLIntegral_const, add_mul]
    calc I = ∑ p : Fin m → Fin N,
          ∫⁻ z in closedCube (ctr p) h, ENNReal.ofReal (jac f z) := hIsum
      _ ≤ ∑ p : Fin m → Fin N,
          (ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h)
            + ENNReal.ofReal ε * volume (closedCube (ctr p) h)) :=
        Finset.sum_le_sum fun p _ => hstep p
      _ = S + ENNReal.ofReal ε * ∑ p : Fin m → Fin N,
          volume (closedCube (ctr p) h) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, hS]
      _ = S + ENNReal.ofReal ε * V := by rw [← hVsum]
  -- The graph over `R` decomposes along the cells.
  have hgU : graph f R = ⋃ p : Fin m → Fin N, graph f (closedCube (ctr p) h) := by
    rw [graph, ← hcover, Set.image_iUnion]
    rfl
  constructor
  · -- Upper bound: countable subadditivity.
    calc μ = μHE[m] (⋃ p : Fin m → Fin N, graph f (closedCube (ctr p) h)) := by
          rw [hμ, hgU]
      _ ≤ ∑ p : Fin m → Fin N, μHE[m] (graph f (closedCube (ctr p) h)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ p : Fin m → Fin N, ENNReal.ofReal ((1 + ε) ^ m * jac f (ctr p))
            * volume (closedCube (ctr p) h) :=
          Finset.sum_le_sum fun p _ => (hcell p).2
      _ = ENNReal.ofReal ((1 + ε) ^ m) * S := by
          rw [hS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal ((1 + ε) ^ m) * (I + ENNReal.ofReal ε * V) :=
          mul_le_mul_right hSle _
  · -- Lower bound: a.e.-additivity of the (almost disjoint) graph pieces.
    have hAE : ((Finset.univ : Finset (Fin m → Fin N)) : Set (Fin m → Fin N)).Pairwise
        (Function.onFun (AEDisjoint μHE[m])
          fun p => graph f (closedCube (ctr p) h)) := by
      intro p _ q _ hpq
      exact graph_inter_null hU hf hhpos ((hQR p).trans hsub)
        ((hQR q).trans hsub) (hodisj hpq)
    have hmeasF : ∀ p ∈ (Finset.univ : Finset (Fin m → Fin N)),
        NullMeasurableSet (graph f (closedCube (ctr p) h)) μHE[m] := by
      intro p _
      exact (((isCompact_closedCube (ctr p) hhpos.le).image_of_continuousOn
        ((continuousOn_graphMap hf.continuousOn).mono
          ((hQR p).trans hsub))).measurableSet).nullMeasurableSet
    have hμsum : ∑ p : Fin m → Fin N,
        ENNReal.ofReal ((1 - ε) ^ m * jac f (ctr p))
          * volume (closedCube (ctr p) h) ≤ μ := by
      calc ∑ p : Fin m → Fin N, ENNReal.ofReal ((1 - ε) ^ m * jac f (ctr p))
            * volume (closedCube (ctr p) h)
          ≤ ∑ p : Fin m → Fin N, μHE[m] (graph f (closedCube (ctr p) h)) :=
            Finset.sum_le_sum fun p _ => (hcell p).1
        _ = μHE[m] (⋃ p ∈ (Finset.univ : Finset (Fin m → Fin N)),
              graph f (closedCube (ctr p) h)) :=
            (measure_biUnion_finset₀ hAE hmeasF).symm
        _ = μ := by
            rw [hμ, hgU]
            congr 1
            simp
    calc ENNReal.ofReal ((1 - ε) ^ m) * I
        ≤ ENNReal.ofReal ((1 - ε) ^ m) * (S + ENNReal.ofReal ε * V) :=
          mul_le_mul_right hIleS _
      _ = ENNReal.ofReal ((1 - ε) ^ m) * S
          + ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal ε * V) := mul_add _ _ _
      _ ≤ μ + ENNReal.ofReal ε * V := by
          refine add_le_add ?_ ?_
          · calc ENNReal.ofReal ((1 - ε) ^ m) * S
                = ∑ p : Fin m → Fin N,
                  ENNReal.ofReal ((1 - ε) ^ m * jac f (ctr p))
                    * volume (closedCube (ctr p) h) := by
                  rw [hS, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) m), mul_assoc]
              _ ≤ μ := hμsum
          · have hb1 : ENNReal.ofReal ((1 - ε) ^ m) ≤ 1 :=
              ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by linarith) (by linarith))
            calc ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal ε * V)
                ≤ 1 * (ENNReal.ofReal ε * V) := by gcongr
              _ = ENNReal.ofReal ε * V := one_mul _

/-- **Area formula over a closed cube.** Grid the cube at a scale
realizing gradient oscillation `ε`, apply `local_area_estimate` per
cell, compare Riemann sums with the integral, and let the grid refine
and `ε ↓ 0`. -/
theorem cube_area {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (z₀ : EM m) {s : ℝ} (hs : 0 < s)
    (hsub : closedCube z₀ s ⊆ U) :
    μHE[m] (graph f (closedCube z₀ s))
      = ∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z) := by
  have hVfin : volume (closedCube z₀ s) ≠ ⊤ := by
    rw [volume_closedCube z₀ hs.le]
    exact ENNReal.ofReal_ne_top
  have hRcomp : IsCompact (closedCube z₀ s) := isCompact_closedCube z₀ hs.le
  -- `J` is bounded on the compact cube, so the integral is finite.
  obtain ⟨C, hC⟩ := hRcomp.exists_bound_of_continuousOn
    ((continuousOn_jac hU hf).mono hsub)
  have hIfin : (∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z)) ≠ ⊤ := by
    have hle : (∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z))
        ≤ ENNReal.ofReal C * volume (closedCube z₀ s) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hRcomp.isClosed.measurableSet fun x hx => ?_
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hle
  exact eq_of_grid_estimates hIfin hVfin fun ε hε0 hε1 =>
    cube_grid_estimate hU hf z₀ hs hsub hε0 hε1

/- ======================= from Build/Main.lean ======================= -/

/-
# The main theorem: the area formula for a C¹ graph in `ℝᵐ⁺¹`

    μHE[m] (Γ_f) = ∫_U √(1 + ‖∇f‖²)

with `μHE[m]` Mathlib's Euclidean-normalized `m`-dimensional Hausdorff
measure — the honest `m`-dimensional area of the hypersurface `Γ_f` in
`ℝᵐ⁺¹`.

Both sides live in `[0,∞]` and are finite or infinite together — `ℝ≥0∞`
arithmetic handles this automatically, a genuine advantage over a
pen-and-paper case analysis.

The proof assembles the single-cube result `cube_area` over the dyadic
decomposition of the open base `U`.  The measurability/overlap
bookkeeping is entirely handled by `graph_null_of_volume_null`: the
cubes meet only along their (volume-null) frontiers, whose graphs carry
no area.
-/




variable {m : ℕ}

/-- **The area formula** (main theorem), for `m ≥ 1`.

Proof plan: decompose `U` into non-overlapping dyadic cubes `Qₙ`
(`dyadic_decomposition`), so `Γ_f = ⋃ₙ Φ(Qₙ)`.

* UPPER: countable subadditivity `measure_iUnion_le` + `cube_area` on
  each `Qₙ`, then `Σₙ ∫_{Qₙ} J = ∫_U J` — interiors are pairwise
  disjoint, the frontiers and the leftover are volume-null, and the
  `lintegral` ignores null sets.
* LOWER: for each finite subfamily `F`,
  `μHE[m](Γ_f) ≥ μHE[m](⋃_{n∈F} Φ(Qₙ)) = Σ_{n∈F} μHE[m](Φ(Qₙ))`
  — the pieces are compact hence measurable, pairwise overlaps are
  graphs over shared (volume-null) frontiers and hence null; then
  `cube_area` per piece and `ENNReal.tsum_eq_iSup_sum`. -/
theorem area_formula (hm : 0 < m) {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    μHE[m] (graph f U) = ∫⁻ z in U, ENNReal.ofReal (jac f z) := by
  rcases Set.eq_empty_or_nonempty U with rfl | hne
  · simp [graph]
  obtain ⟨z, s, hprop, hdisj, hunion⟩ := dyadic_decomposition hm hU hne one_pos
  set Q : ℕ → Set (EM m) := fun n => closedCube (z n) (s n) with hQdef
  have hQU : ∀ n, Q n ⊆ U := fun n => (hprop n).2.2
  have hQs : ∀ n, 0 < s n := fun n => (hprop n).1
  have hcompact : ∀ n, IsCompact (Q n) := fun n => isCompact_closedCube _ (hQs n).le
  have hconvex : ∀ n, Convex ℝ (Q n) := fun n => convex_closedCube _ _
  have hsq : ∀ n, μHE[m] (graph f (Q n)) = ∫⁻ w in Q n, ENNReal.ofReal (jac f w) :=
    fun n => cube_area hU hf (z n) (hQs n) (hQU n)
  -- The graph decomposes along the cubes.
  have hgraph : graph f U = ⋃ n, graph f (Q n) := by
    rw [graph, ← hunion, Set.image_iUnion]
    rfl
  -- Frontiers are volume-null, so cubes agree a.e. with their
  -- (pairwise disjoint) interiors.
  have hfr_null : ∀ n, volume (Q n \ interior (Q n)) = 0 := fun n =>
    volume_frontier_closedCube _ (hQs n).le
  have hae : ∀ n, (Q n : Set (EM m)) =ᵐ[volume] interior (Q n) := by
    intro n
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hfr_null n, by
      rw [Set.sdiff_eq_empty.mpr interior_subset]
      exact measure_empty⟩
  have hdisj' : Pairwise (Function.onFun Disjoint fun n => interior (Q n)) :=
    fun a b hab => Set.disjoint_iff_inter_eq_empty.mpr (hdisj hab)
  -- The integral over `U` is the sum of the integrals over the cubes.
  have hUae : (U : Set (EM m)) =ᵐ[volume] ⋃ n, interior (Q n) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (measure_iUnion_null hfr_null)
      intro x hx
      obtain ⟨hxU, hxint⟩ := hx
      rw [← hunion] at hxU
      obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hxU
      simp only [Set.mem_iUnion, not_exists] at hxint
      exact Set.mem_iUnion.mpr ⟨n, hxn, hxint n⟩
    · rw [Set.sdiff_eq_empty.mpr ?_]
      · exact measure_empty
      · exact Set.iUnion_subset fun n => interior_subset.trans (hQU n)
  have htotal : ∫⁻ w in U, ENNReal.ofReal (jac f w)
      = ∑' n, ∫⁻ w in Q n, ENNReal.ofReal (jac f w) := by
    rw [setLIntegral_congr hUae,
      lintegral_iUnion (fun n => isOpen_interior.measurableSet) hdisj']
    exact tsum_congr fun n => (setLIntegral_congr (hae n)).symm
  -- UPPER BOUND: countable subadditivity.
  have hupper : μHE[m] (graph f U) ≤ ∫⁻ w in U, ENNReal.ofReal (jac f w) := by
    rw [hgraph, htotal]
    calc μHE[m] (⋃ n, graph f (Q n)) ≤ ∑' n, μHE[m] (graph f (Q n)) :=
        measure_iUnion_le _
      _ = ∑' n, ∫⁻ w in Q n, ENNReal.ofReal (jac f w) := tsum_congr hsq
  -- LOWER BOUND: finite pieces are almost disjoint (overlaps are graphs
  -- over the null frontiers), so additivity applies.
  have hlower : ∫⁻ w in U, ENNReal.ofReal (jac f w) ≤ μHE[m] (graph f U) := by
    rw [htotal, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have hAE : (F : Set ℕ).Pairwise (Function.onFun (AEDisjoint μHE[m])
        fun n => graph f (Q n)) := by
      intro a _ b _ hab
      show μHE[m] (graph f (Q a) ∩ graph f (Q b)) = 0
      have hinter : graph f (Q a) ∩ graph f (Q b) = graph f (Q a ∩ Q b) := by
        rw [graph, graph, graph, ← Set.image_inter graphMap_injective]
      rw [hinter]
      refine le_antisymm ?_ zero_le
      have hsub : Q a ∩ Q b ⊆ (Q a \ interior (Q a)) ∪ (Q b \ interior (Q b)) := by
        rintro x ⟨hxa, hxb⟩
        by_cases hx : x ∈ interior (Q a)
        · refine Or.inr ⟨hxb, fun hx' => ?_⟩
          have hmem : x ∈ interior (Q a) ∩ interior (Q b) := ⟨hx, hx'⟩
          rw [hdisj hab] at hmem
          exact hmem
        · exact Or.inl ⟨hxa, hx⟩
      calc μHE[m] (graph f (Q a ∩ Q b))
          ≤ μHE[m] (graph f (Q a \ interior (Q a)) ∪ graph f (Q b \ interior (Q b))) := by
            refine measure_mono ?_
            rw [graph, graph, graph, ← Set.image_union]
            exact Set.image_mono hsub
        _ ≤ μHE[m] (graph f (Q a \ interior (Q a)))
              + μHE[m] (graph f (Q b \ interior (Q b))) := measure_union_le _ _
        _ = 0 := by
            rw [graph_null_of_volume_null hU hf (hcompact a) (hconvex a) (hQU a)
                Set.sdiff_subset (hfr_null a),
              graph_null_of_volume_null hU hf (hcompact b) (hconvex b) (hQU b)
                Set.sdiff_subset (hfr_null b), add_zero]
    have hmeasF : ∀ n ∈ F, NullMeasurableSet (graph f (Q n)) μHE[m] := by
      intro n _
      exact (((hcompact n).image_of_continuousOn
        ((continuousOn_graphMap hf.continuousOn).mono (hQU n))).measurableSet).nullMeasurableSet
    calc ∑ n ∈ F, ∫⁻ w in Q n, ENNReal.ofReal (jac f w)
        = ∑ n ∈ F, μHE[m] (graph f (Q n)) :=
          Finset.sum_congr rfl fun n _ => (hsq n).symm
      _ = μHE[m] (⋃ n ∈ F, graph f (Q n)) :=
          (measure_biUnion_finset₀ hAE hmeasF).symm
      _ ≤ μHE[m] (graph f U) := by
          refine measure_mono (Set.iUnion₂_subset fun n _ => ?_)
          exact Set.image_mono (hQU n)
  exact le_antisymm hupper hlower

/- ======================= from Build/Applications.lean ======================= -/

/-
# Applying the area formula — the user-facing API

This file is the part you actually reach for when you want to *compute*
the `m`-dimensional measure of a concrete `(n−1 = m)`-dimensional
surface sitting in `ℝⁿ` (`n = m + 1`).

Contents:
* `area_formula_of_isometry` — the area formula transported along any
  isometry, so it applies to a graph patch that has been rotated,
  translated, or re-embedded into another Euclidean/metric space.  This
  is the workhorse for a surface presented as an isometric image of a
  graph.
* `measure_split_two` — glue two graph patches across a null seam
  (e.g. two coordinate charts of a closed hypersurface meeting along a
  lower-dimensional set).
* Ready-to-use computations: `jac_const` / `area_flat_graph` (a flat
  graph has area equal to the base volume), and `area_affine_graph`
  (a tilted hyperplane patch has area `√(1+‖p‖²)·vol`).

See the `HOW TO USE` note at the bottom for the standard recipe.
-/




variable {m : ℕ}

/-! ## Transport and gluing -/

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **The area formula for an isometric copy of a graph.**  If `ι` is an
isometry (e.g. the inclusion of a rotated/translated hyperplane patch,
or the identification `EN m ≃ᵢ EuclideanSpace ℝ (Fin (m+1))`), the
surface `ι '' Γ_f` has the same area integral.  This is what one uses on
a concrete surface presented as an isometric image of a graph. -/
theorem area_formula_of_isometry (hm : 0 < m) {U : Set (EM m)} {f : EM m → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {ι : EN m → X} (hι : Isometry ι) :
    μHE[m] (ι '' graph f U) = ∫⁻ z in U, ENNReal.ofReal (jac f z) := by
  rw [hι.euclideanHausdorffMeasure_image, area_formula hm hU hf]

omit [EMetricSpace X] [BorelSpace X] in
/-- **Gluing two patches across a null seam.**  `μ(A ∪ B ∪ N) = μ A + μ B`
when `A`, `B` are disjoint, `B` is measurable, and `N` is null.  For a
closed hypersurface: two coordinate charts `A`, `B` and their
(lower-dimensional, hence null) overlap `N`. -/
theorem measure_split_two {μ : Measure X} {A B N : Set X}
    (hAB : Disjoint A B) (hB : MeasurableSet B) (hN : μ N = 0) :
    μ (A ∪ B ∪ N) = μ A + μ B := by
  have h1 : μ (A ∪ B ∪ N) = μ (A ∪ B) := by
    apply le_antisymm
    · calc μ (A ∪ B ∪ N) ≤ μ (A ∪ B) + μ N := measure_union_le _ _
        _ = μ (A ∪ B) := by rw [hN, add_zero]
    · exact measure_mono Set.subset_union_left
  rw [h1, measure_union hAB hB]

/-! ## Ready-to-use computations -/

/-- The Jacobian of a constant function is `1` (a flat graph is
isometric to its shadow). -/
@[simp] theorem jac_const (c : ℝ) (z : EM m) : jac (fun _ => c) z = 1 := by
  have h0 : fderiv ℝ (fun _ : EM m => c) z = 0 := fderiv_const_apply c
  rw [jac, h0]
  simp

/-- **A flat graph has area equal to its base volume.**  Sanity check
and the simplest application: for `f ≡ c`, `√(1+‖∇f‖²) = 1`, so the
integral is just `volume U`. -/
theorem area_flat_graph (hm : 0 < m) {U : Set (EM m)} (hU : IsOpen U) (c : ℝ) :
    μHE[m] (graph (fun _ => c) U) = volume U := by
  rw [area_formula hm hU (contDiffOn_const)]
  simp

/-- **The area of a tilted-hyperplane patch.**  For the affine graph
`Φ_aff(z) = (z, ⟪p, z⟫ + c)` over a base `A`, the area is exactly
`√(1+‖p‖²)·vol(A)`.  (This holds for *every* set `A` — no openness or
measurability needed — because it is `affine_area` directly, not the
general C¹ theorem.)  Handy for computing areas of simplices,
parallelepipeds, and other flat pieces. -/
theorem area_affine_graph (p : EM m) (c : ℝ) (A : Set (EM m)) :
    μHE[m] (affGraphMap p c '' A)
      = ENNReal.ofReal (Real.sqrt (1 + ‖p‖ ^ 2)) * volume A :=
  affine_area p c A

/-- The area of a tilted-hyperplane patch over a closed `m`-cube of side
`s`: `√(1+‖p‖²)·sᵐ`.  A fully worked closed-form number, combining
`area_affine_graph` with `volume_closedCube`. -/
theorem area_affine_graph_cube (p : EM m) (c : ℝ) (z₀ : EM m) {s : ℝ}
    (hs : 0 ≤ s) :
    μHE[m] (affGraphMap p c '' closedCube z₀ s)
      = ENNReal.ofReal (Real.sqrt (1 + ‖p‖ ^ 2)) * ENNReal.ofReal (s ^ m) := by
  rw [area_affine_graph, volume_closedCube z₀ hs]

/-!
## HOW TO USE — recipe

To compute the `m`-dimensional area of a surface `S ⊆ ℝᵐ⁺¹`:

1. **Present `S` as (an isometric image of) a graph.**  Find an open
   `U ⊆ ℝᵐ`, a function `f : ℝᵐ → ℝ` with `ContDiffOn ℝ 1 f U`, and —
   if `S` is not already `Γ_f` in the standard `EN m` coordinates — an
   isometry `ι` with `S = ι '' graph f U`.

2. **Apply the theorem.**
   * `S = graph f U` in standard coordinates → `area_formula hm hU hf`.
   * `S = ι '' graph f U` → `area_formula_of_isometry hm hU hf hι`.
   Either yields `μHE[m] S = ∫⁻ z in U, ENNReal.ofReal (jac f z)`, where
   `jac f z = √(1 + ‖∇f(z)‖²)`.

3. **Evaluate the integral.**  `jac` is `Real.sqrt (1 + ‖fderiv ℝ f z‖^2)`;
   compute `fderiv ℝ f` and integrate.  For a flat piece use
   `area_flat_graph`; for a hyperplane piece use `area_affine_graph`
   (exact, no integral).

4. **Closed surfaces**: cover `S` by finitely many graph charts meeting
   along lower-dimensional (null) sets and add up with
   `measure_split_two`.

Here `m = n − 1`: the surface is `m`-dimensional and the ambient space
`EN m = ℝᵐ⁺¹` is `n`-dimensional.  The measure `μHE[m]` is Mathlib's
Euclidean-normalized Hausdorff measure, i.e. genuine `m`-dimensional
area/volume.
-/

/-- Restatement making the ambient dimension `n = m + 1` explicit: the
graph of `f : ℝⁿ⁻¹ → ℝ` is an `(n−1)`-dimensional surface in `ℝⁿ`, and
its `(n−1)`-area is `∫ √(1+‖∇f‖²)`.  Definitionally the same as
`area_formula`; provided for readability when thinking in terms of the
ambient dimension `n`. -/
theorem hypersurface_area {n : ℕ} (hn : 0 < n) {U : Set (EM n)} {f : EM n → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    μHE[n] (graph f U) = ∫⁻ z in U, ENNReal.ofReal (jac f z) :=
  area_formula hn hU hf

/- ======================= from Build/SurfaceIntegral.lean ======================= -/

/-
# Surface integration over a C¹ graph

**This is a genuinely separate result from the area formula.** The area
formula (`Main.area_formula`) computes the *measure of the graph* — i.e.
the surface integral of the constant function `1`. This file upgrades it
to the **surface integral of an arbitrary (measurable) field** `g`:

    ∫_{Γ_f} g dμHE[m]  =  ∫_U g(z, f z) · √(1 + ‖∇f‖²) dz.

The upgrade is a change-of-variables / pushforward statement. The route
(a standard measure-uniqueness argument) is:

1. `graphMap f` restricted to the base subtype `↥U` is a **measurable
   embedding** (a continuous injection on a Polish space).
2. The pullback (`comap`) of `μHE[m]` and the weighted base measure
   `√(1+‖∇f‖²)·volume` agree on the **open** sets — which is exactly
   `area_formula` — hence agree everywhere, by π-system uniqueness
   (`ext_of_generateFrom_of_iUnion`). This gives the **area formula for
   every measurable base set**.
3. Transporting the resulting measure identity through the embedding
   turns it into the surface-integral formula for every measurable `g`.

Everything inherits the hypothesis `0 < m` from `area_formula`.
-/




variable {m : ℕ} {U : Set (EM m)} {f : EM m → ℝ}

/-! ### The graph embedding of the base subtype -/

/-- The graph map viewed as a map out of the base subtype `↥U`. On `↥U`
it is a continuous injection, hence a measurable embedding. -/
def baseEmb (f : EM m → ℝ) (U : Set (EM m)) : ↥U → EN m := fun z => graphMap f z.1

/-- The graph over a set is the graph map's image (definitional, but
`graph` does not rewrite, so we record it). -/
lemma graph_eq_image (s : Set (EM m)) : graph f s = graphMap f '' s := rfl

/-- The image of a subtype set under `baseEmb` is the graph over its
projection. -/
lemma baseEmb_image (T : Set ↥U) :
    baseEmb f U '' T = graphMap f '' (Subtype.val '' T) :=
  (Set.image_image (graphMap f) Subtype.val T).symm

lemma baseEmb_continuous (hf : ContDiffOn ℝ 1 f U) :
    Continuous (baseEmb f U) :=
  (continuousOn_graphMap hf.continuousOn).comp_continuous continuous_subtype_val
    (fun z => z.2)

lemma baseEmb_injective : Function.Injective (baseEmb f U) := fun _a _b h =>
  Subtype.ext (graphMap_injective h)

lemma range_baseEmb : Set.range (baseEmb f U) = graph f U := by
  rw [← Set.image_univ, baseEmb_image, Set.image_univ, Subtype.range_coe, graph_eq_image]

/-- **`baseEmb` is a measurable embedding.** A continuous injection on a
Polish space (an open subset of Euclidean space) into a Borel space. -/
lemma measurableEmbedding_baseEmb (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    MeasurableEmbedding (baseEmb f U) := by
  haveI : PolishSpace (EM m) := inferInstance
  haveI : PolishSpace U := hU.polishSpace
  exact (baseEmb_continuous hf).measurableEmbedding baseEmb_injective

/-! ### The base measures on `↥U` -/

/-- `volume` on the base transported to the subtype `↥U`. -/
def baseVol (U : Set (EM m)) : Measure ↥U := Measure.comap Subtype.val volume

/-- The weighted base measure `√(1+‖∇f‖²) · volume` on `↥U`, whose
pushforward along `baseEmb` will be shown to equal the surface measure. -/
def baseArea (f : EM m → ℝ) (U : Set (EM m)) : Measure ↥U :=
  (baseVol U).withDensity (fun z => ENNReal.ofReal (jac f z.1))

/-- Converting a subtype integral back to a set integral on the base
(any integrand — measurable-embedding `lintegral_map` needs no
measurability of the integrand). -/
private lemma lintegral_baseVol (hU : IsOpen U) (H : EM m → ℝ≥0∞) :
    ∫⁻ a, H a.1 ∂(baseVol U) = ∫⁻ x in U, H x ∂volume := by
  rw [baseVol, ← (MeasurableEmbedding.subtype_coe hU.measurableSet).lintegral_map H,
    map_comap_subtype_coe hU.measurableSet]

/-- Restricted version of `lintegral_baseVol`. -/
private lemma setLIntegral_baseVol (hU : IsOpen U) {V : Set (EM m)}
    (hV : MeasurableSet V) (H : EM m → ℝ≥0∞) :
    ∫⁻ a in (Subtype.val ⁻¹' V : Set ↥U), H a.1 ∂(baseVol U)
      = ∫⁻ x in V ∩ U, H x ∂volume := by
  have hVU : MeasurableSet (Subtype.val ⁻¹' V : Set ↥U) :=
    hV.preimage measurable_subtype_coe
  rw [← lintegral_indicator hVU]
  have hpt : (fun a : ↥U => (Subtype.val ⁻¹' V).indicator (fun a => H a.1) a)
      = fun a : ↥U => (V.indicator H) a.1 := by
    funext a
    by_cases h : a.1 ∈ V <;> simp [Set.mem_preimage, h]
  rw [hpt, lintegral_baseVol hU (V.indicator H), ← lintegral_indicator hU.measurableSet,
    Set.indicator_indicator, Set.inter_comm U V,
    lintegral_indicator (hV.inter hU.measurableSet)]

/-! ### The area formula for measurable base sets (the pushforward core) -/

/-- **The pullback of `μHE[m]` along the graph embedding equals the
weighted base measure.** Proven by π-system uniqueness: both measures
agree on open sets by `area_formula`, and the base is covered by open
sets of finite weighted measure (where `jac` is bounded). This is the
technical heart — from it, both the measurable-set area formula and the
surface integral follow. -/
theorem comap_euclideanHausdorff_eq_baseArea (hm : 0 < m) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    Measure.comap (baseEmb f U) μHE[m] = baseArea f U := by
  have hemb := measurableEmbedding_baseEmb hU hf
  -- Agreement on the open sets of `↥U`.
  have key : ∀ s : Set ↥U, IsOpen s →
      Measure.comap (baseEmb f U) μHE[m] s = baseArea f U s := by
    intro s hs
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hs
    -- `baseEmb '' (val⁻¹' V) = graph f (V ∩ U)`.
    have himg : baseEmb f U '' (Subtype.val ⁻¹' V) = graph f (V ∩ U) := by
      rw [baseEmb_image, Set.image_preimage_eq_inter_range, Subtype.range_coe, graph_eq_image]
    rw [hemb.comap_apply, himg,
      area_formula hm (hV.inter hU) (hf.mono Set.inter_subset_right),
      baseArea, withDensity_apply _ ((hV.preimage continuous_subtype_val).measurableSet),
      setLIntegral_baseVol hU hV.measurableSet (fun x => ENNReal.ofReal (jac f x))]
  -- Covering `↥U` by opens of finite weighted measure (where `jac < n`).
  set Wn : ℕ → Set (EM m) := fun n =>
    (U ∩ jac f ⁻¹' Set.Iio (n : ℝ)) ∩ Metric.ball 0 (n : ℝ) with hWn
  have hWn_open : ∀ n, IsOpen (Wn n) := fun n =>
    ((continuousOn_jac hU hf).isOpen_inter_preimage hU isOpen_Iio).inter Metric.isOpen_ball
  set B : ℕ → Set ↥U := fun n => Subtype.val ⁻¹' Wn n with hB
  have hB_open : ∀ n, IsOpen (B n) := fun n => (hWn_open n).preimage continuous_subtype_val
  have hB_cover : ⋃ n, B n = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt (max (jac f a.1) ‖a.1‖)
    refine Set.mem_iUnion.mpr ⟨n, ⟨a.2, (le_max_left _ _).trans_lt hn⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (le_max_right _ _).trans_lt hn
  have hB_fin : ∀ n, baseArea f U (B n) ≠ ⊤ := by
    intro n
    rw [hB, baseArea, withDensity_apply _ ((hWn_open n).measurableSet.preimage
        measurable_subtype_coe),
      setLIntegral_baseVol hU (hWn_open n).measurableSet
        (fun x => ENNReal.ofReal (jac f x))]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (n : ℝ)
        * volume (Metric.ball (0 : EM m) (n : ℝ)))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((Metric.isBounded_ball : Bornology.IsBounded
          (Metric.ball (0 : EM m) (n : ℝ))).measure_lt_top (μ := volume)).ne) ?_
    calc ∫⁻ x in Wn n ∩ U, ENNReal.ofReal (jac f x) ∂volume
        ≤ ∫⁻ _x in Wn n ∩ U, ENNReal.ofReal (n : ℝ) ∂volume := by
          refine setLIntegral_mono_ae aemeasurable_const
            (Filter.Eventually.of_forall fun x hx => ?_)
          exact ENNReal.ofReal_le_ofReal (le_of_lt hx.1.1.2)
      _ = ENNReal.ofReal (n : ℝ) * volume (Wn n ∩ U) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (n : ℝ) * volume (Metric.ball (0 : EM m) (n : ℝ)) := by
          gcongr
          exact Set.inter_subset_left.trans Set.inter_subset_right
  -- π-system uniqueness. Finiteness must be stated for the LHS measure
  -- (`comap`), obtained from `baseArea` via `key`.
  have hμB : ∀ n, Measure.comap (baseEmb f U) μHE[m] (B n) ≠ ⊤ := by
    intro n; rw [key (B n) (hB_open n)]; exact hB_fin n
  exact ext_of_generateFrom_of_iUnion {s : Set ↥U | IsOpen s} B
    BorelSpace.measurable_eq isPiSystem_isOpen hB_cover hB_open hμB key

/-- **The area formula for an arbitrary measurable base set.**
`μHE[m](Γ_f|_S) = ∫_S √(1+‖∇f‖²)` for every measurable `S ⊆ U` — the
`area_formula` extended off open sets. -/
theorem area_formula_measurable (hm : 0 < m) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {S : Set (EM m)} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    μHE[m] (graph f S) = ∫⁻ z in S, ENNReal.ofReal (jac f z) := by
  have hemb := measurableEmbedding_baseEmb hU hf
  have himg : baseEmb f U '' (Subtype.val ⁻¹' S) = graph f S := by
    rw [baseEmb_image, Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_left.mpr hSU, graph_eq_image]
  rw [← himg, ← hemb.comap_apply, comap_euclideanHausdorff_eq_baseArea hm hU hf,
    baseArea, withDensity_apply _ (hS.preimage measurable_subtype_coe),
    setLIntegral_baseVol hU hS (fun x => ENNReal.ofReal (jac f x)),
    Set.inter_eq_left.mpr hSU]

/-! ### Surface integration -/

/-- **The pushforward (surface-measure) identity.** The surface measure
`μHE[m]` restricted to the graph is the pushforward, along the graph
map, of `√(1+‖∇f‖²) · volume` on the base. -/
theorem euclideanHausdorff_graph_eq_map (hm : 0 < m) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    μHE[m].restrict (graph f U) = Measure.map (baseEmb f U) (baseArea f U) := by
  have hemb := measurableEmbedding_baseEmb hU hf
  rw [← comap_euclideanHausdorff_eq_baseArea hm hU hf, hemb.map_comap, range_baseEmb]

/-- **Surface integration.** For every measurable `g : ℝᵐ⁺¹ → [0,∞]`,

    ∫_{Γ_f} g dμHE[m]  =  ∫_U g(z, f z) · √(1 + ‖∇f‖²) dz.

The `g ≡ 1` case is `area_formula`; this is the full change-of-variables
statement. -/
theorem surface_lintegral (hm : 0 < m) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {g : EN m → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in graph f U, g x ∂μHE[m]
      = ∫⁻ z in U, g (graphMap f z) * ENNReal.ofReal (jac f z) ∂volume := by
  have hemb := measurableEmbedding_baseEmb hU hf
  have hw_cont : Continuous (fun z : ↥U => jac f z.1) :=
    (continuousOn_jac hU hf).comp_continuous continuous_subtype_val (fun z => z.2)
  have hw_meas : Measurable (fun z : ↥U => ENNReal.ofReal (jac f z.1)) :=
    (ENNReal.continuous_ofReal.comp hw_cont).measurable
  rw [euclideanHausdorff_graph_eq_map hm hU hf, hemb.lintegral_map, baseArea,
    lintegral_withDensity_eq_lintegral_mul (baseVol U) hw_meas
      (g := fun a => g (baseEmb f U a)) (hg.comp hemb.measurable),
    ← lintegral_baseVol hU (fun x => g (graphMap f x) * ENNReal.ofReal (jac f x))]
  refine lintegral_congr fun a => ?_
  simp only [Pi.mul_apply]
  exact mul_comm _ _

end GeneralizedGraphFull
