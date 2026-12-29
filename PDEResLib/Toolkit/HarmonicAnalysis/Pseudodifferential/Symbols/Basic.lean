import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.WeightedClass
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# The symbol classes `S^m_{ρ,δ}`

A function `a(x, ξ)` on phase space `E × E`, with values in a normed space, is a **symbol** of order
`m` and type `(ρ, δ)` if it is smooth and

`‖∂ₓ^α ∂_ξ^β a(x, ξ)‖ ≤ C_{α,β} ⟨ξ⟩^{m − ρ|β| + δ|α|}`,  `⟨ξ⟩ = (1 + ‖ξ‖²)^{1/2}`.

The definition is written without coordinates: the derivative of order `n` in directions
`vᵢ = (yᵢ, ηᵢ)` is bounded by `C ⟨ξ⟩^m ∏ᵢ (⟨ξ⟩^δ ‖yᵢ‖ + ⟨ξ⟩^{−ρ} ‖ηᵢ‖)`. The theorem
`isSymbol_iff_mixed` says that this is the same as the bounds on all mixed derivatives.

## Main definitions

* `IsSymbol ρ δ m a`: the function `a` is a symbol of order `m` and type `(ρ, δ)`.
* `phaseSeminorm r s`: the seminorm `(y, η) ↦ r ‖y‖ + s ‖η‖` on phase space.

## Main results

* `isSymbol_iff_mixed`: the definition in terms of mixed derivatives.
* `IsSymbol.mono`, `IsSymbol.of_type_le`: inclusions between the classes.
* `IsSymbol.bilinear`: products; the orders add.
* `IsSymbol.fderiv_fst`, `IsSymbol.fderiv_snd`: a derivative in `x` changes the order by `δ`, and a
  derivative in `ξ` by `−ρ`.
* `IsSymbol.hasTemperateGrowth`: symbols have temperate growth.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Chapter VI.
-/

open scoped ContDiff

noncomputable section

namespace PDEResLib

variable {ι E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ### The seminorms -/

/-- The seminorm `(y, η) ↦ |r| ‖y‖ + |s| ‖η‖` on phase space. -/
def phaseSeminorm (r s : ℝ) : Seminorm ℝ (E × E) :=
  Seminorm.of (fun v ↦ |r| * ‖v.1‖ + |s| * ‖v.2‖)
    (fun u v ↦ by
      have h1 := mul_le_mul_of_nonneg_left (norm_add_le u.1 v.1) (abs_nonneg r)
      have h2 := mul_le_mul_of_nonneg_left (norm_add_le u.2 v.2) (abs_nonneg s)
      simp only [Prod.fst_add, Prod.snd_add]
      linarith)
    fun c v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul]
      ring

/-- The value of `phaseSeminorm` for nonnegative coefficients. -/
theorem phaseSeminorm_apply {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (v : E × E) :
    phaseSeminorm r s v = r * ‖v.1‖ + s * ‖v.2‖ := by
  change |r| * ‖v.1‖ + |s| * ‖v.2‖ = _
  rw [abs_of_nonneg hr, abs_of_nonneg hs]

/-- The seminorm `⟨ξ⟩^δ ‖y‖ + ⟨ξ⟩^{−ρ} ‖η‖` that measures the derivatives of symbols of type
`(ρ, δ)` at `(x, ξ)`. -/
def symbolSeminorm (ρ δ : ℝ) (z : E × E) : Seminorm ℝ (E × E) :=
  phaseSeminorm (bracket z.2 ^ δ) (bracket z.2 ^ (-ρ))

/-- The value of `symbolSeminorm`. -/
theorem symbolSeminorm_apply (ρ δ : ℝ) (z v : E × E) :
    symbolSeminorm ρ δ z v = bracket z.2 ^ δ * ‖v.1‖ + bracket z.2 ^ (-ρ) * ‖v.2‖ :=
  phaseSeminorm_apply (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _) v

/-- For symbols of type `(1, 0)` the seminorm is `‖y‖ + ⟨ξ⟩⁻¹ ‖η‖`. -/
theorem symbolSeminorm_one_zero (z v : E × E) :
    symbolSeminorm 1 0 z v = ‖v.1‖ + (bracket z.2)⁻¹ * ‖v.2‖ := by
  simp [symbolSeminorm_apply, Real.rpow_neg_one]

/-! ### Symbols -/

/-- A smooth function `a(x, ξ)` is a **symbol** of order `m` and type `(ρ, δ)` if its derivatives of
every order `n` satisfy `‖Dⁿa(x, ξ)[v₁, …, vₙ]‖ ≤ C ⟨ξ⟩^m ∏ᵢ (⟨ξ⟩^δ ‖yᵢ‖ + ⟨ξ⟩^{−ρ} ‖ηᵢ‖)`, where
`vᵢ = (yᵢ, ηᵢ)`. This is the class `S^m_{ρ,δ}`; see `isSymbol_iff_mixed`. -/
structure IsSymbol (ρ δ m : ℝ) (a : E × E → F) : Prop where
  /-- A symbol is smooth. -/
  contDiff : ContDiff ℝ ∞ a
  /-- The bounds on the derivatives. -/
  bound : ∀ n : ℕ, ∃ C : ℝ, ∀ z : E × E, ∀ v : Fin n → E × E,
    ‖iteratedFDeriv ℝ n a z v‖ ≤ C * bracket z.2 ^ m *
      ∏ i, (bracket z.2 ^ δ * ‖(v i).1‖ + bracket z.2 ^ (-ρ) * ‖(v i).2‖)

/-- The functions `a i` are symbols of order `m` and type `(ρ, δ)`, with constants that do not
depend on `i`. -/
abbrev IsSymbolFamily (ρ δ m : ℝ) (a : ι → E × E → F) : Prop :=
  HasSymbolBounds (fun z : E × E ↦ bracket z.2 ^ m) (symbolSeminorm ρ δ) a

variable {ρ δ m m₁ m₂ : ℝ} {a : E × E → F} {b : E × E → G}

/-- A symbol is the same as a family of symbols with one element. -/
theorem isSymbol_iff_family : IsSymbol ρ δ m a ↔ IsSymbolFamily ρ δ m fun _ : Unit ↦ a := by
  refine ⟨fun h ↦ ⟨fun _ ↦ h.contDiff, fun n ↦ ?_⟩, fun h ↦ ⟨h.contDiff (), fun n ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := h.bound n
    exact ⟨C, fun _ z v ↦ by simpa only [symbolSeminorm_apply] using hC z v⟩
  · obtain ⟨C, hC⟩ := h.bound n
    exact ⟨C, fun z v ↦ by simpa only [symbolSeminorm_apply] using hC () z v⟩

/-- The members of a family of symbols are symbols. -/
theorem HasSymbolBounds.isSymbol {a : ι → E × E → F} (h : IsSymbolFamily ρ δ m a) (i : ι) :
    IsSymbol ρ δ m (a i) :=
  isSymbol_iff_family.2 (h.reindex fun _ ↦ i)

omit [NormedSpace ℝ E] in
/-- The weight `⟨ξ⟩^m` is nonnegative. -/
private theorem weight_nonneg (m : ℝ) (z : E × E) : 0 ≤ bracket z.2 ^ m :=
  bracket_rpow_nonneg _ _

/-- **Symbols through mixed derivatives.** A smooth function is a symbol of order `m` and type
`(ρ, δ)` if and only if every derivative with `j` directions in `x` and `k` directions in `ξ` is
bounded by `C ⟨ξ⟩^{m + δj − ρk}`. The set `s` contains the positions of the directions in `x`. -/
theorem isSymbol_iff_mixed : IsSymbol ρ δ m a ↔ ContDiff ℝ ∞ a ∧
    ∀ (n : ℕ) (s : Finset (Fin n)), ∃ C : ℝ, ∀ z : E × E, ∀ v : Fin n → E,
      ‖iteratedFDeriv ℝ n a z (s.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, v i))‖
        ≤ C * bracket z.2 ^ (m + δ * s.card - ρ * sᶜ.card) * ∏ i, ‖v i‖ := by
  have hw (z : E × E) (j k : ℕ) : bracket z.2 ^ (m + δ * j - ρ * k)
      = bracket z.2 ^ m * ((bracket z.2 ^ δ) ^ j * (bracket z.2 ^ (-ρ)) ^ k) := by
    have h0 := bracket_pos z.2
    rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0,
      ← Real.rpow_add h0]
    ring_nf
  constructor
  · refine fun h ↦ ⟨h.contDiff, fun n s ↦ ?_⟩
    obtain ⟨C, hC⟩ := h.bound n
    refine ⟨C, fun z v ↦ (hC z _).trans_eq ?_⟩
    have h1 (i : Fin n) : bracket z.2 ^ δ * ‖(s.piecewise (fun i ↦ (v i, (0 : E)))
        (fun i ↦ (0, v i)) i).1‖ + bracket z.2 ^ (-ρ) * ‖(s.piecewise (fun i ↦ (v i, (0 : E)))
        (fun i ↦ (0, v i)) i).2‖
        = s.piecewise (fun _ ↦ bracket z.2 ^ δ) (fun _ ↦ bracket z.2 ^ (-ρ)) i * ‖v i‖ := by
      by_cases hi : i ∈ s <;> simp [hi]
    rw [hw]
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_piecewise, Finset.prod_const,
      Finset.univ_inter, ← Finset.compl_eq_univ_sdiff]
    ring
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun n ↦ ?_⟩
    choose C hC using h n
    refine ⟨∑ s, |C s|, fun z v ↦ ?_⟩
    have hv : v = (fun i ↦ ((v i).1, (0 : E))) + fun i ↦ ((0 : E), (v i).2) := by
      ext i <;> simp
    set P := ∏ i, (bracket z.2 ^ δ * ‖(v i).1‖ + bracket z.2 ^ (-ρ) * ‖(v i).2‖) with hP
    have h1 (s : Finset (Fin n)) : ‖iteratedFDeriv ℝ n a z
        (s.piecewise (fun i ↦ ((v i).1, 0)) fun i ↦ (0, (v i).2))‖
          ≤ |C s| * bracket z.2 ^ m * P := by
      have h2 : (s.piecewise (fun i ↦ ((v i).1, (0 : E))) fun i ↦ (0, (v i).2))
          = s.piecewise (fun i ↦ (s.piecewise (fun i ↦ (v i).1) (fun i ↦ (v i).2) i, 0))
            fun i ↦ (0, s.piecewise (fun i ↦ (v i).1) (fun i ↦ (v i).2) i) := by
        ext i <;> by_cases hi : i ∈ s <;> simp [hi]
      rw [h2]
      refine (hC s z _).trans ?_
      have h3 : (bracket z.2 ^ δ) ^ s.card * (bracket z.2 ^ (-ρ)) ^ sᶜ.card
          * ∏ i, ‖s.piecewise (fun i ↦ (v i).1) (fun i ↦ (v i).2) i‖ ≤ P := by
        have h4 : (bracket z.2 ^ δ) ^ s.card * (bracket z.2 ^ (-ρ)) ^ sᶜ.card
            = ∏ i, s.piecewise (fun _ ↦ bracket z.2 ^ δ) (fun _ ↦ bracket z.2 ^ (-ρ)) i := by
          simp [Finset.prod_piecewise, ← Finset.compl_eq_univ_sdiff]
        rw [h4, ← Finset.prod_mul_distrib, hP]
        have h5 := bracket_rpow_nonneg z.2 δ
        have h6 := bracket_rpow_nonneg z.2 (-ρ)
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
        · by_cases hi : i ∈ s <;> simp only [hi, Finset.piecewise_eq_of_mem,
            Finset.piecewise_eq_of_notMem, not_false_eq_true] <;> positivity
        · by_cases hi : i ∈ s
          · simpa [hi] using by positivity
          · simpa [hi] using by positivity
      have h7 := bracket_rpow_nonneg z.2 m
      have h8 : 0 ≤ (bracket z.2 ^ δ) ^ s.card * (bracket z.2 ^ (-ρ)) ^ sᶜ.card
          * ∏ i, ‖s.piecewise (fun i ↦ (v i).1) (fun i ↦ (v i).2) i‖ := by
        have h5 := bracket_rpow_nonneg z.2 δ
        have h6 := bracket_rpow_nonneg z.2 (-ρ)
        positivity
      rw [hw]
      calc _ = C s * (bracket z.2 ^ m * ((bracket z.2 ^ δ) ^ s.card
            * (bracket z.2 ^ (-ρ)) ^ sᶜ.card
            * ∏ i, ‖s.piecewise (fun i ↦ (v i).1) (fun i ↦ (v i).2) i‖)) := by ring
        _ ≤ |C s| * (bracket z.2 ^ m * P) := by
            gcongr
            exact le_abs_self _
        _ = |C s| * bracket z.2 ^ m * P := by ring
    calc ‖iteratedFDeriv ℝ n a z v‖ = ‖∑ s : Finset (Fin n), iteratedFDeriv ℝ n a z
          (s.piecewise (fun i ↦ ((v i).1, 0)) fun i ↦ (0, (v i).2))‖ := by
          conv_lhs => rw [hv, ContinuousMultilinearMap.map_add_univ]
      _ ≤ ∑ s, |C s| * bracket z.2 ^ m * P := norm_sum_le_of_le _ fun s _ ↦ h1 s
      _ = _ := by simp only [Finset.sum_mul]

namespace IsSymbol

/-- A symbol of order `m` is bounded by `C ⟨ξ⟩^m`. -/
theorem norm_le (ha : IsSymbol ρ δ m a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖a z‖ ≤ C * bracket z.2 ^ m := by
  obtain ⟨C, hC⟩ := (isSymbol_iff_family.1 ha).norm_le
  refine ⟨max C 0, le_max_right _ _, fun z ↦ (hC () z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_nonneg m z)

/-- The classes increase with the order. -/
theorem mono (ha : IsSymbol ρ δ m₁ a) (h : m₁ ≤ m₂) : IsSymbol ρ δ m₂ a :=
  isSymbol_iff_family.2 <| (isSymbol_iff_family.1 ha).mono_weight (weight_nonneg m₁) (A := 1)
    fun z ↦ by simpa using bracket_rpow_mono h

/-- The classes increase when `ρ` decreases and `δ` increases. -/
theorem of_type_le {ρ' δ' : ℝ} (ha : IsSymbol ρ δ m a) (hρ : ρ' ≤ ρ) (hδ : δ ≤ δ') :
    IsSymbol ρ' δ' m a :=
  isSymbol_iff_family.2 <| (isSymbol_iff_family.1 ha).mono_seminorm (weight_nonneg m) zero_le_one
    fun z v ↦ by
      rw [symbolSeminorm_apply, symbolSeminorm_apply, one_mul]
      have h1 := bracket_rpow_mono (ξ := z.2) hδ
      have h2 := bracket_rpow_mono (ξ := z.2) (neg_le_neg hρ)
      gcongr

/-- The zero symbol. -/
theorem zero : IsSymbol ρ δ m fun _ : E × E ↦ (0 : F) :=
  isSymbol_iff_family.2 .zero

/-- Sums of symbols. -/
theorem add {a' : E × E → F} (ha : IsSymbol ρ δ m a) (ha' : IsSymbol ρ δ m a') :
    IsSymbol ρ δ m fun z ↦ a z + a' z :=
  isSymbol_iff_family.2 <| (isSymbol_iff_family.1 ha).add (isSymbol_iff_family.1 ha')

/-- Finite sums of symbols. -/
theorem sum {κ : Type*} {s : Finset κ} {a : κ → E × E → F} (ha : ∀ k ∈ s, IsSymbol ρ δ m (a k)) :
    IsSymbol ρ δ m fun z ↦ ∑ k ∈ s, a k z :=
  isSymbol_iff_family.2 <| HasSymbolBounds.sum (f := fun k _ ↦ a k)
    fun k hk ↦ isSymbol_iff_family.1 (ha k hk)

/-- Composition of a symbol with a continuous linear map of the values. -/
theorem clm_comp (L : F →L[ℝ] G) (ha : IsSymbol ρ δ m a) : IsSymbol ρ δ m fun z ↦ L (a z) :=
  isSymbol_iff_family.2 <| (isSymbol_iff_family.1 ha).clm_comp L (weight_nonneg m)

/-- Negatives of symbols. -/
theorem neg (ha : IsSymbol ρ δ m a) : IsSymbol ρ δ m fun z ↦ -a z :=
  isSymbol_iff_family.2 <| (isSymbol_iff_family.1 ha).neg (weight_nonneg m)

/-- Differences of symbols. -/
theorem sub {a' : E × E → F} (ha : IsSymbol ρ δ m a) (ha' : IsSymbol ρ δ m a') :
    IsSymbol ρ δ m fun z ↦ a z - a' z :=
  isSymbol_iff_family.2 <|
    (isSymbol_iff_family.1 ha).sub (isSymbol_iff_family.1 ha') (weight_nonneg m)

/-- **Products of symbols.** A bilinear expression in symbols of orders `m₁` and `m₂` is a symbol of
order `m₁ + m₂`. -/
theorem bilinear (B : F →L[ℝ] G →L[ℝ] H) (ha : IsSymbol ρ δ m₁ a) (hb : IsSymbol ρ δ m₂ b) :
    IsSymbol ρ δ (m₁ + m₂) fun z ↦ B (a z) (b z) :=
  isSymbol_iff_family.2 <| ((isSymbol_iff_family.1 ha).bilinear B (isSymbol_iff_family.1 hb)
    (weight_nonneg m₁) (weight_nonneg m₂)).mono_weight
    (fun z ↦ mul_nonneg (weight_nonneg _ z) (weight_nonneg _ z)) (A := 1)
    fun z ↦ by rw [one_mul, Real.rpow_add (bracket_pos _)]

/-- A derivative in `x` of a symbol of order `m` is a symbol of order `m + δ`. -/
theorem fderiv_fst (ha : IsSymbol ρ δ m a) (u : E) :
    IsSymbol ρ δ (m + δ) fun z ↦ fderiv ℝ a z (u, 0) :=
  isSymbol_iff_family.2 <| ((isSymbol_iff_family.1 ha).fderiv_apply (weight_nonneg m)
    (fun _ ↦ (u, 0)) (r := fun z ↦ bracket z.2 ^ δ * ‖u‖)
    fun _ z ↦ by simp [symbolSeminorm_apply]).mono_weight
    (fun z ↦ mul_nonneg (weight_nonneg _ z) (mul_nonneg (weight_nonneg _ z) (norm_nonneg u)))
    (A := ‖u‖) fun z ↦ by
      rw [Real.rpow_add (bracket_pos _)]
      exact le_of_eq (by ring)

/-- A derivative in `ξ` of a symbol of order `m` is a symbol of order `m − ρ`. -/
theorem fderiv_snd (ha : IsSymbol ρ δ m a) (u : E) :
    IsSymbol ρ δ (m - ρ) fun z ↦ fderiv ℝ a z (0, u) :=
  isSymbol_iff_family.2 <| ((isSymbol_iff_family.1 ha).fderiv_apply (weight_nonneg m)
    (fun _ ↦ (0, u)) (r := fun z ↦ bracket z.2 ^ (-ρ) * ‖u‖)
    fun _ z ↦ by simp [symbolSeminorm_apply]).mono_weight
    (fun z ↦ mul_nonneg (weight_nonneg _ z) (mul_nonneg (weight_nonneg _ z) (norm_nonneg u)))
    (A := ‖u‖) fun z ↦ by
      rw [sub_eq_add_neg, Real.rpow_add (bracket_pos _)]
      exact le_of_eq (by ring)

/-- **Smooth functions of symbols of order `0`.** Let `φ` be smooth on an open set `U`, and let `a`
be a symbol of order `0` with values in a compact subset of `U`. Then `φ ∘ a` is a symbol of
order `0`. -/
theorem comp_contDiffOn {φ : F → G} {U K : Set F} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : ContDiffOn ℝ ∞ φ U) (ha : IsSymbol ρ δ 0 a) (haK : ∀ z, a z ∈ K) :
    IsSymbol ρ δ 0 fun z ↦ φ (a z) := by
  have h := isSymbol_iff_family.1 ha
  simp only [IsSymbolFamily, Real.rpow_zero] at h
  refine isSymbol_iff_family.2 ?_
  simp only [IsSymbolFamily, Real.rpow_zero]
  exact h.comp_contDiffOn hU hK hKU hφ fun _ z ↦ haK z

/-- A symbol has temperate growth. -/
theorem hasTemperateGrowth (ha : IsSymbol ρ δ m a) : a.HasTemperateGrowth := by
  refine ⟨ha.contDiff, fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := (isSymbol_iff_family.1 ha).exists_bound (weight_nonneg m) n
  let k := ⌈|m|⌉₊
  let l := ⌈|δ|⌉₊ + ⌈|ρ|⌉₊
  have hp (z : E × E) {r : ℝ} {j : ℕ} (h : r ≤ j) : bracket z.2 ^ r ≤ (1 + ‖z‖) ^ j := by
    calc bracket z.2 ^ r ≤ bracket z.2 ^ (j : ℝ) := bracket_rpow_mono h
      _ = bracket z.2 ^ j := Real.rpow_natCast _ _
      _ ≤ (1 + ‖z‖) ^ j := by
          have := bracket_pos z.2
          gcongr
          exact (bracket_le_one_add _).trans (by gcongr; exact norm_snd_le z)
  refine ⟨k + l * n, C * 2 ^ n, fun z ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    fun v ↦ (hC n le_rfl () z v).trans ?_⟩
  have h1 : bracket z.2 ^ m ≤ (1 + ‖z‖) ^ k := hp z ((le_abs_self m).trans (Nat.le_ceil _))
  have h2 (i : Fin n) : symbolSeminorm ρ δ z (v i) ≤ 2 * (1 + ‖z‖) ^ l * ‖v i‖ := by
    rw [symbolSeminorm_apply]
    have h3 : bracket z.2 ^ δ ≤ (1 + ‖z‖) ^ l := by
      refine hp z ((le_abs_self δ).trans ((Nat.le_ceil _).trans ?_))
      simp [l]
    have h4 : bracket z.2 ^ (-ρ) ≤ (1 + ‖z‖) ^ l := by
      refine hp z ((neg_le_abs ρ).trans ((Nat.le_ceil _).trans ?_))
      simp [l]
    have h5 := norm_fst_le (v i)
    have h6 := norm_snd_le (v i)
    calc _ ≤ (1 + ‖z‖) ^ l * ‖v i‖ + (1 + ‖z‖) ^ l * ‖v i‖ := by gcongr
      _ = _ := by ring
  calc C * bracket z.2 ^ m * ∏ i, symbolSeminorm ρ δ z (v i)
      ≤ C * (1 + ‖z‖) ^ k * ∏ i, (2 * (1 + ‖z‖) ^ l * ‖v i‖) := by
        gcongr with i
        exact h2 i
    _ = C * 2 ^ n * (1 + ‖z‖) ^ (k + l * n) * ∏ i, ‖v i‖ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

end IsSymbol

end PDEResLib
