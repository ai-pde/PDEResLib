import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Cordes.CordesLocalization
import Mathlib.Data.Set.Finite.List

/-! # Mixed directional derivatives for localized symbols -/

open MeasureTheory SchwartzMap
open scoped ContDiff ENNReal LineDeriv

noncomputable section

namespace PDEResLib

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Successively apply directional derivatives in the order given. -/
def directionalDerivatives (l : List V) (f : V → ℂ) : V → ℂ :=
  l.foldl (fun g v x ↦ fderiv ℝ g x v) f

/-- `directionalDerivatives [] f` equals `f`. -/
@[simp] theorem directionalDerivatives_nil (f : V → ℂ) :
    directionalDerivatives [] f = f := rfl

/-- The iterated directional derivative for the list `v :: l` differentiates along `v` first. -/
theorem directionalDerivatives_cons (v : V) (l : List V) (f : V → ℂ) :
    directionalDerivatives (v :: l) f =
      directionalDerivatives l (fun x ↦ fderiv ℝ f x v) := rfl

/-- A directional derivative of a smooth function is smooth. -/
private theorem contDiff_directionalDerivative {f : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (v : V) : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x v) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

/-- The iterated directional derivatives of a smooth function are smooth. -/
theorem contDiff_directionalDerivatives (l : List V) {f : V → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (directionalDerivatives l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons v l ih => exact ih (contDiff_directionalDerivative hf v)

/-- The iterated directional derivatives of a compactly supported function have compact support. -/
theorem hasCompactSupport_directionalDerivatives (l : List V) {f : V → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (directionalDerivatives l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons v l ih => exact ih (hf.fderiv_apply ℝ v)

/-- Taking directional derivatives does not enlarge the support. -/
theorem tsupport_directionalDerivatives_subset (l : List V) (f : V → ℂ) :
    tsupport (directionalDerivatives l f) ⊆ tsupport f := by
  induction l generalizing f with
  | nil => exact fun _ h ↦ h
  | cons v l ih => exact (ih _).trans (tsupport_fderiv_apply_subset ℝ v)

/-- The iterated directional derivatives are additive on smooth functions. -/
theorem directionalDerivatives_add (l : List V) {f g : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    directionalDerivatives l (f + g) =
      directionalDerivatives l f + directionalDerivatives l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons v l ih =>
    simp only [directionalDerivatives_cons]
    have he : (fun x ↦ fderiv ℝ (f + g) x v) =
        (fun x ↦ fderiv ℝ f x v) + (fun x ↦ fderiv ℝ g x v) := by
      funext x
      rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
      rfl
    rw [he, ih (contDiff_directionalDerivative hf v) (contDiff_directionalDerivative hg v)]

/-- The iterated directional derivatives commute with translations. -/
theorem directionalDerivatives_comp_add_left (l : List V) (p : V) (f : V → ℂ) :
    directionalDerivatives l (fun x ↦ f (p + x)) =
      fun x ↦ directionalDerivatives l f (p + x) := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    simp only [directionalDerivatives_cons]
    have he : (fun x ↦ fderiv ℝ (fun y ↦ f (p + y)) x v) =
        fun x ↦ fderiv ℝ f (p + x) v := by
      funext x
      rw [fderiv_comp_add_left]
    rw [he]
    exact ih (fun x ↦ fderiv ℝ f x v)

/-- Leibniz estimate using bounds for the sublists of the derivative word. -/
theorem norm_directionalDerivatives_mul_le (l : List V) {f g : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {M N : ℝ}
    (hM : ∀ s : List V, s.Sublist l → ∀ x, ‖directionalDerivatives s f x‖ ≤ M)
    (hN : ∀ s : List V, s.Sublist l → ∀ x, ‖directionalDerivatives s g x‖ ≤ N) (x : V) :
    ‖directionalDerivatives l (f * g) x‖ ≤ 2 ^ l.length * M * N := by
  induction l generalizing f g with
  | nil =>
    simp only [directionalDerivatives_nil, Pi.mul_apply, List.length_nil, pow_zero, one_mul,
      norm_mul]
    exact mul_le_mul (hM [] List.Sublist.slnil x) (hN [] List.Sublist.slnil x)
      (norm_nonneg _) ((norm_nonneg _).trans (hM [] List.Sublist.slnil x))
  | cons v l ih =>
    simp only [directionalDerivatives_cons, List.length_cons]
    let df (x : V) := fderiv ℝ f x v
    let dg (x : V) := fderiv ℝ g x v
    have hdf : ContDiff ℝ ∞ df := contDiff_directionalDerivative hf v
    have hdg : ContDiff ℝ ∞ dg := contDiff_directionalDerivative hg v
    have he : (fun y ↦ fderiv ℝ (f * g) y v) = df * g + f * dg := by
      funext y
      rw [fderiv_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
      simp only [df, dg, Pi.add_apply, Pi.mul_apply, add_apply,
        smul_apply, smul_eq_mul]
      ring
    have ha := directionalDerivatives_add l (f := df * g) (g := f * dg)
      (hdf.mul hg) (hf.mul hdg)
    rw [he, ha]
    change ‖directionalDerivatives l (df * g) x + directionalDerivatives l (f * dg) x‖ ≤ _
    have h1 := ih hdf hg (fun s hs ↦ hM (v :: s) (hs.cons_cons v))
      (fun s hs ↦ hN s (hs.cons v))
    have h2 := ih hf hdg (fun s hs ↦ hM s (hs.cons v))
      (fun s hs ↦ hN (v :: s) (hs.cons_cons v))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by rw [pow_succ]; ring))

/-- On Schwartz functions the iterated directional derivatives agree with `listDeriv`, with the list
reversed. -/
private theorem directionalDerivatives_reverse_eq_listDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : List E) (f : 𝓢(E, ℂ)) :
    directionalDerivatives l.reverse f = ⇑(FourierSchwartz.listDeriv l f) := by
  rw [FourierSchwartz.listDeriv_coe]
  unfold directionalDerivatives
  exact List.foldl_reverse

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "P" => WithLp 2 (E × E)
local notation "I" => Fin (Module.finrank ℝ E)

/-- A basis direction in either block of the product. -/
def blockDirection : I ⊕ I → P
  | .inl i => WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, 0)
  | .inr i => WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i)

/-- A word containing at most two derivatives in each block. -/
def IsMixedDerivativeWord (l : List (I ⊕ I)) : Prop :=
  l.countP Sum.isLeft ≤ 2 ∧ l.countP Sum.isRight ≤ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `IsMixedDerivativeWord l`, then `l.length` is bounded above by `4`. -/
theorem IsMixedDerivativeWord.length_le {l : List (I ⊕ I)}
    (hl : IsMixedDerivativeWord l) : l.length ≤ 4 := by
  have he : (fun x : I ⊕ I ↦ decide (¬ x.isLeft = true)) = Sum.isRight := by
    funext x
    cases x <;> rfl
  rw [List.length_eq_countP_add_countP Sum.isLeft, he]
  exact Nat.add_le_add hl.1 hl.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A sublist of a mixed derivative word is a mixed derivative word. -/
theorem IsMixedDerivativeWord.sublist {l s : List (I ⊕ I)}
    (hl : IsMixedDerivativeWord l) (hs : s.Sublist l) : IsMixedDerivativeWord s :=
  ⟨hs.countP_le.trans hl.1, hs.countP_le.trans hl.2⟩

/-- Uniform bounds on all mixed derivatives through second order in each block. -/
def HasBoundedMixedDerivatives (a : P → ℂ) (M : ℝ) : Prop :=
  ∀ l : List (I ⊕ I), IsMixedDerivativeWord l → ∀ x : P,
    ‖directionalDerivatives (l.map blockDirection) a x‖ ≤ M

omit [MeasurableSpace E] [BorelSpace E] in
/-- A symbol with bounded mixed derivatives is itself bounded. -/
theorem HasBoundedMixedDerivatives.norm_le {a : P → ℂ} {M : ℝ}
    (h : HasBoundedMixedDerivatives a M) (x : P) : ‖a x‖ ≤ M :=
  h [] (by simp [IsMixedDerivativeWord]) x

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivatives of the window up to order four are bounded. -/
private theorem exists_bound_window_derivatives (w : 𝓢(E, ℂ))
    (hw : HasCompactSupport (w : E → ℂ)) : ∃ D : ℝ, 0 ≤ D ∧
      ∀ l : List (I ⊕ I), l.length ≤ 4 → ∀ x : P,
        ‖directionalDerivatives (l.map blockDirection) (symbolWindow w) x‖ ≤ D := by
  have h₁ (l : List (I ⊕ I)) : ∃ D : ℝ, ∀ x : P,
      ‖directionalDerivatives (l.map blockDirection) (symbolWindow w) x‖ ≤ D := by
    have hh := (contDiff_directionalDerivatives (l.map blockDirection)
      (contDiff_symbolWindow w)).continuous.norm.bddAbove_range_of_hasCompactSupport
        (hasCompactSupport_directionalDerivatives _ (hasCompactSupport_symbolWindow w hw)).norm
    rcases hh with ⟨D, hD⟩
    exact ⟨D, fun x ↦ hD ⟨x, rfl⟩⟩
  choose D hD using h₁
  obtain ⟨B, hB⟩ := ((List.finite_length_le (I ⊕ I) 4).image D).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun l hl x ↦
    (hD l x).trans ((hB ⟨l, hl, rfl⟩).trans (le_max_left _ _))⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The mixed derivatives of the localized symbol are bounded, by the Leibniz rule. -/
private theorem norm_localSymbol_derivatives_le (w : 𝓢(E, ℂ))
    (hw : HasCompactSupport (w : E → ℂ)) {a : P → ℂ} (ha : ContDiff ℝ ∞ a)
    {M D : ℝ} (hM : HasBoundedMixedDerivatives a M) (hD₀ : 0 ≤ D)
    (hD : ∀ l : List (I ⊕ I), l.length ≤ 4 → ∀ x : P,
      ‖directionalDerivatives (l.map blockDirection) (symbolWindow w) x‖ ≤ D)
    (p x : P) (l : List (I ⊕ I)) (hl : IsMixedDerivativeWord l) :
    ‖directionalDerivatives (l.map blockDirection) (localizedSymbol w hw a ha p) x‖ ≤
      16 * M * D := by
  have hMe : 0 ≤ M := (norm_nonneg _).trans (hM.norm_le (0 : P))
  have he : (localizedSymbol w hw a ha p : P → ℂ) =
      (fun y ↦ a (p + y)) * symbolWindow w := by
    funext y
    exact localizedSymbol_apply w hw a ha p y
  rw [he]
  refine (norm_directionalDerivatives_mul_le (l.map blockDirection)
    (ha.comp (contDiff_const.add contDiff_id)) (contDiff_symbolWindow w)
    (M := M) (N := D) ?_ ?_ x).trans ?_
  · intro s hs y
    obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hs
    change ‖directionalDerivatives (l'.map blockDirection) (fun y ↦ a (p + y)) y‖ ≤ M
    rw [directionalDerivatives_comp_add_left]
    exact hM l' (hl.sublist hl') _
  · intro s hs y
    obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hs
    exact hD l' (hl'.length_le.trans hl.length_le) y
  · simp only [List.length_map]
    have hpow : (2 : ℝ) ^ l.length ≤ 16 := by
      calc (2 : ℝ) ^ l.length ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hl.length_le
        _ = 16 := by norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hMe) hD₀

/-- The iterated directional derivative as a continuous linear map on Schwartz functions. -/
private def listDerivCLM : List P → 𝓢(P, ℂ) →L[ℂ] 𝓢(P, ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | v :: l => (LineDeriv.lineDerivOpCLM ℂ 𝓢(P, ℂ) v).comp (listDerivCLM l)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The bundled iterated derivative has the values of `listDeriv`. -/
private theorem listDerivCLM_apply (l : List P) (f : 𝓢(P, ℂ)) :
    listDerivCLM l f = FourierSchwartz.listDeriv l f := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change ∂_{v} (listDerivCLM l f) = ∂_{v} (FourierSchwartz.listDeriv l f)
    rw [ih]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `FourierSchwartz.listDeriv (l₁ ++ l₂) f` equals `FourierSchwartz.listDeriv l₁
(FourierSchwartz.listDeriv l₂ f)`. -/
private theorem listDeriv_append (l₁ l₂ : List P) (f : 𝓢(P, ℂ)) :
    FourierSchwartz.listDeriv (l₁ ++ l₂) f =
      FourierSchwartz.listDeriv l₁ (FourierSchwartz.listDeriv l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons v l ih => simp only [List.cons_append, FourierSchwartz.listDeriv_cons, ih]

/-- The two-letter derivative word differentiating twice in the same first-block direction. -/
private abbrev firstWord (i : I) : List P :=
  [blockDirection (Sum.inl i), blockDirection (Sum.inl i)]

/-- The two-letter derivative word differentiating twice in the same second-block direction. -/
private abbrev secondWord (i : I) : List P :=
  [blockDirection (Sum.inr i), blockDirection (Sum.inr i)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The product of the two Helmholtz operators, expanded into second and fourth derivatives. -/
private theorem helmholtzFst_helmholtzSnd_expand (f : 𝓢(P, ℂ)) :
    helmholtzFst (helmholtzSnd f) =
      (f - ∑ j : I, FourierSchwartz.listDeriv (secondWord j) f) -
        ∑ i : I, (FourierSchwartz.listDeriv (firstWord i) f -
          ∑ j : I, FourierSchwartz.listDeriv (firstWord i ++ secondWord j) f) := by
  change (f - ∑ j : I, FourierSchwartz.listDeriv (secondWord j) f) -
    (∑ i : I, FourierSchwartz.listDeriv (firstWord i)
      (f - ∑ j : I, FourierSchwartz.listDeriv (secondWord j) f)) = _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← listDerivCLM_apply, map_sub, map_sum, listDerivCLM_apply]
  simp_rw [listDerivCLM_apply, listDeriv_append]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A common bound for the mixed derivatives bounds the product of the two Helmholtz operators. -/
private theorem norm_helmholtzFst_helmholtzSnd_le (f : 𝓢(P, ℂ)) (x : P) {C : ℝ}
    (h0 : ‖f x‖ ≤ C)
    (h1 : ∀ i : I, ‖FourierSchwartz.listDeriv (firstWord i) f x‖ ≤ C)
    (h2 : ∀ j : I, ‖FourierSchwartz.listDeriv (secondWord j) f x‖ ≤ C)
    (h12 : ∀ i j : I, ‖FourierSchwartz.listDeriv (firstWord i ++ secondWord j) f x‖ ≤ C) :
    ‖helmholtzFst (helmholtzSnd f) x‖ ≤ (1 + Module.finrank ℝ E) ^ 2 * C := by
  let d : ℝ := Module.finrank ℝ E
  have hR : ‖∑ j : I, FourierSchwartz.listDeriv (secondWord j) f x‖ ≤ d * C := by
    refine (norm_sum_le _ _).trans ?_
    simpa [d] using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ h2 j)
  have hC (i : I) : ‖∑ j : I, FourierSchwartz.listDeriv (firstWord i ++ secondWord j) f x‖ ≤
      d * C := by
    refine (norm_sum_le _ _).trans ?_
    simpa [d] using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ h12 i j)
  have hL : ‖∑ i : I, (FourierSchwartz.listDeriv (firstWord i) f x -
      ∑ j : I, FourierSchwartz.listDeriv (firstWord i ++ secondWord j) f x)‖ ≤ d * (C + d * C) := by
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      (norm_sub_le _ _).trans (add_le_add (h1 i) (hC i)))
    simpa [d, mul_add] using h
  simp only [helmholtzFst_helmholtzSnd_expand, sub_apply, sum_apply]
  exact (norm_sub_le _ _).trans
    ((add_le_add ((norm_sub_le _ _).trans (add_le_add h0 hR)) hL).trans_eq (by dsimp [d]; ring))

/-- Uniform L² bounds for the two-block differential operator on the
localized symbol, with a constant depending only on the fixed window. -/
theorem exists_lintegral_sq_localSymbol_helmholtz_le (w : 𝓢(E, ℂ))
    (hw : HasCompactSupport (w : E → ℂ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {a : P → ℂ} (ha : ContDiff ℝ ∞ a) {M : ℝ},
      HasBoundedMixedDerivatives a M → ∀ p : P,
        (∫⁻ x : P, ‖helmholtzFst (helmholtzSnd (localizedSymbol w hw a ha p)) x‖ₑ ^ 2) ≤
          (D * ENNReal.ofReal M) ^ 2 := by
  obtain ⟨K, hK₀, hK⟩ := exists_bound_window_derivatives w hw
  let S := tsupport (symbolWindow w)
  have hSc : IsCompact S := hasCompactSupport_symbolWindow w hw
  let c : ℝ := (1 + Module.finrank ℝ E) ^ 2 * 16 * K
  let D := ENNReal.ofReal c * volume S ^ (1 / 2 : ℝ)
  refine ⟨D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_, fun {a} ha {M} hM p ↦ ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hSc.measure_lt_top.ne
  let f := localizedSymbol w hw a ha p
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM.norm_le (0 : P))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsup : tsupport (f : P → ℂ) ⊆ S := by
    change tsupport ((fun y ↦ a (p + y)) * symbolWindow w) ⊆ S
    exact tsupport_mul_subset_right
  have hder (l : List P) : tsupport (FourierSchwartz.listDeriv l f : P → ℂ) ⊆ S := by
    rw [← directionalDerivatives_reverse_eq_listDeriv]
    exact (tsupport_directionalDerivatives_subset _ _).trans hsup
  have hzero (x : P) (hx : x ∉ S) : helmholtzFst (helmholtzSnd f) x = 0 := by
    have hf : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsup h))
    have hd (l : List P) : FourierSchwartz.listDeriv l f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hder l h))
    simp only [helmholtzFst_helmholtzSnd_expand, sub_apply, sum_apply, hf, hd,
      Finset.sum_const_zero, sub_zero]
  have hpt (x : P) : ‖helmholtzFst (helmholtzSnd f) x‖ ≤ c * M := by
    have hh (l : List (I ⊕ I)) (hl : IsMixedDerivativeWord l) :=
      norm_localSymbol_derivatives_le w hw ha hM hK₀ hK p x l hl
    have h0 := hh [] (by simp [IsMixedDerivativeWord])
    have h1 (i : I) : ‖FourierSchwartz.listDeriv (firstWord i) f x‖ ≤ 16 * M * K := by
      rw [← directionalDerivatives_reverse_eq_listDeriv]
      exact hh [.inl i, .inl i] (by simp [IsMixedDerivativeWord, List.countP_cons])
    have h2 (j : I) : ‖FourierSchwartz.listDeriv (secondWord j) f x‖ ≤ 16 * M * K := by
      rw [← directionalDerivatives_reverse_eq_listDeriv]
      exact hh [.inr j, .inr j] (by simp [IsMixedDerivativeWord, List.countP_cons])
    have h12 (i j : I) :
        ‖FourierSchwartz.listDeriv (firstWord i ++ secondWord j) f x‖ ≤ 16 * M * K := by
      rw [← directionalDerivatives_reverse_eq_listDeriv]
      exact hh [.inr j, .inr j, .inl i, .inl i]
        (by simp [IsMixedDerivativeWord, List.countP_cons])
    refine (norm_helmholtzFst_helmholtzSnd_le f x h0 h1 h2 h12).trans_eq ?_
    dsimp [c]
    ring
  calc
    _ ≤ ∫⁻ x : P, S.indicator (fun _ ↦ ENNReal.ofReal (c * M) ^ 2) x := by
      apply lintegral_mono
      intro x
      change ‖helmholtzFst (helmholtzSnd f) x‖ₑ ^ 2 ≤
        S.indicator (fun _ ↦ ENNReal.ofReal (c * M) ^ 2) x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, ← ofReal_norm]
        exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (hpt x)) 2
      · simp [Set.indicator_of_notMem hx, hzero x hx]
    _ = _ := by
      rw [lintegral_indicator hSc.isClosed.measurableSet, lintegral_const,
        Measure.restrict_apply_univ, ENNReal.ofReal_mul hc]
      dsimp [D]
      rw [mul_pow, mul_pow, mul_pow, VolterraKernel.rpow_half_pow_two]
      ac_rfl

end Blocks

end PDEResLib
