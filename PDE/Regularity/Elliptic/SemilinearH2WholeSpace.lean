import PDE.FunctionSpaces.SobolevSpace.TangentialDifferenceQuotientW0
import PDE.FunctionSpaces.SobolevSpace.HkSpaces

/-!
# `H²` regularity for `−Δu + b(u) = f` on `ℝᵈ` by difference quotients

Let `u ∈ W^{1,2}(ℝᵈ)` have compact support and be a weak solution of the semilinear equation

  `−Δu + b(u) = f  in ℝᵈ`,   `f ∈ L²(ℝᵈ)`,  `b : ℝ → ℝ` nondecreasing with `b(u) ∈ L²`,

in the sense that `Σⱼ ∫ ∂ⱼu ∂ⱼv + ∫ b(u) v = ∫ f v` for every compactly supported
`v ∈ W^{1,2}(ℝᵈ)` (`IsWeakSolutionSemilinear`). Then `u ∈ W^{2,2}(ℝᵈ)`
(`mem_W22_of_isWeakSolutionSemilinear`), with the uniform bound
`‖D_k^h ∂ⱼu‖_{L²} ≤ ‖f‖_{L²}` (`eLpNorm_diffQuot_weakDeriv_le`).

Proof (Evans §6.3.1, Theorem 1, without cutoff): test with `v = −D_k^{−h} D_k^h u`
(a compactly supported `W^{1,2}` function). Discrete integration by parts
(`integral_diffQuot_mul_L2`) turns the identity into

  `Σⱼ ‖D_k^h ∂ⱼu‖² + ∫ D_k^h(b(u)) D_k^h u = −∫ f D_k^{−h} D_k^h u`;

the middle term is `≥ 0` by monotonicity of `b`, and
`|∫ f D_k^{−h}D_k^h u| ≤ ‖f‖ ‖D_k^{−h} D_k^h u‖ ≤ ‖f‖ ‖∂_k D_k^h u‖ = ‖f‖ ‖D_k^h ∂_k u‖`
(`WkpU.eLpNorm_diffQuot_le`). Hence `Σⱼ ‖D_k^h ∂ⱼu‖² ≤ ‖f‖²`. Bounded difference quotients give
weak derivatives in `L²` (`exists_mem_WkpU_of_diffQuot_seq_bounded`), so every `∂ⱼu ∈ W^{1,2}`,
and iterating weak derivatives (`mem_WkpU_two_of_weakDeriv_mem`) yields `u ∈ W^{2,2}(ℝᵈ)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

/-! ## Difference quotients of `L²` functions -/

section L2

variable {k : Fin d}

/-- `D_k^h g ∈ L²(ℝᵈ)` for `g ∈ L²(ℝᵈ)`. -/
theorem memLp_diffQuot {g : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 (μU d Set.univ)) (h : ℝ) :
    MemLp (diffQuot h k g) 2 (μU d Set.univ) := by
  have hmp := (isTranslationInvariant_univ k).measurePreserving MeasurableSet.univ h
  have h1 : MemLp (fun x => g (x + Pi.single k h)) 2 (μU d Set.univ) :=
    hg.comp_measurePreserving hmp
  have h2 := (h1.sub hg).const_mul h⁻¹
  exact h2

/-- **Discrete integration by parts** (integrability form): `∫ D_k^h g · w = −∫ g · D_k^{−h} w`
whenever `g · w` and `g · w(· − h eₖ)` are integrable (the third product `g(· + h eₖ) · w` is then
integrable by translation invariance). -/
theorem integral_diffQuot_mul_of_integrable {g w : (Fin d → ℝ) → ℝ} (h : ℝ)
    (hi1 : Integrable (fun x => g x * w x) (μU d Set.univ))
    (hi2 : Integrable (fun x => g x * w (x + Pi.single k (-h))) (μU d Set.univ)) :
    ∫ x, diffQuot h k g x * w x ∂(μU d Set.univ)
      = -∫ x, g x * diffQuot (-h) k w x ∂(μU d Set.univ) := by
  set μ := μU d Set.univ with hμ
  have hinv := isTranslationInvariant_univ (d := d) k
  have hi3 : Integrable (fun x => g (x + Pi.single k h) * w x) μ := by
    have := hinv.integrable_comp MeasurableSet.univ h hi2
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have hcv : ∫ x, g (x + Pi.single k h) * w x ∂μ = ∫ x, g x * w (x + Pi.single k (-h)) ∂μ := by
    have := hinv.integral_comp MeasurableSet.univ h (fun x => g x * w (x + Pi.single k (-h)))
    rw [← this]
    congr 1; funext x
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have e1 : ∫ x, diffQuot h k g x * w x ∂μ
      = h⁻¹ * ∫ x, g (x + Pi.single k h) * w x ∂μ - h⁻¹ * ∫ x, g x * w x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi3.const_mul _) (hi1.const_mul _)]
    congr 1; funext x; simp only [diffQuot]; ring
  have e2 : ∫ x, g x * diffQuot (-h) k w x ∂μ
      = (-h)⁻¹ * ∫ x, g x * w (x + Pi.single k (-h)) ∂μ - (-h)⁻¹ * ∫ x, g x * w x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi2.const_mul _) (hi1.const_mul _)]
    congr 1; funext x; simp only [diffQuot]; ring
  rw [e1, e2, hcv]
  ring

/-- **Discrete integration by parts in `L²(ℝᵈ)`**: `∫ D_k^h g · w = −∫ g · D_k^{−h} w`. -/
theorem integral_diffQuot_mul_L2 {g w : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 (μU d Set.univ))
    (hw : MemLp w 2 (μU d Set.univ)) (h : ℝ) :
    ∫ x, diffQuot h k g x * w x ∂(μU d Set.univ)
      = -∫ x, g x * diffQuot (-h) k w x ∂(μU d Set.univ) :=
  integral_diffQuot_mul_of_integrable h (hg.integrable_mul hw)
    (hg.integrable_mul (hw.comp_measurePreserving
      ((isTranslationInvariant_univ k).measurePreserving MeasurableSet.univ (-h))))

/-- `D_k^h` respects a.e. equality. -/
theorem diffQuot_congr_ae {g g' : (Fin d → ℝ) → ℝ} (hgg' : g =ᵐ[μU d Set.univ] g') (h : ℝ) :
    diffQuot h k g =ᵐ[μU d Set.univ] diffQuot h k g' := by
  have hmp := (isTranslationInvariant_univ k).measurePreserving MeasurableSet.univ h
  have h1 : (fun x => g (x + Pi.single k h)) =ᵐ[μU d Set.univ] fun x => g' (x + Pi.single k h) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hgg'
  filter_upwards [hgg', h1] with x hx hx1
  simp only [diffQuot, hx, hx1]

/-- Monotone `b`: `(b s − b t)(s − t) ≥ 0`. -/
theorem mul_nonneg_of_monotone {b : ℝ → ℝ} (hb : Monotone b) (s t : ℝ) :
    0 ≤ (b s - b t) * (s - t) := by
  rcases le_total s t with hst | hts
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hb hst]) (by linarith)
  · exact mul_nonneg (by linarith [hb hts]) (by linarith)

/-- Pointwise: `D_k^h(b ∘ u) · D_k^h u ≥ 0` for nondecreasing `b`. -/
theorem diffQuot_comp_mul_diffQuot_nonneg {b : ℝ → ℝ} (hb : Monotone b) (u : (Fin d → ℝ) → ℝ)
    (h : ℝ) (x : Fin d → ℝ) :
    0 ≤ diffQuot h k (fun y => b (u y)) x * diffQuot h k u x := by
  simp only [diffQuot]
  have := mul_nonneg_of_monotone hb (u (x + Pi.single k h)) (u x)
  calc (0 : ℝ) ≤ (h⁻¹) ^ 2 * ((b (u (x + Pi.single k h)) - b (u x)) * (u (x + Pi.single k h) - u x)) :=
        mul_nonneg (sq_nonneg _) this
    _ = h⁻¹ * (b (u (x + Pi.single k h)) - b (u x)) * (h⁻¹ * (u (x + Pi.single k h) - u x)) := by
        ring

end L2

/-! ## Compact support (a.e.) -/

/-- `v` vanishes a.e. outside a compact set. -/
def AEZeroOutsideCompact (v : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ K : Set (Fin d → ℝ), IsCompact K ∧ ∀ᵐ x ∂(μU d Set.univ), x ∉ K → v x = 0

theorem AEZeroOutsideCompact.congr {v v' : (Fin d → ℝ) → ℝ} (hv : AEZeroOutsideCompact v)
    (hvv' : v =ᵐ[μU d Set.univ] v') : AEZeroOutsideCompact v' := by
  obtain ⟨K, hK, hv⟩ := hv
  refine ⟨K, hK, ?_⟩
  filter_upwards [hv, hvv'] with x hx hx'
  intro hxK
  rw [← hx']; exact hx hxK

/-- Difference quotients preserve a.e. compact support. -/
theorem AEZeroOutsideCompact.diffQuot {k : Fin d} {v : (Fin d → ℝ) → ℝ}
    (hv : AEZeroOutsideCompact v) (h : ℝ) : AEZeroOutsideCompact (diffQuot h k v) := by
  obtain ⟨K, hK, hv⟩ := hv
  have hmp := (isTranslationInvariant_univ k).measurePreserving MeasurableSet.univ h
  have hK' : IsCompact ((fun x : Fin d → ℝ => x + Pi.single k h) ⁻¹' K) :=
    (Homeomorph.addRight (Pi.single k h : Fin d → ℝ)).isCompact_preimage.mpr hK
  refine ⟨K ∪ (fun x : Fin d → ℝ => x + Pi.single k h) ⁻¹' K, hK.union hK', ?_⟩
  have hv' : ∀ᵐ x ∂(μU d Set.univ), x + Pi.single k h ∉ K → v (x + Pi.single k h) = 0 :=
    hmp.quasiMeasurePreserving.tendsto_ae.eventually hv
  filter_upwards [hv, hv'] with x hx hx'
  intro hxK
  have h1 : x ∉ K := fun h => hxK (Or.inl h)
  have h2 : x + Pi.single k h ∉ K := fun h => hxK (Or.inr h)
  show h⁻¹ * (v (x + Pi.single k h) - v x) = 0
  rw [hx h1, hx' h2, sub_zero, mul_zero]

/-! ## `W^{2,2}` from first derivatives in `W^{1,2}` -/

/-- The first weak derivative `∂ⱼu` of `u ∈ W^{1,p}(U)` as an element of `L¹_loc(U)`. -/
noncomputable def WkpU.firstDerivLoc {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    (u : WkpU d 1 p U hU) (j : Fin d) : Lp_locU d 1 U :=
  WeakmultiderivU U u.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv u 1 le_rfl _)

theorem WkpU.firstDerivLoc_coe {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    (u : WkpU d 1 p U hU) (j : Fin d) :
    ((WkpU.firstDerivLoc u j : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)
      = (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) := rfl

theorem WkpU.firstDerivLoc_memLp {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    (u : WkpU d 1 p U hU) (j : Fin d) :
    MemLp ((WkpU.firstDerivLoc u j : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) p (μU d U) :=
  WkpU.weakDeriv_memLp u 1 le_rfl _

theorem WkpU.isWeakMultiDerivU_firstDerivLoc {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    (u : WkpU d 1 p U hU) (j : Fin d) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => j) u.val (WkpU.firstDerivLoc u j) :=
  WeakmultiderivU_spec U u.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv u 1 le_rfl _)

/-- If `u ∈ W^{1,2}(U)` and each first weak derivative `∂ⱼu` lies in `W^{1,2}(U)`, then
`u ∈ W^{2,2}(U)`: the second weak derivative in the directions `(j, k)` is `∂ₖ(∂ⱼu)`. -/
theorem mem_WkpU_two_of_firstDerivLoc_mem {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : WkpU d 1 2 U hU)
    (hder : ∀ j, WkpU.firstDerivLoc u j ∈ WkpU d 1 2 U hU) :
    u.val ∈ WkpU d 2 2 U hU := by
  refine ⟨WkpU.memLp u, fun n hn s => ?_⟩
  rcases Nat.lt_or_ge (n : ℕ) 2 with hlt | hge
  · -- order one: from `u ∈ W^{1,2}`
    have hn1 : n ≤ 1 := by
      have := n.pos
      have : (n : ℕ) ≤ 1 := by omega
      exact_mod_cast this
    exact u.property.2 n hn1 s
  · -- order two
    have hn2 : (n : ℕ) = 2 := le_antisymm (by exact_mod_cast hn) hge
    have hn2' : n = 2 := PNat.eq hn2
    subst hn2'
    set j := s ⟨0, by norm_num⟩ with hj
    set kk := s ⟨1, by norm_num⟩ with hk
    set Dj : WkpU d 1 2 U hU := ⟨WkpU.firstDerivLoc u j, hder j⟩ with hDj
    set w : Lp_locU d 1 U := WkpU.firstDerivLoc Dj kk with hw
    have hwmem : MemLp (w : (Fin d → ℝ) → ℝ) 2 (μU d U) := WkpU.firstDerivLoc_memLp Dj kk
    have hIs : IsWeakMultiDerivU U s u.val w := by
      rw [isWeakMultiDerivU_iff]
      intro ψ hψ
      set χ : (Fin d → ℝ) → ℝ := fun y => fderiv ℝ ψ y (Pi.single kk 1) with hχ
      have e0 : ∀ x, iteratedFDeriv ℝ 1 ψ x (unitSeq fun _ : Fin 1 => kk) = χ x := by
        intro x; simp [iteratedFDeriv_one_apply, unitSeq, hχ]
      have hχmem : χ ∈ Cc_inftyU d U := by
        have := FderivCcinfty (fun _ : Fin 1 => kk) hψ
        have e : (fun x => iteratedFDeriv ℝ 1 ψ x (unitSeq fun _ : Fin 1 => kk)) = χ := funext e0
        rwa [e] at this
      have h1 := (isWeakMultiDerivU_iff.mp (WkpU.isWeakMultiDerivU_firstDerivLoc u j)) χ hχmem
      have h2 := (isWeakMultiDerivU_iff.mp (WkpU.isWeakMultiDerivU_firstDerivLoc Dj kk)) ψ hψ
      -- `∂²ψ(e_{s0}, e_{s1}) = ∂_{s0} χ`
      have key : ∀ x, iteratedFDeriv ℝ ((2 : ℕ+) : ℕ) ψ x (unitSeq s)
          = iteratedFDeriv ℝ 1 χ x (unitSeq fun _ : Fin 1 => j) := by
        intro x
        show iteratedFDeriv ℝ (1 + 1) ψ x (unitSeq s) = _
        rw [iteratedFDeriv_succ_apply_right' hψ.2.2 1 x, iteratedFDeriv_one_apply,
          iteratedFDeriv_one_apply]
        simp only [unitSeq, Fin.init, hχ, hj, hk]
        rfl
      simp only [key, e0] at h1 h2 ⊢
      rw [h1]
      simp only [pow_one, smul_eq_mul] at h2 ⊢
      have h2' : ∫ x, ((WkpU.firstDerivLoc u j : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x * χ x ∂(μU d U)
          = -1 * ∫ x, ψ x * (w : (Fin d → ℝ) → ℝ) x ∂(μU d U) := h2
      have hcomm : ∫ x, χ x * ((WkpU.firstDerivLoc u j : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x ∂(μU d U)
          = ∫ x, ((WkpU.firstDerivLoc u j : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x * χ x ∂(μU d U) := by
        congr 1; funext x; ring
      rw [hcomm, h2']
      have h22 : ((2 : ℕ+) : ℕ) = 2 := rfl
      rw [h22]
      ring
    refine ⟨⟨w, hIs⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU s u.val ⟨w, hIs⟩ w hIs
    exact (memLp_congr_ae huniq).mpr hwmem

/-! ## Weak solutions of `−Δu + b(u) = f` on `ℝᵈ` -/

section Semilinear

/-- The `j`-th weak partial derivative of `u ∈ W^{1,2}(ℝᵈ)`, as a function. -/
noncomputable def wd (u : WkpU d 1 2 Set.univ isOpen_univ) (j : Fin d) : (Fin d → ℝ) → ℝ :=
  (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)

theorem memLp_wd (u : WkpU d 1 2 Set.univ isOpen_univ) (j : Fin d) :
    MemLp (wd u j) 2 (μU d Set.univ) :=
  WkpU.weakDeriv_memLp u 1 le_rfl _

/-- **Weak solution of `−Δu + b(u) = f` in `ℝᵈ`** (with compact support): `u ∈ W^{1,2}(ℝᵈ)`
vanishes a.e. outside a compact set, `b(u) ∈ L²(ℝᵈ)` (so that the formulation makes sense), and
`Σⱼ ∫ ∂ⱼu ∂ⱼv + ∫ b(u) v = ∫ f v` for every compactly supported `v ∈ W^{1,2}(ℝᵈ)`. -/
structure IsWeakSolutionSemilinear (b : ℝ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (u : WkpU d 1 2 Set.univ isOpen_univ) : Prop where
  supp : AEZeroOutsideCompact (u : (Fin d → ℝ) → ℝ)
  bu_memLp : MemLp (fun x => b (u x)) 2 (μU d Set.univ)
  eq : ∀ v : WkpU d 1 2 Set.univ isOpen_univ, AEZeroOutsideCompact (v : (Fin d → ℝ) → ℝ) →
    (∑ j, ∫ x, wd u j x * wd v j x ∂(μU d Set.univ))
      + ∫ x, b (u x) * v x ∂(μU d Set.univ) = ∫ x, f x * v x ∂(μU d Set.univ)

/-- **Weak solution of `−Δu + b(u) = f` in `ℝᵈ`** (compact support, minimal integrability):
`u ∈ W^{1,2}(ℝᵈ)` vanishes a.e. outside a compact set and, for every compactly supported
`v ∈ W^{1,2}(ℝᵈ)`, the product `b(u) v` is integrable — exactly what the textbook weak
formulation presupposes in order for `∫ b(u) v` to be meaningful — and
`Σⱼ ∫ ∂ⱼu ∂ⱼv + ∫ b(u) v = ∫ f v`. `IsWeakSolutionSemilinear` (`b(u) ∈ L²`) is a special case
(`IsWeakSolutionSemilinear.toMin`). -/
structure IsWeakSolutionSemilinearMin (b : ℝ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (u : WkpU d 1 2 Set.univ isOpen_univ) : Prop where
  supp : AEZeroOutsideCompact (u : (Fin d → ℝ) → ℝ)
  bu_integrable : ∀ v : WkpU d 1 2 Set.univ isOpen_univ,
    AEZeroOutsideCompact (v : (Fin d → ℝ) → ℝ) →
    Integrable (fun x => b (u x) * v x) (μU d Set.univ)
  eq : ∀ v : WkpU d 1 2 Set.univ isOpen_univ, AEZeroOutsideCompact (v : (Fin d → ℝ) → ℝ) →
    (∑ j, ∫ x, wd u j x * wd v j x ∂(μU d Set.univ))
      + ∫ x, b (u x) * v x ∂(μU d Set.univ) = ∫ x, f x * v x ∂(μU d Set.univ)

variable {b : ℝ → ℝ} {f : (Fin d → ℝ) → ℝ} {u : WkpU d 1 2 Set.univ isOpen_univ}

/-- `b(u) ∈ L²` makes `b(u) v` integrable for every `v ∈ W^{1,2}(ℝᵈ)`. -/
theorem IsWeakSolutionSemilinear.toMin (hu : IsWeakSolutionSemilinear b f u) :
    IsWeakSolutionSemilinearMin b f u where
  supp := hu.supp
  bu_integrable v _ := hu.bu_memLp.integrable_mul (WkpU.memLp v)
  eq := hu.eq

/-- The a.e. compact-support notion, with Lebesgue measure. -/
theorem aeZeroOutsideCompact_iff_volume {v : (Fin d → ℝ) → ℝ} :
    AEZeroOutsideCompact v ↔
      ∃ K : Set (Fin d → ℝ), IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → v x = 0 := by
  unfold AEZeroOutsideCompact
  rw [muU_univ_eq_volume]

/-- `L²`-norm as a real number. -/
noncomputable abbrev l2norm (g : (Fin d → ℝ) → ℝ) : ℝ := (eLpNorm g 2 (μU d Set.univ)).toReal

theorem l2norm_sq {g : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 (μU d Set.univ)) :
    l2norm g ^ 2 = ∫ x, g x * g x ∂(μU d Set.univ) := by
  rw [← eLpNorm_sq_toReal_mul g hg, ← ENNReal.toReal_rpow, Real.rpow_two]

theorem l2norm_nonneg (g : (Fin d → ℝ) → ℝ) : 0 ≤ l2norm g := ENNReal.toReal_nonneg

/-- Cauchy–Schwarz: `|∫ f g| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem abs_integral_mul_le_l2norm {f g : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (μU d Set.univ))
    (hg : MemLp g 2 (μU d Set.univ)) :
    |∫ x, f x * g x ∂(μU d Set.univ)| ≤ l2norm f * l2norm g := by
  have hinner : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂(μU d Set.univ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp only [RCLike.inner_apply, RCLike.conj_to_real, hx, hy]
    ring
  rw [← hinner]
  have h := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [Lp.norm_toLp, Lp.norm_toLp] at h
  exact h

set_option maxHeartbeats 800000 in
/-- **Uniform bound on the difference quotients of `∇u`**: for a weak solution and every
`h ≠ 0`, `Σⱼ ∫ (D_k^h ∂ⱼu)² ≤ ‖f‖²_{L²}`. -/
theorem sum_integral_sq_diffQuot_wd_le_min (hb : Monotone b) (hf : MemLp f 2 (μU d Set.univ))
    (hu : IsWeakSolutionSemilinearMin b f u) (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    ∑ j, ∫ x, diffQuot h k (wd u j) x * diffQuot h k (wd u j) x ∂(μU d Set.univ)
      ≤ l2norm f ^ 2 := by
  have hinv := isTranslationInvariant_univ (d := d) k
  -- the test function `v = D_k^{−h} D_k^h u`
  set dq := diffQuotWkpU isOpen_univ hinv h u with hdq
  set v := diffQuotWkpU isOpen_univ hinv (-h) dq with hv
  have hdq_coe : ⇑dq =ᵐ[μU d Set.univ] diffQuot h k (u : (Fin d → ℝ) → ℝ) :=
    diffQuotWkpU_coe isOpen_univ hinv h u
  have hdq_wd : ∀ j, wd dq j =ᵐ[μU d Set.univ] diffQuot h k (wd u j) := fun j =>
    weakDeriv_diffQuotWkpU_ae isOpen_univ hinv h u 1 le_rfl (fun _ => j)
  have hv_coe : ⇑v =ᵐ[μU d Set.univ] diffQuot (-h) k (diffQuot h k (u : (Fin d → ℝ) → ℝ)) :=
    (diffQuotWkpU_coe isOpen_univ hinv (-h) dq).trans (diffQuot_congr_ae hdq_coe (-h))
  have hv_wd : ∀ j, wd v j =ᵐ[μU d Set.univ] diffQuot (-h) k (diffQuot h k (wd u j)) := fun j =>
    (weakDeriv_diffQuotWkpU_ae isOpen_univ hinv (-h) dq 1 le_rfl (fun _ => j)).trans
      (diffQuot_congr_ae (hdq_wd j) (-h))
  have hv_supp : AEZeroOutsideCompact (v : (Fin d → ℝ) → ℝ) :=
    ((hu.supp.diffQuot h).diffQuot (-h)).congr hv_coe.symm
  have heq := hu.eq v hv_supp
  -- `L²` memberships
  have hu2 : MemLp (u : (Fin d → ℝ) → ℝ) 2 (μU d Set.univ) := WkpU.memLp u
  have hDu : MemLp (diffQuot h k (u : (Fin d → ℝ) → ℝ)) 2 (μU d Set.univ) := memLp_diffQuot hu2 h
  have hG : MemLp (diffQuot (-h) k (diffQuot h k (u : (Fin d → ℝ) → ℝ))) 2 (μU d Set.univ) :=
    memLp_diffQuot hDu (-h)
  have hp : ∀ j, MemLp (wd u j) 2 (μU d Set.univ) := memLp_wd u
  have hDp : ∀ j, MemLp (diffQuot h k (wd u j)) 2 (μU d Set.univ) := fun j => memLp_diffQuot (hp j) h
  -- integrability of the nonlinear term against `D_k^h u` and `D_k^{−h} u`
  have hi1 : Integrable (fun x => b (u x) * diffQuot h k (u : (Fin d → ℝ) → ℝ) x)
      (μU d Set.univ) := by
    have := hu.bu_integrable dq ((hu.supp.diffQuot h).congr hdq_coe.symm)
    refine this.congr ?_
    filter_upwards [hdq_coe] with x hx
    simp only [hx]
  have hi2 : Integrable
      (fun x => b (u x) * diffQuot h k (u : (Fin d → ℝ) → ℝ) (x + Pi.single k (-h)))
      (μU d Set.univ) := by
    have hdq'_coe : ⇑(diffQuotWkpU isOpen_univ hinv (-h) u)
        =ᵐ[μU d Set.univ] diffQuot (-h) k (u : (Fin d → ℝ) → ℝ) :=
      diffQuotWkpU_coe isOpen_univ hinv (-h) u
    have := hu.bu_integrable (diffQuotWkpU isOpen_univ hinv (-h) u)
      ((hu.supp.diffQuot (-h)).congr hdq'_coe.symm)
    refine this.congr ?_
    filter_upwards [hdq'_coe] with x hx
    simp only [hx, diffQuot, add_single_add_single, neg_add_cancel, Pi.single_zero, add_zero]
    ring
  -- rewrite the three terms of the tested identity
  have hT1 : ∀ j, ∫ x, wd u j x * wd v j x ∂(μU d Set.univ)
      = -∫ x, diffQuot h k (wd u j) x * diffQuot h k (wd u j) x ∂(μU d Set.univ) := by
    intro j
    have e : ∫ x, wd u j x * wd v j x ∂(μU d Set.univ)
        = ∫ x, wd u j x * diffQuot (-h) k (diffQuot h k (wd u j)) x ∂(μU d Set.univ) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_wd j] with x hx
      rw [hx]
    rw [e, ← neg_neg (∫ x, wd u j x * _ ∂(μU d Set.univ)), ← integral_diffQuot_mul_L2 (hp j) (hDp j) h]
  have hT2 : ∫ x, b (u x) * v x ∂(μU d Set.univ)
      = -∫ x, diffQuot h k (fun y => b (u y)) x * diffQuot h k (u : (Fin d → ℝ) → ℝ) x ∂(μU d Set.univ) := by
    have e : ∫ x, b (u x) * v x ∂(μU d Set.univ)
        = ∫ x, b (u x) * diffQuot (-h) k (diffQuot h k (u : (Fin d → ℝ) → ℝ)) x ∂(μU d Set.univ) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_coe] with x hx
      rw [hx]
    rw [e, ← neg_neg (∫ x, b (u x) * _ ∂(μU d Set.univ)), ← integral_diffQuot_mul_of_integrable h hi1 hi2]
  have hT3 : ∫ x, f x * v x ∂(μU d Set.univ)
      = ∫ x, f x * diffQuot (-h) k (diffQuot h k (u : (Fin d → ℝ) → ℝ)) x ∂(μU d Set.univ) := by
    refine integral_congr_ae ?_
    filter_upwards [hv_coe] with x hx
    rw [hx]
  simp only [hT1, hT2, hT3, Finset.sum_neg_distrib] at heq
  -- the monotone term is nonnegative
  have hN : 0 ≤ ∫ x, diffQuot h k (fun y => b (u y)) x * diffQuot h k (u : (Fin d → ℝ) → ℝ) x ∂(μU d Set.univ) :=
    integral_nonneg fun x => diffQuot_comp_mul_diffQuot_nonneg hb _ h x
  set S := ∑ j, ∫ x, diffQuot h k (wd u j) x * diffQuot h k (wd u j) x ∂(μU d Set.univ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => integral_nonneg fun x => mul_self_nonneg _
  -- Cauchy–Schwarz and the difference-quotient bound
  set G := diffQuot (-h) k (diffQuot h k (u : (Fin d → ℝ) → ℝ)) with hGdef
  have hCS : |∫ x, f x * G x ∂(μU d Set.univ)| ≤ l2norm f * l2norm G := abs_integral_mul_le_l2norm hf hG
  have hGle : l2norm G ≤ l2norm (diffQuot h k (wd u k)) := by
    have h1 := WkpU.eLpNorm_diffQuot_le (p := 2) (by norm_num) hinv dq (neg_ne_zero.mpr hh)
    have e1 : eLpNorm G 2 (μU d Set.univ) = eLpNorm (diffQuot (-h) k (dq : (Fin d → ℝ) → ℝ)) 2 (μU d Set.univ) :=
      eLpNorm_congr_ae (diffQuot_congr_ae hdq_coe (-h)).symm
    have e2 : eLpNorm (WkpU.weakDeriv dq 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) 2 (μU d Set.univ)
        = eLpNorm (diffQuot h k (wd u k)) 2 (μU d Set.univ) := eLpNorm_congr_ae (hdq_wd k)
    have : eLpNorm G 2 (μU d Set.univ) ≤ eLpNorm (diffQuot h k (wd u k)) 2 (μU d Set.univ) := by
      rw [e1, ← e2]; exact h1
    exact ENNReal.toReal_mono (hDp k).eLpNorm_ne_top this
  have hkS : l2norm (diffQuot h k (wd u k)) ^ 2 ≤ S := by
    rw [l2norm_sq (hDp k)]
    exact Finset.single_le_sum (f := fun j => ∫ x, diffQuot h k (wd u j) x * diffQuot h k (wd u j) x ∂(μU d Set.univ))
      (fun j _ => integral_nonneg fun x => mul_self_nonneg _) (Finset.mem_univ k)
  have hkS' : l2norm (diffQuot h k (wd u k)) ≤ Real.sqrt S := by
    rw [← Real.sqrt_sq (l2norm_nonneg _)]
    exact Real.sqrt_le_sqrt hkS
  -- `S ≤ ‖f‖ √S`
  have hmain : S ≤ l2norm f * Real.sqrt S := by
    have h1 : S = -(∫ x, f x * G x ∂(μU d Set.univ)) - ∫ x, diffQuot h k (fun y => b (u y)) x *
        diffQuot h k (u : (Fin d → ℝ) → ℝ) x ∂(μU d Set.univ) := by linarith
    calc S ≤ -(∫ x, f x * G x ∂(μU d Set.univ)) := by linarith
      _ ≤ |∫ x, f x * G x ∂(μU d Set.univ)| := neg_le_abs _
      _ ≤ l2norm f * l2norm G := hCS
      _ ≤ l2norm f * Real.sqrt S :=
          mul_le_mul_of_nonneg_left (hGle.trans hkS') (l2norm_nonneg f)
  -- conclude `S ≤ ‖f‖²`
  have hsqS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
  rcases eq_or_lt_of_le (Real.sqrt_nonneg S) with h0 | hpos
  · have : S = 0 := by rw [← hsqS, ← h0]; ring
    rw [this]; positivity
  · have h2 : Real.sqrt S ≤ l2norm f := by
      have : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * l2norm f := by
        calc Real.sqrt S * Real.sqrt S = S := by rw [← sq, hsqS]
          _ ≤ l2norm f * Real.sqrt S := hmain
          _ = Real.sqrt S * l2norm f := by ring
      exact le_of_mul_le_mul_left this hpos
    calc S = Real.sqrt S ^ 2 := hsqS.symm
      _ ≤ l2norm f ^ 2 := by gcongr

/-- `Σⱼ ∫ (D_k^h ∂ⱼu)² ≤ ‖f‖²_{L²}` for a weak solution with `b(u) ∈ L²`. -/
theorem sum_integral_sq_diffQuot_wd_le (hb : Monotone b) (hf : MemLp f 2 (μU d Set.univ))
    (hu : IsWeakSolutionSemilinear b f u) (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    ∑ j, ∫ x, diffQuot h k (wd u j) x * diffQuot h k (wd u j) x ∂(μU d Set.univ)
      ≤ l2norm f ^ 2 :=
  sum_integral_sq_diffQuot_wd_le_min hb hf hu.toMin k hh

/-- `‖D_k^h ∂ⱼu‖_{L²} ≤ ‖f‖_{L²}` for every `j`, `k` and `h ≠ 0` (minimal integrability). -/
theorem eLpNorm_diffQuot_wd_le_min (hb : Monotone b) (hf : MemLp f 2 (μU d Set.univ))
    (hu : IsWeakSolutionSemilinearMin b f u) (j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (diffQuot h k (wd u j)) 2 (μU d Set.univ) ≤ eLpNorm f 2 (μU d Set.univ) := by
  have hDp : MemLp (diffQuot h k (wd u j)) 2 (μU d Set.univ) := memLp_diffQuot (memLp_wd u j) h
  have hS := sum_integral_sq_diffQuot_wd_le_min hb hf hu k hh
  have hj : ∫ x, diffQuot h k (wd u j) x * diffQuot h k (wd u j) x ∂(μU d Set.univ)
      ≤ ∑ i, ∫ x, diffQuot h k (wd u i) x * diffQuot h k (wd u i) x ∂(μU d Set.univ) :=
    Finset.single_le_sum
      (f := fun i => ∫ x, diffQuot h k (wd u i) x * diffQuot h k (wd u i) x ∂(μU d Set.univ))
      (fun i _ => integral_nonneg fun x => mul_self_nonneg _) (Finset.mem_univ j)
  have hsq : l2norm (diffQuot h k (wd u j)) ^ 2 ≤ l2norm f ^ 2 := by
    rw [l2norm_sq hDp]; exact hj.trans hS
  have hle : l2norm (diffQuot h k (wd u j)) ≤ l2norm f :=
    (pow_le_pow_iff_left₀ (l2norm_nonneg _) (l2norm_nonneg _) two_ne_zero).mp hsq
  exact (ENNReal.toReal_le_toReal hDp.eLpNorm_ne_top hf.eLpNorm_ne_top).mp hle

/-- `‖D_k^h ∂ⱼu‖_{L²} ≤ ‖f‖_{L²}` for every `j`, `k` and `h ≠ 0`. -/
theorem eLpNorm_diffQuot_wd_le (hb : Monotone b) (hf : MemLp f 2 (μU d Set.univ))
    (hu : IsWeakSolutionSemilinear b f u) (j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (diffQuot h k (wd u j)) 2 (μU d Set.univ) ≤ eLpNorm f 2 (μU d Set.univ) :=
  eLpNorm_diffQuot_wd_le_min hb hf hu.toMin j k hh

/-- **`H²` regularity** (minimal integrability): a compactly supported weak solution
`u ∈ W^{1,2}(ℝᵈ)` of `−Δu + b(u) = f` with `b` nondecreasing and `f ∈ L²(ℝᵈ)` belongs to
`W^{2,2}(ℝᵈ)`. -/
theorem mem_W22_of_isWeakSolutionSemilinearMin (hb : Monotone b) (hf : MemLp f 2 (μU d Set.univ))
    (hu : IsWeakSolutionSemilinearMin b f u) :
    u.val ∈ WkpU d 2 2 Set.univ isOpen_univ := by
  refine mem_WkpU_two_of_firstDerivLoc_mem u fun j => ?_
  refine exists_mem_WkpU_of_diffQuot_seq_bounded (WkpU.firstDerivLoc u j)
    (WkpU.firstDerivLoc_memLp u j) fun k => ⟨l2norm f, fun n => ?_⟩
  rw [WkpU.firstDerivLoc_coe]
  have hh : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
  have := eLpNorm_diffQuot_wd_le_min hb hf hu j k hh
  rwa [ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

/-- **`H²` regularity**: a compactly supported weak solution `u ∈ W^{1,2}(ℝᵈ)` of
`−Δu + b(u) = f` with `b` nondecreasing and `f ∈ L²(ℝᵈ)` belongs to `W^{2,2}(ℝᵈ)`. -/
theorem mem_W22_of_isWeakSolutionSemilinear (hb : Monotone b) (hf : MemLp f 2 (μU d Set.univ))
    (hu : IsWeakSolutionSemilinear b f u) :
    u.val ∈ WkpU d 2 2 Set.univ isOpen_univ :=
  mem_W22_of_isWeakSolutionSemilinearMin hb hf hu.toMin

/-! ### The textbook weak formulation on `ℝᵈ` (Lebesgue measure, all `H¹` test functions)

In PDE sources the weak formulation of `−Δu + b(u) = f` in `ℝᵈ` is written with Lebesgue measure,
with the gradient pairing `∫ Du·Dv = ∫ Σⱼ ∂ⱼu ∂ⱼv`, and for **every** test function
`v ∈ H¹(ℝᵈ)`. Such a solution is in particular an `IsWeakSolutionSemilinear` (fewer test functions
are required there), so the `H²`-regularity theorem applies. -/

/-- `∂ⱼu ∂ⱼv` is Lebesgue integrable for `u, v ∈ W^{1,2}(ℝᵈ)`. -/
theorem integrable_wd_mul_wd (u v : WkpU d 1 2 Set.univ isOpen_univ) (j : Fin d) :
    Integrable (fun x => wd u j x * wd v j x) volume :=
  ((memLp_wd u j).integrable_mul (memLp_wd v j)).mono_measure (le_of_eq muU_univ_eq_volume.symm)

/-- `∫ Σⱼ ∂ⱼu ∂ⱼv = Σⱼ ∫ ∂ⱼu ∂ⱼv` for `u, v ∈ W^{1,2}(ℝᵈ)`. -/
theorem integral_sum_wd_mul_wd (u v : WkpU d 1 2 Set.univ isOpen_univ) :
    ∫ x, ∑ j, wd u j x * wd v j x = ∑ j, ∫ x, wd u j x * wd v j x :=
  integral_finsetSum _ fun j _ => integrable_wd_mul_wd u v j

/-! ### Textbook weak formulation with compactly supported test functions (Lebesgue measure)

The source formulation of Kentucky-type prelim problems: `∫ Du·Dv + ∫ b(u) v = ∫ f v` for every
compactly supported `v ∈ W^{1,2}(ℝⁿ)`, with the integral `∫ b(u) v` meaningful (`b(u) v ∈ L¹`). -/

/-- **Constructor from the textbook weak formulation with compactly supported test functions**
(Lebesgue measure, gradient pairing `∫ Σⱼ ∂ⱼu ∂ⱼv`, integrability of `b(u) v` as part of the
formulation). -/
theorem IsWeakSolutionSemilinearMin.of_volume
    (hsupp : ∃ K : Set (Fin d → ℝ), IsCompact K ∧
      ∀ᵐ x ∂volume, x ∉ K → (u : (Fin d → ℝ) → ℝ) x = 0)
    (hweak : ∀ v : WkpU d 1 2 Set.univ isOpen_univ,
      (∃ K : Set (Fin d → ℝ), IsCompact K ∧
        ∀ᵐ x ∂volume, x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0) →
      Integrable (fun x => b (u x) * v x) volume ∧
      (∫ x, ∑ j, wd u j x * wd v j x) + ∫ x, b (u x) * v x = ∫ x, f x * v x) :
    IsWeakSolutionSemilinearMin b f u where
  supp := aeZeroOutsideCompact_iff_volume.mpr hsupp
  bu_integrable v hv :=
    ((hweak v (aeZeroOutsideCompact_iff_volume.mp hv)).1).mono_measure
      (le_of_eq muU_univ_eq_volume)
  eq v hv := by
    simp only [integral_muU_univ]
    rw [← integral_sum_wd_mul_wd]
    exact (hweak v (aeZeroOutsideCompact_iff_volume.mp hv)).2

/-- `‖D_k^h ∂ⱼu‖_{L²(ℝᵈ)} ≤ ‖f‖_{L²(ℝᵈ)}` (Lebesgue measure) for `h ≠ 0`. -/
theorem eLpNorm_diffQuot_wd_le_min_volume (hb : Monotone b) (hf : MemLp f 2 volume)
    (hu : IsWeakSolutionSemilinearMin b f u) (j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (diffQuot h k (wd u j)) 2 volume ≤ eLpNorm f 2 volume := by
  have := eLpNorm_diffQuot_wd_le_min hb (hf.mono_measure (le_of_eq muU_univ_eq_volume)) hu j k hh
  rwa [muU_univ_eq_volume] at this

/-- **`H²` regularity, minimal integrability, Lebesgue measure.** -/
theorem mem_W22_of_isWeakSolutionSemilinearMin_volume (hb : Monotone b) (hf : MemLp f 2 volume)
    (hu : IsWeakSolutionSemilinearMin b f u) :
    u.val ∈ WkpU d 2 2 Set.univ isOpen_univ :=
  mem_W22_of_isWeakSolutionSemilinearMin hb (hf.mono_measure (le_of_eq muU_univ_eq_volume)) hu


/-- **Constructor from the textbook weak formulation**: `u ∈ W^{1,2}(ℝᵈ)` vanishing a.e. outside a
compact set, with `b(u) ∈ L²(ℝᵈ)` and `∫ Σⱼ ∂ⱼu ∂ⱼv + ∫ b(u) v = ∫ f v` for **every**
`v ∈ W^{1,2}(ℝᵈ)` (Lebesgue measure), is a weak solution in the sense of
`IsWeakSolutionSemilinear`. -/
theorem IsWeakSolutionSemilinear.of_forall_volume
    (hsupp : ∃ K : Set (Fin d → ℝ), IsCompact K ∧
      ∀ᵐ x ∂volume, x ∉ K → (u : (Fin d → ℝ) → ℝ) x = 0)
    (hbu : MemLp (fun x => b (u x)) 2 volume)
    (hweak : ∀ v : WkpU d 1 2 Set.univ isOpen_univ,
      (∫ x, ∑ j, wd u j x * wd v j x) + ∫ x, b (u x) * v x = ∫ x, f x * v x) :
    IsWeakSolutionSemilinear b f u where
  supp := by
    obtain ⟨K, hK, hsupp⟩ := hsupp
    exact ⟨K, hK, hsupp.filter_mono (le_of_eq (by rw [muU_univ_eq_volume]))⟩
  bu_memLp := hbu.mono_measure (le_of_eq muU_univ_eq_volume)
  eq v _ := by
    simp only [integral_muU_univ]
    rw [← integral_sum_wd_mul_wd]
    exact hweak v

/-- **`H²` regularity, textbook formulation**: if `u ∈ H¹(ℝᵈ)` vanishes a.e. outside a compact set,
`b` is nondecreasing with `b(u) ∈ L²(ℝᵈ)`, `f ∈ L²(ℝᵈ)`, and
`∫ Du·Dv + ∫ b(u) v = ∫ f v` for every `v ∈ H¹(ℝᵈ)`, then `u ∈ H²(ℝᵈ)`. -/
theorem mem_W22_of_forall_volume (hb : Monotone b) (hf : MemLp f 2 volume)
    (hsupp : ∃ K : Set (Fin d → ℝ), IsCompact K ∧
      ∀ᵐ x ∂volume, x ∉ K → (u : (Fin d → ℝ) → ℝ) x = 0)
    (hbu : MemLp (fun x => b (u x)) 2 volume)
    (hweak : ∀ v : WkpU d 1 2 Set.univ isOpen_univ,
      (∫ x, ∑ j, wd u j x * wd v j x) + ∫ x, b (u x) * v x = ∫ x, f x * v x) :
    u.val ∈ WkpU d 2 2 Set.univ isOpen_univ :=
  mem_W22_of_isWeakSolutionSemilinear hb (hf.mono_measure (le_of_eq muU_univ_eq_volume))
    (IsWeakSolutionSemilinear.of_forall_volume hsupp hbu hweak)

end Semilinear

end Sobolev
