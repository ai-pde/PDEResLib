import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Commutator
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier

/-!
# Energy estimates for `Σₖ Aₖ(v) ∂ₖ`

For a real field `v ∈ Hˢ`, `s > n/2 + 1`, and real symmetric `Aₖ(v)`:

* **`L²` bound** (`exists_abs_re_inner_quasiOp_L2_le`):
  `|Re ⟨Σₖ Aₖ(v)∂ₖw, w⟩_{L²}| ≤ C ‖v‖_{Hˢ} ‖w‖²_{L²}`. The constant part contributes `0`
  (`A⁰ₖ` symmetric, constant), and integration by parts on the Fourier side turns the variable part
  into `−½ ⟨Σₖ (∂ₖAₖ(v)) w, w⟩`, bounded by `‖∇v‖_∞ ≲ ‖v‖_{Hˢ}` (`Hˢ ⊂ C¹`).
* **`Hˢ` bound** (`exists_re_inner_quasiOp_ge`):
  `Re ⟨Σₖ Aₖ(v)∂ₖw, w⟩_{Hˢ} ≥ −C ‖v‖_{Hˢ} ‖w‖²_{Hˢ}` for `w ∈ H^{s+1}`: write
  `Λˢ(Aₖ(v)∂ₖw) = Aₖ(v)∂ₖΛˢw + [Λˢ, Aₖ(v)]∂ₖw`; the first term by the `L²` bound, the commutator
  by Kato–Ponce (`BesselPotentialSpace.norm_besselCommutator_le`).
* The named constants `quasiL2Const`, `quasiEnergyConst`.

The Fourier transform of `u ∈ Hᵗ` is `BesselPotentialSpace.fourierRep u`; products are Mathlib's
convolutions `F ⋆[ContinuousLinearMap.mul ℂ ℂ] G` on the Fourier side.
-/

open PDEResLib PDEResLib.BesselPotentialSpace

open scoped InnerProductSpace

noncomputable section

/-! ### Auxiliary lemmas (Fourier side)

`⟨b ⋆ G, H⟩ = ⟨G, b ⋆ H⟩` for Hermitian-symmetric `b ∈ L¹` (Fubini), the Leibniz rule
`b ⋆ ∂G − ∂(b ⋆ G) = −(∂b) ⋆ G`, and the symmetrization `2 Re Σ Aᵢₗ zᵢₗ = Re Σ Aᵢₗ (zᵢₗ + z̄ₗᵢ)`
for symmetric `A` reduce the `L²` bound to `‖𝓕(∂vⱼ)‖_{L¹} ≲ ‖v‖_{Hˢ}`. -/

section EnergyAux

open MeasureTheory Filter

open scoped ComplexConjugate

namespace HyperbolicEquations.Quasilinear.EnergyAux

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `Hᵗ(V; ℂ)`. -/
local notation "𝐇ᵥ[" t "]" => PDEResLib.BesselPotentialSpace V ℂ t 2

/-- The product of functions on the Fourier side, `(F ⋆ₘ G)(ξ) = ∫ F(η) G(ξ − η) dη`. -/
local notation:67 F:68 " ⋆ₘ " G:68 =>
  MeasureTheory.convolution F G (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume

/-- The scalar multiplication `ℂ × ℂ → ℂ`, as a bilinear map. -/
local notation "μℂ" => ContinuousLinearMap.mul ℂ ℂ

/-- `(fourierRep F : V → ℂ)` is measurable. -/
theorem measurable_fourierRep {t : ℝ} (F : 𝐇ᵥ[t]) : Measurable (fourierRep F : V → ℂ) :=
  (Lp.stronglyMeasurable _).measurable

/-- If `0 ≤ t`, then `(fourierRep F : V → ℂ)` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_fourierRep {t : ℝ} (ht : 0 ≤ t) (F : 𝐇ᵥ[t]) :
    MemLp (fourierRep F : V → ℂ) 2 volume :=
  (Lp.memLp _).mono_measure (volume_le_hsMeasure ht)

/-- `⟪F, G⟫_ℂ` is the integral `∫ ξ, ((bracket ξ ^ (2 * t) : ℝ) : ℂ) * (conj (fourierRep F ξ) *
fourierRep G ξ)`. -/
theorem inner_hs_eq {t : ℝ} (F G : 𝐇ᵥ[t]) :
    ⟪F, G⟫_ℂ =
      ∫ ξ, ((bracket ξ ^ (2 * t) : ℝ) : ℂ) * (conj (fourierRep F ξ) * fourierRep G ξ) := by
  rw [← inner_fourierRep, L2.inner_def]
  change ∫ ξ, _ ∂(volume.withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun ξ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), bracket_rpow_eq, mul_div_cancel_left₀ _ two_ne_zero]
  simp only [RCLike.inner_apply, Complex.real_smul]
  ring

/-- `⟪F, G⟫_ℂ` is the integral `∫ ξ, conj (fourierRep F ξ) * fourierRep G ξ`. -/
theorem inner_hs0_eq (F G : 𝐇ᵥ[0]) :
    ⟪F, G⟫_ℂ = ∫ ξ, conj (fourierRep F ξ) * fourierRep G ξ := by
  rw [inner_hs_eq]
  simp

/-- If `F` belongs to $L^2$ and `G` belongs to $L^2$, then `fun ξ => conj (F ξ) * G ξ` is
integrable. -/
theorem integrable_conj_mul {F G : V → ℂ} (hF : MemLp F 2) (hG : MemLp G 2) :
    Integrable fun ξ => conj (F ξ) * G ξ := by
  have : MemLp (fun ξ => conj (F ξ)) 2 := hF.star
  exact this.integrable_mul hG

/-- The adjoint identity `⟨b ⋆ G, H⟩ = ⟨G, b ⋆ H⟩` for a Hermitian-symmetric `b ∈ L¹`. -/
theorem integral_conj_conv_mul {b G H : V → ℂ} (hbm : Measurable b) (hb : Integrable b)
    (hsym : ∀ ζ, conj (b ζ) = b (-ζ)) (hGm : Measurable G) (hHm : Measurable H)
    (hG : MemLp G 2) (hH : MemLp H 2) :
    ∫ ξ, conj ((b ⋆ₘ G) ξ) * H ξ = ∫ ξ, conj (G ξ) * (b ⋆ₘ H) ξ := by
  set K : V → V → ℂ := fun ξ η => b (η - ξ) * conj (G η) * H ξ with hKdef
  have hG2 : Integrable fun η => ‖G η‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).1 hG
  have hH2 : Integrable fun η => ‖H η‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hHm.aestronglyMeasurable).1 hH
  have hbn : Integrable fun ζ => ‖b (-ζ)‖ := hb.norm.comp_neg
  have P1 := hG2.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hbn
  have P2 := (hH2.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hb.norm).swap
  simp only [ContinuousLinearMap.mul_apply', neg_sub] at P1 P2
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine (P1.add P2).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (((hbm.comp (measurable_snd.sub measurable_fst)).mul
        (Complex.continuous_conj.measurable.comp (hGm.comp measurable_snd))).mul
          (hHm.comp measurable_fst)).aestronglyMeasurable
    · simp only [Function.uncurry, hKdef, Function.comp, Prod.fst_swap, Prod.snd_swap,
        norm_mul, RCLike.norm_conj, Pi.add_apply]
      have hx := norm_nonneg (b (p.2 - p.1))
      have hy := norm_nonneg (G p.2)
      have hz := norm_nonneg (H p.1)
      nlinarith [mul_nonneg hx (sq_nonneg (‖G p.2‖ - ‖H p.1‖))]
  have hL : ∀ ξ, conj ((b ⋆ₘ G) ξ) * H ξ = ∫ η, K ξ η := fun ξ => by
    rw [convolution_eq_swap, ← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [hKdef, ContinuousLinearMap.mul_apply', map_mul, hsym, neg_sub]
  have hR : ∀ η, conj (G η) * (b ⋆ₘ H) η = ∫ ξ, K ξ η := fun η => by
    rw [convolution_eq_swap, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [hKdef, ContinuousLinearMap.mul_apply']
    ring
  simp_rw [hL, hR]
  exact integral_integral_swap hK

/-- The symbol `2πi ⟪ξ, e⟫` of `∂ₑ` (`BesselPotentialSpace.lineDerivCLM`). -/
def dsym (e ξ : V) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((⟪ξ, e⟫_ℝ : ℝ) : ℂ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The complex conjugate of `dsym e ξ` equals `-dsym e ξ`. -/
theorem conj_dsym (e ξ : V) : conj (dsym e ξ) = -dsym e ξ := by
  simp only [dsym, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- `(fourierRep (lineDerivCLM ℂ e F) : V → ℂ)` agrees with the map `fun ξ => dsym e ξ *
fourierRep F ξ` almost everywhere with respect to `volume`. -/
theorem fourierRep_lineDerivCLM_ae {t : ℝ} (e : V) (F : 𝐇ᵥ[t]) :
    (fourierRep (lineDerivCLM ℂ e F) : V → ℂ) =ᵐ[volume]
      fun ξ => dsym e ξ * fourierRep F ξ := by
  filter_upwards [fourierRep_lineDerivCLM e F] with ξ h
  rw [h, smul_eq_mul]
  rfl

/-- The Leibniz rule on the Fourier side: `a ⋆ (∂g) − ∂(a ⋆ g) = −(∂a) ⋆ g`. -/
theorem conv_dsym (e : V) {a g : V → ℂ} (ha : MemLp a 2) (hg : MemLp g 2)
    (hDg : MemLp (fun η => dsym e η * g η) 2) (ξ : V) :
    (a ⋆ₘ fun η => dsym e η * g η) ξ - dsym e ξ * (a ⋆ₘ g) ξ
      = -((fun ζ => dsym e ζ * a ζ) ⋆ₘ g) ξ := by
  have h1 := ConvolutionL2.integrable_conv_integrand ha hg ξ
  have h2 := ConvolutionL2.integrable_conv_integrand ha hDg ξ
  simp only [convolution_eq_swap, ContinuousLinearMap.mul_apply']
  rw [← integral_const_mul, ← integral_sub h2 (h1.const_mul _), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [dsym, inner_sub_left]
  push_cast
  ring

/-! ### `L²`-level operators -/

/-- `∂ₑ : H¹ → L²`. -/
def Dop (e : V) : 𝐇ᵥ[1] →L[ℂ] 𝐇ᵥ[0] :=
  (inclusion ℂ (s := 1 - 1) (s' := 0) (by norm_num)).comp (lineDerivCLM ℂ e)

/-- The inclusion `H¹ ⊂ L²`. -/
def Jop : 𝐇ᵥ[1] →L[ℂ] 𝐇ᵥ[0] := inclusion ℂ zero_le_one

/-- `(fourierRep (Dop e G) : V → ℂ)` agrees with the map `fun ξ => dsym e ξ * fourierRep G ξ`
almost everywhere with respect to `volume`. -/
theorem coeFn_Dop (e : V) (G : 𝐇ᵥ[1]) :
    (fourierRep (Dop e G) : V → ℂ) =ᵐ[volume] fun ξ => dsym e ξ * fourierRep G ξ :=
  (fourierRep_inclusion (F := ℂ) (by norm_num : (0 : ℝ) ≤ 1 - 1) (lineDerivCLM ℂ e G)).trans
    (fourierRep_lineDerivCLM_ae e G)

/-- `(fourierRep (Jop G) : V → ℂ)` agrees with `fourierRep G` almost everywhere with respect to
`volume`. -/
theorem coeFn_Jop (G : 𝐇ᵥ[1]) : (fourierRep (Jop G) : V → ℂ) =ᵐ[volume] fourierRep G :=
  fourierRep_inclusion _ _

/-- The map `fun ξ => dsym e ξ * fourierRep G ξ` belongs to $L^2$. -/
theorem memLp_dsym (e : V) (G : 𝐇ᵥ[1]) : MemLp (fun ξ => dsym e ξ * fourierRep G ξ) 2 :=
  (memLp_fourierRep_zero (Dop e G)).ae_eq (coeFn_Dop e G)

/-- `⟨∂G, H⟩ = −⟨G, ∂H⟩`. -/
theorem inner_Dop_left (e : V) (G H : 𝐇ᵥ[1]) :
    ⟪Dop e G, Jop H⟫_ℂ = -⟪Jop G, Dop e H⟫_ℂ := by
  rw [inner_hs0_eq, inner_hs0_eq, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_Dop e G, coeFn_Jop H, coeFn_Jop G, coeFn_Dop e H] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_mul, conj_dsym]
  ring

/-- `‖b G‖_{L²} ≤ ‖𝓕b‖_{L¹} ‖G‖_{L²}`. -/
theorem norm_mulL2_le {t : ℝ} {b : 𝐇ᵥ[t]} (hb : Integrable (fourierRep b : V → ℂ))
    (G : 𝐇ᵥ[0]) : ‖bilinMulL2 μℂ hb G‖ ≤ (∫ ξ, ‖fourierRep b ξ‖) * ‖G‖ := by
  refine (norm_bilinMulL2_apply_le _ hb G).trans ?_
  have h0 : 0 ≤ (∫ ξ, ‖fourierRep b ξ‖) * ‖G‖ :=
    mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left h0 (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)

/-- Multiplication by a real function is self-adjoint on `L²`. -/
theorem inner_mulL2_left {t : ℝ} (b : 𝐇ᵥ[t]) (hb : Integrable (fourierRep b : V → ℂ))
    (hreal : IsReal b) (G H : 𝐇ᵥ[0]) :
    ⟪bilinMulL2 μℂ hb G, H⟫_ℂ = ⟪G, bilinMulL2 μℂ hb H⟫_ℂ := by
  set b' : V → ℂ := fun ζ => (fourierRep b ζ + conj (fourierRep b (-ζ))) / 2 with hb'
  have hbb : (fourierRep b : V → ℂ) =ᵐ[volume] b' := by
    filter_upwards [isReal_iff_fourierRep.1 hreal] with ζ h
    simp only [hb', h, Complex.conj_conj]
    ring
  have hsym : ∀ ζ, conj (b' ζ) = b' (-ζ) := fun ζ => by
    simp only [hb', map_div₀, map_add, Complex.conj_conj, neg_neg, map_ofNat]
    ring
  have hbm : Measurable b' :=
    ((measurable_fourierRep b).add (Complex.continuous_conj.measurable.comp
      ((measurable_fourierRep b).comp measurable_neg))).div_const _
  have hconv : ∀ X : 𝐇ᵥ[0],
      (fourierRep (bilinMulL2 μℂ hb X) : V → ℂ) =ᵐ[volume] b' ⋆ₘ fourierRep X := fun X => by
    rw [← convolution_congr _ hbb EventuallyEq.rfl]
    exact fourierRep_bilinMulL2 _ hb X
  rw [inner_hs0_eq, inner_hs0_eq]
  calc ∫ ξ, conj (fourierRep (bilinMulL2 μℂ hb G) ξ) * fourierRep H ξ
        = ∫ ξ, conj ((b' ⋆ₘ fourierRep G) ξ) * fourierRep H ξ :=
        integral_congr_ae (by filter_upwards [hconv G] with ξ h; rw [h])
    _ = ∫ ξ, conj (fourierRep G ξ) * (b' ⋆ₘ fourierRep H) ξ :=
        integral_conj_conv_mul hbm (hb.congr hbb) hsym (measurable_fourierRep G)
          (measurable_fourierRep H) (memLp_fourierRep_zero G) (memLp_fourierRep_zero H)
    _ = _ := integral_congr_ae (by filter_upwards [hconv H] with ξ h; rw [h])

/-- The Leibniz rule in weak form: `⟨b ∂G, H⟩ + ⟨b G, ∂H⟩ = −⟨(∂b) G, H⟩`. -/
theorem inner_mulL2_Dop {t : ℝ} (ht : 0 ≤ t) (b : 𝐇ᵥ[t]) (hb : Integrable (fourierRep b : V → ℂ))
    (e : V) (hb' : Integrable (fourierRep (lineDerivCLM ℂ e b) : V → ℂ)) (G H : 𝐇ᵥ[1]) :
    ⟪bilinMulL2 μℂ hb (Dop e G), Jop H⟫_ℂ + ⟪bilinMulL2 μℂ hb (Jop G), Dop e H⟫_ℂ
      = -⟪bilinMulL2 μℂ hb' (Jop G), Jop H⟫_ℂ := by
  have e1 : (fourierRep b : V → ℂ) ⋆ₘ fourierRep (Dop e G) =
      (fourierRep b : V → ℂ) ⋆ₘ fun η => dsym e η * fourierRep G η :=
    convolution_congr _ EventuallyEq.rfl (coeFn_Dop e G)
  have e2 : (fourierRep b : V → ℂ) ⋆ₘ fourierRep (Jop G) =
      (fourierRep b : V → ℂ) ⋆ₘ fourierRep G :=
    convolution_congr _ EventuallyEq.rfl (coeFn_Jop G)
  have e3 : (fourierRep (lineDerivCLM ℂ e b) : V → ℂ) ⋆ₘ fourierRep (Jop G) =
      (fun ζ => dsym e ζ * fourierRep b ζ) ⋆ₘ fourierRep G :=
    convolution_congr _ (fourierRep_lineDerivCLM_ae e b) (coeFn_Jop G)
  rw [inner_hs0_eq, inner_hs0_eq, inner_hs0_eq,
    ← integral_add (integrable_conj_mul (memLp_fourierRep_zero _) (memLp_fourierRep_zero _))
      (integrable_conj_mul (memLp_fourierRep_zero _) (memLp_fourierRep_zero _)),
    ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [fourierRep_bilinMulL2 μℂ hb (Dop e G), fourierRep_bilinMulL2 μℂ hb (Jop G),
    fourierRep_bilinMulL2 μℂ hb' (Jop G), coeFn_Jop H, coeFn_Dop e H] with ξ h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, e1, e2, e3]
  have hc := congrArg conj (conv_dsym e (memLp_fourierRep ht b)
    (memLp_fourierRep zero_le_one G) (memLp_dsym e G) ξ)
  simp only [map_sub, map_mul, map_neg, conj_dsym] at hc
  linear_combination (fourierRep H ξ) * hc

/-! ### Symmetrization -/

/-- If `A.IsSymm` and `∀ i l, z i l + conj (z l i) = y i l`, then `2 * (∑ i, ∑ l, (A i l : ℂ) * z
i l).re` equals `(∑ i, ∑ l, (A i l : ℂ) * y i l).re`. -/
theorem two_re_sum_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsSymm)
    (z y : Fin m → Fin m → ℂ) (h : ∀ i l, z i l + conj (z l i) = y i l) :
    2 * (∑ i, ∑ l, (A i l : ℂ) * z i l).re = (∑ i, ∑ l, (A i l : ℂ) * y i l).re := by
  have hc : ∑ i, ∑ l, (A i l : ℂ) * conj (z l i) = conj (∑ i, ∑ l, (A i l : ℂ) * z i l) := by
    rw [Finset.sum_comm]
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hA.apply i l]
  have e : ∑ i, ∑ l, (A i l : ℂ) * y i l
      = ∑ i, ∑ l, (A i l : ℂ) * z i l + conj (∑ i, ∑ l, (A i l : ℂ) * z i l) := by
    simp_rw [← h, mul_add, Finset.sum_add_distrib, hc]
  rw [e, Complex.add_re, Complex.conj_re]
  ring

/-- The constant-coefficient part is skew: `Re Σ Aᵢₗ ⟨∂fₗ, fᵢ⟩ = 0`. -/
theorem re_sum_Dop_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsSymm) (e : V)
    (f : Fin m → 𝐇ᵥ[1]) :
    (∑ i, ∑ l, (A i l : ℂ) * ⟪Dop e (f l), Jop (f i)⟫_ℂ).re = 0 := by
  have h := two_re_sum_eq A hA (fun i l => ⟪Dop e (f l), Jop (f i)⟫_ℂ) (fun _ _ => 0)
    fun i l => by rw [inner_conj_symm, inner_Dop_left, neg_add_cancel]
  simp only [mul_zero, Finset.sum_const_zero, Complex.zero_re] at h
  linarith

/-- The variable part: `|Re Σ Aᵢₗ ⟨b ∂fₗ, fᵢ⟩| ≲ ‖∂b‖_{L¹} ‖f‖²`. -/
theorem abs_re_sum_mulL2_Dop_le {m : ℕ} {t : ℝ} (ht : (Module.finrank ℝ V : ℝ) < 2 * (t - 1))
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsSymm) (b : 𝐇ᵥ[t])
    (hb : Integrable (fourierRep b : V → ℂ)) (hreal : IsReal b) (e : V) (f : Fin m → 𝐇ᵥ[1])
    {B : ℝ} (hB : ∀ i, ‖Jop (f i)‖ ≤ B) :
    |(∑ i, ∑ l, (A i l : ℂ) * ⟪bilinMulL2 μℂ hb (Dop e (f l)), Jop (f i)⟫_ℂ).re|
      ≤ (∑ i, ∑ l, |A i l|) *
        ((sobolevEmbeddingConst V (t - 1)).toReal * (2 * Real.pi * ‖e‖) * ‖b‖) * B ^ 2 := by
  have ht0 : 0 ≤ t := by
    have := (Nat.cast_nonneg (Module.finrank ℝ V) : (0 : ℝ) ≤ _); linarith
  have hb' : Integrable (fourierRep (lineDerivCLM ℂ e b) : V → ℂ) := integrable_fourierRep ht _
  have h := two_re_sum_eq A hA (fun i l => ⟪bilinMulL2 μℂ hb (Dop e (f l)), Jop (f i)⟫_ℂ)
    (fun i l => -⟪bilinMulL2 μℂ hb' (Jop (f l)), Jop (f i)⟫_ℂ)
    fun i l => by
      rw [inner_conj_symm, ← inner_mulL2_left b hb hreal, inner_mulL2_Dop ht0]
  set W := (sobolevEmbeddingConst V (t - 1)).toReal * (2 * Real.pi * ‖e‖) * ‖b‖ with hW
  have hWw : ∫ ξ, ‖fourierRep (lineDerivCLM ℂ e b) ξ‖ ≤ W :=
    (integral_norm_fourierRep_le ht _).trans (by
      rw [hW, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_lineDerivCLM_le e b) ENNReal.toReal_nonneg)
  have hterm : ∀ i l, ‖(A i l : ℂ) * -⟪bilinMulL2 μℂ hb' (Jop (f l)),
      Jop (f i)⟫_ℂ‖ ≤ |A i l| * (W * B ^ 2) := fun i l => by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖bilinMulL2 μℂ hb' (Jop (f l))‖ * ‖Jop (f i)‖
        ≤ ((∫ ξ, ‖fourierRep (lineDerivCLM ℂ e b) ξ‖) * ‖Jop (f l)‖) * ‖Jop (f i)‖ :=
          mul_le_mul_of_nonneg_right (norm_mulL2_le _ _) (norm_nonneg _)
      _ ≤ (W * B) * B := by
          have hW0 : 0 ≤ W := (integral_nonneg fun _ => norm_nonneg _).trans hWw
          exact mul_le_mul (mul_le_mul hWw (hB l) (norm_nonneg _) hW0) (hB i) (norm_nonneg _)
            (mul_nonneg hW0 hB0)
      _ = W * B ^ 2 := by ring
  have hsum : |(∑ i, ∑ l, (A i l : ℂ) * -⟪bilinMulL2 μℂ hb' (Jop (f l)),
      Jop (f i)⟫_ℂ).re| ≤ (∑ i, ∑ l, |A i l|) * (W * B ^ 2) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hterm i l
  rw [← h] at hsum
  rw [abs_mul, abs_two] at hsum
  calc _ ≤ 2 * |(∑ i, ∑ l, (A i l : ℂ) * ⟪bilinMulL2 μℂ hb (Dop e (f l)), Jop (f i)⟫_ℂ).re| := by
        linarith [abs_nonneg (∑ i, ∑ l, (A i l : ℂ) * ⟪bilinMulL2 μℂ hb (Dop e (f l)),
          Jop (f i)⟫_ℂ).re]
    _ ≤ _ := hsum.trans (le_of_eq (by ring))

/-! ### `Λᵗ` into `L²` -/

/-- `Λᵗ : Hᵗ → L²`. -/
def Lb (t : ℝ) : 𝐇ᵥ[t] →L[ℂ] 𝐇ᵥ[0] :=
  (inclusion ℂ (s := t - t) (s' := 0) (by simp)).comp (bessel ℂ t)

/-- `(fourierRep (Lb t F) : V → ℂ)` agrees with the map `fun ξ => ((bracket ξ ^ t : ℝ) : ℂ) *
fourierRep F ξ` almost everywhere with respect to `volume`. -/
theorem coeFn_Lb {t : ℝ} (F : 𝐇ᵥ[t]) :
    (fourierRep (Lb t F) : V → ℂ) =ᵐ[volume]
      fun ξ => ((bracket ξ ^ t : ℝ) : ℂ) * fourierRep F ξ :=
  (fourierRep_inclusion (F := ℂ) (by simp : (0 : ℝ) ≤ t - t) (bessel ℂ t F)).trans
    (fourierRep_bessel t F)

/-- The norm of `Lb t F` is bounded above by the norm of `F`. -/
theorem norm_Lb_le {t : ℝ} (F : 𝐇ᵥ[t]) : ‖Lb t F‖ ≤ ‖F‖ := by
  rw [Lb, ContinuousLinearMap.comp_apply]
  exact (norm_inclusion_apply_le _ _).trans (norm_bessel t F).le

/-- `⟨F, G⟩_{Hᵗ} = ⟨ΛᵗF, ΛᵗG⟩_{L²}`. -/
theorem inner_eq_inner_Lb {t : ℝ} (F G : 𝐇ᵥ[t]) : ⟪F, G⟫_ℂ = ⟪Lb t F, Lb t G⟫_ℂ := by
  rw [inner_hs_eq, inner_hs0_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_Lb F, coeFn_Lb G] with ξ h1 h2
  rw [h1, h2, map_mul, Complex.conj_ofReal, two_mul, Real.rpow_add (bracket_pos ξ)]
  push_cast
  ring

end HyperbolicEquations.Quasilinear.EnergyAux

namespace HyperbolicEquations.Quasilinear.EnergyAux

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

/-- The scalar multiplication `ℂ × ℂ → ℂ`, as a bilinear map. -/
local notation "μℂ" => ContinuousLinearMap.mul ℂ ℂ

/-- If `(n : ℝ) / 2 + 1 < s`, then `(Module.finrank ℝ (Sp n) : ℝ)` is strictly less than `2 * (s -
1)`. -/
theorem finrank_lt_sub_one (hs : (n : ℝ) / 2 + 1 < s) :
    (Module.finrank ℝ (Sp n) : ℝ) < 2 * (s - 1) :=
  finrank_lt (n := n) (r := s - 1) (by linarith)

/-- If `(n : ℝ) / 2 + 1 < s`, then `(Module.finrank ℝ (Sp n) : ℝ)` is strictly less than `2 * s`.
-/
theorem finrank_lt_self (hs : (n : ℝ) / 2 + 1 < s) : (Module.finrank ℝ (Sp n) : ℝ) < 2 * s :=
  finrank_lt (n := n) (r := s) (by linarith)

/-- The `L²` form `Σᵢ ⟨Σₖ Aₖ(v) ∂ₖ f, f⟩` for `f ∈ H¹`, written out in components. -/
def Qform (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s)
    (f : Fin m → PDEResLib.BesselPotentialSpace (Sp n) ℂ 1 2) : ℂ :=
  ∑ i, ((∑ k, ∑ l, ((a.A0 k i l : ℝ) : ℂ) * ⟪Dop (ek k) (f l), Jop (f i)⟫_ℂ) +
    ∑ k, ∑ j, ∑ l, ((a.A1 k j i l : ℝ) : ℂ) *
      ⟪bilinMulL2 μℂ (integrable_fourierRep (E := Sp n) (F := ℂ) (s := s) (finrank_lt_self (n := n) hs) (component j v))
        (Dop (ek k) (f l)), Jop (f i)⟫_ℂ)

/-- The constant of the `L²` bound. -/
def quasiK (s : ℝ) : ℝ :=
  ∑ k, ∑ j, (∑ i, ∑ l, |a.A1 k j i l|) *
    ((sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi * ‖ek k‖))

/-- `quasiK a s` is nonnegative. -/
theorem quasiK_nonneg (s : ℝ) : 0 ≤ quasiK a s := by
  have := (sobolevEmbeddingConst (Sp n) (s - 1)).toReal_nonneg
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => mul_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _) ?_
  positivity

/-- Assume `(n : ℝ) / 2 + 1 < s`, `v` is real, and `∀ i, ‖Jop (f i)‖ ≤ B`. Then the absolute value
of `(Qform a hs v f).re` is bounded above by `quasiK a s * ‖v‖ * B ^ 2`. -/
theorem abs_re_Qform_le (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s} (hv : IsRealVector v)
    (f : Fin m → PDEResLib.BesselPotentialSpace (Sp n) ℂ 1 2) {B : ℝ} (hB : ∀ i, ‖Jop (f i)‖ ≤ B) :
    |(Qform a hs v f).re| ≤ quasiK a s * ‖v‖ * B ^ 2 := by
  have hQ : Qform a hs v f
      = ∑ k, (∑ i, ∑ l, ((a.A0 k i l : ℝ) : ℂ) * ⟪Dop (ek k) (f l), Jop (f i)⟫_ℂ)
        + ∑ k, ∑ j, (∑ i, ∑ l, ((a.A1 k j i l : ℝ) : ℂ) *
          ⟪bilinMulL2 μℂ (integrable_fourierRep (E := Sp n) (F := ℂ) (s := s) (finrank_lt_self (n := n) hs) (component j v))
            (Dop (ek k) (f l)), Jop (f i)⟫_ℂ) := by
    unfold Qform
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hQ, Complex.add_re, Complex.re_sum, Complex.re_sum,
    Finset.sum_eq_zero (fun k _ => re_sum_Dop_eq_zero _ (a.symm0 k) _ _), zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold quasiK
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (abs_re_sum_mulL2_Dop_le (finrank_lt_sub_one (n := n) hs) (a.A1 k j) (a.symm1 k j)
    (component j v) _ (hv j) (ek k) f hB).trans ?_
  have h1 := norm_component_le v j
  have h2 : 0 ≤ (∑ i, ∑ l, |a.A1 k j i l|) * ((sobolevEmbeddingConst (Sp n) (s - 1)).toReal *
      (2 * Real.pi * ‖ek k‖)) := by
    have := (sobolevEmbeddingConst (Sp n) (s - 1)).toReal_nonneg
    exact mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
      (by positivity)
  calc _ = (∑ i, ∑ l, |a.A1 k j i l|) * ((sobolevEmbeddingConst (Sp n) (s - 1)).toReal *
        (2 * Real.pi * ‖ek k‖)) * ‖component j v‖ * B ^ 2 := by ring
    _ ≤ _ := by gcongr

/-! ### Part 1 -/

/-- The components of `w ∈ Hˢ`, as elements of `H¹`. -/
def fW (hs : (n : ℝ) / 2 + 1 < s) (w : 𝐇[n, m] s) : Fin m → PDEResLib.BesselPotentialSpace (Sp n) ℂ 1 2 :=
  fun l => inclusion ℂ (one_lt_of_half_add_one_lt hs).le (component l w)

/-- Assume `(n : ℝ) / 2 + 1 < s`, `(0 : ℝ) ≤ s - 1`, `s - 1 ≤ s - 1 + 1 - 1`, and `s - 1 + 1 ≤ s`.
Then `inclusion ℂ (s' := 0) h1 (inclusion ℂ (s' := s - 1) (s := s - 1 + 1 - 1) h2 (lineDerivCLM ℂ
e (component l (inclusion _ (s' := s - 1 + 1) h3 w : 𝐇[n, m] (s - 1 + 1)))))` equals `Dop e (fW hs
w l)`. -/
theorem incl_deriv_eq_Dop (hs : (n : ℝ) / 2 + 1 < s) (w : 𝐇[n, m] s) (l : Fin m)
    (e : Sp n) (h1 : (0 : ℝ) ≤ s - 1) (h2 : s - 1 ≤ s - 1 + 1 - 1) (h3 : s - 1 + 1 ≤ s) :
    inclusion ℂ (s' := 0) h1 (inclusion ℂ (s' := s - 1) (s := s - 1 + 1 - 1) h2
      (lineDerivCLM ℂ e (component l (inclusion _ (s' := s - 1 + 1) h3 w : 𝐇[n, m] (s - 1 + 1)))))
      = Dop e (fW hs w l) :=
  ext (by simp only [Dop, fW, ContinuousLinearMap.comp_apply, toDistribution_inclusion,
    toDistribution_lineDerivCLM, component_inclusion])

/-- The Sobolev product in the transport term agrees with its $L^2$ realization after inclusion.
-/
theorem incl_mulCLM_eq_mulL2 (hs : (n : ℝ) / 2 + 1 < s) (v w : 𝐇[n, m] s) (j l : Fin m)
    (e : Sp n) (hr : (Module.finrank ℝ (Sp n) : ℝ) < 2 * (s - 1)) (hrs : s - 1 ≤ s)
    (h1 : (0 : ℝ) ≤ s - 1) (h2 : s - 1 ≤ s - 1 + 1 - 1) (h3 : s - 1 + 1 ≤ s) :
    inclusion ℂ (s' := 0) h1 (bilinMulCLM μℂ hr (inclusion ℂ hrs (component j v))
      (inclusion ℂ (s' := s - 1) (s := s - 1 + 1 - 1) h2
        (lineDerivCLM ℂ e (component l (inclusion _ (s' := s - 1 + 1) h3 w :
          𝐇[n, m] (s - 1 + 1))))))
      = bilinMulL2 μℂ (integrable_fourierRep (E := Sp n) (F := ℂ) (s := s) (finrank_lt_self (n := n) hs) (component j v))
          (Dop e (fW hs w l)) := by
  refine eq_of_fourierRep_ae_eq ?_
  refine (fourierRep_inclusion _ _).trans ((fourierRep_bilinMulCLM _ _ _ _).trans ?_)
  refine Filter.EventuallyEq.trans ?_ (fourierRep_bilinMulL2 _ _ _).symm
  refine Filter.EventuallyEq.of_eq (MeasureTheory.convolution_congr _ ?_ ?_)
  · exact fourierRep_ae_eq _ _ (by simp only [toDistribution_inclusion])
  · exact fourierRep_ae_eq _ _ (by simp only [Dop, fW, ContinuousLinearMap.comp_apply,
      toDistribution_inclusion, toDistribution_lineDerivCLM, component_inclusion])

/-! ### Part 2 -/

/-- `Λˢw` for `w ∈ H^{s+1}`, in components, as elements of `H¹`. -/
def fB (w : 𝐇[n, m] (s + 1)) : Fin m → PDEResLib.BesselPotentialSpace (Sp n) ℂ 1 2 :=
  fun l => inclusion ℂ (s' := 1) (s := s + 1 - s) (by linarith) (bessel ℂ s (component l w))

/-- `(fourierRep (fB w l) : Sp n → ℂ)` agrees with the map `fun ξ => ((bracket ξ ^ s : ℝ) : ℂ) *
fourierRep (component l w) ξ` almost everywhere with respect to `MeasureTheory.volume`. -/
theorem coeFn_fB (w : 𝐇[n, m] (s + 1)) (l : Fin m) :
    (fourierRep (fB w l) : Sp n → ℂ) =ᵐ[MeasureTheory.volume]
      fun ξ => ((bracket ξ ^ s : ℝ) : ℂ) * fourierRep (component l w) ξ :=
  (fourierRep_inclusion _ _).trans (fourierRep_bessel s _)

/-- If `s ≤ s + 1 - 1`, then `Lb s (inclusion ℂ (s' := s) (s := s + 1 - 1) h1 (lineDerivCLM ℂ e
(component l w)))` equals `Dop e (fB w l)`. -/
theorem Lb_incl_deriv_eq_Dop (w : 𝐇[n, m] (s + 1)) (l : Fin m) (e : Sp n)
    (h1 : s ≤ s + 1 - 1) :
    Lb s (inclusion ℂ (s' := s) (s := s + 1 - 1) h1 (lineDerivCLM ℂ e (component l w)))
      = Dop e (fB w l) := by
  refine eq_of_fourierRep_ae_eq ?_
  filter_upwards [coeFn_Lb (inclusion ℂ (s' := s) (s := s + 1 - 1) h1
      (lineDerivCLM ℂ e (component l w))),
    fourierRep_inclusion (F := ℂ) h1 (lineDerivCLM ℂ e (component l w)),
    fourierRep_lineDerivCLM_ae e (component l w), coeFn_Dop e (fB w l), coeFn_fB w l]
    with ξ c1 c2 c3 c4 c5
  rw [c1, c2, c3, c4, c5]
  ring

/-- The Bessel multiplier applied to the transport product agrees with the differentiated
component formula. -/
theorem Lb_mulCLM_eq (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) (w : 𝐇[n, m] (s + 1))
    (j l : Fin m) (e : Sp n) (hr : (Module.finrank ℝ (Sp n) : ℝ) < 2 * s) (hrs : s ≤ s)
    (h1 : s ≤ s + 1 - 1) (hw : s ≤ s + 1) :
    Lb s (bilinMulCLM μℂ hr (inclusion ℂ hrs (component j v))
      (inclusion ℂ (s' := s) (s := s + 1 - 1) h1 (lineDerivCLM ℂ e (component l w))))
      = bilinMulL2 μℂ (integrable_fourierRep (E := Sp n) (F := ℂ) (s := s) (finrank_lt_self (n := n) hs) (component j v))
          (Dop e (fB w l))
        + besselCommutator μℂ (finrank_lt_sub_one (n := n) hs) (component j v)
          (lineDerivCLM ℂ e (component l (inclusion _ (s' := s) hw w))) := by
  set G : PDEResLib.BesselPotentialSpace (Sp n) ℂ s 2 :=
    inclusion ℂ (s' := s) (s := s + 1 - 1) h1 (lineDerivCLM ℂ e (component l w)) with hGdef
  have hG : lineDerivCLM ℂ e (component l (inclusion _ (s' := s) hw w)) =
      inclusion ℂ (by linarith) G :=
    ext (by simp only [hGdef, toDistribution_inclusion, toDistribution_lineDerivCLM,
      component_inclusion])
  have hD : Dop e (fB w l) = inclusion ℂ (sub_self s).ge (bessel ℂ s G) := by
    refine eq_of_fourierRep_ae_eq ?_
    filter_upwards [coeFn_Dop e (fB w l), coeFn_fB w l, fourierRep_inclusion (sub_self s).ge
      (bessel ℂ s G), fourierRep_bessel s G,
      fourierRep_inclusion (F := ℂ) h1 (lineDerivCLM ℂ e (component l w)),
      fourierRep_lineDerivCLM_ae e (component l w)] with ξ c1 c2 c3 c4 c5 c6
    rw [c1, c2, c3, c4, c5, c6, smul_eq_mul]
    ring
  rw [hG, besselCommutator_eq, hD, inclusion_refl]
  simp only [Lb, ContinuousLinearMap.comp_apply]
  abel

/-- The constant of the commutator terms. -/
def quasiK2 (s : ℝ) : ℝ :=
  ∑ i, ∑ k, ∑ j, ∑ l, |a.A1 k j i l| *
    (2 ^ (s + 1) * s * (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi * ‖ek k‖))

/-- If `0 ≤ s`, then `quasiK2 a s` is nonnegative. -/
theorem quasiK2_nonneg (hs : 0 ≤ s) : 0 ≤ quasiK2 a s := by
  have := (sobolevEmbeddingConst (Sp n) (s - 1)).toReal_nonneg
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) ?_
  positivity

end HyperbolicEquations.Quasilinear.EnergyAux

end EnergyAux

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

open EnergyAux

/-- **`L²` bound** on the symmetric part. -/
theorem exists_abs_re_inner_quasiOp_L2_le (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : 𝐇[n, m] s, IsRealVector v → ∀ w : 𝐇[n, m] s, IsRealVector w →
      |(⟪inclusion _ (s' := 0) (by linarith [one_lt_of_half_add_one_lt hs])
            (quasiOp a (r := s - 1) (by linarith) (by linarith) v (inclusion _ (by linarith) w)),
          (inclusion _ (s' := 0) (by linarith [one_lt_of_half_add_one_lt hs]) w :
            𝐇[n, m] 0)⟫_ℂ).re|
        ≤ C * ‖v‖ * ‖(inclusion _ (s' := 0) (by linarith [one_lt_of_half_add_one_lt hs]) w :
            𝐇[n, m] 0)‖ ^ 2 := by
  refine ⟨quasiK a s, quasiK_nonneg a s, fun v hv w _ => ?_⟩
  have hs1 := one_lt_of_half_add_one_lt hs
  have hW : ∀ i, component i (inclusion _ (s' := 0) (by linarith) w : 𝐇[n, m] 0)
      = Jop (fW hs w i) := fun i => by
    rw [component_inclusion, Jop, fW, BesselPotentialSpace.inclusion_inclusion]
  have hB : ∀ i, ‖Jop (fW hs w i)‖
      ≤ ‖(inclusion _ (s' := 0) (by linarith) w : 𝐇[n, m] 0)‖ := fun i => by
    rw [← hW]
    exact norm_component_le _ _
  refine Eq.trans_le ?_ (abs_re_Qform_le a hs hv (fW hs w) hB)
  congr 2
  rw [inner_eq_sum]
  unfold Qform
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hW, component_inclusion, quasiOp_apply, map_add, comp_opConst, comp_opVar, map_add,
    map_sum, map_sum]
  simp only [map_sum, map_smul, incl_deriv_eq_Dop hs w, incl_mulCLM_eq_mulL2 hs v w,
    inner_add_left, sum_inner, inner_smul_left, Complex.conj_ofReal]

/-- **`Hˢ` energy bound.** -/
theorem exists_re_inner_quasiOp_ge (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : 𝐇[n, m] s, IsRealVector v → ∀ w : 𝐇[n, m] (s + 1), IsRealVector w →
      -(C * ‖v‖ * ‖(inclusion _ (s' := s) (by linarith) w : 𝐇[n, m] s)‖ ^ 2)
        ≤ (⟪quasiOp a (r := s) (by linarith) le_rfl v w,
            (inclusion _ (s' := s) (by linarith) w : 𝐇[n, m] s)⟫_ℂ).re := by
  have hs1 := one_lt_of_half_add_one_lt hs
  refine ⟨quasiK a s + quasiK2 a s, add_nonneg (quasiK_nonneg a s) (quasiK2_nonneg a (by linarith)),
    fun v hv w _ => ?_⟩
  have hw : s ≤ s + 1 := by linarith
  set Ws : 𝐇[n, m] s := inclusion _ (s' := s) hw w with hWs
  have hJ : ∀ i, Jop (fB w i) = Lb s (component i Ws) := fun i =>
    ext (by simp only [hWs, Jop, fB, Lb, ContinuousLinearMap.comp_apply, component_inclusion,
      toDistribution_inclusion, toDistribution_bessel])
  have hB : ∀ i, ‖Jop (fB w i)‖ ≤ ‖Ws‖ := fun i => by
    rw [hJ]
    exact (norm_Lb_le _).trans (norm_component_le _ _)
  set R : ℂ := ∑ i, ∑ k, ∑ j, ∑ l, ((a.A1 k j i l : ℝ) : ℂ) *
    ⟪besselCommutator (ContinuousLinearMap.mul ℂ ℂ) (finrank_lt_sub_one (n := n) hs) (component j v)
      (lineDerivCLM ℂ (ek k) (component l Ws)), Jop (fB w i)⟫_ℂ with hR
  have key : ⟪quasiOp a (r := s) (by linarith) le_rfl v w, Ws⟫_ℂ
      = Qform a hs v (fB w) + R := by
    rw [inner_eq_sum, hR]
    unfold Qform
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eq_inner_Lb, ← hJ, quasiOp_apply, map_add, comp_opConst, comp_opVar, map_add,
      map_sum, map_sum]
    simp only [map_sum, map_smul, Lb_incl_deriv_eq_Dop w, Lb_mulCLM_eq hs v w (hw := hw),
      inner_add_left, sum_inner, inner_smul_left, Complex.conj_ofReal, mul_add,
      Finset.sum_add_distrib]
    ring
  have hRle : |R.re| ≤ quasiK2 a s * ‖v‖ * ‖Ws‖ ^ 2 := by
    have hK0 : 0 ≤ 2 ^ (s + 1) * s * (sobolevEmbeddingConst (Sp n) (s - 1)).toReal := by
      have := (sobolevEmbeddingConst (Sp n) (s - 1)).toReal_nonneg
      have : 0 ≤ s := by linarith
      positivity
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [mul_assoc, quasiK2]
    simp only [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun l _ => ?_))))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := norm_component_le v j
    have h2 : ‖lineDerivCLM ℂ (ek k) (component l Ws)‖ ≤ 2 * Real.pi * ‖ek k‖ * ‖Ws‖ :=
      (norm_lineDerivCLM_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_component_le _ _) (by positivity))
    have hC : ‖besselCommutator (ContinuousLinearMap.mul ℂ ℂ) (finrank_lt_sub_one (n := n) hs)
        (component j v) (lineDerivCLM ℂ (ek k) (component l Ws))‖
        ≤ 2 ^ (s + 1) * s * (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * ‖component j v‖
          * ‖lineDerivCLM ℂ (ek k) (component l Ws)‖ := by
      refine (norm_besselCommutator_le _ _ _ _).trans ?_
      have h0 : 0 ≤ 2 ^ (s + 1) * s * (sobolevEmbeddingConst (Sp n) (s - 1)).toReal *
          ‖component j v‖ * ‖lineDerivCLM ℂ (ek k) (component l Ws)‖ := by
        have : 0 ≤ s := by linarith
        have := (sobolevEmbeddingConst (Sp n) (s - 1)).toReal_nonneg
        positivity
      calc _ = (2 ^ (s + 1) * s * (sobolevEmbeddingConst (Sp n) (s - 1)).toReal *
            ‖component j v‖ * ‖lineDerivCLM ℂ (ek k) (component l Ws)‖) *
            ‖ContinuousLinearMap.mul ℂ ℂ‖ := by ring
        _ ≤ _ := mul_le_of_le_one_right h0 (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
    calc _ ≤ _ := norm_inner_le_norm _ _
      _ ≤ (2 ^ (s + 1) * s * (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * ‖component j v‖
            * ‖lineDerivCLM ℂ (ek k) (component l Ws)‖) * ‖Ws‖ :=
          mul_le_mul hC (hB i) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hK0 (norm_nonneg _)) (norm_nonneg _))
      _ ≤ (2 ^ (s + 1) * s * (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * ‖v‖
            * (2 * Real.pi * ‖ek k‖ * ‖Ws‖)) * ‖Ws‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 hK0) h2
            (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hQ := abs_re_Qform_le a hs hv (fB w) hB
  rw [key, Complex.add_re]
  have := neg_abs_le (Qform a hs v (fB w)).re
  have := neg_abs_le R.re
  nlinarith

/-- The constant of `exists_abs_re_inner_quasiOp_L2_le`. -/
def quasiL2Const (hs : (n : ℝ) / 2 + 1 < s) : ℝ :=
  Classical.choose (exists_abs_re_inner_quasiOp_L2_le a hs)

/-- If `(n : ℝ) / 2 + 1 < s`, then `quasiL2Const a hs` is nonnegative. -/
theorem quasiL2Const_nonneg (hs : (n : ℝ) / 2 + 1 < s) : 0 ≤ quasiL2Const a hs :=
  (Classical.choose_spec (exists_abs_re_inner_quasiOp_L2_le a hs)).1

/-- For real Sobolev fields with $s>n/2+1$, the absolute real part of the quasilinear $L^2$ energy
pairing is bounded by the background Sobolev norm times the squared $L^2$ norm of the test field,
up to `quasiL2Const`. -/
theorem abs_re_inner_quasiOp_L2_le (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s}
    (hv : IsRealVector v) {w : 𝐇[n, m] s} (hw : IsRealVector w) :
    |(⟪inclusion _ (s' := 0) (by linarith [one_lt_of_half_add_one_lt hs])
          (quasiOp a (r := s - 1) (by linarith) (by linarith) v (inclusion _ (by linarith) w)),
        (inclusion _ (s' := 0) (by linarith [one_lt_of_half_add_one_lt hs]) w :
          𝐇[n, m] 0)⟫_ℂ).re|
      ≤ quasiL2Const a hs * ‖v‖ *
        ‖(inclusion _ (s' := 0) (by linarith [one_lt_of_half_add_one_lt hs]) w : 𝐇[n, m] 0)‖ ^ 2 :=
  (Classical.choose_spec (exists_abs_re_inner_quasiOp_L2_le a hs)).2 v hv w hw

/-- The constant of `exists_re_inner_quasiOp_ge`. -/
def quasiEnergyConst (hs : (n : ℝ) / 2 + 1 < s) : ℝ :=
  Classical.choose (exists_re_inner_quasiOp_ge a hs)

/-- If `(n : ℝ) / 2 + 1 < s`, then `quasiEnergyConst a hs` is nonnegative. -/
theorem quasiEnergyConst_nonneg (hs : (n : ℝ) / 2 + 1 < s) : 0 ≤ quasiEnergyConst a hs :=
  (Classical.choose_spec (exists_re_inner_quasiOp_ge a hs)).1

/-- The real part of the Sobolev energy pairing is bounded below by minus the quasilinear energy
constant times the background norm and the squared solution norm. -/
theorem re_inner_quasiOp_ge (hs : (n : ℝ) / 2 + 1 < s) {v : 𝐇[n, m] s} (hv : IsRealVector v)
    {w : 𝐇[n, m] (s + 1)} (hw : IsRealVector w) :
    -(quasiEnergyConst a hs * ‖v‖ * ‖(inclusion _ (s' := s) (by linarith) w : 𝐇[n, m] s)‖ ^ 2)
      ≤ (⟪quasiOp a (r := s) (by linarith) le_rfl v w,
          (inclusion _ (s' := s) (by linarith) w : 𝐇[n, m] s)⟫_ℂ).re :=
  (Classical.choose_spec (exists_re_inner_quasiOp_ge a hs)).2 v hv w hw

end HyperbolicEquations.Quasilinear
