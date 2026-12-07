import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.L55Coords

/-!
# Lemma 5.5 (proof, part 3): local norms, pieces and the term bounds

Homogeneity of the local norms, the local estimates of the pieces, uniform bounds along lists of
directions, the term list `Dl`/`Tm` of `N(f, g)` (`nonlinColl_eq_Tm`), `fpr_le`, `term_bound`,
`comm_right_terms` (namespace `L55`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos one_le_bracket)

variable {γ : ℝ}

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin 3) ℝ

section L55proof

open KineticTheory.Implosion.PhaseCalc
open KineticTheory.Implosion.PhaseEmbedding (Idx ed phi coords)
open Filter
open scoped ContDiff

-- (part 9)
namespace L55

variable {γ : ℝ}

/-! #### Homogeneity of the local norms -/

/-- `sigmaLoc γ c u (fun V => a * φ V)` equals `|a| * sigmaLoc γ c u φ`. -/
theorem sigmaLoc_smul (c : ℝ) (u : Vel 3) (a : ℝ) (φ : Vel 3 → ℝ) :
    sigmaLoc γ c u (fun V => a * φ V) = |a| * sigmaLoc γ c u φ := by
  unfold sigmaLoc sigmaLocSq
  have e : (fun W => (fun V => a * φ V) (u + c • W)) = a • fun W => φ (u + c • W) := rfl
  rw [e, landauDissNormSq_smul, ← mul_assoc, mul_comm (ENNReal.ofReal (c ^ (γ + 6))),
    mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_mul
    (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- `wL2 N c u (fun V => a * φ V)` equals `|a| * wL2 N c u φ`. -/
theorem wL2_smul (N c : ℝ) (u : Vel 3) (a : ℝ) (φ : Vel 3 → ℝ) :
    wL2 N c u (fun V => a * φ V) = |a| * wL2 N c u φ := by
  unfold wL2
  have e : ∀ V, ENNReal.ofReal (bracket (ringV c u V) ^ (-(2 * N)) * (a * φ V) ^ 2) =
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (bracket (ringV c u V) ^ (-(2 * N)) * φ V ^ 2) := by
    intro V
    rw [← ENNReal.ofReal_mul (sq_nonneg a)]; congr 1; ring
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- If `∀ i ∈ T, 0 ≤ a i`, then `√(∑ i ∈ T, a i)` is bounded above by `∑ i ∈ T, √(a i)`. -/
theorem sqrt_sum_le_sum_sqrt {ι : Type*} (T : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ T, 0 ≤ a i) :
    √(∑ i ∈ T, a i) ≤ ∑ i ∈ T, √(a i) := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun i hi => Real.sqrt_nonneg _)]
  calc ∑ i ∈ T, a i = ∑ i ∈ T, √(a i) ^ 2 :=
        Finset.sum_congr rfl fun i hi => (Real.sq_sqrt (ha i hi)).symm
    _ ≤ (∑ i ∈ T, √(a i)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _

/-- **`wL2` from a pointwise bound** by a finite sum. -/
theorem wL2_le_sum {ι : Type*} (T : Finset ι) {N c : ℝ} {u : Vel 3} {φ : Vel 3 → ℝ}
    {ψ : ι → Vel 3 → ℝ} {K : ℝ} (hK : 0 ≤ K) (hψc : ∀ i ∈ T, Continuous (ψ i))
    (hψ : ∀ i ∈ T, (∫⁻ V, ENNReal.ofReal (ψ i V ^ 2)) ≠ ⊤)
    (h : ∀ V, bracket (ringV c u V) ^ (-N) * |φ V| ≤ K * ∑ i ∈ T, |ψ i V|) :
    wL2 N c u φ ≤ K * √(T.card) * ∑ i ∈ T, l2Norm (ψ i) := by
  have hpt : ∀ V, bracket (ringV c u V) ^ (-(2 * N)) * φ V ^ 2 ≤
      K ^ 2 * T.card * ∑ i ∈ T, ψ i V ^ 2 := by
    intro V
    have hJ := bracket_pos (ringV c u V)
    have hpow : (bracket (ringV c u V) ^ (-N)) ^ 2 = bracket (ringV c u V) ^ (-(2 * N)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le]; congr 1; push_cast; ring
    have e : bracket (ringV c u V) ^ (-(2 * N)) * φ V ^ 2 =
        (bracket (ringV c u V) ^ (-N) * |φ V|) ^ 2 := by
      rw [mul_pow, sq_abs, hpow]
    rw [e]
    have h0 : 0 ≤ bracket (ringV c u V) ^ (-N) * |φ V| := by positivity
    calc (bracket (ringV c u V) ^ (-N) * |φ V|) ^ 2 ≤ (K * ∑ i ∈ T, |ψ i V|) ^ 2 :=
          pow_le_pow_left₀ h0 (h V) 2
      _ = K ^ 2 * (∑ i ∈ T, |ψ i V|) ^ 2 := by ring
      _ ≤ K ^ 2 * (T.card * ∑ i ∈ T, |ψ i V| ^ 2) := by
          gcongr; exact sq_sum_le_card_mul_sum_sq
      _ = _ := by simp only [sq_abs]; ring
  have hint : ∫⁻ V, ENNReal.ofReal (K ^ 2 * T.card * ∑ i ∈ T, ψ i V ^ 2) =
      ENNReal.ofReal (K ^ 2 * T.card) * ∑ i ∈ T, ∫⁻ V, ENNReal.ofReal (ψ i V ^ 2) := by
    have e1 : ∀ V, ENNReal.ofReal (K ^ 2 * T.card * ∑ i ∈ T, ψ i V ^ 2) =
        ENNReal.ofReal (K ^ 2 * T.card) * ∑ i ∈ T, ENNReal.ofReal (ψ i V ^ 2) := fun V => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    simp_rw [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i hi =>
      (show Continuous fun V => ψ i V ^ 2 from
        (hψc i hi).pow 2).measurable.ennreal_ofReal.aemeasurable]
  have hfin : ENNReal.ofReal (K ^ 2 * T.card) * ∑ i ∈ T, ∫⁻ V, ENNReal.ofReal (ψ i V ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 hψ)
  unfold wL2
  calc √(∫⁻ V, ENNReal.ofReal (bracket (ringV c u V) ^ (-(2 * N)) * φ V ^ 2)).toReal
      ≤ √(ENNReal.ofReal (K ^ 2 * T.card) * ∑ i ∈ T, ∫⁻ V, ENNReal.ofReal (ψ i V ^ 2)).toReal := by
        refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
        rw [← hint]
        exact lintegral_mono fun V => ENNReal.ofReal_le_ofReal (hpt V)
    _ = √(K ^ 2 * T.card) * √(∑ i ∈ T, (∫⁻ V, ENNReal.ofReal (ψ i V ^ 2)).toReal) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_sum fun i hi => hψ i hi, Real.sqrt_mul (by positivity)]
    _ ≤ (K * √(T.card)) * ∑ i ∈ T, l2Norm (ψ i) := by
        rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
        gcongr
        exact sqrt_sum_le_sum_sqrt T fun i _ => ENNReal.toReal_nonneg

end L55

-- (part 10)
namespace L55

variable {γ : ℝ}

/-- The pieces of the decomposition (5.10) after moving `V̊` into the `f`-slot. -/
inductive Pc
  /-- The diffusion term given by the velocity divergence of the collision matrix applied to the
  gradient. -/
  | p0
  /-- The velocity divergence of the input times the collision drift. -/
  | p1
  /-- The velocity divergence of the input times column `k` of the collision matrix. -/
  | p2 (k : Fin 3)
  /-- Component `k` of the collision matrix applied to the velocity gradient. -/
  | p3 (k : Fin 3)
  /-- Entry `(j, k)` of the collision matrix multiplied by the input. -/
  | p4 (j k : Fin 3)
  /-- Component `k` of the collision drift multiplied by the input. -/
  | p5 (k : Fin 3)

/-- The bilinear phase operator of a piece. -/
def Pc.op (γ : ℝ) : Pc → PhaseFn → PhaseFn → PhaseFn
  | .p0 => P0 γ
  | .p1 => P1 γ
  | .p2 k => P2 γ k
  | .p3 k => P3 γ k
  | .p4 j k => P4 γ j k
  | .p5 k => P5 γ k

/-- The power of `C̄_s⁻¹` accompanying a piece. -/
def Pc.cp : Pc → ℕ
  | .p0 => 0
  | .p1 => 0
  | .p2 _ => 1
  | .p3 _ => 1
  | .p4 _ _ => 2
  | .p5 _ => 1

/-- Each bilinear piece of the collision decomposition obeys the product rule on the collision and
smooth test classes for nonnegative kinetic exponent. -/
theorem Pc.derivB (hγ : 0 ≤ γ) : ∀ τ : Pc, DerivB SFc Sm (τ.op γ)
  | .p0 => derivB_P0 hγ
  | .p1 => derivB_P1 hγ
  | .p2 k => derivB_P2 hγ k
  | .p3 k => derivB_P3 hγ k
  | .p4 j k => derivB_P4 hγ j k
  | .p5 k => derivB_P5 hγ k

variable (B' : Background) (s : ℝ)

/-- `Fs B' s f P` equals `Fs B' s (f * P) one`. -/
theorem Fs_eq (f P : PhaseFn) : Fs B' s f P = Fs B' s (f * P) one := by
  funext X V; simp [Fs, one]

section Pieces

variable {f g : PhaseFn} (X : Vel 3) (hγ : 0 ≤ γ) (hf : LocDecay (jt f)) (hg : Sm g)
  (hfX : IsSchwartzFn (f X)) (hgX : IsSchwartzFn (g X))
include hγ hf hg hfX hgX

/-- `Npc γ (B'.Cs s X) (B'.Ubar X) 0 (𝔟 k) e' (f X) (g X) V` equals `(B'.Cs s X)⁻¹ * P2 γ k (Fs B'
s f one) g X V`. -/
theorem Npc0_eq (k : Fin 3) (e' V : Vel 3) :
    Npc γ (B'.Cs s X) (B'.Ubar X) 0 (𝔟 k) e' (f X) (g X) V =
      (B'.Cs s X)⁻¹ * P2 γ k (Fs B' s f one) g X V := by
  have hc := B'.Cs_pos s X
  obtain ⟨C, -, -⟩ := field_const_regular hγ hc (B'.Ubar X) hfX hgX (𝔟 k)
  have hF := sfc_Fs B' s hf locPoly_one
  simp only [Npc]
  congr 1
  rw [divergence_coord X ((C.differentiable one_ne_zero) V)
    (H := fun j => g * Acoef γ j k (Fs B' s f one))
    (fun j => sm_mul hg (sm_Acoef hγ hF j k)) (fun j x => ?_)]
  · simp only [P2, finsum_apply']
  · rw [inner_smul_right, inner_Aloc_basis B' s X hγ hf j k x]; rfl

omit hgX in
/-- `Npc γ (B'.Cs s X) (B'.Ubar X) 1 (𝔟 k) e' (f X) (g X) V` equals `(B'.Cs s X)⁻¹ * P3 γ k (Fs B'
s f one) g X V`. -/
theorem Npc1_eq (k : Fin 3) (e' V : Vel 3) :
    Npc γ (B'.Cs s X) (B'.Ubar X) 1 (𝔟 k) e' (f X) (g X) V =
      (B'.Cs s X)⁻¹ * P3 γ k (Fs B' s f one) g X V := by
  simp only [Npc, P3, finsum_apply']
  rw [inner_Aloc_vec B' s X hγ hf hfX]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_gradient_basis X hg, mul_comm]; rfl

omit hg hfX hgX in
/-- `Npc γ (B'.Cs s X) (B'.Ubar X) 2 (𝔟 j) (𝔟 k) (f X) (g X) V` equals `(B'.Cs s X)⁻¹ ^ 2 * P4 γ j
k (Fs B' s f one) g X V`. -/
theorem Npc2_eq (j k : Fin 3) (V : Vel 3) :
    Npc γ (B'.Cs s X) (B'.Ubar X) 2 (𝔟 j) (𝔟 k) (f X) (g X) V =
      (B'.Cs s X)⁻¹ ^ 2 * P4 γ j k (Fs B' s f one) g X V := by
  simp only [Npc, P4, Pi.mul_apply]
  rw [inner_Aloc_basis B' s X hγ hf j k V]; ring

omit hg hfX hgX in
/-- `Npc γ (B'.Cs s X) (B'.Ubar X) 3 (𝔟 k) e' (f X) (g X) V` equals `(B'.Cs s X)⁻¹ * P5 γ k (Fs B'
s f one) g X V`. -/
theorem Npc3_eq (k : Fin 3) (e' V : Vel 3) :
    Npc γ (B'.Cs s X) (B'.Ubar X) 3 (𝔟 k) e' (f X) (g X) V =
      (B'.Cs s X)⁻¹ * P5 γ k (Fs B' s f one) g X V := by
  simp only [Npc, P5, Pi.mul_apply]
  rw [real_inner_comm, inner_bloc_basis B' s X hγ hf k V]; ring

end Pieces

omit B' s in
/-- If `jt F` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position, then `F X` is a Schwartz function. -/
theorem isSchwartzFn_of_locDecay {F : PhaseFn} (hF : LocDecay (jt F)) (X : Vel 3) :
    IsSchwartzFn (F X) := by
  have hs : ContDiff ℝ ∞ (F X) := by
    have h : ContDiff ℝ ∞ ((fun p : Vel 3 × Vel 3 => F p.1 p.2) ∘ fun V : Vel 3 => (X, V)) :=
      hF.1.comp (contDiff_const.prodMk contDiff_id)
    exact h
  exact ⟨⟨F X, hs, hF.slice_decay X⟩, rfl⟩

/-- **The local bound for every piece**, with a general `f`-slot `M₁^{1/2} f P`. -/
theorem piece_bound (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (B' : Background) (s : ℝ) (X : Vel 3) (f P g : PhaseFn), LocDecay (jt f) →
      LocPoly (jt P) → Sm g → IsSchwartzFn (g X) → ∀ h : Vel 3 → ℝ, IsSchwartzFn h →
      ∀ τ : Pc,
      Integrable (fun V => (B'.Cs s X)⁻¹ ^ τ.cp * τ.op γ (Fs B' s f P) g X V * h V) ∧
      |∫ V, (B'.Cs s X)⁻¹ ^ τ.cp * τ.op γ (Fs B' s f P) g X V * h V| ≤
        K * (B'.Cs s X)⁻¹ ^ 3 * wL2 N (B'.Cs s X) (B'.Ubar X) (fun W => f X W * P X W) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (g X) * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) h := by
  obtain ⟨C₁, hC₁⟩ := Nloc_le hγ N hN
  obtain ⟨C₂, hC₂0, hC₂⟩ := Npc_le hγ N hN
  refine ⟨|C₁| + C₂, by positivity, fun B' s X f P g hf hP hg hgX h hh τ => ?_⟩
  have hc := B'.Cs_pos s X
  set c := B'.Cs s X
  set u := B'.Ubar X
  have hfP : LocDecay (jt (f * P)) := hf.mul hP
  have hfPX : IsSchwartzFn ((f * P) X) := isSchwartzFn_of_locDecay hfP X
  have hW := wL2_nonneg N c u ((f * P) X)
  have hσg : 0 ≤ sigmaLoc γ c u (g X) := Real.sqrt_nonneg _
  have hσh : 0 ≤ sigmaLoc γ c u h := Real.sqrt_nonneg _
  have hci : 0 ≤ c⁻¹ ^ 3 := by positivity
  have hX : 0 ≤ c⁻¹ ^ 3 * wL2 N c u ((f * P) X) * sigmaLoc γ c u (g X) * sigmaLoc γ c u h := by
    positivity
  have m1 : ∀ x : ℝ, x * c⁻¹ ^ 3 * wL2 N c u ((f * P) X) * sigmaLoc γ c u (g X) *
      sigmaLoc γ c u h = x * (c⁻¹ ^ 3 * wL2 N c u ((f * P) X) * sigmaLoc γ c u (g X) *
      sigmaLoc γ c u h) := fun x => by ring
  have hC1 : C₁ ≤ |C₁| + C₂ := (le_abs_self _).trans (le_add_of_nonneg_right hC₂0)
  have hC2 : C₂ ≤ |C₁| + C₂ := le_add_of_nonneg_left (abs_nonneg _)
  rw [Fs_eq B' s f P]
  show Integrable (fun V => c⁻¹ ^ τ.cp * τ.op γ (Fs B' s (f * P) one) g X V * h V) ∧
    |∫ V, c⁻¹ ^ τ.cp * τ.op γ (Fs B' s (f * P) one) g X V * h V| ≤
      (|C₁| + C₂) * c⁻¹ ^ 3 * wL2 N c u ((f * P) X) * sigmaLoc γ c u (g X) * sigmaLoc γ c u h
  cases τ with
  | p0 =>
    have e : ∀ V, c⁻¹ ^ Pc.p0.cp * Pc.p0.op γ (Fs B' s (f * P) one) g X V * h V =
        Nloc γ c u 0 ((f * P) X) (g X) V * h V := fun V => by
      simp only [Pc.cp, Pc.op, pow_zero, one_mul]
      rw [N0_eq B' s X hγ hfP hg hfPX hgX]
    simp_rw [e]
    refine ⟨integrable_Nloc_mul hγ hc u hfPX hgX hh 0, (hC₁ 0 c hc u _ _ _ hfPX hgX hh).trans ?_⟩
    rw [m1, m1]; exact mul_le_mul_of_nonneg_right hC1 hX
  | p1 =>
    have e : ∀ V, c⁻¹ ^ Pc.p1.cp * Pc.p1.op γ (Fs B' s (f * P) one) g X V * h V =
        -(Nloc γ c u 1 ((f * P) X) (g X) V * h V) := fun V => by
      simp only [Pc.cp, Pc.op, pow_zero, one_mul]
      rw [N1_eq B' s X hγ hfP hg hfPX hgX]; ring
    simp_rw [e]
    refine ⟨(integrable_Nloc_mul hγ hc u hfPX hgX hh 1).neg, ?_⟩
    rw [integral_neg, abs_neg]
    refine (hC₁ 1 c hc u _ _ _ hfPX hgX hh).trans ?_
    rw [m1, m1]; exact mul_le_mul_of_nonneg_right hC1 hX
  | p2 k =>
    have e : ∀ V, c⁻¹ ^ (Pc.p2 k).cp * (Pc.p2 k).op γ (Fs B' s (f * P) one) g X V * h V =
        Npc γ c u 0 (𝔟 k) 0 ((f * P) X) (g X) V * h V := fun V => by
      simp only [Pc.cp, Pc.op, pow_one]
      rw [Npc0_eq B' s X hγ hfP hg hfPX hgX]
    simp_rw [e]
    obtain ⟨hi, hb⟩ := hC₂ c hc u (𝔟 k) 0 (Implosion.norm_basis k) (by simp) _ _ _ hfPX hgX hh 0
    refine ⟨hi, hb.trans ?_⟩
    rw [m1, m1]; exact mul_le_mul_of_nonneg_right hC2 hX
  | p3 k =>
    have e : ∀ V, c⁻¹ ^ (Pc.p3 k).cp * (Pc.p3 k).op γ (Fs B' s (f * P) one) g X V * h V =
        Npc γ c u 1 (𝔟 k) 0 ((f * P) X) (g X) V * h V := fun V => by
      simp only [Pc.cp, Pc.op, pow_one]
      rw [Npc1_eq B' s X hγ hfP hg hfPX]
    simp_rw [e]
    obtain ⟨hi, hb⟩ := hC₂ c hc u (𝔟 k) 0 (Implosion.norm_basis k) (by simp) _ _ _ hfPX hgX hh 1
    refine ⟨hi, hb.trans ?_⟩
    rw [m1, m1]; exact mul_le_mul_of_nonneg_right hC2 hX
  | p4 j k =>
    have e : ∀ V, c⁻¹ ^ (Pc.p4 j k).cp * (Pc.p4 j k).op γ (Fs B' s (f * P) one) g X V * h V =
        Npc γ c u 2 (𝔟 j) (𝔟 k) ((f * P) X) (g X) V * h V := fun V => by
      simp only [Pc.cp, Pc.op]
      rw [Npc2_eq B' s X hγ hfP]
    simp_rw [e]
    obtain ⟨hi, hb⟩ := hC₂ c hc u (𝔟 j) (𝔟 k) (Implosion.norm_basis j) (Implosion.norm_basis k) _ _
        _ hfPX
      hgX hh 2
    refine ⟨hi, hb.trans ?_⟩
    rw [m1, m1]; exact mul_le_mul_of_nonneg_right hC2 hX
  | p5 k =>
    have e : ∀ V, c⁻¹ ^ (Pc.p5 k).cp * (Pc.p5 k).op γ (Fs B' s (f * P) one) g X V * h V =
        Npc γ c u 3 (𝔟 k) 0 ((f * P) X) (g X) V * h V := fun V => by
      simp only [Pc.cp, Pc.op, pow_one]
      rw [Npc3_eq B' s X hγ hfP]
    simp_rw [e]
    obtain ⟨hi, hb⟩ := hC₂ c hc u (𝔟 k) 0 (Implosion.norm_basis k) (by simp) _ _ _ hfPX hgX hh 3
    refine ⟨hi, hb.trans ?_⟩
    rw [m1, m1]; exact mul_le_mul_of_nonneg_right hC2 hX

end L55

-- (part 11)
namespace L55

variable {γ : ℝ} (B' : Background) (Wt : SpatialWeight) (s : ℝ)

/-- The weight `φ₁^{|α|} C̄_s^{|β|}` of a list of directions. -/
def wt (t : List Idx) (X : Vel 3) : ℝ := Wt.φ X ^ (aX t).abs * B'.Cs s X ^ (aV t).abs

/-- The weighted derivative along a list of coordinate directions. -/
def Dt (t : List Idx) (H : PhaseFn) (X V : Vel 3) : ℝ := wt B' Wt s t X * ddL (t.map ed) H X V

/-- If `q ∈ splits t`, then `wt B' Wt s t X` equals `wt B' Wt s q.1 X * wt B' Wt s q.2 X`. -/
theorem wt_split {t : List Idx} {q : List Idx × List Idx} (hq : q ∈ splits t) (X : Vel 3) :
    wt B' Wt s t X = wt B' Wt s q.1 X * wt B' Wt s q.2 X := by
  unfold wt
  rw [← aX_add hq, ← aV_add hq, Implosion.PhaseCalc.miabs_add, Implosion.PhaseCalc.miabs_add,
      pow_add, pow_add]; ring

/-- If `H` is jointly smooth, then `Dt B' Wt s t H X V` equals `B'.Dab Wt s (aX t) (aV t) H X V`.
-/
theorem Dt_eq_Dab {H : PhaseFn} (hH : Sm H) (t : List Idx) (X V : Vel 3) :
    Dt B' Wt s t H X V = B'.Dab Wt s (aX t) (aV t) H X V := by
  rw [Dab_eq_ddL B' Wt s hH]; rfl

/-- **Weighted Leibniz rule for products.** -/
theorem Dt_mul {A Bf : PhaseFn} (hA : Sm A) (hB : Sm Bf) (t : List Idx) (X V : Vel 3) :
    Dt B' Wt s t (A * Bf) X V =
      ((splits t).map fun q => Dt B' Wt s q.1 A X V * Dt B' Wt s q.2 Bf X V).sum := by
  have hDB : DerivB Sm Sm fun F g => F * g :=
    DerivB.mulU (DerivU.id fun _ h => h) (DerivU.id fun _ h => h)
  unfold Dt
  rw [DerivB.ddL_eq_sum hDB sm_closed sm_closed hA hB, splits_map, List.map_map]
  have e : ∀ L : List (List Idx × List Idx), (∀ q ∈ L, q ∈ splits t) →
      wt B' Wt s t X * ((L.map ((fun s => ddL s.1 A * ddL s.2 Bf) ∘
        fun s => (s.1.map ed, s.2.map ed))).sum X V) =
      (L.map fun q => wt B' Wt s q.1 X * ddL (q.1.map ed) A X V *
        (wt B' Wt s q.2 X * ddL (q.2.map ed) Bf X V)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, Function.comp_apply,
        Pi.mul_apply]
      rw [mul_add, ih fun q' hq' => hL q' (List.mem_cons_of_mem _ hq'),
        wt_split B' Wt s (hL q List.mem_cons_self)]
      ring
  exact e _ fun q hq => hq

omit B' Wt s in
/-- The absolute value of `(L.map F).sum` is bounded above by `(L.map fun i => |F i|).sum`. -/
theorem list_abs_sum_le {ι : Type*} (L : List ι) (F : ι → ℝ) :
    |(L.map F).sum| ≤ (L.map fun i => |F i|).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- If `A` is jointly smooth and `Bf` is jointly smooth, then the absolute value of `Dt B' Wt s t
(A * Bf) X V` is bounded above by `((splits t).map fun q => |Dt B' Wt s q.1 A X V| * |Dt B' Wt s
q.2 Bf X V|).sum`. -/
theorem abs_Dt_mul_le {A Bf : PhaseFn} (hA : Sm A) (hB : Sm Bf) (t : List Idx) (X V : Vel 3) :
    |Dt B' Wt s t (A * Bf) X V| ≤
      ((splits t).map fun q => |Dt B' Wt s q.1 A X V| * |Dt B' Wt s q.2 Bf X V|).sum := by
  rw [Dt_mul B' Wt s hA hB]
  refine (list_abs_sum_le _ _).trans (le_of_eq ?_)
  simp only [abs_mul]

omit B' Wt s in
/-- `wL2_le_sum` indexed by a list. -/
theorem wL2_le_list {ι : Type*} (L : List ι) {N c : ℝ} {u : Vel 3} {φ : Vel 3 → ℝ}
    {ψ : ι → Vel 3 → ℝ} {K : ℝ} (hK : 0 ≤ K) (hψc : ∀ i ∈ L, Continuous (ψ i))
    (hψ : ∀ i ∈ L, (∫⁻ V, ENNReal.ofReal (ψ i V ^ 2)) ≠ ⊤)
    (h : ∀ V, bracket (ringV c u V) ^ (-N) * |φ V| ≤ K * (L.map fun i => |ψ i V|).sum) :
    wL2 N c u φ ≤ K * √L.length * (L.map fun i => l2Norm (ψ i)).sum := by
  have hmem : ∀ j : Fin L.length, L[j.1] ∈ L := fun j => List.getElem_mem _
  have := wL2_le_sum (Finset.univ : Finset (Fin L.length)) (ψ := fun j => ψ L[j.1]) hK
    (fun j _ => hψc _ (hmem j)) (fun j _ => hψ _ (hmem j))
    (fun V => (h V).trans_eq (by rw [Fin.sum_univ_fun_getElem L fun i => |ψ i V|]))
  rwa [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_fun_getElem L fun i => l2Norm (ψ i)]
    at this

omit B' Wt s in
/-- If `φ` is a Schwartz function, then `(∫⁻ V, ENNReal.ofReal (φ V ^ 2))` is finite. -/
theorem lintegral_sq_ne_top {φ : Vel 3 → ℝ} (hφ : IsSchwartzFn φ) :
    (∫⁻ V, ENNReal.ofReal (φ V ^ 2)) ≠ ⊤ := by
  have hi := schwartzFn_integrable_sq hφ
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun V => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-! #### Uniform bounds along lists of directions -/

/-- `|D_t H| ≤ K W` for all lists `t` of length `≤ n`, uniformly over siblings and `s ≥ 0`. -/
def UB (B : Background) (n : ℕ) (H : Background → ℝ → PhaseFn)
    (W : Background → ℝ → Vel 3 → Vel 3 → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V (t : List Idx), t.length ≤ n →
    |Dt B' Wt s t (H B' s) X V| ≤ K * W B' s X V

omit B' s in
/-- Multiplication combines uniform derivative bounds with the product weight. -/
theorem UB.mul (B : Background) (n : ℕ) {H₁ H₂ : Background → ℝ → PhaseFn}
    {W₁ W₂ : Background → ℝ → Vel 3 → Vel 3 → ℝ} (hW₁ : ∀ B' s X V, 0 ≤ W₁ B' s X V)
    (hW₂ : ∀ B' s X V, 0 ≤ W₂ B' s X V)
    (hS₁ : ∀ B' s, Sm (H₁ B' s)) (hS₂ : ∀ B' s, Sm (H₂ B' s))
    (h₁ : UB Wt B n H₁ W₁) (h₂ : UB Wt B n H₂ W₂) :
    UB Wt B n (fun B' s => H₁ B' s * H₂ B' s) (fun B' s X V => W₁ B' s X V * W₂ B' s X V) := by
  obtain ⟨K₁, hK₁, h₁⟩ := h₁
  obtain ⟨K₂, hK₂, h₂⟩ := h₂
  refine ⟨2 ^ n * (K₁ * K₂), by positivity, fun B' hB' s hs X V t ht => ?_⟩
  refine (abs_Dt_mul_le B' Wt s (hS₁ B' s) (hS₂ B' s) t X V).trans ?_
  have hq : ∀ q ∈ splits t, |Dt B' Wt s q.1 (H₁ B' s) X V| * |Dt B' Wt s q.2 (H₂ B' s) X V| ≤
      K₁ * K₂ * (W₁ B' s X V * W₂ B' s X V) := by
    intro q hq
    have hl := mem_splits_length hq
    have e1 := h₁ B' hB' s hs X V q.1 (by omega)
    have e2 := h₂ B' hB' s hs X V q.2 (by omega)
    calc _ ≤ (K₁ * W₁ B' s X V) * (K₂ * W₂ B' s X V) :=
          mul_le_mul e1 e2 (abs_nonneg _) (mul_nonneg hK₁ (hW₁ B' s X V))
      _ = _ := by ring
  calc ((splits t).map fun q => |Dt B' Wt s q.1 (H₁ B' s) X V| *
        |Dt B' Wt s q.2 (H₂ B' s) X V|).sum
      ≤ ((splits t).map fun _ => K₁ * K₂ * (W₁ B' s X V * W₂ B' s X V)).sum :=
        List.sum_le_sum fun q hq' => hq q hq'
    _ = 2 ^ t.length * (K₁ * K₂ * (W₁ B' s X V * W₂ B' s X V)) := by
        rw [List.map_const', List.sum_replicate, length_splits, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := by
        have := mul_nonneg (mul_nonneg hK₁ hK₂) (mul_nonneg (hW₁ B' s X V) (hW₂ B' s X V))
        rw [mul_assoc (2 ^ n : ℝ)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) this

omit B' s in
/-- A uniform derivative bound persists under domination by the new weight with the stated
constant. -/
theorem UB.mono (B : Background) (n : ℕ) {H : Background → ℝ → PhaseFn}
    {W W' : Background → ℝ → Vel 3 → Vel 3 → ℝ} (hW : ∀ B' s X V, W B' s X V ≤ W' B' s X V)
    (h : UB Wt B n H W) : UB Wt B n H W' := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, hK, fun B' hB' s hs X V t ht =>
    (h B' hB' s hs X V t ht).trans (mul_le_mul_of_nonneg_left (hW B' s X V) hK)⟩

omit B' s in
/-- `UB` from bounds on `D_{α,β}` for `|α| + |β| ≤ n`. -/
theorem UB.of_Dab' (B : Background) (n : ℕ) {H : Background → ℝ → PhaseFn}
    {W : Background → ℝ → Vel 3 → Vel 3 → ℝ} (hW : ∀ B' s X V, 0 ≤ W B' s X V)
    (hH : ∀ B' s, Sm (H B' s))
    (h : ∀ α β : MI, α.abs + β.abs ≤ n → ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      |B'.Dab Wt s α β (H B' s) X V| ≤ C * W B' s X V) : UB Wt B n H W := by
  classical
  have h' : ∀ α β : MI, ∃ C : ℝ, α.abs + β.abs ≤ n → ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ X V, |B'.Dab Wt s α β (H B' s) X V| ≤ C * W B' s X V := by
    intro α β
    by_cases hn : α.abs + β.abs ≤ n
    · obtain ⟨C, hC⟩ := h α β hn; exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose C hC using h'
  refine ⟨∑ p ∈ miPairs n, |C p.1 p.2|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun B' hB' s hs X V t ht => ?_⟩
  rw [Dt_eq_Dab B' Wt s (hH B' s)]
  have hmem : (aX t, aV t) ∈ miPairs n := by
    rw [PhaseCalc.mem_miPairs, abs_aX_add_aV]; exact ht
  have hn : (aX t).abs + (aV t).abs ≤ n := by rw [abs_aX_add_aV]; exact ht
  refine (hC _ _ hn B' hB' s hs X V).trans ?_
  calc C (aX t) (aV t) * W B' s X V ≤ |C (aX t) (aV t)| * W B' s X V :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hW B' s X V)
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun p : MI × MI => |C p.1 p.2|)
          (fun _ _ => abs_nonneg _) hmem) (hW B' s X V)

omit B' Wt s in
/-- `ddL l one` equals `if l = [] then one else 0`. -/
theorem ddL_one (l : List (Vel 3 × Vel 3)) : ddL l one = if l = [] then one else 0 := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have h0 : ∀ c : ℝ, dd u (fun _ _ => c) = 0 := fun c => by
      funext X V; show fderiv ℝ (fun _ => c) (X, V) u = 0; simp
    rw [if_neg (List.cons_ne_nil u l), ddL_cons, ih]
    split_ifs
    · exact h0 1
    · exact h0 0

omit s in
/-- The constant multiplier one satisfies uniform weighted derivative bounds with unit weight. -/
theorem UB_one (B : Background) (n : ℕ) :
    UB Wt B n (fun _ _ => one) (fun _ _ _ _ => 1) := by
  refine ⟨1, zero_le_one, fun B' _ s _ X V t _ => ?_⟩
  unfold Dt
  rw [ddL_one]
  by_cases ht : t.map ed = []
  · rw [if_pos ht, List.map_eq_nil_iff.1 ht]
    simp [wt, one, aX, aV, MI.abs]
  · rw [if_neg ht]; simp

omit s in
/-- The normalized velocity coordinate satisfies the uniform derivative bounds with its indicated
bracket weight. -/
theorem UB_Vk (B : Background) (n : ℕ) (k : Fin 3) :
    UB Wt B n (fun B' s => Vk B' s k) (fun B' s X V => bracket (B'.Vring s X V)) :=
  UB.of_Dab' Wt B n (fun B' s X V => (bracket_pos _).le)
    (fun B' s => sm_Vk B' s k) fun α β _ => by
      obtain ⟨C, hC⟩ := deriv_Vk_le Wt B α β
      exact ⟨C, fun B' hB' s hs X V => hC B' hB' s hs X V k⟩

omit s in
/-- The inverse sound speed satisfies the uniform derivative bounds at the indicated spatial and
velocity weights. -/
theorem UB_cinv (B : Background) (n p : ℕ) :
    UB Wt B n (fun B' s => fun Y (_ : Vel 3) => (B'.Cs s Y)⁻¹ ^ p)
      (fun B' s X _ => (B'.Cs s X)⁻¹ ^ p) :=
  UB.of_Dab' Wt B n (fun B' s X V => by have := B'.Cs_pos s X; positivity)
    (fun B' s => sm_cinv_pow B' s p) fun α β _ => deriv_cinv_le Wt B α β p

omit s in
/-- The multiplier `smP` satisfies the uniform weighted derivative bounds. -/
theorem UB_smP (B : Background) (n : ℕ) :
    UB Wt B n (fun B' s => smP B' s)
      (fun B' s X V => bracket (B'.Vring s X V) ^ (2 * n) * smP B' s X V) := by
  refine UB.of_Dab' Wt B n (fun B' s X V => ?_) (fun B' s => sm_smP B' s) fun α β hn => ?_
  · have := smP_pos B' s X V; have := bracket_pos (B'.Vring s X V); positivity
  · obtain ⟨C, hC⟩ := Background.deriv_sqrtM1_le B Wt α β
    refine ⟨|C|, fun B' hB' s hs X V => ((hC B' hB' s hs X V).1).trans ?_⟩
    have hJ := one_le_bracket (B'.Vring s X V)
    have hp : bracket (B'.Vring s X V) ^ (β.abs + 2 * α.abs) ≤ bracket (B'.Vring s X V) ^ (2 * n) :=
      pow_le_pow_right₀ hJ (by omega)
    have hm := (smP_pos B' s X V).le
    have hm' : √(B'.M1 s X V) = smP B' s X V := rfl
    rw [hm']
    calc C * bracket (B'.Vring s X V) ^ (β.abs + 2 * α.abs) * smP B' s X V
        ≤ |C| * bracket (B'.Vring s X V) ^ (2 * n) * smP B' s X V := by
          gcongr
          · exact le_abs_self _
      _ = _ := by ring

end L55

-- (part 12)
namespace L55

variable {γ : ℝ}

/-- The `f`-slot multipliers `1`, `V̊ₖ`, `V̊ₖV̊ⱼ`. -/
inductive Sl
  /-- The constant multiplier one in the first argument. -/
  | one
  /-- Multiplication by the normalized relative velocity coordinate `k` in the first argument. -/
  | v (k : Fin 3)
  /-- Multiplication by the product of the normalized relative velocity coordinates `k` and `j`.
  -/
  | vv (k j : Fin 3)

/-- The multiplier as a phase function. -/
def Sl.P (B' : Background) (s : ℝ) : Sl → PhaseFn
  | .one => L55.one
  | .v k => L55.one * Vk B' s k
  | .vv k j => L55.one * Vk B' s k * Vk B' s j

/-- Each first-slot velocity multiplier has locally uniform polynomial derivative bounds in
velocity. -/
theorem Sl.locPoly (B' : Background) (s : ℝ) : ∀ σ : Sl, LocPoly (jt (σ.P B' s))
  | .one => locPoly_one
  | .v k => locPoly_mul locPoly_one (locPoly_Vk B' s k)
  | .vv k j => locPoly_mul (locPoly_mul locPoly_one (locPoly_Vk B' s k)) (locPoly_Vk B' s j)

/-- **The decomposition (5.10) as a list** `(coefficient, piece, slot)`. -/
def Dl : List (ℝ × Pc × Sl) :=
  [(1, .p0, .one), (-1, .p1, .one)] ++
    (List.finRange 3).map (fun k => (-kappa2, .p2 k, .v k)) ++
    (List.finRange 3).map (fun k => (-kappa2, .p3 k, .v k)) ++
    (List.finRange 3).flatMap (fun k => (List.finRange 3).map fun j =>
      (kappa2 ^ 2, .p4 k j, .vv k j)) ++
    (List.finRange 3).map (fun k => (kappa2, .p5 k, .v k)) ++
    (List.finRange 3).map (fun j => (-kappa2, .p4 j j, .one))

variable (B' : Background) (s : ℝ)

/-- A term `a C̄_s^{−p} Π(M₁^{1/2} f P, g)` of the decomposition. -/
def Tm (γ : ℝ) (d : ℝ × Pc × Sl) (f g : PhaseFn) : PhaseFn :=
  fun X V => d.1 * ((B'.Cs s X)⁻¹ ^ d.2.1.cp * d.2.1.op γ (Fs B' s f (d.2.2.P B' s)) g X V)

/-- **(5.10) in phase-space coordinates**: `N(f, g) = Σ_d Tm_d(f, g)`. -/
theorem nonlinColl_eq_Tm (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    {f g : PhaseFn} (hf : LocDecay (jt f)) (hg : LocDecay (jt g)) (X V : Vel 3) :
    B'.nonlinColl (landau γ hγ hc ht) s f g X V = (Dl.map fun d => Tm B' s γ d f g X V).sum := by
  have hfX := isSchwartzFn_of_locDecay hf X
  have hgX := isSchwartzFn_of_locDecay hg X
  have hgS : Sm g := hg.1
  have e0 : B'.nonlinColl (landau γ hγ hc ht) s f g X V =
      ∑ i, Nloc γ (B'.Cs s X) (B'.Ubar X) i (f X) (g X) V := by
    rw [← nonlinLoc_eq_sum hγ (B'.Cs_pos s X) (B'.Ubar X) hfX hgX V]; rfl
  rw [e0, Fin.sum_univ_six, N0_eq B' s X hγ hf hgS hfX hgX, N1_eq B' s X hγ hf hgS hfX hgX,
    N2_eq B' s X hγ hf hgS hfX hgX, N3_eq B' s X hγ hf hgS hfX, N4_eq B' s X hγ hf hfX,
    N5_eq B' s X hγ hf]
  simp only [Dl, Tm, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.flatMap, Pc.cp, Pc.op,
    Sl.P, List.finRange_succ, List.finRange_zero, Fin.sum_univ_three, List.flatten]
  simp
  ring

end L55

-- (part 13)
namespace L55

variable {γ : ℝ} (Wt : SpatialWeight)

/-- `(L.map F).sum X V` equals `(L.map fun i => F i X V).sum`. -/
theorem list_sum_apply {ι : Type*} (L : List ι) (F : ι → PhaseFn) (X V : Vel 3) :
    (L.map F).sum X V = (L.map fun i => F i X V).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]

/-- Each slot multiplier satisfies the uniform derivative estimates with its corresponding bracket
weight. -/
theorem UB_slot (B : Background) (n : ℕ) (σ : Sl) :
    UB Wt B n (fun B' s => σ.P B' s) (fun B' s X V => bracket (B'.Vring s X V) ^ 2) := by
  have hJ : ∀ B' s X V, 1 ≤ bracket (Background.Vring B' s X V) := fun B' s X V =>
    one_le_bracket _
  have hJ0 : ∀ B' s X V, 0 ≤ bracket (Background.Vring B' s X V) := fun B' s X V =>
    (bracket_pos _).le
  cases σ with
  | one =>
    exact UB.mono Wt B n (fun B' s X V => by nlinarith [hJ B' s X V]) (UB_one Wt B n)
  | v k =>
    have h := UB.mul Wt B n (fun _ _ _ _ => zero_le_one) (hJ0) (fun _ _ => locPoly_one.1)
      (fun B' s => sm_Vk B' s k) (UB_one Wt B n) (UB_Vk Wt B n k)
    exact UB.mono Wt B n (fun B' s X V => by nlinarith [hJ B' s X V]) h
  | vv k j =>
    have h1 := UB.mul Wt B n (fun _ _ _ _ => zero_le_one) (hJ0) (fun _ _ => locPoly_one.1)
      (fun B' s => sm_Vk B' s k) (UB_one Wt B n) (UB_Vk Wt B n k)
    have h2 := UB.mul Wt B n (fun B' s X V => mul_nonneg zero_le_one (hJ0 B' s X V)) hJ0
      (fun B' s => (locPoly_mul locPoly_one (locPoly_Vk B' s k)).1)
      (fun B' s => sm_Vk B' s j) h1 (UB_Vk Wt B n j)
    exact UB.mono Wt B n (fun B' s X V => by nlinarith [hJ B' s X V]) h2

/-- `((L.flatMap F).map g).sum` equals `(L.map fun x => ((F x).map g).sum).sum`. -/
theorem sum_flatMap' {α β : Type*} (L : List α) (F : α → List β) (g : β → ℝ) :
    ((L.flatMap F).map g).sum = (L.map fun x => ((F x).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- If `∀ i ∈ L, F i ≤ G i`, then `(L.map F).sum` is bounded above by `(L.map G).sum`. -/
theorem list_sum_le_sum {ι : Type*} (L : List ι) {F G : ι → ℝ} (h : ∀ i ∈ L, F i ≤ G i) :
    (L.map F).sum ≤ (L.map G).sum := List.sum_le_sum fun i hi => h i hi

/-- If `∀ i ∈ L, 0 ≤ F i`, then `(L.map F).sum` is nonnegative. -/
theorem list_sum_nonneg {ι : Type*} (L : List ι) {F : ι → ℝ} (h : ∀ i ∈ L, 0 ≤ F i) :
    0 ≤ (L.map F).sum := List.sum_nonneg fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact h i hi

/-- `a * (L.map F).sum` equals `(L.map fun i => a * F i).sum`. -/
theorem list_mul_sum {ι : Type*} (L : List ι) (F : ι → ℝ) (a : ℝ) :
    a * (L.map F).sum = (L.map fun i => a * F i).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- The `f`-lists of the expansion of `∂_t(M₁^{1/2} f P)`. -/
def fL (t : List Idx) : List (List Idx) :=
  (splits t).flatMap fun q => (splits q.2).map fun r => r.1

/-- If `r ∈ fL t`, then there exists `q ∈ splits t` such that there exists `r' ∈ splits q.2` such
that `r'.1` equals `r`. -/
theorem mem_fL {t r : List Idx} (hr : r ∈ fL t) : ∃ q ∈ splits t, ∃ r' ∈ splits q.2, r'.1 = r := by
  simp only [fL, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨q, hq, r', hr', rfl⟩ := hr
  exact ⟨q, hq, r', hr', rfl⟩

/-- **Pointwise bound of the `f`-slot derivative**:
`⟨V̊⟩^{−(2n+2)} |w_t M₁^{−1/2} ∂_t(M₁^{1/2} f P)| ≲ Σ_{r} |D_r f|`. -/
theorem fpr_le (B : Background) (n : ℕ) (σ : Sl) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (f : PhaseFn), Sm f → ∀ X V (t : List Idx),
      t.length ≤ n →
      bracket (B'.Vring s X V) ^ (-((2 * n + 2 : ℕ) : ℝ)) *
          |wt B' Wt s t X * fpr B' s f (σ.P B' s) (t.map ed) X V| ≤
        K * ((fL t).map fun r => |Dt B' Wt s r f X V|).sum := by
  obtain ⟨Km, hKm0, hKm⟩ := UB_smP Wt B n
  obtain ⟨KP, hKP0, hKP⟩ := UB_slot Wt B n σ
  refine ⟨Km * KP, by positivity, fun B' hB' s hs f hf X V t ht => ?_⟩
  set P := σ.P B' s
  have hPs : Sm P := (Sl.locPoly B' s σ).1
  have hm := smP_pos B' s X V
  set J := bracket (B'.Vring s X V)
  have hJ : 1 ≤ J := one_le_bracket _
  have hJ0 : 0 < J := by linarith
  -- the expansion
  have e : wt B' Wt s t X * fpr B' s f P (t.map ed) X V =
      ((splits t).map fun q => Dt B' Wt s q.2 (f * P) X V *
        (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V)).sum := by
    rw [fpr, splits_map, List.map_map, list_sum_apply, list_mul_sum]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    simp only [Function.comp_apply, Pi.mul_apply, Dt]
    have hR : Rl B' s (q.1.map ed) X V = ddL (q.1.map ed) (smP B' s) X V / smP B' s X V := by
      rw [ddL_smP]; simp only [Pi.mul_apply]; field_simp
    rw [hR, wt_split B' Wt s hq]; ring
  -- bounds of the factors
  have hq : ∀ q ∈ splits t, |Dt B' Wt s q.2 (f * P) X V *
      (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V)| ≤
      (Km * J ^ (2 * n)) *
        (KP * J ^ 2 * ((splits q.2).map fun r => |Dt B' Wt s r.1 f X V|).sum) := by
    intro q hq
    have hl := mem_splits_length hq
    rw [abs_mul, abs_div, abs_of_pos hm, mul_comm]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · rw [div_le_iff₀ hm]
      have := hKm B' hB' s hs X V q.1 (by omega)
      simp only at this
      rw [mul_assoc]; exact this
    · refine (abs_Dt_mul_le B' Wt s hf hPs q.2 X V).trans ?_
      rw [list_mul_sum]
      refine list_sum_le_sum _ fun r hr => ?_
      have hl' := mem_splits_length hr
      calc |Dt B' Wt s r.1 f X V| * |Dt B' Wt s r.2 P X V|
          ≤ |Dt B' Wt s r.1 f X V| * (KP * J ^ 2) :=
            mul_le_mul_of_nonneg_left (by
              have := hKP B' hB' s hs X V r.2 (by omega); simpa using this) (abs_nonneg _)
        _ = _ := by ring
  rw [e]
  have hJn : J ^ (-((2 * n + 2 : ℕ) : ℝ)) * (J ^ (2 * n) * J ^ 2) = 1 := by
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_add hJ0]; norm_num
  have hpos : 0 ≤ J ^ (-((2 * n + 2 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos hJ0 _).le
  calc J ^ (-((2 * n + 2 : ℕ) : ℝ)) * |((splits t).map fun q => Dt B' Wt s q.2 (f * P) X V *
        (Dt B' Wt s q.1 (smP B' s) X V / smP B' s X V)).sum|
      ≤ J ^ (-((2 * n + 2 : ℕ) : ℝ)) * ((splits t).map fun q => (Km * J ^ (2 * n)) *
          (KP * J ^ 2 * ((splits q.2).map fun r => |Dt B' Wt s r.1 f X V|).sum)).sum :=
        mul_le_mul_of_nonneg_left ((list_abs_sum_le _ _).trans (list_sum_le_sum _ hq)) hpos
    _ = Km * KP * ((fL t).map fun r => |Dt B' Wt s r f X V|).sum := by
        rw [fL, sum_flatMap', list_mul_sum, list_mul_sum]
        refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
        simp only [List.map_map, Function.comp_def]
        have := hJn
        calc J ^ (-((2 * n + 2 : ℕ) : ℝ)) * (Km * J ^ (2 * n) * (KP * J ^ 2 *
              ((splits q.2).map fun r => |Dt B' Wt s r.1 f X V|).sum))
            = (J ^ (-((2 * n + 2 : ℕ) : ℝ)) * (J ^ (2 * n) * J ^ 2)) * (Km * KP *
              ((splits q.2).map fun r => |Dt B' Wt s r.1 f X V|).sum) := by ring
          _ = _ := by rw [this, one_mul]

end L55

-- (part 14)
namespace L55

variable {γ : ℝ} (Wt : SpatialWeight)

/-- If `a` is smooth, then there exists `b : Vel 3 → ℝ` such that `b` is smooth and `ddL l (fun X
_ => a X)` is given pointwise by `fun X _ => b X`. -/
theorem ddL_liftX' {a : Vel 3 → ℝ} (ha : ContDiff ℝ ∞ a) (l : List (Vel 3 × Vel 3)) :
    ∃ b : Vel 3 → ℝ, ContDiff ℝ ∞ b ∧ ddL l (fun X _ => a X) = fun X _ => b X := by
  induction l with
  | nil => exact ⟨a, ha, rfl⟩
  | cons u l ih =>
    obtain ⟨b, hb, e⟩ := ih
    refine ⟨fun X => fderiv ℝ b X u.1, (hb.fderiv_right (m := ∞) le_rfl).clm_apply
      contDiff_const, ?_⟩
    rw [ddL_cons, e]
    funext X V
    show fderiv ℝ (b ∘ Prod.fst) (X, V) u = _
    rw [fderiv_comp (X, V) (hb.differentiable (by simp) X) differentiableAt_fst, fderiv_fst]
    rfl

/-- `(fL t).length` is bounded above by `4 ^ t.length`. -/
theorem length_fL_le (t : List Idx) : (fL t).length ≤ 4 ^ t.length := by
  rw [fL, List.length_flatMap]
  calc ((splits t).map fun q => ((splits q.2).map fun r => r.1).length).sum
      ≤ ((splits t).map fun _ => 2 ^ t.length).sum := by
        refine List.sum_le_sum fun q hq => ?_
        rw [List.length_map, length_splits]
        have := mem_splits_length hq
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 ^ t.length := by
        rw [List.map_const', List.sum_replicate, length_splits, smul_eq_mul, ← mul_pow]
        norm_num

/-- **The bound of one commutator term** `w D_a(C̄_s^{−p}) Π(∂_{t₁}(M₁^{1/2} f P), ∂_{t₂} g)`. -/
theorem term_bound (hγ : 0 ≤ γ) (B : Background) (n : ℕ) (τ : Pc) (σ : Sl) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X (f g : PhaseFn), LocDecay (jt f) →
      LocDecay (jt g) → ∀ (a₀ : ℝ) (a : List Idx) (q : List Idx × List Idx),
      a.length ≤ n → q.1.length ≤ n → q.2.length ≤ n → ∀ h : Vel 3 → ℝ, IsSchwartzFn h →
      Integrable (fun V => wt B' Wt s a X * wt B' Wt s q.1 X * wt B' Wt s q.2 X *
        (a₀ * (ddL (a.map ed) (fun Y (_ : Vel 3) => (B'.Cs s Y)⁻¹ ^ τ.cp) X V *
          τ.op γ (ddL (q.1.map ed) (Fs B' s f (σ.P B' s))) (ddL (q.2.map ed) g) X V)) * h V) ∧
      |∫ V, wt B' Wt s a X * wt B' Wt s q.1 X * wt B' Wt s q.2 X *
        (a₀ * (ddL (a.map ed) (fun Y (_ : Vel 3) => (B'.Cs s Y)⁻¹ ^ τ.cp) X V *
          τ.op γ (ddL (q.1.map ed) (Fs B' s f (σ.P B' s))) (ddL (q.2.map ed) g) X V)) * h V| ≤
        K * |a₀| * (B'.Cs s X)⁻¹ ^ 3 *
          ((fL q.1).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (fun V => Dt B' Wt s q.2 g X V) *
          sigmaLoc γ (B'.Cs s X) (B'.Ubar X) h := by
  obtain ⟨Kp, hKp0, hKp⟩ := piece_bound hγ ((2 * n + 2 : ℕ) : ℝ) (by positivity)
  obtain ⟨Kf, hKf0, hKf⟩ := fpr_le Wt B n σ
  obtain ⟨Kκ, hKκ0, hKκ⟩ := UB_cinv Wt B n τ.cp
  refine ⟨Kκ * Kp * (Kf * 2 ^ n), by positivity, fun B' hB' s hs X f g hf hg a₀ a q ha hq1 hq2
    h hh => ?_⟩
  set c := B'.Cs s X with hcdef
  set u := B'.Ubar X
  have hc : 0 < c := B'.Cs_pos s X
  set P := σ.P B' s
  have hP := Sl.locPoly B' s σ
  set κ : PhaseFn := fun Y (_ : Vel 3) => (B'.Cs s Y)⁻¹ ^ τ.cp
  have hκC : ContDiff ℝ ∞ fun Y => (B'.Cs s Y)⁻¹ ^ τ.cp := (contDiff_Cs_inv B' s).pow _
  set f'' := fpr B' s f P (q.1.map ed)
  have hf'' : LocDecay (jt f'') := locDecay_fpr B' s hf hP _
  set G' := ddL (q.2.map ed) g
  have hG' : LocDecay (jt G') := locDecay_ddL hg _
  have hG'X : IsSchwartzFn (G' X) := isSchwartzFn_of_locDecay hG' X
  have eF : ddL (q.1.map ed) (Fs B' s f P) = Fs B' s f'' one := by
    rw [ddL_Fs B' s hf.1 hP.1]; funext Y W
    show smP B' s Y W * f'' Y W = smP B' s Y W * (f'' Y W * 1)
    rw [mul_one]
  obtain ⟨hint, hbd⟩ := hKp B' s X f'' one G' hf'' locPoly_one hG'.1 hG'X h hh τ
  -- the coefficient does not depend on `V`
  set kk := ddL (a.map ed) κ X 0
  have hkk : ∀ V, ddL (a.map ed) κ X V = kk := by
    intro V
    obtain ⟨b, -, e⟩ := ddL_liftX' hκC (a.map ed)
    show ddL (a.map ed) (fun Y _ => (B'.Cs s Y)⁻¹ ^ τ.cp) X V =
      ddL (a.map ed) (fun Y _ => (B'.Cs s Y)⁻¹ ^ τ.cp) X 0
    rw [e]
  have hcp : 0 < c⁻¹ ^ τ.cp := by positivity
  set M := wt B' Wt s a X * wt B' Wt s q.1 X * wt B' Wt s q.2 X * a₀ * kk * (c⁻¹ ^ τ.cp)⁻¹
    with hMdef
  have eI : ∀ V, wt B' Wt s a X * wt B' Wt s q.1 X * wt B' Wt s q.2 X *
      (a₀ * (ddL (a.map ed) κ X V *
        τ.op γ (ddL (q.1.map ed) (Fs B' s f P)) G' X V)) * h V =
      M * (c⁻¹ ^ τ.cp * τ.op γ (Fs B' s f'' one) G' X V * h V) := by
    intro V
    rw [hkk, eF, hMdef]
    field_simp
  simp_rw [eI]
  refine ⟨hint.const_mul M, ?_⟩
  rw [integral_const_mul, abs_mul]
  -- the factors
  have hw : ∀ t : List Idx, 0 ≤ wt B' Wt s t X := fun t => by
    unfold wt
    obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
    have := (hφ X).1
    have := bracket_pos X
    have : 0 < Wt.φ X := lt_of_lt_of_le (by positivity) (hφ X).1
    positivity
  have hM : |M| ≤ Kκ * |a₀| * (wt B' Wt s q.1 X * wt B' Wt s q.2 X) := by
    have h1 : |wt B' Wt s a X * kk| ≤ Kκ * c⁻¹ ^ τ.cp := by
      have := hKκ B' hB' s hs X 0 a ha
      exact this
    have eM : M = (wt B' Wt s a X * kk) * (a₀ * ((wt B' Wt s q.1 X * wt B' Wt s q.2 X) *
        (c⁻¹ ^ τ.cp)⁻¹)) := by rw [hMdef]; ring
    have h3 : |wt B' Wt s q.1 X * wt B' Wt s q.2 X * (c⁻¹ ^ τ.cp)⁻¹| =
        wt B' Wt s q.1 X * wt B' Wt s q.2 X * (c⁻¹ ^ τ.cp)⁻¹ :=
      abs_of_nonneg (by have := hw q.1; have := hw q.2; positivity)
    rw [eM, abs_mul (wt B' Wt s a X * kk), abs_mul a₀, h3]
    calc |wt B' Wt s a X * kk| * (|a₀| * (wt B' Wt s q.1 X * wt B' Wt s q.2 X * (c⁻¹ ^ τ.cp)⁻¹))
        ≤ (Kκ * c⁻¹ ^ τ.cp) * (|a₀| * (wt B' Wt s q.1 X * wt B' Wt s q.2 X * (c⁻¹ ^ τ.cp)⁻¹)) :=
          mul_le_mul_of_nonneg_right h1 (by have := hw q.1; have := hw q.2; positivity)
      _ = _ := by field_simp
  -- the `f`-slot
  have hDtc : ∀ r : List Idx, Continuous fun V => Dt B' Wt s r f X V := fun r =>
    continuous_const.mul ((locDecay_ddL hf (r.map ed)).1.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hDtS : ∀ r : List Idx, IsSchwartzFn fun V => Dt B' Wt s r f X V := fun r =>
    isSchwartzFn_const_mul (isSchwartzFn_of_locDecay (locDecay_ddL hf (r.map ed)) X) _
  have hwL : wt B' Wt s q.1 X * wL2 ((2 * n + 2 : ℕ) : ℝ) c u (fun W => f'' X W * one X W) ≤
      Kf * 2 ^ n * ((fL q.1).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum := by
    rw [← abs_of_nonneg (hw q.1), ← wL2_smul]
    refine (wL2_le_list (fL q.1) (ψ := fun r V => Dt B' Wt s r f X V) hKf0
      (fun r _ => hDtc r) (fun r _ => lintegral_sq_ne_top (hDtS r)) fun V => ?_).trans ?_
    · have := hKf B' hB' s hs f hf.1 X V q.1 hq1
      calc _ = bracket (B'.Vring s X V) ^ (-((2 * n + 2 : ℕ) : ℝ)) *
            |wt B' Wt s q.1 X * fpr B' s f P (q.1.map ed) X V| := by
            simp only [one, mul_one]; rfl
        _ ≤ _ := this
    · have hL : √((fL q.1).length : ℝ) ≤ 2 ^ n := by
        rw [Real.sqrt_le_left (by positivity)]
        have := length_fL_le q.1
        have h4 : (4 : ℝ) ^ q.1.length ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hq1
        calc ((fL q.1).length : ℝ) ≤ 4 ^ q.1.length := by exact_mod_cast this
          _ ≤ 4 ^ n := h4
          _ = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hS := list_sum_nonneg (fL q.1) (F := fun r => l2Norm fun V => Dt B' Wt s r f X V)
        fun r _ => Real.sqrt_nonneg _
      gcongr
  have hσ : wt B' Wt s q.2 X * sigmaLoc γ c u (G' X) =
      sigmaLoc γ c u (fun V => Dt B' Wt s q.2 g X V) := by
    rw [show (fun V => Dt B' Wt s q.2 g X V) = fun V => wt B' Wt s q.2 X * G' X V from rfl,
      sigmaLoc_smul, abs_of_nonneg (hw q.2)]
  have hW0 := wL2_nonneg ((2 * n + 2 : ℕ) : ℝ) c u (fun W => f'' X W * one X W)
  have hσg : 0 ≤ sigmaLoc γ c u (G' X) := Real.sqrt_nonneg _
  have hσh : 0 ≤ sigmaLoc γ c u h := Real.sqrt_nonneg _
  have hci : 0 ≤ c⁻¹ ^ 3 := by positivity
  calc |M| * |∫ V, c⁻¹ ^ τ.cp * τ.op γ (Fs B' s f'' one) G' X V * h V|
      ≤ (Kκ * |a₀| * (wt B' Wt s q.1 X * wt B' Wt s q.2 X)) * (Kp * c⁻¹ ^ 3 *
          wL2 ((2 * n + 2 : ℕ) : ℝ) c u (fun W => f'' X W * one X W) *
          sigmaLoc γ c u (G' X) * sigmaLoc γ c u h) :=
        mul_le_mul hM hbd (abs_nonneg _) (by have := hw q.1; have := hw q.2; positivity)
    _ = Kκ * Kp * |a₀| * c⁻¹ ^ 3 * (wt B' Wt s q.1 X *
          wL2 ((2 * n + 2 : ℕ) : ℝ) c u (fun W => f'' X W * one X W)) *
          (wt B' Wt s q.2 X * sigmaLoc γ c u (G' X)) * sigmaLoc γ c u h := by ring
    _ ≤ Kκ * Kp * |a₀| * c⁻¹ ^ 3 * (Kf * 2 ^ n *
          ((fL q.1).map fun r => l2Norm fun V => Dt B' Wt s r f X V).sum) *
          (wt B' Wt s q.2 X * sigmaLoc γ c u (G' X)) * sigmaLoc γ c u h := by
        gcongr
        exact mul_nonneg (hw q.2) hσg
    _ = _ := by rw [hσ]; ring


end L55

-- (part 15)
namespace L55

variable {γ : ℝ} (Wt : SpatialWeight)

/-- `C̄_s^{−p}` as a phase function. -/
def kap (B' : Background) (s : ℝ) (p : ℕ) : PhaseFn := fun Y _ => (B'.Cs s Y)⁻¹ ^ p

/-- `Tm B' s γ d f g` equals `d.1 • (kap B' s d.2.1.cp * d.2.1.op γ (Fs B' s f (d.2.2.P B' s))
g)`. -/
theorem Tm_eq (B' : Background) (s : ℝ) (d : ℝ × Pc × Sl) (f g : PhaseFn) :
    Tm B' s γ d f g = d.1 • (kap B' s d.2.1.cp * d.2.1.op γ (Fs B' s f (d.2.2.P B' s)) g) := rfl

/-- Assume `0 ≤ γ`, `jt f` is smooth with derivatives rapidly decreasing in velocity locally
uniformly in position, and `g` is jointly smooth. Then `Tm B' s γ d f g` is jointly smooth. -/
theorem sm_Tm (hγ : 0 ≤ γ) (B' : Background) (s : ℝ) (d : ℝ × Pc × Sl) {f g : PhaseFn}
    (hf : LocDecay (jt f)) (hg : Sm g) : Sm (Tm B' s γ d f g) := by
  rw [Tm_eq]
  exact (sm_mul (sm_cinv_pow B' s _) ((Pc.derivB hγ d.2.1 _ _
    (locDecay_Fs B' s hf (Sl.locPoly B' s _)) hg).1)).smul _

/-- **The Leibniz expansion of a term** along a list of directions. -/
theorem ddL_Tm (hγ : 0 ≤ γ) (B' : Background) (s : ℝ) (d : ℝ × Pc × Sl) {f g : PhaseFn}
    (hf : LocDecay (jt f)) (hg : Sm g) (l : List (Vel 3 × Vel 3)) (X V : Vel 3) :
    ddL l (Tm B' s γ d f g) X V = d.1 * ((splits l).map fun q => ddL q.1 (kap B' s d.2.1.cp) X V *
      ((splits q.2).map fun q' => d.2.1.op γ (ddL q'.1 (Fs B' s f (d.2.2.P B' s)))
        (ddL q'.2 g) X V).sum).sum := by
  have hF := locDecay_Fs B' s hf (Sl.locPoly B' s d.2.2)
  have hDB : DerivB Sm Sm fun F g => F * g :=
    DerivB.mulU (DerivU.id fun _ h => h) (DerivU.id fun _ h => h)
  have hk : Sm (kap B' s d.2.1.cp) := sm_cinv_pow B' s d.2.1.cp
  have hop := (Pc.derivB hγ d.2.1 _ _ hF hg).1
  rw [Tm_eq, ddL_smul (sm_mul hk hop), Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    DerivB.ddL_eq_sum hDB sm_closed sm_closed hk hop, list_sum_apply]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  rw [Pi.mul_apply, Pi.mul_apply, DerivB.ddL_eq_sum (Pc.derivB hγ d.2.1) sfc_closed sm_closed hF hg,
    list_sum_apply]

/-- `wt B' Wt s [] X` equals one. -/
theorem wt_nil (B' : Background) (s : ℝ) (X : Vel 3) : wt B' Wt s [] X = 1 := by
  simp [wt, aX, aV, MI.abs]

/-- The commutator term of index `p = (a, (t₁, t₂))`. -/
def CT (γ : ℝ) (B' : Background) (s : ℝ) (d : ℝ × Pc × Sl) (f g : PhaseFn)
    (p : List Idx × (List Idx × List Idx)) (X V : Vel 3) : ℝ :=
  wt B' Wt s p.1 X * wt B' Wt s p.2.1 X * wt B' Wt s p.2.2 X *
    (d.1 * (ddL (p.1.map ed) (kap B' s d.2.1.cp) X V *
      d.2.1.op γ (ddL (p.2.1.map ed) (Fs B' s f (d.2.2.P B' s))) (ddL (p.2.2.map ed) g) X V))

/-- **The commutator `D_t N(f, g) − N(f, D_t g)`, term by term** (right version). -/
theorem comm_right_terms (hγ : 0 ≤ γ) (t₀ : List Idx) :
    ∃ CI : List (List Idx × (List Idx × List Idx)),
      (∀ p ∈ CI, ∃ q ∈ splits t₀, p.1 = q.1 ∧ p.2 ∈ splits q.2 ∧ p.2.2.length < t₀.length) ∧
      CI.length ≤ 4 ^ t₀.length ∧
      ∀ (B' : Background) (s : ℝ) (d : ℝ × Pc × Sl) (f g : PhaseFn), LocDecay (jt f) → Sm g →
        ∀ X V, wt B' Wt s t₀ X * ddL (t₀.map ed) (Tm B' s γ d f g) X V -
          wt B' Wt s t₀ X * Tm B' s γ d f (ddL (t₀.map ed) g) X V =
          (CI.map fun p => CT Wt γ B' s d f g p X V).sum := by
  obtain ⟨L, hL, hL1⟩ := splits_eq_append t₀
  have hLmem : ∀ q ∈ L, q ∈ splits t₀ := fun q hq => by rw [hL]; exact List.mem_append_left _ hq
  refine ⟨(L.flatMap fun q => (splits q.2).map fun q' => (q.1, q')) ++
    L.map fun q' => ([], q'), ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨q, hq, q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · refine ⟨q, hLmem q hq, rfl, hq', ?_⟩
      have h1 := mem_splits_length (hLmem q hq)
      have h2 := mem_splits_length hq'
      have h3 : q.1.length ≠ 0 := by
        intro h; exact hL1 q hq (List.length_eq_zero_iff.1 h)
      simp only; omega
    · refine ⟨([], t₀), by rw [hL]; simp, rfl, hLmem q' hq', ?_⟩
      have h2 := mem_splits_length (hLmem q' hq')
      have h3 : q'.1.length ≠ 0 := by
        intro h; exact hL1 q' hq' (List.length_eq_zero_iff.1 h)
      simp only; omega
  · rw [List.length_append, List.length_flatMap, List.length_map]
    have hLl : L.length + 1 = 2 ^ t₀.length := by
      have := congrArg List.length hL
      rw [length_splits, List.length_append, List.length_singleton] at this
      omega
    calc ((L.map fun q => ((splits q.2).map fun q' => (q.1, q')).length).sum + L.length)
        ≤ ((L.map fun _ => 2 ^ t₀.length).sum + L.length) := by
          gcongr
          refine List.sum_le_sum fun q hq => ?_
          rw [List.length_map, length_splits]
          have := mem_splits_length (hLmem q hq)
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = L.length * 2 ^ t₀.length + L.length := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ 2 ^ t₀.length * 2 ^ t₀.length := by nlinarith
      _ = 4 ^ t₀.length := by rw [← mul_pow]; norm_num
  · intro B' s d f g hf hg X V
    rw [ddL_Tm hγ B' s d hf hg, splits_map, List.map_map, hL, List.map_append, List.sum_append]
    simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, splits_map, List.map_map]
    rw [hL, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have key : ∀ w a A k Bs m : ℝ,
        w * (a * (A + k * (Bs + m))) - w * (a * (k * m)) = w * (a * A) + w * (a * (k * Bs)) :=
      fun _ _ _ _ _ _ => by ring
    rw [show Tm B' s γ d f (ddL (t₀.map ed) g) X V = d.1 * (kap B' s d.2.1.cp X V *
      d.2.1.op γ (Fs B' s f (d.2.2.P B' s)) (ddL (t₀.map ed) g) X V) from rfl]
    rw [show ddL [] (kap B' s d.2.1.cp) = kap B' s d.2.1.cp from rfl,
      show ddL [] (Fs B' s f (d.2.2.P B' s)) = Fs B' s f (d.2.2.P B' s) from rfl,
      key, list_mul_sum, list_mul_sum, list_mul_sum, list_mul_sum, list_mul_sum,
      List.map_append, List.sum_append, sum_flatMap']
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      rw [list_mul_sum, list_mul_sum, list_mul_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun q' hq' => ?_)
      simp only [Function.comp_apply, CT]
      rw [wt_split B' Wt s (hLmem q hq), wt_split B' Wt s hq']
      ring
    · rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      simp only [Function.comp_apply, CT, wt_nil Wt, one_mul]
      rw [wt_split B' Wt s (hLmem q hq)]
      rfl

end L55

end L55proof

end KineticTheory.Landau.Implosion
