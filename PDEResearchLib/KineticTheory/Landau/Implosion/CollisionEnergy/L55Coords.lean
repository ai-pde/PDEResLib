import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.L55Local
import PDEResearchLib.KineticTheory.Landau.CollisionLeibniz

/-!
# Lemma 5.5 (proof, part 2): phase-space coordinates and the decomposition (5.10)

Coordinates of phase space, locally uniform decay of phase-regular functions, `M₁^{1/2}` and its
logarithmic derivatives, moving `V̊` into the `f`-slot, the decomposition (5.10) in phase-space
coordinates, splittings and counting of directions, weighted derivatives along lists, uniform
bounds for the coefficients (namespace `L55`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

open PDEResLib (bracket bracket_pos one_add_norm_le_two_bracket)

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion

variable {γ : ℝ}

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin 3) ℝ

section L55proof

open KineticTheory.Implosion.PhaseCalc
open KineticTheory.Implosion.PhaseEmbedding (Idx ed phi coords)
open Filter
open scoped ContDiff

-- (part 3)
namespace L55


/-! #### Coordinates of phase space -/

/-- `p` expands as the sum `∑ k : Idx, coords p.1 p.2 k • ed k`. -/
theorem eq_sum_coords (p : Vel 3 × Vel 3) : p = ∑ k : Idx, coords p.1 p.2 k • ed k := by
  have h : coords p.1 p.2 = ∑ k : Idx, coords p.1 p.2 k • (Pi.single k 1 : Idx → ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  calc p = phi (coords p.1 p.2) := (PhaseEmbedding.phi_coords p.1 p.2).symm
    _ = phi (∑ k : Idx, coords p.1 p.2 k • (Pi.single k 1 : Idx → ℝ)) := by rw [← h]
    _ = _ := by rw [map_sum]; simp only [map_smul]; rfl

/-- A coordinate derivative is a mixed partial `∂^α_X ∂^β_V`. -/
theorem exists_coord_eq_pdXV {n : ℕ} (r : Fin n → Idx) : ∃ α β : MI, α.abs + β.abs = n ∧
    ∀ g : PhaseFn, Sm g → ∀ X V,
      iteratedFDeriv ℝ n (jt g) (X, V) (fun k => ed (r k)) = pdXV α β g X V := by
  have key : ∀ α β : MI, (List.ofFn r).Perm (PhaseEmbedding.idxList α β) →
      α.abs + β.abs = n ∧ ∀ g : PhaseFn, Sm g → ∀ X V,
        iteratedFDeriv ℝ n (jt g) (X, V) (fun k => ed (r k)) = pdXV α β g X V := by
    intro α β hp
    refine ⟨?_, fun g hg X V => ?_⟩
    · have hl := hp.length_eq
      rw [List.length_ofFn] at hl
      rw [hl]
      simp [PhaseEmbedding.idxList, MI.abs, Fin.sum_univ_three]
      ring
    · have e1 : List.ofFn (fun k => ed (r k)) = (List.ofFn r).map ed := by
        rw [List.map_ofFn]; rfl
      have hp' : (List.ofFn fun k => ed (r k)).Perm (lst α β) := by
        rw [e1, show lst α β = PhaseEmbedding.dirList α β from rfl, PhaseEmbedding.dirList_eq]
        exact hp.map ed
      rw [← PDEResLib.iteratedFDeriv_ofFn_get, ← ddL_eq hg, ddL_perm hg hp', ← pdXV_eq hg]
  exact ⟨_, _, key _ _ (PhaseEmbedding.perm_idxList (List.ofFn r))⟩

/-! #### Locally uniform decay of phase-regular functions -/

/-- Phase-regular functions are `LocDecay`. -/
theorem locDecay_of_phaseRegular {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) :
    LocDecay (jt f) := by
  have hS : Sm f := hf.1
  refine ⟨hf.1, fun n m R => ?_⟩
  have hP : ∀ α β X V, pdXV α β f X V = iteratedFDeriv ℝ (PhaseEmbedding.dirList α β).length
      (fun p : Vel 3 × Vel 3 => f p.1 p.2) (X, V)
        (fun k => (PhaseEmbedding.dirList α β).get k) := fun α β X V => by
    rw [PhaseCalc.pdXV_eq hS, PhaseCalc.ddL_eq hS]; rfl
  have hb : ∀ r : Fin n → Idx, ∃ C, ∀ X V, ‖X‖ ≤ R →
      bracket V ^ m * |iteratedFDeriv ℝ n (jt f) (X, V) (fun k => ed (r k))| ≤ C := by
    intro r
    obtain ⟨α, β, -, he⟩ := exists_coord_eq_pdXV r
    obtain ⟨C, hC⟩ := PhaseEmbedding.locUnif_bound (P := fun α β => pdXV α β f) hf.1 hP hf.2 0
      (R + 1) m α β
    refine ⟨C, fun X V hX => ?_⟩
    rw [he f hS X V]
    exact hC X (by rw [Metric.mem_ball, dist_zero_right]; linarith) V
  choose C hC using hb
  refine ⟨2 ^ m * ∑ r, C r, fun X V hX => ?_⟩
  have hJ := bracket_pos V
  calc (1 + ‖V‖) ^ m * ‖iteratedFDeriv ℝ n (jt f) (X, V)‖
      ≤ (2 * bracket V) ^ m * ∑ r : Fin n → Idx,
          |iteratedFDeriv ℝ n (jt f) (X, V) (fun k => ed (r k))| :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (one_add_norm_le_two_bracket V) m)
          (Implosion.norm_le_sum_ed _) (norm_nonneg _) (by positivity)
    _ = 2 ^ m * ∑ r : Fin n → Idx,
          bracket V ^ m * |iteratedFDeriv ℝ n (jt f) (X, V) (fun k => ed (r k))| := by
        rw [mul_pow, mul_assoc, Finset.mul_sum]
    _ ≤ 2 ^ m * ∑ r, C r := by
        gcongr with r; exact hC r X V hX

/-! #### `M₁^{1/2}` and its logarithmic derivatives -/

variable (B' : Background) (s : ℝ)

/-- `M₁^{1/2}` as a phase function. -/
def smP : PhaseFn := fun X V => √(B'.M1 s X V)

/-- `log M₁^{1/2}`. -/
def lq : PhaseFn := fun X V => Real.log (√(B'.M1 s X V))

/-- The map `fun X => (B'.Cs s X)⁻¹` is smooth. -/
theorem contDiff_Cs_inv : ContDiff ℝ ∞ fun X => (B'.Cs s X)⁻¹ :=
  (Background.SpAux.contDiff_Cs B' s).inv fun X => (B'.Cs_pos s X).ne'

/-- `jt fun X V => B'.Vring s X V i` has locally uniform polynomial velocity bounds on its
derivatives. -/
theorem locPoly_Vring (i : Fin 3) : LocPoly (jt fun X V => B'.Vring s X V i) := by
  have e : jt (fun X V => B'.Vring s X V i) = fun p =>
      (B'.Cs s p.1)⁻¹ * ((EuclideanSpace.proj i : Vel 3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3)) p) + B'.Vring s p.1 0 i := by
    funext p
    simp only [Background.Vring, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, zero_sub,
      PiLp.neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_snd']
    rw [show (EuclideanSpace.proj i : Vel 3 →L[ℝ] ℝ) p.2 = p.2 i from rfl]
    ring
  rw [e]
  have h0 : ContDiff ℝ ∞ fun X => B'.Vring s X 0 i :=
    ((EuclideanSpace.proj i : Vel 3 →L[ℝ] ℝ).contDiff.comp
      ((Background.SpAux.contDiff_Vring B' s).comp (contDiff_id.prodMk contDiff_const)))
  refine ((LocPoly.comp_fst (contDiff_Cs_inv B' s)).mul (LocPoly.clm _ (K := 1) fun p => ?_)).add
    (LocPoly.comp_fst h0)
  simpa using PiLp.norm_apply_le p.2 i

/-- `log M₁^{1/2} = a(X) − (5/12)|V̊|²`. -/
theorem lq_eq (X V : Vel 3) : lq B' s X V =
    (1 / 2) * (Real.log ((B'.Cs s X)⁻¹ ^ 3) + Real.log ((2 * π * (3 / 5)) ^ (-((3 : ℕ) : ℝ) / 2)))
      + (-(5 / 12)) * ∑ i, B'.Vring s X V i ^ 2 := by
  have hC := B'.Cs_pos s X
  have hM : 0 < B'.M1 s X V := (Background.SpAux.sm_M1 B' s).2 (X, V)
  unfold lq
  rw [Real.log_sqrt hM.le, B'.M1_eq_mu]
  unfold mu maxwellian
  rw [one_mul, sub_zero, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- `jt (lq B' s)` has locally uniform polynomial velocity bounds on its derivatives. -/
theorem locPoly_lq : LocPoly (jt (lq B' s)) := by
  have e : jt (lq B' s) = fun p =>
      (fun X => (1 / 2) * (Real.log ((B'.Cs s X)⁻¹ ^ 3) +
        Real.log ((2 * π * (3 / 5)) ^ (-((3 : ℕ) : ℝ) / 2)))) p.1 +
      (fun _ => (-(5 / 12) : ℝ)) p * ∑ i, (fun q : Vel 3 × Vel 3 => B'.Vring s q.1 q.2 i) p *
        (fun q : Vel 3 × Vel 3 => B'.Vring s q.1 q.2 i) p := by
    funext p; show lq B' s p.1 p.2 = _; rw [lq_eq]; simp [sq]
  rw [e]
  have ha : ContDiff ℝ ∞ fun X => (1 / 2) * (Real.log ((B'.Cs s X)⁻¹ ^ 3) +
      Real.log ((2 * π * (3 / 5)) ^ (-((3 : ℕ) : ℝ) / 2))) :=
    contDiff_const.mul ((((contDiff_Cs_inv B' s).pow 3).log fun X => by
      have := B'.Cs_pos s X; positivity).add contDiff_const)
  refine (LocPoly.comp_fst ha).add ((LocPoly.const _).mul ?_)
  have : ∀ t : Finset (Fin 3), LocPoly fun p : Vel 3 × Vel 3 =>
      ∑ i ∈ t, B'.Vring s p.1 p.2 i * B'.Vring s p.1 p.2 i := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using LocPoly.const (E := Vel 3) (d := 3) 0
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((locPoly_Vring B' s a).mul (locPoly_Vring B' s a)).add ih
  exact this Finset.univ

/-- `smP B' s X V` is positive. -/
theorem smP_pos (X V : Vel 3) : 0 < smP B' s X V :=
  Real.sqrt_pos.2 ((Background.SpAux.sm_M1 B' s).2 (X, V))

/-- `smP B' s X V` equals the exponential of `lq B' s X V`. -/
theorem smP_eq_exp (X V : Vel 3) : smP B' s X V = Real.exp (lq B' s X V) :=
  (Real.exp_log (smP_pos B' s X V)).symm

/-- `lq B' s` is jointly smooth. -/
theorem sm_lq : Sm (lq B' s) := (locPoly_lq B' s).1

/-- `smP B' s` is jointly smooth. -/
theorem sm_smP : Sm (smP B' s) := by
  have e : jt (smP B' s) = fun p => Real.exp (jt (lq B' s) p) :=
    funext fun p => smP_eq_exp B' s p.1 p.2
  unfold Sm; rw [e]; exact Real.contDiff_exp.comp (sm_lq B' s)

/-- `dd u (smP B' s)` equals `smP B' s * dd u (lq B' s)`. -/
theorem dd_smP (u : Vel 3 × Vel 3) : dd u (smP B' s) = smP B' s * dd u (lq B' s) := by
  funext X V
  have e : jt (smP B' s) = fun p => Real.exp (jt (lq B' s) p) :=
    funext fun p => smP_eq_exp B' s p.1 p.2
  have h := ((sm_lq B' s).diff (X, V)).hasFDerivAt.exp
  simp only [dd, Pi.mul_apply]
  rw [e, h.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← smP_eq_exp]

/-- The logarithmic derivatives `R_l = M₁^{−1/2} ∂_l M₁^{1/2}`, recursively. -/
def Rl : List (Vel 3 × Vel 3) → PhaseFn
  | [] => fun _ _ => 1
  | u :: l => dd u (Rl l) + Rl l * dd u (lq B' s)

/-- `jt (Rl B' s l)` has locally uniform polynomial velocity bounds on its derivatives. -/
theorem locPoly_Rl (l : List (Vel 3 × Vel 3)) : LocPoly (jt (Rl B' s l)) := by
  induction l with
  | nil => exact LocPoly.const 1
  | cons u l ih =>
    exact (ih.fderiv_apply u).add (ih.mul ((locPoly_lq B' s).fderiv_apply u))

/-- `ddL l (smP B' s)` equals `smP B' s * Rl B' s l`. -/
theorem ddL_smP (l : List (Vel 3 × Vel 3)) : ddL l (smP B' s) = smP B' s * Rl B' s l := by
  induction l with
  | nil => funext X V; simp [ddL, Rl]
  | cons u l ih =>
    rw [ddL_cons, ih, dd_mul (sm_smP B' s) (locPoly_Rl B' s l).1, dd_smP]
    funext X V
    simp only [Rl, Pi.add_apply, Pi.mul_apply]
    ring

omit B' s in
/-- `LocPoly` from bounds on coordinate derivatives. -/
theorem locPoly_of_ddL {g : PhaseFn} (hg : Sm g)
    (h : ∀ (l : List (Vel 3 × Vel 3)) (R : ℝ), ∃ C : ℝ, ∃ k : ℕ, ∀ X V, ‖X‖ ≤ R →
      |ddL l g X V| ≤ C * (1 + ‖V‖) ^ k) : LocPoly (jt g) := by
  refine ⟨hg, fun n R => ?_⟩
  choose C k hC using fun r : Fin n → Idx => h (List.ofFn fun i => ed (r i)) R
  refine ⟨∑ r, |C r|, ∑ r, k r, fun X V hX => ?_⟩
  have hV : 1 ≤ 1 + ‖V‖ := by linarith [norm_nonneg V]
  refine (Implosion.norm_le_sum_ed _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  have e : iteratedFDeriv ℝ n (jt g) (X, V) (fun k => ed (r k)) =
      ddL (List.ofFn fun i => ed (r i)) g X V := by
    rw [ddL_eq hg, PDEResLib.iteratedFDeriv_ofFn_get]
  rw [e]
  refine (hC r X V hX).trans ?_
  have hk : k r ≤ ∑ r, k r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  calc C r * (1 + ‖V‖) ^ k r ≤ |C r| * (1 + ‖V‖) ^ (∑ r, k r) := by
        gcongr
        exact le_abs_self _

/-- There exists `M : ℝ` such that for every `X V`, if the norm of `X` is bounded above by `R`,
then `smP B' s X V` is bounded above by `M`. -/
theorem exists_smP_le (R : ℝ) : ∃ M : ℝ, ∀ X V, ‖X‖ ≤ R → smP B' s X V ≤ M := by
  have ha : Continuous fun X => (1 / 2) * (Real.log ((B'.Cs s X)⁻¹ ^ 3) +
      Real.log ((2 * π * (3 / 5)) ^ (-((3 : ℕ) : ℝ) / 2))) :=
    (contDiff_const.mul ((((contDiff_Cs_inv B' s).pow 3).log fun X => by
      have := B'.Cs_pos s X; positivity).add contDiff_const)).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vel 3) R).exists_bound_of_continuousOn
    ha.continuousOn
  refine ⟨Real.exp M, fun X V hX => ?_⟩
  rw [smP_eq_exp, lq_eq]
  refine Real.exp_le_exp.2 ?_
  have h1 := (le_abs_self _).trans (hM X (by simpa using hX))
  have h2 : 0 ≤ ∑ i, B'.Vring s X V i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- `jt (smP B' s)` has locally uniform polynomial velocity bounds on its derivatives. -/
theorem locPoly_smP : LocPoly (jt (smP B' s)) := by
  refine locPoly_of_ddL (sm_smP B' s) fun l R => ?_
  obtain ⟨M, hM⟩ := exists_smP_le B' s R
  obtain ⟨C, k, hC⟩ := (locPoly_Rl B' s l).2 0 R
  refine ⟨|M| * |C|, k, fun X V hX => ?_⟩
  rw [ddL_smP, Pi.mul_apply, Pi.mul_apply, abs_mul, abs_of_pos (smP_pos B' s X V)]
  have h1 := hC X V hX
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  calc smP B' s X V * |Rl B' s l X V| ≤ |M| * (|C| * (1 + ‖V‖) ^ k) :=
        mul_le_mul ((hM X V hX).trans (le_abs_self _))
          (h1.trans (by gcongr; exact le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
    _ = _ := by ring

omit B' s in
/-- If `jt F` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position, then `jt (ddL l F)` is smooth with derivatives rapidly decreasing in velocity locally
uniformly in position. -/
theorem locDecay_ddL {F : PhaseFn} (hF : LocDecay (jt F)) (l : List (Vel 3 × Vel 3)) :
    LocDecay (jt (ddL l F)) := by
  induction l with
  | nil => exact hF
  | cons u l ih => rw [ddL_cons]; exact ih.fderiv_apply u

/-- The `f`-slot `M₁^{1/2} f P`. -/
def Fs (f P : PhaseFn) : PhaseFn := smP B' s * (f * P)

/-- `M₁^{−1/2} ∂_t (M₁^{1/2} f P)`. -/
def fpr (f P : PhaseFn) (t : List (Vel 3 × Vel 3)) : PhaseFn :=
  ((splits t).map fun q => ddL q.2 (f * P) * Rl B' s q.1).sum

/-- Assume `jt f` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position and `jt P` has locally uniform polynomial velocity bounds on its derivatives. Then `jt
(Fs B' s f P)` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position. -/
theorem locDecay_Fs {f P : PhaseFn} (hf : LocDecay (jt f)) (hP : LocPoly (jt P)) :
    LocDecay (jt (Fs B' s f P)) := by
  have h := (hf.mul hP).mul (locPoly_smP B' s)
  have e : jt (Fs B' s f P) = fun p => jt f p * jt P p * jt (smP B' s) p := by
    funext p; show smP B' s p.1 p.2 * (f p.1 p.2 * P p.1 p.2) = _; ring
  rw [e]; exact h

/-- If `f` is jointly smooth and `P` is jointly smooth, then `ddL t (Fs B' s f P)` equals `smP B'
s * fpr B' s f P t`. -/
theorem ddL_Fs {f P : PhaseFn} (hf : Sm f) (hP : Sm P) (t : List (Vel 3 × Vel 3)) :
    ddL t (Fs B' s f P) = smP B' s * fpr B' s f P t := by
  have hB : DerivB Sm Sm fun F g => F * g :=
    DerivB.mulU (DerivU.id fun _ h => h) (DerivU.id fun _ h => h)
  have hcl : DdClosed Sm := fun F hF u => hF.deriv u
  rw [Fs, DerivB.ddL_eq_sum hB hcl hcl (sm_smP B' s) (sm_mul hf hP) t, fpr]
  simp only [ddL_smP]
  induction (splits t) with
  | nil => funext X V; simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    funext X V; simp only [Pi.add_apply, Pi.mul_apply]; ring

omit B' s in
/-- `jt L.sum` is given pointwise by `fun p => ((L.map jt).map fun F => F p).sum`. -/
theorem jt_list_sum (L : List PhaseFn) :
    jt L.sum = fun p => ((L.map jt).map fun F => F p).sum := by
  induction L with
  | nil => rfl
  | cons F L ih =>
    funext p
    simp only [List.sum_cons, List.map_cons]
    rw [← congrFun ih p]; rfl

/-- Assume `jt f` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position and `jt P` has locally uniform polynomial velocity bounds on its derivatives. Then `jt
(fpr B' s f P t)` is smooth with derivatives rapidly decreasing in velocity locally uniformly in
position. -/
theorem locDecay_fpr {f P : PhaseFn} (hf : LocDecay (jt f)) (hP : LocPoly (jt P))
    (t : List (Vel 3 × Vel 3)) : LocDecay (jt (fpr B' s f P t)) := by
  have hfP : LocDecay (jt (f * P)) := hf.mul hP
  rw [fpr, jt_list_sum]
  refine LocDecay.list_sum fun F hF => ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hF
  obtain ⟨q, -, rfl⟩ := hF
  exact (locDecay_ddL hfP q.2).mul (locPoly_Rl B' s q.1)

end L55

-- (part 4)
namespace L55

variable {γ : ℝ}

/-- The class of `f`-slots: smooth with locally uniform rapid decay in `V`. -/
def SFc (F : PhaseFn) : Prop := LocDecay (jt F)

/-- The class `SFc` is closed under coordinate differentiation. -/
theorem sfc_closed : DdClosed SFc := fun _ hF u => LocDecay.fderiv_apply hF u

/-- Jointly smooth phase functions are closed under coordinate differentiation. -/
theorem sm_closed : DdClosed Sm := fun _ hF u => hF.deriv u

/-- `⟪eⱼ, A[F] eₖ⟫` as a phase function. -/
def Acoef (γ : ℝ) (j k : Fin 3) (F : PhaseFn) : PhaseFn :=
  fun X V => vconv (kerC γ (𝔟 j) (𝔟 k)) (jt F) (X, V)

/-- `⟪eⱼ, b[F]⟫` as a phase function. -/
def Bcoef (γ : ℝ) (j : Fin 3) (F : PhaseFn) : PhaseFn :=
  fun X V => vconv (kerD γ (𝔟 j)) (jt F) (X, V)

/-- The diffusion coefficient map obeys the unary differentiation rule on the specified velocity
test class. -/
theorem derivU_Acoef (hγ : 0 ≤ γ) (j k : Fin 3) : DerivU SFc (Acoef γ j k) := by
  intro F hF
  have hK := abs_kerC_le hγ (𝔟 j) (𝔟 k)
  have hKc := continuous_kerC hγ (𝔟 j) (𝔟 k)
  refine ⟨contDiff_vconv hKc hK hF, fun u => ?_⟩
  funext X V
  exact fderiv_vconv_apply hKc hK hF (X, V) u

/-- The drift coefficient map obeys the unary differentiation rule on the specified velocity test
class. -/
theorem derivU_Bcoef (hγ : 0 ≤ γ) (j : Fin 3) : DerivU SFc (Bcoef γ j) := by
  intro F hF
  have hK := abs_kerD_le hγ (𝔟 j)
  have hKc := continuous_kerD hγ (𝔟 j)
  refine ⟨contDiff_vconv hKc hK hF, fun u => ?_⟩
  funext X V
  exact fderiv_vconv_apply hKc hK hF (X, V) u

/-- `∂_{Vₖ}` as a phase operator. -/
abbrev Dv (k : Fin 3) (H : PhaseFn) : PhaseFn := dd (eV k) H

/-- `div(A[F]∇g)`. -/
def P0 (γ : ℝ) (F g : PhaseFn) : PhaseFn := ∑ j, Dv j (∑ k, Acoef γ j k F * Dv k g)
/-- `div(g b[F])`. -/
def P1 (γ : ℝ) (F g : PhaseFn) : PhaseFn := ∑ j, Dv j (g * Bcoef γ j F)
/-- `div(g A[F] eₖ)`. -/
def P2 (γ : ℝ) (k : Fin 3) (F g : PhaseFn) : PhaseFn := ∑ j, Dv j (g * Acoef γ j k F)
/-- `⟪eₖ, A[F]∇g⟫`. -/
def P3 (γ : ℝ) (k : Fin 3) (F g : PhaseFn) : PhaseFn := ∑ j, Acoef γ k j F * Dv j g
/-- `g ⟪eⱼ, A[F] eₖ⟫`. -/
def P4 (γ : ℝ) (j k : Fin 3) (F g : PhaseFn) : PhaseFn := g * Acoef γ j k F
/-- `g ⟪b[F], eₖ⟫`. -/
def P5 (γ : ℝ) (k : Fin 3) (F g : PhaseFn) : PhaseFn := g * Bcoef γ k F

/-- If `0 ≤ γ`, then `P0 γ` obeys the bilinear product rule on the classes `SFc` and `Sm`. -/
theorem derivB_P0 (hγ : 0 ≤ γ) : DerivB SFc Sm (P0 γ) := by
  unfold P0
  refine DerivB.finsum _ fun j _ => DerivB.dd ?_ sfc_closed sm_closed _
  exact DerivB.finsum _ fun k _ =>
    DerivB.mulU (derivU_Acoef hγ j k) (DerivU.dd (fun _ h => h) _)

/-- If `0 ≤ γ`, then `P1 γ` obeys the bilinear product rule on the classes `SFc` and `Sm`. -/
theorem derivB_P1 (hγ : 0 ≤ γ) : DerivB SFc Sm (P1 γ) := by
  unfold P1
  exact DerivB.finsum _ fun j _ => DerivB.dd
    (DerivB.mulU' (derivU_Bcoef hγ j) (DerivU.id fun _ h => h)) sfc_closed sm_closed _

/-- If `0 ≤ γ`, then `P2 γ k` obeys the bilinear product rule on the classes `SFc` and `Sm`. -/
theorem derivB_P2 (hγ : 0 ≤ γ) (k : Fin 3) : DerivB SFc Sm (P2 γ k) := by
  unfold P2
  exact DerivB.finsum _ fun j _ => DerivB.dd
    (DerivB.mulU' (derivU_Acoef hγ j k) (DerivU.id fun _ h => h)) sfc_closed sm_closed _

/-- If `0 ≤ γ`, then `P3 γ k` obeys the bilinear product rule on the classes `SFc` and `Sm`. -/
theorem derivB_P3 (hγ : 0 ≤ γ) (k : Fin 3) : DerivB SFc Sm (P3 γ k) := by
  unfold P3
  exact DerivB.finsum _ fun j _ =>
    DerivB.mulU (derivU_Acoef hγ k j) (DerivU.dd (fun _ h => h) _)

/-- If `0 ≤ γ`, then `P4 γ j k` obeys the bilinear product rule on the classes `SFc` and `Sm`. -/
theorem derivB_P4 (hγ : 0 ≤ γ) (j k : Fin 3) : DerivB SFc Sm (P4 γ j k) := by
  unfold P4
  exact DerivB.mulU' (derivU_Acoef hγ j k) (DerivU.id fun _ h => h)

/-- If `0 ≤ γ`, then `P5 γ k` obeys the bilinear product rule on the classes `SFc` and `Sm`. -/
theorem derivB_P5 (hγ : 0 ≤ γ) (k : Fin 3) : DerivB SFc Sm (P5 γ k) := by
  unfold P5
  exact DerivB.mulU' (derivU_Bcoef hγ k) (DerivU.id fun _ h => h)

end L55

-- (part 5)
namespace L55

variable {γ : ℝ}

/-! #### Moving `V̊` into the `f`-slot -/

/-- `kerC γ e e' z` equals `kerC γ e' e z`. -/
theorem kerC_symm (e e' z : Vel 3) : kerC γ e e' z = kerC γ e' e z := by
  unfold kerC; rw [← inner_kernel_comm, real_inner_comm]

/-- `∑ k, kerC γ (𝔟 j) (𝔟 k) z * a k` equals `⟪𝔟 j, kernel γ z a⟫`. -/
theorem sum_kerC_mul (j : Fin 3) (z a : Vel 3) :
    ∑ k, kerC γ (𝔟 j) (𝔟 k) z * a k = ⟪𝔟 j, kernel γ z a⟫ := by
  have ha : a = ∑ k, a k • 𝔟 k := by
    ext i; simp [Finset.sum_apply, EuclideanSpace.basisFun_apply, Pi.single_apply]
  conv_rhs => rw [ha]
  rw [show kernel γ z (∑ k, a k • 𝔟 k) = kernelLin γ z (∑ k, a k • 𝔟 k) from rfl, map_sum,
    inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_right, kernelLin_apply, kerC, mul_comm]

/-- `∑ k, kerD γ (𝔟 k) z * a k` equals `⟪kernelDiv γ z, a⟫`. -/
theorem sum_kerD_mul (z a : Vel 3) : ∑ k, kerD γ (𝔟 k) z * a k = ⟪kernelDiv γ z, a⟫ := by
  simp only [kerD, EuclideanSpace.basisFun_apply]
  rw [real_inner_comm]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

/-- If `0 ≤ γ`, then `∑ j, kerC γ (𝔟 j) (𝔟 j) z` equals `2 * ‖z‖ ^ (γ + 2)`. -/
theorem trace_kernel (hγ : 0 ≤ γ) (z : Vel 3) :
    ∑ j, kerC γ (𝔟 j) (𝔟 j) z = 2 * ‖z‖ ^ (γ + 2) := by
  by_cases hz : z = 0
  · subst hz
    have h : (0 : ℝ) ^ (γ + 2) = 0 := Real.zero_rpow (by linarith)
    simp [kerC, kernel, h]
  · have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
    simp only [kerC, kernel, inner_smul_right, perpProj, inner_sub_right]
    rw [← Finset.mul_sum]
    have h1 : ∑ j, (⟪𝔟 j, 𝔟 j⟫ - ⟪z, 𝔟 j⟫ / ‖z‖ ^ 2 * ⟪𝔟 j, z⟫) = 3 - 1 := by
      have hb : ∀ j, ⟪(𝔟 j : Vel 3), 𝔟 j⟫ = 1 := fun j => by
        rw [real_inner_self_eq_norm_sq, (𝔟).orthonormal.1 j]; norm_num
      have hs : ∑ j, ⟪z, 𝔟 j⟫ * ⟪𝔟 j, z⟫ = ‖z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        have := (𝔟).sum_inner_mul_inner z z
        simpa [real_inner_comm] using this
      simp only [hb, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div, hs,
        div_self hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [h1]; ring

/-- If `0 ≤ γ`, then `⟪kernelDiv γ z, z⟫` equals `-∑ j, kerC γ (𝔟 j) (𝔟 j) z`. -/
theorem inner_kernelDiv_self (hγ : 0 ≤ γ) (z : Vel 3) :
    ⟪kernelDiv γ z, z⟫ = -∑ j, kerC γ (𝔟 j) (𝔟 j) z := by
  rw [trace_kernel hγ, kernelDiv, real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases hz : z = 0
  · subst hz
    simp [Real.zero_rpow (by linarith : γ + 2 ≠ 0)]
  · have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [Real.rpow_add hp, Real.rpow_two]
    push_cast; ring

/-- Assume `K` is continuous, `∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k`, and `F` is smooth with
derivatives rapidly decreasing in velocity locally uniformly in position. Then `fun w => F (X, V -
w) * K w` is integrable. -/
theorem integrable_vconv_of_locDecay {K : Vel 3 → ℝ} (hKc : Continuous K) {CK : ℝ} {k : ℕ}
    (hK : ∀ z, |K z| ≤ CK * (1 + ‖z‖) ^ k) {F : Vel 3 × Vel 3 → ℝ} (hF : LocDecay F)
    (X V : Vel 3) : Integrable fun w => F (X, V - w) * K w := by
  obtain ⟨S, hS⟩ := abs_le_of_locDecay hF (k + 3 + 1) ‖X‖
  exact integrable_vconv_integrand hKc hK (a := fun q => F (X, q))
    (hF.1.continuous.comp (continuous_const.prodMk continuous_id)) (fun v => hS X v le_rfl) V

/-- **`A[F] V̊ = A[F V̊]`** at the level of the coefficients (`Φ(z) z = 0`). -/
theorem vconv_move_A (hγ : 0 ≤ γ) {F : Vel 3 × Vel 3 → ℝ} (hF : LocDecay F) {r : Vel 3 → Vel 3}
    {a : ℝ} (hr : ∀ V w, r V - r (V - w) = a • w)
    (hFr : ∀ k : Fin 3, LocDecay fun p => F p * r p.2 k) (j : Fin 3) (X V : Vel 3) :
    ∑ k, vconv (kerC γ (𝔟 j) (𝔟 k)) F (X, V) * r V k =
      ∑ k, vconv (kerC γ (𝔟 j) (𝔟 k)) (fun p => F p * r p.2 k) (X, V) := by
  have hK := fun k => abs_kerC_le hγ (𝔟 j) (𝔟 k)
  have hKc := fun k => continuous_kerC hγ (𝔟 j) (𝔟 k)
  unfold vconv
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun k _ =>
      (integrable_vconv_of_locDecay (hKc k) (hK k) hF X V).mul_const _,
    ← integral_finsetSum _ fun k _ => integrable_vconv_of_locDecay (hKc k) (hK k) (hFr k) X V]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  have e1 : ∀ k, F (X, V - w) * r (V - w) k * kerC γ (𝔟 j) (𝔟 k) w =
      F (X, V - w) * (kerC γ (𝔟 j) (𝔟 k) w * r V k) -
        F (X, V - w) * (kerC γ (𝔟 j) (𝔟 k) w * (a • w) k) := by
    intro k
    have := congrArg (fun x : Vel 3 => x k) (hr V w)
    simp only [PiLp.sub_apply] at this
    rw [← this]; ring
  have h0 : ∑ k, kerC γ (𝔟 j) (𝔟 k) w * (a • w) k = 0 := by
    rw [sum_kerC_mul, show kernel γ w (a • w) = kernelLin γ w (a • w) from rfl, map_smul,
      kernelLin_apply, kernel_apply_self, smul_zero, inner_zero_right]
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_sub_distrib, ← Finset.mul_sum (s := univ)
    (f := fun k => kerC γ (𝔟 j) (𝔟 k) w * (a • w) k), h0, mul_zero, sub_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **`b[F]·V̊ = b[F V̊] − c⁻¹ tr A[F]`** at the level of the coefficients. -/
theorem vconv_move_B (hγ : 0 ≤ γ) {F : Vel 3 × Vel 3 → ℝ} (hF : LocDecay F) {r : Vel 3 → Vel 3}
    {a : ℝ} (hr : ∀ V w, r V - r (V - w) = a • w)
    (hFr : ∀ k : Fin 3, LocDecay fun p => F p * r p.2 k) (X V : Vel 3) :
    ∑ k, vconv (kerD γ (𝔟 k)) F (X, V) * r V k =
      ∑ k, vconv (kerD γ (𝔟 k)) (fun p => F p * r p.2 k) (X, V) -
        a * ∑ j, vconv (kerC γ (𝔟 j) (𝔟 j)) F (X, V) := by
  have hK := fun k => abs_kerD_le hγ (𝔟 k)
  have hKc := fun k => continuous_kerD hγ (𝔟 k)
  have hK' := fun j => abs_kerC_le hγ (𝔟 j) (𝔟 j)
  have hKc' := fun j => continuous_kerC hγ (𝔟 j) (𝔟 j)
  unfold vconv
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun k _ =>
      (integrable_vconv_of_locDecay (hKc k) (hK k) hF X V).mul_const _,
    ← integral_finsetSum _ fun k _ => integrable_vconv_of_locDecay (hKc k) (hK k) (hFr k) X V,
    ← integral_finsetSum _ fun j _ => integrable_vconv_of_locDecay (hKc' j) (hK' j) hF X V,
    ← integral_const_mul, ← integral_sub (integrable_finsetSum _ fun k _ =>
      integrable_vconv_of_locDecay (hKc k) (hK k) (hFr k) X V)
      ((integrable_finsetSum _ fun j _ =>
        integrable_vconv_of_locDecay (hKc' j) (hK' j) hF X V).const_mul a)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  have e1 : ∀ k, F (X, V - w) * kerD γ (𝔟 k) w * r V k =
      F (X, V - w) * r (V - w) k * kerD γ (𝔟 k) w +
        F (X, V - w) * (kerD γ (𝔟 k) w * (a • w) k) := by
    intro k
    have := congrArg (fun x : Vel 3 => x k) (hr V w)
    simp only [PiLp.sub_apply] at this
    rw [← this]; ring
  have h0 : ∑ k, kerD γ (𝔟 k) w * (a • w) k = -(a * ∑ j, kerC γ (𝔟 j) (𝔟 j) w) := by
    rw [sum_kerD_mul, real_inner_smul_right, inner_kernelDiv_self hγ]; ring
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_add_distrib,
    ← Finset.mul_sum (s := univ) (f := fun k => kerD γ (𝔟 k) w * (a • w) k), h0]
  have hs : ∑ j, F (X, V - w) * kerC γ (𝔟 j) (𝔟 j) w =
      F (X, V - w) * ∑ j, kerC γ (𝔟 j) (𝔟 j) w := (Finset.mul_sum _ _ _).symm
  rw [hs]; ring

/-- Velocity derivatives of slices are `∂_{Vⱼ}`. -/
theorem fderiv_slice {H : PhaseFn} (hH : Sm H) (X V : Vel 3) (j : Fin 3) :
    fderiv ℝ (fun V' => H X V') V (𝔟 j) = Dv j H X V := by
  have hin : HasFDerivAt (fun V' : Vel 3 => (X, V'))
      (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)) V := hasFDerivAt_prodMk_right X V
  have h := ((hH.diff (X, V)).hasFDerivAt.comp V hin).fderiv
  have e : (fun V' => H X V') = jt H ∘ fun V' => (X, V') := rfl
  rw [e, h]
  simp only [Dv, dd, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.inr_apply, EuclideanSpace.basisFun_apply]
  rfl

/-- If `∀ W, F (X, W) = G (X, W)`, then `vconv K F (X, V)` equals `vconv K G (X, V)`. -/
theorem vconv_congr {K : Vel 3 → ℝ} {F G : Vel 3 × Vel 3 → ℝ} {X : Vel 3}
    (h : ∀ W, F (X, W) = G (X, W)) (V : Vel 3) : vconv K F (X, V) = vconv K G (X, V) := by
  unfold vconv; simp only [h]

end L55

-- (part 6)
namespace L55

variable {γ : ℝ} (B' : Background) (s : ℝ)

/-- The constant `1`. -/
def one : PhaseFn := fun _ _ => 1

/-- `V̊ₖ`. -/
def Vk (k : Fin 3) : PhaseFn := fun X V => B'.Vring s X V k

/-- `jt one` has locally uniform polynomial velocity bounds on its derivatives. -/
theorem locPoly_one : LocPoly (jt one) := LocPoly.const 1

/-- `jt (Vk B' s k)` has locally uniform polynomial velocity bounds on its derivatives. -/
theorem locPoly_Vk (k : Fin 3) : LocPoly (jt (Vk B' s k)) := locPoly_Vring B' s k

/-- Assume `jt P` has locally uniform polynomial velocity bounds on its derivatives and `jt Q` has
locally uniform polynomial velocity bounds on its derivatives. Then `jt (P * Q)` has locally
uniform polynomial velocity bounds on its derivatives. -/
theorem locPoly_mul {P Q : PhaseFn} (hP : LocPoly (jt P)) (hQ : LocPoly (jt Q)) :
    LocPoly (jt (P * Q)) := hP.mul hQ

/-- `p ↦ (ringV c u p.2)ₖ` (constant parameters) is `LocPoly`. -/
theorem locPoly_ringV_const (c : ℝ) (u : Vel 3) (k : Fin 3) :
    LocPoly (fun p : Vel 3 × Vel 3 => ringV c u p.2 k) := by
  have e : (fun p : Vel 3 × Vel 3 => ringV c u p.2 k) = fun p =>
      (fun _ => c⁻¹) p * ((EuclideanSpace.proj k : Vel 3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3)) p) + (fun _ => -(c⁻¹ * u k)) p := by
    funext p
    simp only [ringV, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    show c⁻¹ * (p.2 k - u k) = c⁻¹ * p.2 k + -(c⁻¹ * u k)
    ring
  rw [e]
  exact ((LocPoly.const _).mul (LocPoly.clm _ (K := 1) fun p => by
    simpa using PiLp.norm_apply_le p.2 k)).add (LocPoly.const _)

/-- `ringV c u V - ringV c u (V - w)` equals `c⁻¹ • w`. -/
theorem ringV_sub (c : ℝ) (u V w : Vel 3) : ringV c u V - ringV c u (V - w) = c⁻¹ • w := by
  simp only [ringV, ← smul_sub]; congr 1; abel

/-! #### The decomposition (5.10) in phase-space coordinates -/

section Decomp

variable {f g : PhaseFn} (X : Vel 3)

/-- Assume `0 ≤ γ` and `jt f` is smooth with derivatives rapidly decreasing in velocity locally
uniformly in position. Then `⟪𝔟 j, Aloc γ (B'.Cs s X) (B'.Ubar X) (f X) V (𝔟 k)⟫` equals `Acoef γ
j k (Fs B' s f one) X V`. -/
theorem inner_Aloc_basis (hγ : 0 ≤ γ) (hf : LocDecay (jt f)) (j k : Fin 3) (V : Vel 3) :
    ⟪𝔟 j, Aloc γ (B'.Cs s X) (B'.Ubar X) (f X) V (𝔟 k)⟫ =
      Acoef γ j k (Fs B' s f one) X V := by
  have h := inner_diffMatrix_eq_vconv hγ (locDecay_Fs B' s hf locPoly_one) X V (𝔟 j) (𝔟 k)
  refine Eq.trans ?_ h
  unfold Aloc
  congr 3
  funext W
  show √(M1loc _ _ W) * f X W = √(B'.M1 s X W) * (f X W * 1)
  rw [mul_one]; rfl

/-- Assume `0 ≤ γ` and `jt f` is smooth with derivatives rapidly decreasing in velocity locally
uniformly in position. Then `⟪𝔟 j, bloc γ (B'.Cs s X) (B'.Ubar X) (f X) V⟫` equals `Bcoef γ j (Fs
B' s f one) X V`. -/
theorem inner_bloc_basis (hγ : 0 ≤ γ) (hf : LocDecay (jt f)) (j : Fin 3) (V : Vel 3) :
    ⟪𝔟 j, bloc γ (B'.Cs s X) (B'.Ubar X) (f X) V⟫ = Bcoef γ j (Fs B' s f one) X V := by
  have h := inner_drift_eq_vconv hγ (locDecay_Fs B' s hf locPoly_one) X V (𝔟 j)
  refine Eq.trans ?_ h
  unfold bloc
  congr 3
  funext W
  show √(M1loc _ _ W) * f X W = √(B'.M1 s X W) * (f X W * 1)
  rw [mul_one]; rfl

/-- `ξ` expands as the sum `∑ k, ⟪𝔟 k, ξ⟫ • 𝔟 k`. -/
theorem vec_eq_sum (ξ : Vel 3) : ξ = ∑ k, ⟪𝔟 k, ξ⟫ • 𝔟 k := by
  ext i
  simp [Finset.sum_apply, EuclideanSpace.basisFun_apply, Pi.single_apply,
    EuclideanSpace.inner_single_left]

/-- `⟪𝔟 k, ξ⟫` equals `ξ k`. -/
theorem inner_basis_eq (k : Fin 3) (ξ : Vel 3) : ⟪𝔟 k, ξ⟫ = ξ k := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- `Acoef γ j k F` equals `Acoef γ k j F`. -/
theorem Acoef_symm (j k : Fin 3) (F : PhaseFn) : Acoef γ j k F = Acoef γ k j F := by
  have e : kerC γ (𝔟 j) (𝔟 k) = kerC γ (𝔟 k) (𝔟 j) := funext fun z => kerC_symm _ _ z
  unfold Acoef; rw [e]

/-- Moving `V̊ₖ` into the `f`-slot of `A`. -/
theorem moveA (hγ : 0 ≤ γ) (hf : LocDecay (jt f)) {P : PhaseFn} (hP : LocPoly (jt P))
    (j : Fin 3) (x : Vel 3) :
    ∑ k, Acoef γ j k (Fs B' s f P) X x * ringV (B'.Cs s X) (B'.Ubar X) x k =
      ∑ k, Acoef γ j k (Fs B' s f (P * Vk B' s k)) X x := by
  have hF := locDecay_Fs B' s hf hP
  have h := vconv_move_A hγ hF (ringV_sub (B'.Cs s X) (B'.Ubar X))
    (fun k => hF.mul (locPoly_ringV_const _ _ k)) j X x
  refine h.trans (Finset.sum_congr rfl fun k _ => vconv_congr (fun W => ?_) x)
  show √(B'.M1 s X W) * (f X W * P X W) * ringV (B'.Cs s X) (B'.Ubar X) W k =
    √(B'.M1 s X W) * (f X W * (P X W * B'.Vring s X W k))
  rw [show ringV (B'.Cs s X) (B'.Ubar X) W = B'.Vring s X W from rfl]; ring

/-- Moving `V̊` into the `f`-slot of `b`. -/
theorem moveB (hγ : 0 ≤ γ) (hf : LocDecay (jt f)) {P : PhaseFn} (hP : LocPoly (jt P))
    (x : Vel 3) :
    ∑ k, Bcoef γ k (Fs B' s f P) X x * ringV (B'.Cs s X) (B'.Ubar X) x k =
      ∑ k, Bcoef γ k (Fs B' s f (P * Vk B' s k)) X x -
        (B'.Cs s X)⁻¹ * ∑ j, Acoef γ j j (Fs B' s f P) X x := by
  have hF := locDecay_Fs B' s hf hP
  have h := vconv_move_B hγ hF (ringV_sub (B'.Cs s X) (B'.Ubar X))
    (fun k => hF.mul (locPoly_ringV_const _ _ k)) X x
  refine h.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => vconv_congr (fun W => ?_) x
  show √(B'.M1 s X W) * (f X W * P X W) * ringV (B'.Cs s X) (B'.Ubar X) W k =
    √(B'.M1 s X W) * (f X W * (P X W * B'.Vring s X W k))
  rw [show ringV (B'.Cs s X) (B'.Ubar X) W = B'.Vring s X W from rfl]; ring

/-- Assume `0 ≤ γ`, `jt f` is smooth with derivatives rapidly decreasing in velocity locally
uniformly in position, and `f X` is a Schwartz function. Then `⟪𝔟 j, Aloc γ (B'.Cs s X) (B'.Ubar
X) (f X) x ξ⟫` expands as the sum `∑ k, ⟪𝔟 k, ξ⟫ * Acoef γ j k (Fs B' s f one) X x`. -/
theorem inner_Aloc_vec (hγ : 0 ≤ γ) (hf : LocDecay (jt f)) (hfX : IsSchwartzFn (f X))
    (j : Fin 3) (x ξ : Vel 3) :
    ⟪𝔟 j, Aloc γ (B'.Cs s X) (B'.Ubar X) (f X) x ξ⟫ =
      ∑ k, ⟪𝔟 k, ξ⟫ * Acoef γ j k (Fs B' s f one) X x := by
  obtain ⟨hFm, hFi, -⟩ := sqrtM1_regular (γ := γ) (B'.Cs_pos s X) (B'.Ubar X) hfX
  rw [Aloc, diffMatrix_eq_sum_basis (by linarith) hFm hFi x ξ, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, ← inner_Aloc_basis B' s X hγ hf j k x]
  rfl

/-- Assume `0 ≤ γ` and `jt f` is smooth with derivatives rapidly decreasing in velocity locally
uniformly in position. Then `⟪bloc γ (B'.Cs s X) (B'.Ubar X) (f X) x, ξ⟫` expands as the sum `∑ k,
Bcoef γ k (Fs B' s f one) X x * ⟪𝔟 k, ξ⟫`. -/
theorem inner_bloc_vec (hγ : 0 ≤ γ) (hf : LocDecay (jt f)) (x ξ : Vel 3) :
    ⟪bloc γ (B'.Cs s X) (B'.Ubar X) (f X) x, ξ⟫ =
      ∑ k, Bcoef γ k (Fs B' s f one) X x * ⟪𝔟 k, ξ⟫ := by
  conv_lhs => rw [vec_eq_sum ξ]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, real_inner_comm (𝔟 k), inner_bloc_basis B' s X hγ hf k x, mul_comm]

/-- If `g` is jointly smooth, then `⟪𝔟 k, gradient (g X) x⟫` equals `Dv k g X x`. -/
theorem inner_gradient_basis {g : PhaseFn} (hg : Sm g) (k : Fin 3) (x : Vel 3) :
    ⟪𝔟 k, gradient (g X) x⟫ = Dv k g X x := by
  rw [real_inner_comm, inner_gradient_left, fderiv_slice hg]

/-- Assume `Ψ` is differentiable at `V`, `∀ j, Sm (H j)`, and `∀ j x, ⟪𝔟 j, Ψ x⟫ = H j X x`. Then
`divergence Ψ V` expands as the sum `∑ j, Dv j (H j) X V`. -/
theorem divergence_coord {Ψ : Vel 3 → Vel 3} {V : Vel 3} (hΨ : DifferentiableAt ℝ Ψ V)
    {H : Fin 3 → PhaseFn} (hH : ∀ j, Sm (H j)) (hΨH : ∀ j x, ⟪𝔟 j, Ψ x⟫ = H j X x) :
    divergence Ψ V = ∑ j, Dv j (H j) X V := by
  rw [divergence_eq_sum hΨ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun x => ⟪𝔟 j, Ψ x⟫) = fun x => H j X x from funext (hΨH j), fderiv_slice (hH j)]

/-- If `0 ≤ γ` and `SFc F`, then `Acoef γ j k F` is jointly smooth. -/
theorem sm_Acoef (hγ : 0 ≤ γ) {F : PhaseFn} (hF : SFc F) (j k : Fin 3) : Sm (Acoef γ j k F) :=
  (derivU_Acoef hγ j k F hF).1

/-- If `0 ≤ γ` and `SFc F`, then `Bcoef γ j F` is jointly smooth. -/
theorem sm_Bcoef (hγ : 0 ≤ γ) {F : PhaseFn} (hF : SFc F) (j : Fin 3) : Sm (Bcoef γ j F) :=
  (derivU_Bcoef hγ j F hF).1

/-- `(∑ i ∈ t, H i) X V` expands as the sum `∑ i ∈ t, H i X V`. -/
theorem finsum_apply' {ι : Type*} (t : Finset ι) (H : ι → PhaseFn) (X V : Vel 3) :
    (∑ i ∈ t, H i) X V = ∑ i ∈ t, H i X V := by
  rw [Finset.sum_apply, Finset.sum_apply]

end Decomp


end L55

-- (part 7)
namespace L55

variable {γ : ℝ} (B' : Background) (s : ℝ)

section Decomp

variable {f g : PhaseFn} (X : Vel 3) (hγ : 0 ≤ γ) (hf : LocDecay (jt f)) (hg : Sm g)
  (hfX : IsSchwartzFn (f X)) (hgX : IsSchwartzFn (g X))
include hγ hf hg hfX hgX

omit hγ hg hfX hgX in
/-- The rescaled weighted input belongs to the collision test class. -/
theorem sfc_Fs {P : PhaseFn} (hP : LocPoly (jt P)) : SFc (Fs B' s f P) := locDecay_Fs B' s hf hP

/-- `Nloc γ (B'.Cs s X) (B'.Ubar X) 0 (f X) (g X) V` equals `P0 γ (Fs B' s f one) g X V`. -/
theorem N0_eq (V : Vel 3) :
    Nloc γ (B'.Cs s X) (B'.Ubar X) 0 (f X) (g X) V = P0 γ (Fs B' s f one) g X V := by
  have hc := B'.Cs_pos s X
  obtain ⟨⟨C0, -, -⟩, -, -⟩ := fields_regular hγ hc (B'.Ubar X) hfX hgX
  have hF := sfc_Fs B' s hf locPoly_one
  simp only [Nloc]
  rw [divergence_coord X ((C0.differentiable one_ne_zero) V)
    (H := fun j => ∑ k, Acoef γ j k (Fs B' s f one) * Dv k g)
    (fun j => Sm.finsum fun k _ => sm_mul (sm_Acoef hγ hF j k) (hg.deriv _)) (fun j x => ?_)]
  · simp only [P0, finsum_apply']
  · rw [inner_Aloc_vec B' s X hγ hf hfX, finsum_apply']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_gradient_basis X hg, Pi.mul_apply, Pi.mul_apply, mul_comm]

/-- `Nloc γ (B'.Cs s X) (B'.Ubar X) 1 (f X) (g X) V` equals `-P1 γ (Fs B' s f one) g X V`. -/
theorem N1_eq (V : Vel 3) :
    Nloc γ (B'.Cs s X) (B'.Ubar X) 1 (f X) (g X) V = -P1 γ (Fs B' s f one) g X V := by
  have hc := B'.Cs_pos s X
  obtain ⟨-, ⟨C1, -, -⟩, -⟩ := fields_regular hγ hc (B'.Ubar X) hfX hgX
  have hF := sfc_Fs B' s hf locPoly_one
  simp only [Nloc]
  rw [divergence_coord X ((C1.differentiable one_ne_zero) V)
    (H := fun j => g * Bcoef γ j (Fs B' s f one))
    (fun j => sm_mul hg (sm_Bcoef hγ hF j)) (fun j x => ?_)]
  · simp only [P1, finsum_apply']
  · rw [inner_smul_right, inner_bloc_basis B' s X hγ hf j x]; rfl

omit hγ hf hg hfX hgX in
/-- `⟪r, y⟫` expands as the sum `∑ j, r j * ⟪𝔟 j, y⟫`. -/
theorem inner_vec_eq (r y : Vel 3) : ⟪r, y⟫ = ∑ j, r j * ⟪𝔟 j, y⟫ := by
  conv_lhs => rw [vec_eq_sum r]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, inner_basis_eq]

/-- `Nloc γ (B'.Cs s X) (B'.Ubar X) 2 (f X) (g X) V` equals `-(kappa2 * (B'.Cs s X)⁻¹) * ∑ k, P2 γ
k (Fs B' s f (one * Vk B' s k)) g X V`. -/
theorem N2_eq (V : Vel 3) :
    Nloc γ (B'.Cs s X) (B'.Ubar X) 2 (f X) (g X) V = -(kappa2 * (B'.Cs s X)⁻¹) *
      ∑ k, P2 γ k (Fs B' s f (one * Vk B' s k)) g X V := by
  have hc := B'.Cs_pos s X
  obtain ⟨-, -, ⟨C2, -, -⟩⟩ := fields_regular hγ hc (B'.Ubar X) hfX hgX
  have hF : ∀ k, SFc (Fs B' s f (one * Vk B' s k)) := fun k =>
    sfc_Fs B' s hf (locPoly_mul locPoly_one (locPoly_Vk B' s k))
  simp only [Nloc]
  congr 1
  rw [divergence_coord X ((C2.differentiable one_ne_zero) V)
    (H := fun j => ∑ k, g * Acoef γ j k (Fs B' s f (one * Vk B' s k)))
    (fun j => Sm.finsum fun k _ => sm_mul hg (sm_Acoef hγ (hF k) j k)) (fun j x => ?_)]
  · simp only [P2, finsum_apply']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Dv]
    rw [dd_finsum fun k _ => sm_mul hg (sm_Acoef hγ (hF k) j k), finsum_apply']
  · rw [inner_smul_right, inner_Aloc_vec B' s X hγ hf hfX, finsum_apply']
    have hm := moveA B' s X hγ hf locPoly_one j x
    simp only [Pi.mul_apply]
    rw [← Finset.mul_sum, ← hm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_basis_eq, mul_comm]

omit hgX in
/-- `Nloc γ (B'.Cs s X) (B'.Ubar X) 3 (f X) (g X) V` equals `-(kappa2 * (B'.Cs s X)⁻¹) * ∑ j, P3 γ
j (Fs B' s f (one * Vk B' s j)) g X V`. -/
theorem N3_eq (V : Vel 3) :
    Nloc γ (B'.Cs s X) (B'.Ubar X) 3 (f X) (g X) V = -(kappa2 * (B'.Cs s X)⁻¹) *
      ∑ j, P3 γ j (Fs B' s f (one * Vk B' s j)) g X V := by
  simp only [Nloc]
  congr 1
  rw [inner_vec_eq]
  simp only [inner_Aloc_vec B' s X hγ hf hfX, inner_gradient_basis X hg, P3, finsum_apply',
    Pi.mul_apply]
  -- `Σⱼ V̊ⱼ Σₖ ∂ₖg Aⱼₖ = Σₖ ∂ₖg Σⱼ Aₖⱼ V̊ⱼ`
  have e1 : ∑ j, ringV (B'.Cs s X) (B'.Ubar X) V j *
      ∑ k, Dv k g X V * Acoef γ j k (Fs B' s f one) X V =
      ∑ k, Dv k g X V * ∑ j, Acoef γ k j (Fs B' s f one) X V *
        ringV (B'.Cs s X) (B'.Ubar X) V j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Acoef_symm j k]; ring
  rw [e1]
  simp only [moveA B' s X hγ hf locPoly_one _ V, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Acoef_symm k j]; ring

omit hg hgX in
/-- `Nloc γ (B'.Cs s X) (B'.Ubar X) 4 (f X) (g X) V` equals `kappa2 ^ 2 * (B'.Cs s X)⁻¹ ^ 2 * ∑ k,
∑ j, P4 γ k j (Fs B' s f (one * Vk B' s k * Vk B' s j)) g X V`. -/
theorem N4_eq (V : Vel 3) :
    Nloc γ (B'.Cs s X) (B'.Ubar X) 4 (f X) (g X) V = kappa2 ^ 2 * (B'.Cs s X)⁻¹ ^ 2 *
      ∑ k, ∑ j, P4 γ k j (Fs B' s f (one * Vk B' s k * Vk B' s j)) g X V := by
  simp only [Nloc, mul_assoc]
  congr 1
  rw [inner_vec_eq]
  simp only [inner_Aloc_vec B' s X hγ hf hfX, P4, Pi.mul_apply, inner_basis_eq]
  have e1 : ∑ j, ringV (B'.Cs s X) (B'.Ubar X) V j *
      ∑ k, ringV (B'.Cs s X) (B'.Ubar X) V k * Acoef γ j k (Fs B' s f one) X V =
      ∑ j, ringV (B'.Cs s X) (B'.Ubar X) V j *
        ∑ k, Acoef γ j k (Fs B' s f (one * Vk B' s k)) X V := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← moveA B' s X hγ hf locPoly_one j V]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1]
  have e2 : ∑ j, ringV (B'.Cs s X) (B'.Ubar X) V j *
      ∑ k, Acoef γ j k (Fs B' s f (one * Vk B' s k)) X V =
      ∑ k, ∑ j, Acoef γ k j (Fs B' s f (one * Vk B' s k)) X V *
        ringV (B'.Cs s X) (B'.Ubar X) V j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Acoef_symm j k]; ring
  rw [e2]
  simp only [moveA B' s X hγ hf (locPoly_mul locPoly_one (locPoly_Vk B' s _)) _ V,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc]

omit hg hfX hgX in
/-- `Nloc γ (B'.Cs s X) (B'.Ubar X) 5 (f X) (g X) V` equals `kappa2 * (B'.Cs s X)⁻¹ * ∑ k, P5 γ k
(Fs B' s f (one * Vk B' s k)) g X V - kappa2 * (B'.Cs s X)⁻¹ ^ 2 * ∑ j, P4 γ j j (Fs B' s f one) g
X V`. -/
theorem N5_eq (V : Vel 3) :
    Nloc γ (B'.Cs s X) (B'.Ubar X) 5 (f X) (g X) V =
      kappa2 * (B'.Cs s X)⁻¹ * ∑ k, P5 γ k (Fs B' s f (one * Vk B' s k)) g X V -
        kappa2 * (B'.Cs s X)⁻¹ ^ 2 * ∑ j, P4 γ j j (Fs B' s f one) g X V := by
  simp only [Nloc]
  rw [inner_bloc_vec B' s X hγ hf]
  simp only [inner_basis_eq]
  rw [moveB B' s X hγ hf locPoly_one V]
  simp only [P5, P4, Pi.mul_apply]
  rw [mul_sub]
  simp only [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

end Decomp


end L55

-- (part 8)
namespace L55

variable {γ : ℝ}

/-! #### Splittings: images, the extreme splittings -/

/-- `splits (l.map g)` equals `(splits l).map fun s => (s.1.map g, s.2.map g)`. -/
theorem splits_map {α β : Type*} (g : α → β) (l : List α) :
    splits (l.map g) = (splits l).map fun s => (s.1.map g, s.2.map g) := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [splits, ih, List.map_append, List.map_map, Function.comp_def]

/-- There exists `L` such that `splits l` equals `L ++ [([], l)]` and for every `s ∈ L`, `s.1`
differs from `[]`. -/
theorem splits_eq_append {α : Type*} (l : List α) :
    ∃ L, splits l = L ++ [([], l)] ∧ ∀ s ∈ L, s.1 ≠ [] := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons u l ih =>
    obtain ⟨L, hL, hL1⟩ := ih
    refine ⟨(splits l).map (fun s => (u :: s.1, s.2)) ++ L.map (fun s => (s.1, u :: s.2)),
      ?_, ?_⟩
    · simp [splits, hL, List.map_append]
    · intro s hs
      simp only [List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩
      · simp
      · exact hL1 t ht

/-- There exists `L` such that `splits l` equals `(l, []) :: L` and for every `s ∈ L`, `s.2`
differs from `[]`. -/
theorem splits_eq_cons {α : Type*} (l : List α) :
    ∃ L, splits l = (l, []) :: L ∧ ∀ s ∈ L, s.2 ≠ [] := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons u l ih =>
    obtain ⟨L, hL, hL1⟩ := ih
    refine ⟨L.map (fun s => (u :: s.1, s.2)) ++ (splits l).map (fun s => (s.1, u :: s.2)),
      ?_, ?_⟩
    · simp [splits, hL]
    · intro s hs
      simp only [List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | ⟨t, -, rfl⟩
      · exact hL1 t ht
      · simp

/-- If `s ∈ splits l`, then `s.1.length + s.2.length` equals `l.length`. -/
theorem mem_splits_length {α : Type*} {l : List α} {s : List α × List α} (hs : s ∈ splits l) :
    s.1.length + s.2.length = l.length := by
  induction l generalizing s with
  | nil => simp [splits] at hs; subst hs; rfl
  | cons u l ih =>
    simp only [splits, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have := ih ht; simp; omega
    · have := ih ht; simp; omega

/-! #### Counting directions -/

/-- The `X`-multi-index of a list of coordinate directions. -/
def aX (t : List Idx) : MI := fun i => @List.count Idx instBEqOfDecidableEq (Sum.inl i) t

/-- The `V`-multi-index of a list of coordinate directions. -/
def aV (t : List Idx) : MI := fun i => @List.count Idx instBEqOfDecidableEq (Sum.inr i) t

/-- A phase derivative word is a permutation of the canonical word for its position and velocity
multiplicities. -/
theorem perm_idx (t : List Idx) : t.Perm (PhaseEmbedding.idxList (aX t) (aV t)) :=
  PhaseEmbedding.perm_idxList t

/-- If `H` is jointly smooth, then `ddL (t.map ed) H` equals `pdXV (aX t) (aV t) H`. -/
theorem ddL_map_ed {H : PhaseFn} (hH : Sm H) (t : List Idx) :
    ddL (t.map ed) H = pdXV (aX t) (aV t) H := by
  rw [pdXV_eq hH, ddL_perm hH ((perm_idx t).map ed), ← PhaseEmbedding.dirList_eq]
  rfl

/-- If `s ∈ splits t`, then `aX s.1 + aX s.2` equals `aX t`. -/
theorem aX_add {t : List Idx} {s : List Idx × List Idx} (hs : s ∈ splits t) :
    aX s.1 + aX s.2 = aX t := funext fun i => mem_splits_count hs (Sum.inl i)

/-- If `s ∈ splits t`, then `aV s.1 + aV s.2` equals `aV t`. -/
theorem aV_add {t : List Idx} {s : List Idx × List Idx} (hs : s ∈ splits t) :
    aV s.1 + aV s.2 = aV t := funext fun i => mem_splits_count hs (Sum.inr i)

/-- `(aX t).abs + (aV t).abs` equals `t.length`. -/
theorem abs_aX_add_aV (t : List Idx) : (aX t).abs + (aV t).abs = t.length := by
  have h := (perm_idx t).length_eq
  rw [h]
  simp [PhaseEmbedding.idxList, MI.abs, Fin.sum_univ_three]
  ring

/-- `aX (PhaseEmbedding.idxList α β)` equals `α`. -/
theorem aX_idxList (α β : MI) : aX (PhaseEmbedding.idxList α β) = α := by
  funext i; fin_cases i <;> simp [aX, PhaseEmbedding.idxList, List.count_replicate]

/-- `aV (PhaseEmbedding.idxList α β)` equals `β`. -/
theorem aV_idxList (α β : MI) : aV (PhaseEmbedding.idxList α β) = β := by
  funext i; fin_cases i <;> simp [aV, PhaseEmbedding.idxList, List.count_replicate]

/-! #### Weighted derivatives along lists -/

variable (B' : Background) (Wt : SpatialWeight) (s : ℝ)

/-- If `H` is jointly smooth, then `B'.Dab Wt s (aX t) (aV t) H X V` equals `Wt.φ X ^ (aX t).abs *
B'.Cs s X ^ (aV t).abs * ddL (t.map ed) H X V`. -/
theorem Dab_eq_ddL {H : PhaseFn} (hH : Sm H) (t : List Idx) (X V : Vel 3) :
    B'.Dab Wt s (aX t) (aV t) H X V =
      Wt.φ X ^ (aX t).abs * B'.Cs s X ^ (aV t).abs * ddL (t.map ed) H X V := by
  rw [ddL_map_ed hH]; rfl

/-! #### Uniform bounds for the coefficients -/

variable (B : Background)

/-- `Vk B' s k` is jointly smooth. -/
theorem sm_Vk (B' : Background) (s : ℝ) (k : Fin 3) : Sm (Vk B' s k) := (locPoly_Vk B' s k).1

/-- `|D_{α,β} V̊ₖ| ≲ ⟨V̊⟩`. -/
theorem deriv_Vk_le (α β : MI) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V (k : Fin 3),
    |B'.Dab Wt s α β (Vk B' s k) X V| ≤ C * bracket (B'.Vring s X V) := by
  choose C hC h using fun k => (SymCalc.sym_Vring B Wt k).Dab_le α β
  exact ⟨∑ k, C k, fun B' hB' s hs X V k => (h k B' hB' s hs X V).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ k))
      (bracket_pos _).le)⟩

/-- `fun Y (_ : Vel 3) => (B'.Cs s Y)⁻¹ ^ p` is jointly smooth. -/
theorem sm_cinv_pow (B' : Background) (s : ℝ) (p : ℕ) :
    Sm (fun Y (_ : Vel 3) => (B'.Cs s Y)⁻¹ ^ p) :=
  ((contDiff_Cs_inv B' s).pow p).comp contDiff_fst

/-- `|D_{α,β} C̄_s^{−p}| ≲ C̄_s^{−p}`. -/
theorem deriv_cinv_le (α β : MI) (p : ℕ) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
    |B'.Dab Wt s α β (fun Y _ => (B'.Cs s Y)⁻¹ ^ p) X V| ≤ C * (B'.Cs s X)⁻¹ ^ p := by
  obtain ⟨C, -, h⟩ := SymCalc.ImpSym.Dab_le (((SymCalc.sym_Cs B Wt (b := SymCalc.scV)
    fun _ X _ => ⟨(SymCalc.phi_pos Wt X).le, le_rfl⟩).inv fun j _ X _ =>
      SymCalc.Cs_pos' j X).pow' p) α β
  exact ⟨C, h⟩

end L55

end L55proof

end KineticTheory.Landau.Implosion
