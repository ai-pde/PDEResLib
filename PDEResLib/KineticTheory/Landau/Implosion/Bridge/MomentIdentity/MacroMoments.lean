import PDEResLib.KineticTheory.Landau.Implosion.Bridge.MomentIdentity.MacroBase

/-!
# The moment identity (3.11): velocity moments and the pieces of the residual

Notation for `Bridge/MomentIdentity/MacroIdentity.lean` (BCGJVY Appendix A.2):

* `vMom B τ f ψ Y = ∫ M₁^{1/2} f ψ(V̊) dV` (the moments of `F_E`: `FE_fst_eq`, `FE_snd_eq`,
  `FE_thd_eq`);
* `tG B Ft s X V = (∂_s + T)(M₁^{1/2}F̃)(s, X, V)` (the transport of `G = M₁^{1/2}F̃`);
* `collM B Q s f X V = Q(M, M₁^{1/2}f) + Q(M₁^{1/2}f, M) + Q(M₁^{1/2}f, M₁^{1/2}f)` (`M₁^{1/2}`
  times the collision terms of (2.23b)).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion

variable (B : KineticTheory.Implosion.Background)

/-- The velocity moment `∫ M₁^{1/2} f ψ(V̊) dV` at `(τ, Y)`. -/
def vMom (τ : ℝ) (f : PhaseFn) (ψ : Vel 3 → ℝ) (Y : Vel 3) : ℝ :=
  ∫ V, √(B.M1 τ Y V) * f Y V * ψ (B.Vring τ Y V)

/-- The transport `(∂_s + T)(M₁^{1/2}F̃)` at `(s, X, V)`. -/
def tG (Ft : ℝ → PhaseFn) (s : ℝ) (X V : Vel 3) : ℝ :=
  deriv (fun τ => √(B.M1 τ X V) * Ft τ X V) s +
    fderiv ℝ (fun Y => √(B.M1 s Y V) * Ft s Y V) X (V + B.cx • X) +
    fderiv ℝ (fun W => √(B.M1 s X W) * Ft s X W) V (B.cv • V)

/-- `M₁^{1/2}` times the collision terms: `Q(M, u) + Q(u, M) + Q(u, u)`, `u = M₁^{1/2}f`. -/
def collM (Q : CollisionOperator) (s : ℝ) (f : PhaseFn) (X V : Vel 3) : ℝ :=
  Q.Q (B.M s X) (fun W => √(B.M1 s X W) * f X W) V +
    Q.Q (fun W => √(B.M1 s X W) * f X W) (B.M s X) V +
    Q.Q (fun W => √(B.M1 s X W) * f X W) (fun W => √(B.M1 s X W) * f X W) V

/-- A Schwartz function times a function of polynomial growth is integrable. -/
theorem integrable_schwartz_mul_poly {φ : Vel 3 → ℝ} (hφ : IsSchwartzFn φ) {ψ : Vel 3 → ℝ}
    (hψ : PolyGrowth ψ) : Integrable (fun V => φ V * ψ V) := by
  obtain ⟨f, rfl⟩ := hφ
  obtain ⟨C, k, hC0, hC⟩ := hψ.exists_nonneg
  have h1 : Integrable (fun V : Vel 3 => C * 2 ^ k * (‖f V‖ + ‖V‖ ^ k * ‖f V‖)) :=
    ((f.integrable.norm).add (f.integrable_pow_mul volume k)).const_mul _
  refine h1.mono' (f.continuous.mul hψ.1).aestronglyMeasurable
    (Eventually.of_forall fun V => ?_)
  have hk : (1 + ‖V‖) ^ k ≤ 2 ^ k * (1 + ‖V‖ ^ k) := by
    rcases le_total ‖V‖ 1 with h | h
    · calc (1 + ‖V‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ 2 ^ k * (1 + ‖V‖ ^ k) := le_mul_of_one_le_right (by positivity)
            (by have := pow_nonneg (norm_nonneg V) k; linarith)
    · calc (1 + ‖V‖) ^ k ≤ (2 * ‖V‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * ‖V‖ ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (1 + ‖V‖ ^ k) := by gcongr; linarith
  rw [norm_mul]
  calc ‖f V‖ * ‖ψ V‖ ≤ ‖f V‖ * (C * (1 + ‖V‖) ^ k) := by gcongr; exact hC V
    _ ≤ ‖f V‖ * (C * (2 ^ k * (1 + ‖V‖ ^ k))) := by gcongr
    _ = C * 2 ^ k * (‖f V‖ + ‖V‖ ^ k * ‖f V‖) := by ring

/-- Composition with an affine map preserves polynomial growth. -/
theorem polyGrowth_comp_affine {ψ : Vel 3 → ℝ} (hψ : PolyGrowth ψ) (c : ℝ) (U : Vel 3) :
    PolyGrowth (fun V => ψ (c • (V - U))) := by
  obtain ⟨C, k, hC0, hC⟩ := hψ.exists_nonneg
  refine ⟨hψ.1.comp (by fun_prop), C * ((1 + |c|) * (1 + ‖U‖)) ^ k, k, fun V => ?_⟩
  have h1 : 1 + ‖c • (V - U)‖ ≤ (1 + |c|) * (1 + ‖U‖) * (1 + ‖V‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have h2 := norm_sub_le V U
    have h3 : |c| * ‖V - U‖ ≤ |c| * (‖V‖ + ‖U‖) := by gcongr
    nlinarith [norm_nonneg U, norm_nonneg V, abs_nonneg c,
      mul_nonneg (abs_nonneg c) (norm_nonneg U), mul_nonneg (abs_nonneg c) (norm_nonneg V),
      mul_nonneg (norm_nonneg U) (norm_nonneg V),
      mul_nonneg (mul_nonneg (abs_nonneg c) (norm_nonneg U)) (norm_nonneg V)]
  calc ‖ψ (c • (V - U))‖ ≤ C * (1 + ‖c • (V - U)‖) ^ k := hC _
    _ ≤ C * ((1 + |c|) * (1 + ‖U‖) * (1 + ‖V‖)) ^ k := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

/-- `fun w : Vel 3 => w j` is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_apply (j : Fin 3) : PolyGrowth fun w : Vel 3 => w j :=
  ⟨(EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ).continuous, 1, 1, fun w => by
    rw [one_mul, pow_one]
    exact (PiLp.norm_apply_le w j).trans (by linarith [norm_nonneg w])⟩

/-- `fun w : Vel 3 => ‖w‖ ^ 2 / 3` is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_normSq_third : PolyGrowth fun w : Vel 3 => ‖w‖ ^ 2 / 3 := by
  have h := (PolyGrowth.id (d := 3)).norm.pow 2 |>.mul (PolyGrowth.const ((1 : ℝ) / 3))
  have e : (fun w : Vel 3 => ‖w‖ ^ 2 * (1 / 3)) = fun w => ‖w‖ ^ 2 / 3 := by
    funext w; ring
  rw [← e]; exact h

/-- `M₁^{1/2} f ψ(V̊)` is integrable for a Schwartz slice and `ψ` of polynomial growth. -/
theorem integrable_sqrtM1_mul_poly {τ : ℝ} {f : PhaseFn} {Y : Vel 3} (hf : IsSchwartzFn (f Y))
    {ψ : Vel 3 → ℝ} (hψ : PolyGrowth ψ) :
    Integrable (fun V => √(B.M1 τ Y V) * f Y V * ψ (B.Vring τ Y V)) :=
  integrable_schwartz_mul_poly (B.isSchwartzFn_sqrtM1_mul τ Y hf)
    (polyGrowth_comp_affine hψ (B.Cs τ Y)⁻¹ (B.Ubar Y))

/-- `M₁^{1/2} f V̊ⱼ` is integrable for a Schwartz slice. -/
theorem integrable_sqrtM1_mul_coord {τ : ℝ} {f : PhaseFn} {Y : Vel 3} (hf : IsSchwartzFn (f Y))
    (j : Fin 3) : Integrable (fun V => √(B.M1 τ Y V) * f Y V * B.Vring τ Y V j) :=
  integrable_sqrtM1_mul_poly B (τ := τ) (f := f) (Y := Y)
    (ψ := fun w : Vel 3 => w j) hf (polyGrowth_apply j)

/-- Coordinates of a vector moment `∫ h V̊` (integrable coordinates). -/
theorem integral_smul_Vring_coord {τ : ℝ} {Y : Vel 3} {h : Vel 3 → ℝ}
    (hi : ∀ k : Fin 3, Integrable (fun V => h V * B.Vring τ Y V k)) (j : Fin 3) :
    (∫ V, h V • B.Vring τ Y V) j = ∫ V, h V * B.Vring τ Y V j := by
  have hI : Integrable (fun V => h V • B.Vring τ Y V) := by
    have e : (fun V => h V • B.Vring τ Y V) = fun V =>
        ∑ k : Fin 3, (h V * B.Vring τ Y V k) • EuclideanSpace.single k (1 : ℝ) := by
      funext V; ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    rw [e]
    exact integrable_finsetSum _ fun k _ => (hi k).smul_const _
  have := (EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ).integral_comp_comm hI
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] at this
  exact this.symm

/-- The `Ũ`-moment of `F_E` in coordinates. -/
theorem FE_fst_eq {τ : ℝ} {f : PhaseFn} {Y : Vel 3} (hf : IsSchwartzFn (f Y)) (j : Fin 3) :
    (B.FE τ f Y).1 j = vMom B τ f (fun w => w j) Y :=
  integral_smul_Vring_coord B (fun k => integrable_sqrtM1_mul_coord B hf k) j

/-- The `P̃`-moment of `F_E`. -/
theorem FE_snd_eq (τ : ℝ) (f : PhaseFn) (Y : Vel 3) :
    (B.FE τ f Y).2.1 = vMom B τ f (fun w => ‖w‖ ^ 2 / 3) Y := rfl

/-- The `B̃`-moment of `F_E`: `B̃ = ρ̃ − P̃`. -/
theorem FE_thd_eq {τ : ℝ} {f : PhaseFn} {Y : Vel 3} (hf : IsSchwartzFn (f Y)) :
    (B.FE τ f Y).2.2 = vMom B τ f (fun _ => 1) Y - vMom B τ f (fun w => ‖w‖ ^ 2 / 3) Y := by
  have h1 := integrable_sqrtM1_mul_poly B (τ := τ) hf (PolyGrowth.const (1 : ℝ))
  have h2 := integrable_sqrtM1_mul_poly B (τ := τ) hf polyGrowth_normSq_third
  rw [vMom, vMom, ← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only; ring

end KineticTheory.Landau.Implosion.MacroId
