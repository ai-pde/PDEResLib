import PDEResLib.FluidEquations.NavierStokes.Incompressible.LocalExistence.TorusHs.Uniqueness
import PDEResLib.Toolkit.ODE.Existence.ContinuationCriterion
import PDEResLib.Toolkit.ODE.Inequalities.ContinuityBootstrap
import PDEResLib.Toolkit.ODE.Inequalities.GronwallInequalities

/-!
# The Fourier–Galerkin semi-discretization of Navier–Stokes on `𝕋ᵈ`

Copied from `Galerkin/Tests/Problem107/Galerkin.lean`; declarations renamed.

For `N ∈ ℕ` let `V_N ⊂ Hˢ_σ` be the real divergence-free fields with Fourier modes in `|k| ≤ N`
(`galSpace`, a closed subspace, `GalSpace d s N`) and `P_N` the Fourier truncation. The
**Fourier–Galerkin scheme** for `∂ₜu + ℙ((u·∇)u) = νΔu` is the ODE on `V_N`

  `u_N' = P_N [νΔu_N − ℙ((u_N·∇)u_N)]`,  `u_N(0) = P_N u₀`

(`galField`, `galFieldG`, `IsGalerkinSolution`).

* `real_inner_galField_le` — the `Hˢ` energy inequality `⟪u, F_N(u)⟫_{Hˢ} ≤ C_E ‖u‖³_{Hˢ}` on `V_N`
  (`ν ≥ 0`): the viscous term is dissipative, and `P_N`,
  `ℙ` are `Hˢ`-self-adjoint and fix `u ∈ V_N`,
  so the transport term is the linearized Euler problem's Kato–Ponce bound `re_inner_transport_ge`;
* `exists_lipschitzOnWith_galFieldG` — `F_N` is Lipschitz on balls (`P_N : H^{s−2} → Hˢ` is
  bounded);
* `exists_galerkinSolution` — **existence on `[0,T]` with the uniform bound** `‖u_N(t)‖_{Hˢ} ≤
  2‖u₀‖`
  whenever `2 C_E (2‖u₀‖ + 1) T ≤ 1` (uniform in `N` and `ν ≥ 0`). Proof: pde_ai's continuation
  criterion `ODEContinuation.exists_forall_hasDerivWithinAt_Icc_of_bound`; the a priori bound is a
  bootstrap (`Bootstrap.forall_dist_le_of_continuousOn`) with pde_ai's Grönwall lemma
  `Gronwall.le_mul_exp_of_hasDerivAt_le_Icc` applied to `‖u_N‖²`.

Auxiliary Fourier-truncation facts: `inner_proj_left` (self-adjointness), `norm_proj_le`, and the
**tail estimate** `norm_incl_sub_proj_le`: `‖(I − P_N)x‖_{L²} ≤ (1 + N²)^{−r/2} ‖x‖_{Hʳ}`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev ComplexConjugate NNReal

namespace FluidEquations.IncompressibleTorus

open PDEResLib hiding bracket bracket_pos bracket_sq
open AbstractGalerkin PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq normSq_nonneg bracket bracket_pos bracket_sq rpow_bracket_pos)

variable {d : Type*} [Fintype d] {s : ℝ}

/-! ### Fourier truncation -/

section Truncation

/-- The truncation symbol is real: `1` on `|k| ≤ N`, `0` otherwise. -/
theorem projSymbol_eq_ofReal (N : ℕ) (k : d → ℤ) :
    TorusSobolev.projSymbol N k = ((if normSq k ≤ (N : ℝ) ^ 2 then 1 else 0 : ℝ) : ℂ) := by
  unfold TorusSobolev.projSymbol; split_ifs <;> simp

/-- `TorusSobolev.projSymbol N k * TorusSobolev.projSymbol N k` equals `TorusSobolev.projSymbol N
k`. -/
theorem projSymbol_mul_self (N : ℕ) (k : d → ℤ) :
    TorusSobolev.projSymbol N k * TorusSobolev.projSymbol N k = TorusSobolev.projSymbol N k := by
  unfold TorusSobolev.projSymbol; split_ifs <;> simp

/-- The complex conjugate of `TorusSobolev.projSymbol N k` equals `TorusSobolev.projSymbol N k`.
-/
theorem conj_projSymbol (N : ℕ) (k : d → ℤ) : conj (TorusSobolev.projSymbol N k) =
    TorusSobolev.projSymbol N k := by
  unfold TorusSobolev.projSymbol; split_ifs <;> simp

/-- `proj N (proj N u)` equals `proj N u`. -/
theorem proj_proj (N : ℕ) (u : VectorField d s) : proj N (proj N u) = proj N u :=
  ext_coeff fun i k ↦ by simp only [coeff_proj, ← mul_assoc, projSymbol_mul_self]

/-- If `t ≤ s`, then `proj N (projSmooth N h u)` equals `projSmooth N h u`. -/
theorem proj_projSmooth {t : ℝ} (N : ℕ) (h : t ≤ s) (u : VectorField d t) :
    proj N (projSmooth N h u) = projSmooth N h u :=
  ext_coeff fun i k ↦ by simp only [coeff_proj, coeff_projSmooth, ← mul_assoc, projSymbol_mul_self]

/-- `P_N` is self-adjoint in `Hˢ`. -/
theorem inner_proj_left (N : ℕ) (u v : VectorField d s) : ⟪proj N u, v⟫_ℂ = ⟪u, proj N v⟫_ℂ := by
  rw [inner_eq_tsum, inner_eq_tsum]
  refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun k ↦ ?_
  simp only [coeff_proj, map_mul, conj_projSymbol]
  ring

/-- The norm of `proj N u` is bounded above by the norm of `u`. -/
theorem norm_proj_le (N : ℕ) (u : VectorField d s) : ‖proj N u‖ ≤ ‖u‖ := by
  have h1 : ‖(TorusSobolev.proj (d := d) (s := s) N)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ TorusSobolev.norm_mult_le _ _ x
  change ‖map (TorusSobolev.proj N) u‖ ≤ ‖u‖
  exact (norm_map_le _ u).trans (by nlinarith [norm_nonneg u])

/-- If `t ≤ s` and `x ∈ solenoidal d t`, then `projSmooth N h x` belongs to `solenoidal d s`. -/
theorem projSmooth_mem_sigma {t : ℝ} (N : ℕ) (h : t ≤ s) {x : VectorField d t}
    (hx : x ∈ solenoidal d t) :
    projSmooth N h x ∈ solenoidal d s := by
  obtain ⟨hr, hd⟩ := hx
  refine ⟨fun i k ↦ ?_, fun k ↦ ?_⟩
  · have := (IsReal.proj N hr) i k
    simpa only [coeff_projSmooth, coeff_proj] using this
  · have := (IsDivFree.proj N hd) k
    simpa only [coeff_projSmooth, coeff_proj] using this

/-- If `x ∈ solenoidal d s`, then `proj N x` belongs to `solenoidal d s`. -/
theorem proj_mem_sigma (N : ℕ) {x : VectorField d s} (hx : x ∈ solenoidal d s) : proj N x ∈
    solenoidal d s :=
  ⟨hx.1.proj N, hx.2.proj N⟩

/-- A field with `P_N u = u` lies in every `Hᵗ`, `t ≥ s`: `VectorField.inclusion (P_N u) = u`. -/
theorem incl_projSmooth_of_proj_eq {t : ℝ} (N : ℕ) (h : s ≤ t) {u : VectorField d s}
    (hu : proj N u = u) :
    VectorField.inclusion h (projSmooth N h u) = u :=
  ext_coeff fun i k ↦ by
    rw [coeff_inclusion, coeff_projSmooth, ← coeff_proj, hu]

/-- **Tail estimate**: `‖(I − P_N) x‖_{L²} ≤ (1 + N²)^{−r/2} ‖x‖_{Hʳ}` for `r ≥ 0`. -/
theorem norm_incl_sub_proj_le {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (x : VectorField d r) :
    ‖(VectorField.inclusion hr x : VectorField d 0) - proj N (VectorField.inclusion hr x)‖ ≤
        (1 + (N : ℝ) ^ 2) ^ (-r / 2) * ‖x‖ := by
  set c : ℝ := (1 + (N : ℝ) ^ 2) ^ (-r) with hc
  have hN1 : (1 : ℝ) ≤ 1 + (N : ℝ) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
  have hc0 : 0 ≤ c := by positivity
  -- termwise comparison
  have hterm : ∀ i k, bracket k ^ (2 * (0 : ℝ))
      * ‖coeff ((VectorField.inclusion hr x : VectorField d 0) - proj N
          (VectorField.inclusion hr x)) i k‖ ^ 2
      ≤ c * (bracket k ^ (2 * r) * ‖coeff x i k‖ ^ 2) := by
    intro i k
    rw [coeff_sub, coeff_proj, coeff_inclusion, mul_zero, Real.rpow_zero, one_mul]
    unfold TorusSobolev.projSymbol
    split_ifs with hk
    · rw [one_mul, sub_self, norm_zero]
      exact (by norm_num : (0 : ℝ) ^ 2 = 0).le.trans
        (mul_nonneg hc0 (mul_nonneg (rpow_bracket_pos k _).le (by positivity)))
    · rw [zero_mul, sub_zero]
      have hb : (1 + (N : ℝ) ^ 2) ^ r ≤ bracket k ^ (2 * r) := by
        rw [mul_comm, Real.rpow_mul (bracket_pos k).le, show (bracket k ^ r) ^ (2 : ℝ)
          = (bracket k ^ (2 : ℝ)) ^ r by
            rw [← Real.rpow_mul (bracket_pos k).le, ← Real.rpow_mul (bracket_pos k).le, mul_comm],
          Real.rpow_two, bracket_sq]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hr
      have h1 : c * (1 + (N : ℝ) ^ 2) ^ r = 1 := by
        rw [hc, Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
      calc ‖coeff x i k‖ ^ 2 = (c * (1 + (N : ℝ) ^ 2) ^ r) * ‖coeff x i k‖ ^ 2 :=
          by rw [h1, one_mul]
        _ ≤ (c * bracket k ^ (2 * r)) * ‖coeff x i k‖ ^ 2 := by gcongr
        _ = _ := by ring
  have hsq : ‖(VectorField.inclusion hr x : VectorField d 0) - proj N (VectorField.inclusion hr x)‖
      ^ 2 ≤ c * ‖x‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (hterm i) (TorusSobolev.summable_norm_sq (component i _))
      ((TorusSobolev.summable_norm_sq (component i x)).mul_left c)
  have hcs : c = ((1 + (N : ℝ) ^ 2) ^ (-r / 2)) ^ 2 := by
    rw [hc, ← Real.rpow_mul_natCast (by positivity)]
    congr 1; push_cast; ring
  rw [hcs, ← mul_pow] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Truncation

/-! ### The Galerkin space `V_N` -/

section Space

variable (d s) in
/-- `V_N`: real divergence-free fields in `Hˢ` with Fourier modes in `|k| ≤ N`. -/
def galSpace (N : ℕ) : Submodule ℝ (VectorField d s) :=
  solenoidal d s ⊓ LinearMap.ker
    (((ContinuousLinearMap.id ℂ (VectorField d s) - proj N).restrictScalars ℝ : VectorField d s
        →L[ℝ] VectorField d s) :
      VectorField d s →ₗ[ℝ] VectorField d s)

/-- `u` belongs to `galSpace d s N` if and only if `u` belongs to `solenoidal d s` and `proj N u`
equals `u`. -/
theorem mem_galSpace {N : ℕ} {u : VectorField d s} : u ∈ galSpace d s N ↔ u ∈ solenoidal d s ∧ proj
    N u = u := by
  simp only [galSpace, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_restrictScalars', sub_apply, ContinuousLinearMap.id_apply]
  exact and_congr_right fun _ ↦ sub_eq_zero.trans eq_comm

/-- `(galSpace d s N : Set (VectorField d s))` is closed. -/
theorem isClosed_galSpace (N : ℕ) : IsClosed (galSpace d s N : Set (VectorField d s)) := by
  rw [galSpace, Submodule.coe_inf]
  exact isClosed_solenoidal.inter (ContinuousLinearMap.isClosed_ker _)

variable (d s) in
/-- The Galerkin space `V_N` as a type: a real Hilbert space. -/
abbrev GalSpace (N : ℕ) : Type _ := ↥(galSpace d s N)

/-- The Galerkin space is complete. -/
instance (N : ℕ) : CompleteSpace (GalSpace d s N) := (isClosed_galSpace N).completeSpace_coe

/-- `(u : VectorField d s)` belongs to `solenoidal d s`. -/
theorem GalSpace.mem_sigma {N : ℕ} (u : GalSpace d s N) : (u : VectorField d s) ∈ solenoidal d s :=
  (mem_galSpace.1 u.property).1

/-- `proj N (u : VectorField d s)` equals `u`. -/
theorem GalSpace.proj_eq {N : ℕ} (u : GalSpace d s N) : proj N (u : VectorField d s) = u :=
  (mem_galSpace.1 u.property).2

/-- The VectorField.inclusion `V_N ⊂ Hˢ_σ`. -/
def GalSpace.toSol (N : ℕ) : GalSpace d s N →L[ℝ] Solenoidal d s :=
  (galSpace d s N).subtypeL.codRestrict (solenoidal d s) fun u ↦ GalSpace.mem_sigma u

/-- `((GalSpace.toSol N u : Solenoidal d s) : VectorField d s)` equals `u`. -/
@[simp] theorem GalSpace.coe_toSol {N : ℕ} (u : GalSpace d s N) :
    ((GalSpace.toSol N u : Solenoidal d s) : VectorField d s) = u := rfl

/-- The norm of `GalSpace.toSol N u` equals the norm of `u`. -/
theorem GalSpace.norm_toSol {N : ℕ} (u : GalSpace d s N) : ‖GalSpace.toSol N u‖ = ‖u‖ := rfl

/-- `P_N u₀ ∈ V_N` for `u₀ ∈ Hˢ_σ`. -/
def GalSpace.ofProj (N : ℕ) (u₀ : Solenoidal d s) : GalSpace d s N :=
  ⟨proj N (u₀ : VectorField d s), mem_galSpace.2 ⟨proj_mem_sigma N u₀.property, proj_proj N _⟩⟩

end Space

/-! ### The Galerkin vector field -/

section Field

variable [DecidableEq d]

/-- The Galerkin field `F_N(u) = P_N[νΔu − ℙ((u·∇)u)]`, `Hˢ_σ → Hˢ` (`P_N : H^{s−2} → Hˢ`). -/
def galField (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (N : ℕ) (u : Solenoidal d s) :
    VectorField d s :=
  projSmooth N (show s - 2 ≤ s by linarith)
    (ν • laplacian (u : VectorField d s)
      - VectorField.inclusion (show s - 2 ≤ s - 1 by linarith) (leray (drift hs u u)))

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `galField hs ν N u` belongs to `galSpace d s N`.
-/
theorem galField_mem (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (N : ℕ) (u : Solenoidal d s) :
    galField hs ν N u ∈ galSpace d s N := by
  have hu := mem_solenoidal.mp u.property
  refine mem_galSpace.2 ⟨projSmooth_mem_sigma N _ (sub_mem
    (Submodule.smul_mem _ ν ⟨hu.1.laplacian, hu.2.laplacian⟩) ?_), proj_projSmooth N _ _⟩
  have hD : IsReal (drift hs u u) := by
    rw [drift_apply]; exact IsReal.transport _ _ hu.1 hu.1.inclusion
  have h := leray_mem_sigma hD
  exact ⟨h.1.inclusion, h.2.inclusion⟩

/-- The Galerkin field as a map `V_N → V_N`. -/
def galFieldG (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (N : ℕ) (u : GalSpace d s N) :
    GalSpace d s N :=
  ⟨galField hs ν N (GalSpace.toSol N u), galField_mem hs ν N _⟩

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `(galFieldG hs ν N u : VectorField d s)` equals
`galField hs ν N (GalSpace.toSol N u)`. -/
@[simp] theorem coe_galFieldG (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (N : ℕ)
    (u : GalSpace d s N) : (galFieldG hs ν N u : VectorField d s) = galField hs ν N
        (GalSpace.toSol N u) :=
  rfl

omit [DecidableEq d] in
/-- `Re ⟨P_N Δu, u⟩_{Hˢ} ≤ 0`. -/
theorem re_inner_projSmooth_laplace_nonpos (N : ℕ) (h : s - 2 ≤ s) (u : VectorField d s) :
    (⟪projSmooth N h (laplacian u), u⟫_ℂ).re ≤ 0 := by
  set p : (d → ℤ) → ℝ := fun k ↦ if normSq k ≤ (N : ℝ) ^ 2 then 1 else 0 with hp
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦ by simp only [hp]; split_ifs <;> norm_num
  have h1 : ⟪projSmooth N h (laplacian u), u⟫_ℂ = ((∑ i, ∑' k, -(bracket k ^ (2 * s) * p k
      * (4 * Real.pi ^ 2 * normSq k) * ‖coeff u i k‖ ^ 2) : ℝ) : ℂ) := by
    rw [inner_eq_tsum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    have hc : conj (coeff u i k) * coeff u i k = ((‖coeff u i k‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]; norm_cast
    rw [coeff_projSmooth, coeff_laplacian, projSymbol_eq_ofReal, map_mul, map_mul, map_neg,
      Complex.conj_ofReal, Complex.conj_ofReal]
    calc _ = ((bracket k ^ (2 * s) : ℝ) : ℂ) * ((p k : ℝ) : ℂ) * -((4 * Real.pi ^ 2 * normSq k : ℝ)
        : ℂ)
          * (conj (coeff u i k) * coeff u i k) := by simp only [hp]; ring
      _ = _ := by rw [hc]; push_cast; ring
  rw [h1, Complex.ofReal_re]
  refine Finset.sum_nonpos fun i _ ↦ tsum_nonpos fun k ↦ neg_nonpos.2 ?_
  have := normSq_nonneg k
  have := (rpow_bracket_pos k (2 * s)).le
  have := hp0 k
  positivity

/-- **`Hˢ` energy inequality** on `V_N`: `⟪u, F_N(u)⟫_{Hˢ} ≤ C_E ‖u‖³_{Hˢ}` for `ν ≥ 0`. -/
theorem real_inner_galField_le (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν)
    (N : ℕ) (u : GalSpace d s N) :
    ⟪(u : VectorField d s), galField hs ν N (GalSpace.toSol N u)⟫_ℝ
      ≤ transportEnergyConst d hs * ‖(u : VectorField d s)‖ ^ 3 := by
  set U : VectorField d s := ↑u with hUdef
  have hUσ := mem_solenoidal.mp (GalSpace.mem_sigma u)
  have hUp : proj N U = U := GalSpace.proj_eq u
  set U' : VectorField d (s + 1) := projSmooth N (show s ≤ s + 1 by linarith) U with hU'
  have hinc : VectorField.inclusion (show s ≤ s + 1 by linarith) U' = U :=
      incl_projSmooth_of_proj_eq N _ hUp
  have hcU' : ∀ i m, coeff U' i m = coeff U i m := fun i m ↦ by
    rw [← coeff_inclusion (show s ≤ s + 1 by linarith), hinc]
  -- the nonlinear term is `P_N ℙ ((U·∇)U')`
  set Tr : VectorField d s := transport (r := s) (by linarith) le_rfl U U' with hTr
  have hNL : projSmooth N (show s - 2 ≤ s by linarith)
      (VectorField.inclusion (show s - 2 ≤ s - 1 by linarith) (leray (drift hs (GalSpace.toSol N u)
        (GalSpace.toSol N u)))) = proj N (leray Tr) := by
    refine ext_coeff fun i k ↦ ?_
    simp only [coeff_projSmooth, coeff_inclusion, coeff_leray, coeff_proj, drift_apply,
      coeff_transport, hTr, hcU', GalSpace.coe_toSol, hUdef]
  have hT : (⟪proj N (leray Tr), U⟫_ℂ).re = (⟪Tr, VectorField.inclusion (show s ≤ s + 1 by linarith)
      U'⟫_ℂ).re := by
    rw [inner_proj_left, hUp, inner_leray_left, leray_of_isDivFree hUσ.2, hinc]
  have hE := re_inner_transport_ge hs hUσ.1 hUσ.2 U'
  rw [hinc] at hE
  have hV := re_inner_projSmooth_laplace_nonpos N (show s - 2 ≤ s by linarith) U
  have hexp : ⟪U, galField hs ν N (GalSpace.toSol N u)⟫_ℝ
      = ν * (⟪projSmooth N (show s - 2 ≤ s by linarith) (laplacian U), U⟫_ℂ).re
        - (⟪proj N (leray Tr), U⟫_ℂ).re := by
    rw [real_inner_comm, real_inner_eq, galField, map_sub, ContinuousLinearMap.map_smul_of_tower,
        hNL,
      inner_sub_left, Complex.sub_re, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
      Complex.smul_re, smul_eq_mul]
    rfl
  rw [hexp, hT, hinc]
  have hE' : -(transportEnergyConst d hs * ‖U‖ * ‖U‖ ^ 2) ≤ (⟪Tr, U⟫_ℂ).re := hE
  have h3 : ‖U‖ ^ 3 = ‖U‖ * ‖U‖ ^ 2 := by ring
  have hC := transportEnergyConst_nonneg (d := d) hs
  have : ν * (⟪projSmooth N (show s - 2 ≤ s by linarith) (laplacian U), U⟫_ℂ).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hν hV
  nlinarith

/-- `F_N` is Lipschitz on every ball of `V_N`. -/
theorem exists_lipschitzOnWith_galFieldG (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (N : ℕ)
    (R : ℝ) : ∃ K : ℝ≥0, LipschitzOnWith K (galFieldG hs ν N) (Metric.closedBall 0 R) := by
  obtain ⟨P, hP0, hP⟩ : ∃ P : ℝ, 0 ≤ P ∧ ∀ x : VectorField d (s - 2),
      ‖projSmooth N (show s - 2 ≤ s by linarith) x‖ ≤ P * ‖x‖ :=
    ⟨_, norm_nonneg _, (projSmooth (d := d) N (show s - 2 ≤ s by linarith)).le_opNorm⟩
  obtain ⟨Lc, hL0, hL⟩ : ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ x : VectorField d s, ‖laplacian x‖ ≤ Lc * ‖x‖ :=
    ⟨_, norm_nonneg _, (laplacian (d := d) (s := s)).le_opNorm⟩
  set CT := transportConst d (s - 1) with hCT
  have hCT0 : 0 ≤ CT := transportConst_nonneg _
  set K : ℝ := P * (|ν| * Lc + CT * (2 * max R 0)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K.toNNReal, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [Real.coe_toNNReal _ hK0, dist_eq_norm, dist_eq_norm]
  have ha' : ‖a‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 ha).trans (le_max_left _ _)
  have hb' : ‖b‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 hb).trans (le_max_left _ _)
  set A := GalSpace.toSol N a
  set B := GalSpace.toSol N b
  have hdrift : drift hs A A - drift hs B B = drift hs (A - B) A + drift hs B (A - B) := by
    simp only [drift_apply, Submodule.coe_sub, map_sub, sub_apply]
    abel
  have hsub : (galFieldG hs ν N a : VectorField d s) - galFieldG hs ν N b
      = projSmooth N (show s - 2 ≤ s by linarith) (ν • laplacian
          ((A - B : Solenoidal d s) : VectorField d s)
        - VectorField.inclusion (show s - 2 ≤ s - 1 by linarith)
          (leray (drift hs (A - B) A + drift hs B (A - B)))) := by
    rw [coe_galFieldG, coe_galFieldG, galField, galField, ← map_sub, ← hdrift]
    congr 1
    simp only [Submodule.coe_sub, map_sub, smul_sub]
    abel
  have hAB : ‖A - B‖ = ‖a - b‖ := by rw [← map_sub]; rfl
  have hA : ‖A‖ = ‖a‖ := rfl
  have hB : ‖B‖ = ‖b‖ := rfl
  rw [← Submodule.norm_coe, Submodule.coe_sub, hsub]
  refine (hP _).trans ?_
  rw [hK, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hP0
  calc ‖ν • laplacian ((A - B : Solenoidal d s) : VectorField d s) - VectorField.inclusion
          (show s - 2 ≤ s - 1 by linarith)
        (leray (drift hs (A - B) A + drift hs B (A - B)))‖
      ≤ |ν| * (Lc * ‖A - B‖) + (CT * ‖A - B‖ * ‖A‖ + CT * ‖B‖ * ‖A - B‖) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg _)
        · refine (norm_inclusion_le _ _).trans ((norm_leray_le _).trans
            ((norm_add_le _ _).trans ?_))
          exact add_le_add (norm_drift_le hs _ _) (norm_drift_le hs _ _)
    _ ≤ (|ν| * Lc + CT * (2 * max R 0)) * ‖a - b‖ := by
        rw [hAB, hA, hB]
        have := norm_nonneg (a - b)
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha' hb') (mul_nonneg hCT0 this)]

end Field

/-! ### Existence of the Galerkin solution with a uniform `Hˢ` bound -/

section Existence

variable [DecidableEq d]

/-- `u_N : ℝ → V_N` solves the Galerkin system on `[0,T]`: `u_N(0) = P_N u₀`,
`u_N' = F_N(u_N)` on `[0,T]` (one-sided at the endpoints). -/
def IsGalerkinSolution (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (N : ℕ) (u₀ : Solenoidal d s)
    (T : ℝ) (uN : ℝ → GalSpace d s N) : Prop :=
  uN 0 = GalSpace.ofProj N u₀ ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt uN (galFieldG hs ν N (uN t)) (Icc 0 T) t

/-- **A priori bound**: every solution of the Galerkin system on `[0,T']`, `2 C_E (2‖u₀‖+1) T' ≤ 1`,
satisfies `‖u_N(t)‖_{Hˢ} ≤ 2‖u₀‖` (bootstrap + Grönwall). -/
theorem norm_le_of_isGalerkinSolution (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν)
    (N : ℕ) (u₀ : Solenoidal d s) {T : ℝ}
    (hsmall : 2 * transportEnergyConst d hs * (2 * ‖u₀‖ + 1) * T ≤ 1)
    {x : ℝ → GalSpace d s N} (hx : IsGalerkinSolution hs ν N u₀ T x) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ 2 * ‖u₀‖ := by
  set R := 2 * ‖u₀‖ + 1 with hR
  set CE := transportEnergyConst d hs with hCE
  have hCE0 : 0 ≤ CE := transportEnergyConst_nonneg hs
  have hu0 := norm_nonneg u₀
  have hcont : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hx.2 t ht).continuousWithinAt
  have h0 : ‖x 0‖ ≤ ‖u₀‖ := by
    rw [hx.1, ← Submodule.norm_coe]
    exact norm_proj_le N _
  have hb := Bootstrap.forall_dist_le_of_continuousOn (c := 0) (r := 2 * ‖u₀‖) (R := R)
    (by rw [hR]; linarith) hcont (by rw [dist_zero_right]; linarith) ?_
  · exact fun t ht ↦ by simpa [dist_zero_right] using hb t ht
  intro t ht hRt
  simp only [dist_zero_right] at hRt
  -- Grönwall for `‖x‖²` on `[0,t]`
  have hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt (fun σ ↦ ‖x σ‖ ^ 2)
      (2 * ⟪x τ, galFieldG hs ν N (x τ)⟫_ℝ) τ := fun τ hτ ↦
    ((hx.2 τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))).norm_sq
  have hineq : ∀ τ ∈ Ioo 0 t, 2 * ⟪x τ, galFieldG hs ν N (x τ)⟫_ℝ ≤ (2 * CE * R) * ‖x τ‖ ^ 2 := by
    intro τ hτ
    have h1 := real_inner_galField_le hs hν N (x τ)
    have h2 : ‖x τ‖ ≤ R := hRt τ ⟨hτ.1.le, hτ.2.le⟩
    rw [Submodule.coe_inner, coe_galFieldG]
    rw [← Submodule.norm_coe] at h2
    have h3 : CE * ‖(x τ : VectorField d s)‖ ^ 3 ≤ CE * R * ‖(x τ : VectorField d s)‖ ^ 2 := by
      have := norm_nonneg (x τ : VectorField d s)
      have : ‖(x τ : VectorField d s)‖ ^ 3 = ‖(x τ : VectorField d s)‖ * ‖(x τ : VectorField d s)‖ ^
          2 := by ring
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hCE0
    rw [← Submodule.norm_coe]
    nlinarith
  have hg := Gronwall.le_mul_exp_of_hasDerivAt_le_Icc ((hcont.mono (Icc_subset_Icc_right
      ht.2)).norm.pow 2)
    hderiv hineq (t := t) ⟨ht.1, le_rfl⟩
  have hexp : Real.exp (2 * CE * R * t) ≤ 4 := by
    have : 2 * CE * R * t ≤ 1 := le_trans (by
      have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCE0) (by positivity : (0 : ℝ) ≤ R))
        (sub_nonneg.2 ht.2)
      nlinarith) hsmall
    exact (Real.exp_le_exp.2 this).trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  simp only [Pi.pow_apply] at hg
  have hsq : ‖x t‖ ^ 2 ≤ (2 * ‖u₀‖) ^ 2 := by
    refine hg.trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) h0 2
    nlinarith [Real.exp_pos (2 * CE * R * t)]
  rw [dist_zero_right]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **Existence of the Galerkin solution** on `[0,T]` with the uniform bound `‖u_N(t)‖_{Hˢ} ≤
2‖u₀‖`,
for every `N` and `ν ≥ 0`, whenever `2 C_E (2‖u₀‖ + 1) T ≤ 1`. -/
theorem exists_galerkinSolution (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν)
    (N : ℕ) (u₀ : Solenoidal d s) {T : ℝ} (hT : 0 ≤ T)
    (hsmall : 2 * transportEnergyConst d hs * (2 * ‖u₀‖ + 1) * T ≤ 1) :
    ∃ uN : ℝ → GalSpace d s N, IsGalerkinSolution hs ν N u₀ T uN ∧
      ∀ t ∈ Icc 0 T, ‖uN t‖ ≤ 2 * ‖u₀‖ := by
  have hF : ODEContinuation.IsLocallyLipschitzField (fun _ ↦ galFieldG hs ν N) 0 :=
    ODEContinuation.isLocallyLipschitzField_of_lipschitzOnBalls
      (exists_lipschitzOnWith_galFieldG hs ν N) 0
  obtain ⟨x, hx0, hx⟩ := ODEContinuation.exists_forall_hasDerivWithinAt_Icc_of_bound hF
    (GalSpace.ofProj N u₀) hT (R := 2 * ‖u₀‖) fun T' hT' y hy0 hy ↦
      norm_le_of_isGalerkinSolution hs hν N u₀
        (le_trans (by
          have := transportEnergyConst_nonneg (d := d) hs
          have := norm_nonneg u₀
          have := mul_le_mul_of_nonneg_left hT'.2
            (by positivity : 0 ≤ 2 * transportEnergyConst d hs * (2 * ‖u₀‖ + 1))
          linarith) hsmall) ⟨hy0, hy⟩
  exact ⟨x, ⟨hx0, hx⟩, norm_le_of_isGalerkinSolution hs hν N u₀ hsmall ⟨hx0, hx⟩⟩

end Existence

end FluidEquations.IncompressibleTorus
