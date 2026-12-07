import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Semigroup.Estimates

/-!
# Semigroup of `L_E`: generalized eigenvectors and the corrected Lemma 4.8

Part of `LinearStability/Semigroup.lean`. Compatible splittings (`Splitting`), the projection
`piZ` onto the generalized eigenspace, and the corrected Lemma 4.8 (`chain_mem_range`).
-/

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

/-! ### Generalized eigenvectors and compatible splittings (corrected Lemma 4.8) -/

section GenEigen

/-- Assume `0 ≤ a`, `0 < c`, and `∀ t : ℝ, 0 ≤ t → a ≤ K * Real.exp (-c * t)`. Then `a` vanishes.
-/
theorem eq_zero_of_le_mul_exp {a K c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 ≤ t → a ≤ K * Real.exp (-c * t)) : a = 0 := by
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  set t := (|K| / a + 1) / c
  have ht : 0 ≤ t := by positivity
  have h1 := h t ht
  have h2 : c * t = |K| / a + 1 := by simp only [t]; field_simp
  have h3 : |K| / a + 1 + 1 ≤ Real.exp (c * t) := by rw [h2]; exact Real.add_one_le_exp _
  have h4 : a * Real.exp (c * t) ≤ K := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (c * t)).le
    rwa [mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero,
      mul_one] at this
  have h5 : a * (|K| / a + 1 + 1) ≤ a * Real.exp (c * t) := mul_le_mul_of_nonneg_left h3 ha
  have h6 : a * (|K| / a + 1 + 1) = |K| + 2 * a := by field_simp; ring
  linarith [le_abs_self K]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An eigenvector with `Re z > −λ_s` on which the semigroup decays at rate `λ_s` vanishes. -/
theorem eigen_eq_zero_of_decay [CompleteSpace E] (T : C0Semigroup ℂ E) {lamS C : ℝ} {z : ℂ}
    (hz : -lamS < z.re) (x : T.generator.domain) (hx : T.generator x = z • (x : E))
    (hdec : ∀ t : ℝ, 0 ≤ t → ‖T t x‖ ≤ C * Real.exp (-lamS * t) * ‖(x : E)‖) :
    (x : E) = 0 := by
  have h : ∀ t : ℝ, 0 ≤ t →
      ‖(x : E)‖ ≤ (C * ‖(x : E)‖) * Real.exp (-(lamS + z.re) * t) := by
    intro t ht
    have h1 := hdec t ht
    rw [T.apply_eq_exp_smul_of_eigen x hx ht, norm_smul, Complex.norm_exp] at h1
    have hre : ((t : ℂ) * z).re = t * z.re := by simp
    rw [hre] at h1
    calc ‖(x : E)‖ = Real.exp (-(t * z.re)) * (Real.exp (t * z.re) * ‖(x : E)‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(t * z.re)) * (C * Real.exp (-lamS * t) * ‖(x : E)‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C * ‖(x : E)‖ * Real.exp (-(lamS + z.re) * t) := by
          rw [show -(lamS + z.re) * t = -(t * z.re) + -lamS * t by ring, Real.exp_add]; ring
  exact norm_eq_zero.1 (eq_zero_of_le_mul_exp (norm_nonneg _) (by linarith) h)

/-- A bounded operator commuting with a semigroup commutes with its generator. -/
theorem generator_comm (T : C0Semigroup ℂ E) (Q : E →L[ℂ] E)
    (hQ : ∀ t : ℝ, 0 ≤ t → Commute (T t) Q) (x : T.generator.domain) :
    ∃ hx : Q x ∈ T.generator.domain, T.generator ⟨Q x, hx⟩ = Q (T.generator x) := by
  have h : T.HasGenAt (Q x) (Q (T.generator x)) := by
    have h0 := (Q.continuous.tendsto _).comp (T.hasGenAt_generator x)
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hc : Q (T h x) = T h (Q x) :=
      (congrArg (fun S : E →L[ℂ] E => S (x : E)) (hQ h (le_of_lt hh)).eq).symm
    simp only [Function.comp_apply, Q.map_smul_of_tower, map_sub, hc]
  exact ⟨T.mem_domain_of_hasGenAt h, T.generator_eq_of_hasGenAt _ h⟩

/-- The output of `C0Semigroup.exists_stable_splitting` at rate `λ_s`: a finite-rank projection
commuting with `T`, with range in `D(A)`, and decay at rate `λ_s` on its kernel. -/
structure Splitting (T : C0Semigroup ℂ E) (lamS : ℝ) where
  /-- The continuous projection defining the splitting. -/
  Q : E →L[ℂ] E
  /-- `Q * Q` equals `Q`. -/
  idem : Q * Q = Q
  /-- The range of the projection is finite dimensional over the complex numbers. -/
  fin : FiniteDimensional ℂ (LinearMap.range (Q : E →ₗ[ℂ] E))
  /-- For every `t : ℝ`, if `t` is nonnegative, then `T t` commutes with `Q`. -/
  comm : ∀ t : ℝ, 0 ≤ t → Commute (T t) Q
  /-- For every `x`, `Q x` belongs to `T.generator.domain`. -/
  dom : ∀ x, Q x ∈ T.generator.domain
  /-- There exists `C : ℝ` such that for every `t : ℝ`, if `t` is nonnegative, then for every `x :
  E`, if `Q x` vanishes, then the norm of `T t x` is bounded above by `C * Real.exp (-lamS * t) *
  ‖x‖`. -/
  decay : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : E, Q x = 0 →
    ‖T t x‖ ≤ C * Real.exp (-lamS * t) * ‖x‖

namespace Splitting

variable {T : C0Semigroup ℂ E} {lamS : ℝ} (S : Splitting T lamS)

/-- The (finite-dimensional) range of the projection. -/
abbrev V : Submodule ℂ E := LinearMap.range (S.Q : E →ₗ[ℂ] E)

/-- If `v ∈ S.V`, then `S.Q v` equals `v`. -/
theorem Q_apply_of_mem {v : E} (hv : v ∈ S.V) : S.Q v = v := by
  obtain ⟨y, rfl⟩ := hv
  change (S.Q * S.Q) y = S.Q y
  rw [S.idem]

/-- `S.Q x` belongs to `S.V`. -/
theorem Q_mem (x : E) : S.Q x ∈ S.V := ⟨x, rfl⟩

/-- `S.V` is bounded above by `T.generator.domain`. -/
theorem V_le : S.V ≤ T.generator.domain := fun v hv => by
  rw [← S.Q_apply_of_mem hv]; exact S.dom v

/-- `T.generator ⟨v, S.V_le v.2⟩` belongs to `S.V`. -/
theorem gen_mem (v : S.V) : T.generator ⟨v, S.V_le v.2⟩ ∈ S.V := by
  obtain ⟨_hx, h⟩ := generator_comm T S.Q S.comm ⟨v, S.V_le v.2⟩
  have e : (⟨S.Q v, S.dom v⟩ : T.generator.domain) = ⟨v, S.V_le v.2⟩ :=
    Subtype.ext (S.Q_apply_of_mem v.2)
  rw [← e, h]
  exact S.Q_mem _

/-- The generator restricted to the range of the projection. -/
def B : Module.End ℂ S.V :=
  (T.generator.toFun.comp (Submodule.inclusion S.V_le)).codRestrict S.V fun v => S.gen_mem v

/-- `(S.B v : E)` equals `T.generator ⟨v, S.V_le v.2⟩`. -/
theorem B_apply (v : S.V) : (S.B v : E) = T.generator ⟨v, S.V_le v.2⟩ := rfl

/-- The projection as a map into its range. -/
def QV : E →L[ℂ] S.V := S.Q.codRestrict S.V S.Q_mem

/-- `(S.QV x : E)` equals `S.Q x`. -/
theorem QV_apply (x : E) : (S.QV x : E) = S.Q x := rfl

/-- Vectors with `(A − z) r = 0`, `Q r = 0`, `Re z > −λ_s` vanish. -/
theorem eq_zero_of_ker [CompleteSpace E] {z : ℂ} (hz : -lamS < z.re) (r : T.generator.domain)
    (hr : T.generator r = z • (r : E)) (hQ : S.Q r = 0) : (r : E) = 0 := by
  obtain ⟨C, hC⟩ := S.decay
  exact eigen_eq_zero_of_decay T hz r hr fun t ht => hC t ht r hQ

/-- `A (x − Qx) = Ax − Q(Ax)`. -/
theorem gen_sub_Q (x : T.generator.domain) :
    ∃ h : (x : E) - S.Q x ∈ T.generator.domain,
      T.generator ⟨(x : E) - S.Q x, h⟩ = T.generator x - S.Q (T.generator x) := by
  obtain ⟨hx, e⟩ := generator_comm T S.Q S.comm x
  refine ⟨T.generator.domain.sub_mem x.2 hx, ?_⟩
  rw [← e, ← LinearPMap.map_sub]
  rfl

end Splitting

end GenEigen

section GenEigen2

/-- `B.maxGenEigenspace z` is complementary to `(⨆ (μ : ℂ) (_ : μ ≠ z), B.maxGenEigenspace μ)`. -/
theorem isCompl_maxGenEigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : Module.End ℂ V) (z : ℂ) :
    IsCompl (B.maxGenEigenspace z) (⨆ (μ : ℂ) (_ : μ ≠ z), B.maxGenEigenspace μ) := by
  constructor
  · exact (Module.End.independent_maxGenEigenspace B) z
  · rw [codisjoint_iff, eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top B]
    refine iSup_le fun μ => ?_
    by_cases h : μ = z
    · subst h; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le μ h le_rfl)

/-- A map commuting with `B` commutes with the projection onto a generalized eigenspace. -/
theorem projection_comm {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B L : Module.End ℂ V) (hBL : Commute B L) (z : ℂ) (v : V) :
    (B.maxGenEigenspace z).projection _ (isCompl_maxGenEigenspace B z) (L v) =
      L ((B.maxGenEigenspace z).projection _ (isCompl_maxGenEigenspace B z) v) := by
  set h := isCompl_maxGenEigenspace B z
  have hmaps : ∀ μ, ∀ x ∈ B.maxGenEigenspace μ, L x ∈ B.maxGenEigenspace μ := fun μ x hx =>
    Module.End.mapsTo_genEigenspace_of_comm hBL μ ⊤ hx
  have hC : ∀ x ∈ ⨆ (μ : ℂ) (_ : μ ≠ z), B.maxGenEigenspace μ,
      L x ∈ ⨆ (μ : ℂ) (_ : μ ≠ z), B.maxGenEigenspace μ := by
    intro x hx
    have hle : (⨆ (μ : ℂ) (_ : μ ≠ z), B.maxGenEigenspace μ) ≤
        (⨆ (μ : ℂ) (_ : μ ≠ z), B.maxGenEigenspace μ).comap L :=
      iSup₂_le fun μ hμ y hy =>
        Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ (hmaps μ y hy))
    exact hle hx
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (h.codisjoint.eq_top ▸ Submodule.mem_top :
    v ∈ B.maxGenEigenspace z ⊔ ⨆ (μ : ℂ) (_ : μ ≠ z), B.maxGenEigenspace μ)
  have e1 : ∀ x ∈ B.maxGenEigenspace z, ∀ y ∈ ⨆ (μ : ℂ) (_ : μ ≠ z), B.maxGenEigenspace μ,
      (B.maxGenEigenspace z).projection _ h (x + y) = x := by
    intro x hx y hy
    rw [map_add, Submodule.projection_apply, Submodule.projection_apply,
      Submodule.projectionOnto_apply_of_mem_left h hx,
      (Submodule.projectionOnto_apply_eq_zero_iff h).2 hy]
    simp
  rw [map_add, e1 _ (hmaps z a ha) _ (hC c hc), e1 a ha c hc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {T : C0Semigroup ℂ E} {lamS : ℝ}

namespace Splitting

variable (S : Splitting T lamS)

omit [CompleteSpace E] in
/-- `(((S.B - z • 1) v : S.V) : E)` equals `T.generator ⟨v, S.V_le v.2⟩ - z • (v : E)`. -/
theorem B_sub_apply (z : ℂ) (v : S.V) :
    (((S.B - z • 1) v : S.V) : E) = T.generator ⟨v, S.V_le v.2⟩ - z • (v : E) := rfl

/-- Elements of a Jordan chain at `z` (`Re z > −λ_s`) lie in the range of the projection and in
the generalized eigenspace of the restricted generator. -/
theorem chain_mem {z : ℂ} (hz : -lamS < z.re) (f : ℕ → T.generator.domain) (j : ℕ)
    (h0 : z • (f 0 : E) - T.generator (f 0) = 0)
    (hs : ∀ i, i < j → z • (f (i + 1) : E) - T.generator (f (i + 1)) = f i) :
    ∀ i, i ≤ j → ∃ h : (f i : E) ∈ S.V,
      ((S.B - z • 1) ^ (i + 1)) (⟨f i, h⟩ : S.V) = 0 := by
  have hQQ : ∀ x, S.Q (S.Q x) = S.Q x := fun x => S.Q_apply_of_mem (S.Q_mem x)
  have key : ∀ i, (T.generator (f i) - z • (f i : E)) -
      S.Q (T.generator (f i) - z • (f i : E)) = 0 → (f i : E) ∈ S.V := by
    intro i hi
    obtain ⟨hr, e⟩ := S.gen_sub_Q (f i)
    have hA : T.generator ⟨(f i : E) - S.Q (f i), hr⟩ = z • ((f i : E) - S.Q (f i)) := by
      rw [e]
      rw [map_sub, map_smul] at hi
      linear_combination (norm := module) hi
    have hr0 := S.eq_zero_of_ker hz ⟨_, hr⟩ hA (by simp [map_sub, hQQ])
    rw [sub_eq_zero.1 hr0]
    exact S.Q_mem _
  have hmem : ∀ i, i ≤ j → (f i : E) ∈ S.V := by
    intro i
    induction i with
    | zero =>
      intro _
      apply key 0
      have : T.generator (f 0) - z • (f 0 : E) = 0 := by rw [← neg_sub, h0, neg_zero]
      rw [this, map_zero, sub_zero]
    | succ i ih =>
      intro hi
      apply key
      have hfi := ih (by omega)
      have e := hs i (by omega)
      have : T.generator (f (i + 1)) - z • (f (i + 1) : E) = -(f i : E) := by
        rw [← e]; abel
      rw [this, map_neg, S.Q_apply_of_mem hfi]; abel
  have hstep0 : (S.B - z • 1) (⟨f 0, hmem 0 (Nat.zero_le _)⟩ : S.V) = 0 := by
    ext1
    rw [B_sub_apply]
    change T.generator (f 0) - z • (f 0 : E) = 0
    rw [← neg_sub, h0, neg_zero]
  have hstep : ∀ i (hi : i < j), (S.B - z • 1) (⟨f (i + 1), hmem (i + 1) hi⟩ : S.V) =
      -⟨f i, hmem i hi.le⟩ := by
    intro i hi
    ext1
    rw [B_sub_apply]
    change T.generator (f (i + 1)) - z • (f (i + 1) : E) = -(f i : E)
    rw [← hs i hi]; abel
  intro i
  induction i with
  | zero => intro hi; exact ⟨hmem 0 hi, by rw [zero_add, pow_one]; exact hstep0⟩
  | succ i ih =>
    intro hi
    refine ⟨hmem (i + 1) hi, ?_⟩
    obtain ⟨_, h2⟩ := ih (by omega)
    rw [pow_succ, Module.End.mul_apply, hstep i (by omega), map_neg, h2, neg_zero]

end Splitting

end GenEigen2

section GenEigen3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {T : C0Semigroup ℂ E} {lamS : ℝ}

namespace Splitting

variable (S : Splitting T lamS)

/-- If `0 ≤ t` and `v ∈ S.V`, then `T t v` belongs to `S.V`. -/
theorem T_mem (t : ℝ) (ht : 0 ≤ t) (v : E) (hv : v ∈ S.V) : T t v ∈ S.V := by
  have h := congrArg (fun A : E →L[ℂ] E => A v) (S.comm t ht).eq
  change T t (S.Q v) = S.Q (T t v) at h
  rw [S.Q_apply_of_mem hv] at h
  rw [h]; exact S.Q_mem _

/-- `T(t)` restricted to the range of the projection. -/
def tau (t : ℝ) (ht : 0 ≤ t) : Module.End ℂ S.V :=
  (T t : E →ₗ[ℂ] E).restrict fun v hv => S.T_mem t ht v hv

/-- If `0 ≤ t`, then `S.B` commutes with `S.tau t ht`. -/
theorem commute_B_tau (t : ℝ) (ht : 0 ≤ t) : Commute S.B (S.tau t ht) := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  change T.generator ⟨T t v, S.V_le (S.T_mem t ht v v.2)⟩ = T t (T.generator ⟨v, S.V_le v.2⟩)
  rw [← T.generator_apply_apply ⟨v, S.V_le v.2⟩ ht]

/-- The projection onto the generalized eigenspace at `z` of the restricted generator, composed with
the splitting projection: a finite-rank projection on `E`. -/
def piZ (z : ℂ) : E →L[ℂ] E :=
  haveI := S.fin
  S.V.subtypeL.comp ((LinearMap.toContinuousLinearMap ((S.B.maxGenEigenspace z).projection _
    (isCompl_maxGenEigenspace S.B z))).comp S.QV)

/-- The spectral projection at `z` first projects onto the finite-dimensional range and then onto
the maximal generalized eigenspace of the restricted operator. -/
theorem piZ_apply (z : ℂ) (x : E) :
    haveI := S.fin
    S.piZ z x = ((S.B.maxGenEigenspace z).projection _ (isCompl_maxGenEigenspace S.B z)
      (S.QV x) : E) := rfl

/-- `S.piZ z x` belongs to `S.V`. -/
theorem piZ_mem (z : ℂ) (x : E) : S.piZ z x ∈ S.V := by
  haveI := S.fin
  rw [piZ_apply]; exact Subtype.prop _

/-- If `x ∈ S.V` and `(⟨x, hx⟩ : S.V) ∈ S.B.maxGenEigenspace z`, then `S.piZ z x` equals `x`. -/
theorem piZ_of_mem (z : ℂ) {x : E} (hx : x ∈ S.V)
    (hz : (⟨x, hx⟩ : S.V) ∈ S.B.maxGenEigenspace z) : S.piZ z x = x := by
  haveI := S.fin
  rw [piZ_apply]
  have : S.QV x = ⟨x, hx⟩ := Subtype.ext (S.Q_apply_of_mem hx)
  rw [this, Submodule.projection_apply,
    Submodule.projectionOnto_apply_of_mem_left (isCompl_maxGenEigenspace S.B z) hz]

/-- If `S.QV x ∈ ⨆ (μ : ℂ) (_ : μ ≠ z), S.B.maxGenEigenspace μ`, then `S.piZ z x` vanishes. -/
theorem piZ_eq_zero (z : ℂ) {x : E}
    (hx : S.QV x ∈ ⨆ (μ : ℂ) (_ : μ ≠ z), S.B.maxGenEigenspace μ) : S.piZ z x = 0 := by
  haveI := S.fin
  rw [piZ_apply, Submodule.projection_apply,
    (Submodule.projectionOnto_apply_eq_zero_iff (isCompl_maxGenEigenspace S.B z)).2 hx]
  rfl

/-- The range of the spectral projection at `z` lies in the maximal generalized eigenspace at `z`
of the restricted operator. -/
theorem piZ_gen (z : ℂ) (x : E) :
    haveI := S.fin
    ((⟨S.piZ z x, S.piZ_mem z x⟩ : S.V) ∈ S.B.maxGenEigenspace z) := by
  haveI := S.fin
  have : (⟨S.piZ z x, S.piZ_mem z x⟩ : S.V) =
      (S.B.maxGenEigenspace z).projection _ (isCompl_maxGenEigenspace S.B z) (S.QV x) :=
    Subtype.ext rfl
  rw [this, Submodule.projection_apply]
  exact Subtype.prop _

/-- `S.piZ z * S.piZ z` equals `S.piZ z`. -/
theorem piZ_idem (z : ℂ) : S.piZ z * S.piZ z = S.piZ z := by
  ext x
  exact S.piZ_of_mem z (S.piZ_mem z x) (S.piZ_gen z x)

/-- If `0 ≤ t`, then `T t` commutes with `S.piZ z`. -/
theorem piZ_comm (z : ℂ) (t : ℝ) (ht : 0 ≤ t) : Commute (T t) (S.piZ z) := by
  haveI := S.fin
  refine ContinuousLinearMap.ext fun x => ?_
  change T t (S.piZ z x) = S.piZ z (T t x)
  have h1 : S.QV (T t x) = S.tau t ht (S.QV x) := by
    refine Subtype.ext ?_
    change S.Q (T t x) = T t (S.Q x)
    exact (congrArg (fun A : E →L[ℂ] E => A x) (S.comm t ht).eq).symm
  rw [piZ_apply, piZ_apply, h1, projection_comm S.B (S.tau t ht) (S.commute_B_tau t ht)]
  rfl

/-- The range of `(S.piZ z : E →ₗ[ℂ] E)` is finite dimensional over `ℂ`. -/
theorem finiteDimensional_piZ (z : ℂ) :
    FiniteDimensional ℂ (LinearMap.range (S.piZ z : E →ₗ[ℂ] E)) := by
  haveI := S.fin
  refine Submodule.finiteDimensional_of_le (S₂ := S.V) ?_
  rintro _ ⟨x, rfl⟩
  exact S.piZ_mem z x

/-- Eigenvectors in the range of `piZ z` have eigenvalue `z`. -/
theorem eigen_of_piZ (z μ : ℂ) (x : T.generator.domain) (hx0 : (x : E) ≠ 0)
    (hpx : S.piZ z x = x) (hμ : T.generator x = μ • (x : E)) : μ = z := by
  haveI := S.fin
  by_contra hne
  have hV : (x : E) ∈ S.V := hpx ▸ S.piZ_mem z x
  set v : S.V := ⟨x, hV⟩
  have h1 : v ∈ S.B.maxGenEigenspace z := by
    have := S.piZ_gen z x
    have e : (⟨S.piZ z x, S.piZ_mem z x⟩ : S.V) = v := Subtype.ext hpx
    rwa [e] at this
  have h2 : v ∈ S.B.maxGenEigenspace μ := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, Subtype.ext ?_⟩
    rw [pow_one, B_sub_apply]
    change T.generator ⟨x, _⟩ - μ • (x : E) = 0
    rw [show (⟨(x : E), S.V_le hV⟩ : T.generator.domain) = x from rfl, hμ, sub_self]
  have hd := (Module.End.independent_maxGenEigenspace S.B).pairwiseDisjoint (Ne.symm hne)
  have : v = 0 := (Submodule.disjoint_def.1 hd) v h1 h2
  exact hx0 (congrArg Subtype.val this)

end Splitting

/-- On a Hilbert space, `piZ z` (`Re z > −λ_s`) kills vectors whose orbit decays at rate `λ_s`. -/
theorem Splitting.piZ_eq_zero_of_decay {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : C0Semigroup ℂ H} {lamS : ℝ}
    (S : Splitting T lamS) {z : ℂ} (hz : -lamS < z.re) {x : H} {K : ℝ}
    (hx : ∀ t : ℝ, 0 ≤ t → ‖T t x‖ ≤ K * Real.exp (-lamS * t)) : S.piZ z x = 0 := by
  set lamU := (lamS - z.re) / 2
  obtain ⟨C0, hC0⟩ := unstable_backward T (S.piZ z) (S.piZ_idem z) (S.finiteDimensional_piZ z)
    (fun t ht => S.piZ_comm z t ht) (fun x => S.V_le (S.piZ_mem z x)) (lamU := lamU)
    (fun μ y hy0 hpy hμ => by
      rw [S.eigen_of_piZ z μ y hy0 hpy hμ]; simp only [lamU]; linarith)
  have hpp : S.piZ z (S.piZ z x) = S.piZ z x :=
    congrArg (fun A : H →L[ℂ] H => A x) (S.piZ_idem z)
  refine norm_eq_zero.1 (eq_zero_of_le_mul_exp (norm_nonneg _) (c := lamS - lamU)
    (K := |C0| * ‖S.piZ z‖ * |K|) (by simp only [lamU]; linarith) fun t ht => ?_)
  have h1 := hC0 t ht _ hpp
  have h2 : T t (S.piZ z x) = S.piZ z (T t x) := by
    have := congrArg (fun A : H →L[ℂ] H => A x) (S.piZ_comm z t ht).eq
    exact this
  rw [h2] at h1
  have h3 : ‖S.piZ z (T t x)‖ ≤ ‖S.piZ z‖ * (|K| * Real.exp (-lamS * t)) :=
    ((S.piZ z).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hx t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le))
      (norm_nonneg _))
  calc ‖S.piZ z x‖ ≤ C0 * Real.exp (lamU * t) * ‖S.piZ z (T t x)‖ := h1
    _ ≤ |C0| * Real.exp (lamU * t) * (‖S.piZ z‖ * (|K| * Real.exp (-lamS * t))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le) h3
          (norm_nonneg _) (by positivity)
    _ = |C0| * ‖S.piZ z‖ * |K| * Real.exp (-(lamS - lamU) * t) := by
        rw [show -(lamS - lamU) * t = lamU * t + -lamS * t by ring, Real.exp_add]; ring

end GenEigen3

/-- **Lemma 4.8, corrected form** (abstract). Let `ι : F → H` be a continuous map with dense range
intertwining two `C₀`-semigroups (`ι T_F = T_H ι`, `ι A_F ⊆ A_H ι`), each with a splitting at
the same rate `λ_s` (`exists_stable_splitting`). Then every Jordan chain of `A_H` at `z`,
`Re z > −λ_s`, lies in `ι(F)`. -/
theorem chain_mem_range {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (TX : C0Semigroup ℂ H) (TY : C0Semigroup ℂ F) (ι : F →L[ℂ] H) (hι : DenseRange ι)
    (hgen : ∀ y : TY.generator.domain, ∃ h : ι y ∈ TX.generator.domain,
      TX.generator ⟨ι y, h⟩ = ι (TY.generator y))
    (hT : ∀ t : ℝ, 0 ≤ t → ∀ y, TX t (ι y) = ι (TY t y))
    {lamS : ℝ} (SX : Splitting TX lamS) (SY : Splitting TY lamS) {z : ℂ} (hz : -lamS < z.re)
    (f : ℕ → TX.generator.domain) (j : ℕ)
    (h0 : z • (f 0 : H) - TX.generator (f 0) = 0)
    (hs : ∀ i, i < j → z • (f (i + 1) : H) - TX.generator (f (i + 1)) = f i) :
    ∀ i, i ≤ j → (f i : H) ∈ LinearMap.range (ι : F →ₗ[ℂ] H) := by
  haveI := SX.fin
  haveI := SY.fin
  -- the intertwining `L : V_Y → V_X`, `L v = Q_X ι v`
  set L : SY.V →ₗ[ℂ] SX.V := SX.QV.toLinearMap ∘ₗ ι.toLinearMap ∘ₗ SY.V.subtype
  have hgenV : ∀ v : SY.V, ∃ h : ι v ∈ TX.generator.domain,
      TX.generator ⟨ι v, h⟩ = ι (SY.B v) := fun v => hgen ⟨v, SY.V_le v.2⟩
  have hLB : ∀ v, SX.B (L v) = L (SY.B v) := by
    intro v
    ext1
    rw [SX.B_apply]
    obtain ⟨hv, e⟩ := hgenV v
    obtain ⟨hq, e2⟩ := generator_comm TX SX.Q SX.comm ⟨ι v, hv⟩
    change TX.generator ⟨SX.Q (ι v), _⟩ = SX.Q (ι (SY.B v))
    rw [← e]
    exact e2
  have hLpow : ∀ (μ : ℂ) (k : ℕ) v,
      ((SX.B - μ • 1) ^ k) (L v) = L (((SY.B - μ • 1) ^ k) v) := by
    intro μ k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
      congr 1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hLB,
        map_sub, map_smul]
  have hLgen : ∀ μ v, v ∈ SY.B.maxGenEigenspace μ → L v ∈ SX.B.maxGenEigenspace μ := by
    intro μ v hv
    rw [Module.End.mem_maxGenEigenspace] at hv ⊢
    obtain ⟨k, hk⟩ := hv
    exact ⟨k, by rw [hLpow, hk, map_zero]⟩
  -- generalized eigenvectors of `B_Y` at `z` are mapped into `V_X`
  have hYX : ∀ (k : ℕ) (v : SY.V), ((SY.B - z • 1) ^ k) v = 0 → ι v ∈ SX.V := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [pow_zero, Module.End.one_apply] at hv
      subst hv
      simp
    | succ k ih =>
      intro v hv
      rw [pow_succ, Module.End.mul_apply] at hv
      have hw := ih _ hv
      obtain ⟨hdv, e⟩ := hgenV v
      obtain ⟨hr, e2⟩ := SX.gen_sub_Q ⟨ι v, hdv⟩
      have h1 : ι (SY.B v : F) = ι (((SY.B - z • 1) v : SY.V) : F) + z • ι v := by
        rw [Splitting.B_sub_apply, ← Splitting.B_apply, map_sub, map_smul]
        abel
      have hA : TX.generator ⟨ι v - SX.Q (ι v), hr⟩ = z • (ι v - SX.Q (ι v)) := by
        rw [e2]
        rw [e, h1, map_add, map_smul, SX.Q_apply_of_mem hw]
        module
      have hr0 := SX.eq_zero_of_ker hz ⟨_, hr⟩ hA
        (by rw [map_sub, SX.Q_apply_of_mem (SX.Q_mem _), sub_self])
      have hr0' : ι v - SX.Q (ι v) = 0 := hr0
      rw [sub_eq_zero.1 hr0']
      exact SX.Q_mem _
  -- Step A: the chain lies in the generalized eigenspace in `V_X`
  have hfix : ∀ i, i ≤ j → SX.piZ z (f i) = f i := fun i hi => by
    obtain ⟨hV, hk⟩ := SX.chain_mem hz f j h0 hs i hi
    exact SX.piZ_of_mem z hV ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨_, hk⟩)
  -- Step B: `piZ (ι y) ∈ ι(F)`
  have hB : ∀ y : F, SX.piZ z (ι y) ∈ LinearMap.range (ι : F →ₗ[ℂ] H) := by
    intro y
    obtain ⟨CY, hCY⟩ := SY.decay
    have hdec : SX.piZ z (ι (y - SY.Q y)) = 0 := by
      refine SX.piZ_eq_zero_of_decay hz (K := ‖ι‖ * CY * ‖y - SY.Q y‖) fun t ht => ?_
      rw [hT t ht]
      have := hCY t ht (y - SY.Q y)
        (by rw [map_sub, SY.Q_apply_of_mem (SY.Q_mem y), sub_self])
      calc ‖ι (TY t (y - SY.Q y))‖ ≤ ‖ι‖ * ‖TY t (y - SY.Q y)‖ := ι.le_opNorm _
        _ ≤ ‖ι‖ * (CY * Real.exp (-lamS * t) * ‖y - SY.Q y‖) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = ‖ι‖ * CY * ‖y - SY.Q y‖ * Real.exp (-lamS * t) := by ring
    have hc := (isCompl_maxGenEigenspace SY.B z).codisjoint.eq_top
    obtain ⟨a, ha, c, hcC, hac⟩ := Submodule.mem_sup.1
      (hc ▸ Submodule.mem_top : SY.QV y ∈ SY.B.maxGenEigenspace z ⊔
        ⨆ (μ : ℂ) (_ : μ ≠ z), SY.B.maxGenEigenspace μ)
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 ha
    have hιa : ι a ∈ SX.V := hYX k a hk
    have hLa : L a = ⟨ι a, hιa⟩ := Subtype.ext (SX.Q_apply_of_mem hιa)
    have h1 : SX.piZ z (ι a) = ι a :=
      SX.piZ_of_mem z hιa (by rw [← hLa]; exact hLgen z a ha)
    have h2 : SX.piZ z (ι c) = 0 := by
      refine SX.piZ_eq_zero z ?_
      have hle : (⨆ (μ : ℂ) (_ : μ ≠ z), SY.B.maxGenEigenspace μ) ≤
          (⨆ (μ : ℂ) (_ : μ ≠ z), SX.B.maxGenEigenspace μ).comap L :=
        iSup₂_le fun μ hμ v hv =>
          Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ (hLgen μ v hv))
      exact hle hcC
    have hy : y = (y - SY.Q y) + ((a : F) + (c : F)) := by
      have : ((a : F) + c) = SY.Q y := congrArg Subtype.val hac
      rw [this]; abel
    rw [hy, map_add, map_add, map_add, map_add, hdec, h1, h2, zero_add, add_zero]
    exact ⟨a, rfl⟩
  -- Step C: density
  intro i hi
  set W := Submodule.map (SX.piZ z : H →ₗ[ℂ] H) (LinearMap.range (ι : F →ₗ[ℂ] H))
  haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (S₂ := SX.V)
    (by rintro _ ⟨x, -, rfl⟩; exact SX.piZ_mem z x)
  have hWc : IsClosed (W : Set H) := Submodule.closed_of_finiteDimensional W
  have hmem : SX.piZ z (f i) ∈ W :=
    hι.induction_on (p := fun x => SX.piZ z x ∈ W) (f i : H)
      (hWc.preimage (SX.piZ z).continuous) fun y => ⟨ι y, ⟨y, rfl⟩, rfl⟩
  obtain ⟨x, ⟨y, rfl⟩, e⟩ := hmem
  rw [← hfix i hi, ← e]
  exact hB y

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
