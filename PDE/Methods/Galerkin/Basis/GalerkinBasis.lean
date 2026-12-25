import PDE.Methods.Galerkin.Basis.SpectralEigenbasis

/-!
# The Galerkin basis (Evans §6.5)

`GalerkinBasis`: an `ℕ`-indexed family of `H¹₀(U)` functions that is `L²`-orthonormal,
`H¹`-orthogonal, dense in both `L²(U)` and `H¹₀(U)`, and whose `L²`-projections are
non-expansive in the `H¹` norm.  `exists_galerkinBasis` produces one for bounded nonempty
open `U` from the eigenbasis of the solution operator (`spectral_eigenbasis.lean`):
`wₖ := μₖ⁻¹ • R φₖ`, so `ι(wₖ) = φₖ`; the projection bound is Bessel's inequality for the
`H¹`-orthonormal rescaling `√μₖ • wₖ`.
-/

open MeasureTheory ENNReal Filter Topology NNReal


variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

-- A basis suitable for Evans's Galerkin approximations L^2 orthonormal and H^1 orthogonal
structure GalerkinBasis (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) where

  w : ℕ → H1U0 d U hU
  orthonormal_L2 :
    Orthonormal ℝ (fun k : ℕ => WkpU.toLp (w k).val)
  orthogonal_H1 :
    ∀ {k j : ℕ}, k ≠ j → inner ℝ (w k) (w j) = (0 : ℝ)
  dense_L2 :
    (Submodule.span ℝ
      (Set.range (fun k : ℕ => WkpU.toLp (w k).val))).topologicalClosure = ⊤
  dense_H1 :
    (Submodule.span ℝ (Set.range w)).topologicalClosure = ⊤
  -- The L²-orthogonal projection onto span{w₀,…,w_{m-1}} is non-expansive in the H¹ norm.
  -- (Holds for the eigenfunction basis Evans uses; not derivable from the two orthogonalities
  -- alone, so it is recorded as a defining property of the Galerkin basis.)
  projL2_H1_le :
    ∀ (m : ℕ) (v : H1U0 d U hU),
      ‖∑ k : Fin m,
          (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (w (k : ℕ)).val) : ℝ) • w (k : ℕ)‖ ≤ ‖v‖


/-! ## The eigenfunction Galerkin family (§12.1 breakdown)

`eigenGalerkin φ μs k := μₖ⁻¹ • R φₖ` and the two identities that carry the whole
argument: **(i)** `ι (eigenGalerkin k) = φ k` and **(ii)**
`⟪eigenGalerkin k, v⟫_{H¹} = μₖ⁻¹ ⟪φ k, ι v⟫_{L²}`.  Every `GalerkinBasis` field is then a
short named lemma, and `exists_galerkinBasis` is assembly. -/

section EigenGalerkin

variable (φ : ℕ → Lp ℝ 2 (μU d U)) (μs : ℕ → ℝ)

/-- The candidate Galerkin vector: `wₖ := μₖ⁻¹ • R φₖ`. -/
noncomputable def eigenGalerkin (k : ℕ) : H1U0 d U hU :=
  (μs k)⁻¹ • solOp (hU := hU) (φ k)

lemma eigenGalerkin_def (k : ℕ) :
    eigenGalerkin (hU := hU) φ μs k = (μs k)⁻¹ • solOp (hU := hU) (φ k) := rfl

/-- **Identity (i)**: the `L²` shadow of `eigenGalerkin k` is the eigenfunction itself,
`ι (μₖ⁻¹ • R φₖ) = μₖ⁻¹ • S φₖ = φₖ`. -/
lemma eigenGalerkin_toL2 (hμpos : ∀ k, 0 < μs k)
    (hφeig : ∀ k, solOpL2 (hU := hU) (φ k) = μs k • φ k) (k : ℕ) :
    H1U0.toL2CLM (eigenGalerkin (hU := hU) φ μs k) = φ k := by
  rw [eigenGalerkin_def, map_smul]
  have h1 : H1U0.toL2CLM (solOp (hU := hU) (φ k)) = solOpL2 (hU := hU) (φ k) := rfl
  rw [h1, hφeig k, smul_smul, inv_mul_cancel₀ (hμpos k).ne', one_smul]

/-- Identity (i) in `toLp` form. -/
lemma eigenGalerkin_toLp (hμpos : ∀ k, 0 < μs k)
    (hφeig : ∀ k, solOpL2 (hU := hU) (φ k) = μs k • φ k) (k : ℕ) :
    WkpU.toLp (eigenGalerkin (hU := hU) φ μs k).val = φ k :=
  eigenGalerkin_toL2 φ μs hμpos hφeig k

/-- **Identity (ii)**: the `H¹` pairing against `eigenGalerkin k` is the rescaled `L²`
pairing against the eigenfunction - hypothesis-free, straight from `solOp_inner`. -/
lemma inner_eigenGalerkin (k : ℕ) (v : H1U0 d U hU) :
    (inner ℝ (eigenGalerkin (hU := hU) φ μs k) v : ℝ)
      = (μs k)⁻¹ * inner ℝ (φ k) (H1U0.toL2CLM v) := by
  rw [eigenGalerkin_def, real_inner_smul_left, solOp_inner]

/-- **Field 1**: `L²`-orthonormality - by (i) the `L²` shadows *are* the `φₖ`. -/
lemma eigenGalerkin_orthonormal_L2 (hμpos : ∀ k, 0 < μs k)
    (hφeig : ∀ k, solOpL2 (hU := hU) (φ k) = μs k • φ k) (hφ_on : Orthonormal ℝ φ) :
    Orthonormal ℝ (fun k : ℕ => WkpU.toLp (eigenGalerkin (hU := hU) φ μs k).val) := by
  rw [funext (eigenGalerkin_toLp φ μs hμpos hφeig)]
  exact hφ_on

/-- **Field 2**: `H¹`-orthogonality - (ii) then (i) turn `⟪wₖ, wⱼ⟫_{H¹}` into
`μₖ⁻¹⟪φₖ, φⱼ⟫_{L²} = 0`.  Simultaneous orthogonality is exactly the eigenvector property. -/
lemma eigenGalerkin_orthogonal_H1 (hμpos : ∀ k, 0 < μs k)
    (hφeig : ∀ k, solOpL2 (hU := hU) (φ k) = μs k • φ k) (hφ_on : Orthonormal ℝ φ)
    {k j : ℕ} (hkj : k ≠ j) :
    (inner ℝ (eigenGalerkin (hU := hU) φ μs k) (eigenGalerkin (hU := hU) φ μs j) : ℝ) = 0 := by
  rw [inner_eigenGalerkin, eigenGalerkin_toL2 φ μs hμpos hφeig j,
    hφ_on.inner_eq_zero hkj, mul_zero]

/-- The `H¹` self-pairing: `⟪wₖ, wₖ⟫_{H¹} = μₖ⁻¹` - so `‖wₖ‖_{H¹} = μₖ^{-1/2}`. -/
lemma eigenGalerkin_inner_self (hμpos : ∀ k, 0 < μs k)
    (hφeig : ∀ k, solOpL2 (hU := hU) (φ k) = μs k • φ k) (hφ_on : Orthonormal ℝ φ) (k : ℕ) :
    (inner ℝ (eigenGalerkin (hU := hU) φ μs k) (eigenGalerkin (hU := hU) φ μs k) : ℝ)
      = (μs k)⁻¹ := by
  rw [inner_eigenGalerkin, eigenGalerkin_toL2 φ μs hμpos hφeig]
  have h1 : (inner ℝ (φ k) (φ k) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, hφ_on.norm_eq_one k, one_pow]
  rw [h1, mul_one]

/-- **Field 3**: `L²`-density - by (i) the shadows span what the eigenbasis spans. -/
lemma eigenGalerkin_dense_L2 (hμpos : ∀ k, 0 < μs k)
    (hφeig : ∀ k, solOpL2 (hU := hU) (φ k) = μs k • φ k)
    (hφdense : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤) :
    (Submodule.span ℝ (Set.range
      (fun k : ℕ => WkpU.toLp (eigenGalerkin (hU := hU) φ μs k).val))).topologicalClosure
      = ⊤ := by
  rw [funext (eigenGalerkin_toLp φ μs hμpos hφeig)]
  exact hφdense

/-- **Field 4**: `H¹`-density.  A `v ⊥ span(w)` has, by (ii), its `L²` shadow orthogonal to
every `φₖ`, hence (density of the eigenbasis) `ι v = 0`, hence `v = 0` through the subtype
tower.  Note only (ii) is needed - no eigenvalue equation. -/
lemma eigenGalerkin_dense_H1 (hμpos : ∀ k, 0 < μs k)
    (hφdense : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤) :
    (Submodule.span ℝ (Set.range (eigenGalerkin (hU := hU) φ μs))).topologicalClosure
      = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  have hk : ∀ k, (inner ℝ (eigenGalerkin (hU := hU) φ μs k) v : ℝ) = 0 := fun k =>
    (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨k, rfl⟩)
  have hk2 : ∀ k, (inner ℝ (φ k) (H1U0.toL2CLM v) : ℝ) = 0 := by
    intro k
    have h1 := hk k
    rw [inner_eigenGalerkin] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (hμpos k).ne')
  have hιv0 : H1U0.toL2CLM v = 0 := by
    have hmem : H1U0.toL2CLM v ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        exact hk2 k
      | zero => exact inner_zero_left _
      | add y z hy hz ihy ihz => rw [inner_add_left, ihy, ihz, add_zero]
      | smul a y hy ihy => rw [real_inner_smul_left, ihy, mul_zero]
    rw [Submodule.topologicalClosure_eq_top_iff.mp hφdense] at hmem
    exact hmem
  have hcls : (v.val.val.val : (Fin d → ℝ) →ₘ[μU d U] ℝ) = 0 := by
    have h1 : ((WkpU.toLp v.val : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) →ₘ[μU d U] ℝ)
        = v.val.val.val := WkpU.toLp_val v.val
    rw [← h1]
    have h2 : WkpU.toLp v.val = 0 := hιv0
    rw [h2]
    rfl
  exact Subtype.ext (Subtype.ext (Subtype.ext hcls))

/-- **The `H¹`-orthonormal rescaling** `√μₖ • wₖ` (§12.2): the family that makes field 5 a
Bessel argument, promoted from a `set` inside the old proof to a definition. -/
noncomputable def eigenGalerkinH1 (k : ℕ) : H1U0 d U hU :=
  Real.sqrt (μs k) • eigenGalerkin (hU := hU) φ μs k

/-- The rescaled family is `H¹`-orthonormal: `‖√μₖ • wₖ‖ = √μₖ · μₖ^{-1/2} = 1`, and
orthogonality is field 2. -/
lemma eigenGalerkinH1_orthonormal (hμpos : ∀ k, 0 < μs k)
    (hφeig : ∀ k, solOpL2 (hU := hU) (φ k) = μs k • φ k) (hφ_on : Orthonormal ℝ φ) :
    Orthonormal ℝ (eigenGalerkinH1 (hU := hU) φ μs) := by
  have hsq : ∀ k, Real.sqrt (μs k) ≠ 0 := fun k => (Real.sqrt_pos.mpr (hμpos k)).ne'
  constructor
  · intro k
    show ‖Real.sqrt (μs k) • eigenGalerkin (hU := hU) φ μs k‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : ‖eigenGalerkin (hU := hU) φ μs k‖ = Real.sqrt ((μs k)⁻¹) := by
      rw [norm_eq_sqrt_real_inner, eigenGalerkin_inner_self φ μs hμpos hφeig hφ_on]
    rw [h1, Real.sqrt_inv, mul_inv_cancel₀ (hsq k)]
  · intro k j hkj
    show (inner ℝ (Real.sqrt (μs k) • eigenGalerkin (hU := hU) φ μs k)
        (Real.sqrt (μs j) • eigenGalerkin (hU := hU) φ μs j) : ℝ) = 0
    rw [real_inner_smul_left, real_inner_smul_right,
      eigenGalerkin_orthogonal_H1 φ μs hμpos hφeig hφ_on hkj, mul_zero, mul_zero]

/-- **Field 5**: the `L²`-orthogonal projection onto `span{w₀,…,w_{m−1}}` is non-expansive
in the `H¹` norm.  Mechanism: rewrite the projection over the `H¹`-orthonormal family
`eigenGalerkinH1` and apply **Bessel's inequality** in `H¹`. -/
lemma eigenGalerkin_projL2_H1_le (hμpos : ∀ k, 0 < μs k)
    (hφeig : ∀ k, solOpL2 (hU := hU) (φ k) = μs k • φ k) (hφ_on : Orthonormal ℝ φ)
    (m : ℕ) (v : H1U0 d U hU) :
    ‖∑ k : Fin m,
        (inner ℝ (WkpU.toLp v.val)
          (WkpU.toLp (eigenGalerkin (hU := hU) φ μs (k : ℕ)).val) : ℝ)
          • eigenGalerkin (hU := hU) φ μs (k : ℕ)‖ ≤ ‖v‖ := by
  set w : ℕ → H1U0 d U hU := eigenGalerkin (hU := hU) φ μs with hw
  set uH : ℕ → H1U0 d U hU := eigenGalerkinH1 (hU := hU) φ μs with hu
  have htoLp : ∀ k, WkpU.toLp (w k).val = φ k := eigenGalerkin_toLp φ μs hμpos hφeig
  have hwinner : ∀ (k : ℕ) (x : H1U0 d U hU),
      (inner ℝ (w k) x : ℝ) = (μs k)⁻¹ * inner ℝ (φ k) (H1U0.toL2CLM x) :=
    inner_eigenGalerkin φ μs
  set c : ℕ → ℝ := fun k => inner ℝ (φ k) (H1U0.toL2CLM v) with hc
  have hsum_eq : (∑ k : Fin m,
      (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (w (k:ℕ)).val) : ℝ) • w (k:ℕ))
      = ∑ k : Fin m, c (k:ℕ) • w (k:ℕ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [htoLp]
    exact real_inner_comm _ _
  rw [hsum_eq]
  have hsq : ∀ k, Real.sqrt (μs k) ≠ 0 := fun k => (Real.sqrt_pos.mpr (hμpos k)).ne'
  have hu_on : Orthonormal ℝ uH := eigenGalerkinH1_orthonormal φ μs hμpos hφeig hφ_on
  have hwk_expand : ∀ k, c k • w k
      = (Real.sqrt (μs k) * ((μs k)⁻¹ * c k)) • uH k := by
    intro k
    have hscal : Real.sqrt (μs k) * ((μs k)⁻¹ * c k) * Real.sqrt (μs k) = c k := by
      have h1 : Real.sqrt (μs k) * Real.sqrt (μs k) = μs k :=
        Real.mul_self_sqrt (hμpos k).le
      calc Real.sqrt (μs k) * ((μs k)⁻¹ * c k) * Real.sqrt (μs k)
          = Real.sqrt (μs k) * Real.sqrt (μs k) * (μs k)⁻¹ * c k := by ring
        _ = μs k * (μs k)⁻¹ * c k := by rw [h1]
        _ = c k := by rw [mul_inv_cancel₀ (hμpos k).ne', one_mul]
    calc c k • w k
        = (Real.sqrt (μs k) * ((μs k)⁻¹ * c k) * Real.sqrt (μs k)) • w k := by
          rw [hscal]
      _ = (Real.sqrt (μs k) * ((μs k)⁻¹ * c k)) • (Real.sqrt (μs k) • w k) :=
          (smul_smul _ _ _).symm
      _ = (Real.sqrt (μs k) * ((μs k)⁻¹ * c k)) • uH k := rfl
  have hsum2 : (∑ k : Fin m, c (k:ℕ) • w (k:ℕ))
      = ∑ k : Fin m, (Real.sqrt (μs (k:ℕ)) * ((μs (k:ℕ))⁻¹ * c (k:ℕ))) • uH (k:ℕ) :=
    Finset.sum_congr rfl fun k _ => hwk_expand (k:ℕ)
  rw [hsum2]
  have hcoef : ∀ k : ℕ, (inner ℝ (uH k) v : ℝ)
      = Real.sqrt (μs k) * ((μs k)⁻¹ * c k) := by
    intro k
    show (inner ℝ (Real.sqrt (μs k) • w k) v : ℝ) = _
    rw [real_inner_smul_left, hwinner]
  have huF : Orthonormal ℝ (fun k : Fin m => uH (k:ℕ)) :=
    hu_on.comp _ Fin.val_injective
  set Sm := ∑ k : Fin m, (Real.sqrt (μs (k:ℕ)) * ((μs (k:ℕ))⁻¹ * c (k:ℕ))) • uH (k:ℕ)
    with hSm
  have hnormsq : ‖Sm‖^2
      = ∑ k : Fin m, (Real.sqrt (μs (k:ℕ)) * ((μs (k:ℕ))⁻¹ * c (k:ℕ)))^2 := by
    rw [← real_inner_self_eq_norm_sq, hSm]
    have h1 := huF.inner_sum
      (fun k : Fin m => Real.sqrt (μs (k:ℕ)) * ((μs (k:ℕ))⁻¹ * c (k:ℕ)))
      (fun k : Fin m => Real.sqrt (μs (k:ℕ)) * ((μs (k:ℕ))⁻¹ * c (k:ℕ)))
      Finset.univ
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.conj_to_real, sq]
  have hbessel := huF.sum_inner_products_le (𝕜 := ℝ) (x := v) (s := Finset.univ)
  have hbes2 : (∑ k : Fin m, (Real.sqrt (μs (k:ℕ)) * ((μs (k:ℕ))⁻¹ * c (k:ℕ)))^2)
      ≤ ‖v‖^2 := by
    refine le_trans (le_of_eq ?_) hbessel
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hcoef (k:ℕ), Real.norm_eq_abs, sq_abs]
  have hfinal : ‖Sm‖^2 ≤ ‖v‖^2 := by
    rw [hnormsq]
    exact hbes2
  calc ‖Sm‖ = Real.sqrt (‖Sm‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖v‖^2) := Real.sqrt_le_sqrt hfinal
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg _)

end EigenGalerkin

/-- **Existence of a Galerkin basis** (Evans §6.5: eigenfunctions of the solution operator of
the elliptic problem) - now pure assembly of the `eigenGalerkin` lemmas above.  The
hypotheses are necessary, not technical:
* `hbdd`: a Galerkin basis is a *simultaneous* orthogonal basis for the `L²` and `H¹` inner
  products, which forces its members to be eigenvectors of the compact solution operator; for
  unbounded `U` the operator has purely continuous spectrum and **no** eigenvectors.
* `hne`: for `U = ∅` the space `L²(U)` is trivial and has no orthonormal sequence. -/
theorem exists_galerkinBasis
    (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hne : U.Nonempty) :
    Nonempty (GalerkinBasis d U hU) := by
  classical
  obtain ⟨φ, μs, hφ_on, hμpos, hφeig, hφdense⟩ := exists_eigenbasis (hU := hU) hbdd hne
  exact ⟨⟨eigenGalerkin (hU := hU) φ μs,
    eigenGalerkin_orthonormal_L2 φ μs hμpos hφeig hφ_on,
    fun hkj => eigenGalerkin_orthogonal_H1 φ μs hμpos hφeig hφ_on hkj,
    eigenGalerkin_dense_L2 φ μs hμpos hφeig hφdense,
    eigenGalerkin_dense_H1 φ μs hμpos hφdense,
    eigenGalerkin_projL2_H1_le φ μs hμpos hφeig hφ_on⟩⟩


/-- **Separability of `H¹₀(U)` from a Galerkin basis.**  The basis is a countable family
whose span is `H¹`-dense (`dense_H1`), so `H¹₀(U)` is the closure of a separable set.
Stated as a lemma rather than an instance: producing a basis requires `U` bounded and
nonempty (`exists_galerkinBasis`), so downstream users install it locally with
`haveI := G.separableSpace_H1U0`. -/
theorem GalerkinBasis.separableSpace_H1U0 {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) :
    TopologicalSpace.SeparableSpace (H1U0 d U hU) := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hcl : closure ((Submodule.span ℝ (Set.range G.w) : Submodule ℝ (H1U0 d U hU)) :
      Set (H1U0 d U hU)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, G.dense_H1, Submodule.top_coe]
  rw [← hcl]
  exact ((Set.countable_range G.w).isSeparable.span).closure

/-- Separability of `H⁻¹ = (H¹₀)'` transfers from `H¹₀` along the Riesz isometry, which is
in particular a continuous map with dense range.  (Duals of separable Banach spaces need
not be separable in general, but for Hilbert spaces Riesz gives it.) -/
theorem GalerkinBasis.separableSpace_H1U0_dual {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) :
    TopologicalSpace.SeparableSpace (H1U0_dual d U hU) :=
  haveI := G.separableSpace_H1U0
  (InnerProductSpace.toDual ℝ (H1U0 d U hU)).toContinuousLinearEquiv.surjective.denseRange.separableSpace
    (InnerProductSpace.toDual ℝ (H1U0 d U hU)).continuous

