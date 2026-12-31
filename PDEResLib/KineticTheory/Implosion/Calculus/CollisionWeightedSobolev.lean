import PDEResLib.KineticTheory.Implosion.Calculus.CollisionSmoothPhase
import PDEResLib.KineticTheory.Implosion.Calculus.VelocityScaling

/-!
# Sobolev bounds for phase-regular functions (input of `CollisionWeighted.lean`)

Part of the kinetic implosion framework (BCGJVY, arXiv 2602.05981). Two pointwise bounds by the
unit-cube estimate `PDEResLib.mul_enorm_le_sum_sqrt_setLIntegral_Icc_iteratedFDeriv`:

* `CollWt.velSob_sq` (**velocity Sobolev**): for smooth `h : ℝ³ → ℝ` and every `V`,
  `⟨V⟩^{2m} h(V)² ≲ Σ_{T ⊆ {1,2,3}} ∫ ⟨W⟩^{2m} (∂_T h)²(W) dW`, with
  `∂_T h = D^{|T|} h (e_T)` the mixed derivative in the coordinates of `T`;
* `CollWt.sup_of_regular` (**scaled phase-space Sobolev**): for `g ∈ IsPhaseRegular w`,
  `sup_{X,V} ⟨X⟩^{w+3} ⟨V⟩^{2m} g(X, V)² < ∞`. The gain `⟨X⟩³` comes from cubes of side
  `⟨X⟩/4` in `X`: each `X`-derivative costs `⟨X⟩`, which the weight `⟨X⟩^{w+2|α|}` of
  `IsPhaseRegular` pays for.

Consequently `IsPhaseRegular w g → SupReg (w + 3) g` (`CollWt.supReg_of_regular`), where
`SupReg w A` asks `⟨X⟩^{w+2|α|} ⟨V⟩^m (∂^α_X ∂^β_V A)² ≤ C` uniformly.
-/

open MeasureTheory Set Finset
open PDEResLib (bracket bracket_le_add_norm_sub bracket_le_four_mul bracket_pos bracket_pow_nonneg
  bracket_rpow_le_of_near continuous_bracket one_le_bracket)
open scoped ENNReal ContDiff

noncomputable section


namespace KineticTheory.Implosion


namespace CollWt

open PhaseCalc

/-! ### `⟨·⟩` -/

/-- If `0 ≤ a` and `0 ≤ b`, then `ENNReal.ofReal a * (ENNReal.ofReal b * ‖c‖ₑ) ^ 2` equals the
nonnegative extended-real value of `a * (b * |c|) ^ 2`. -/
theorem ofReal_mul_enorm_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    ENNReal.ofReal a * (ENNReal.ofReal b * ‖c‖ₑ) ^ 2 = ENNReal.ofReal (a * (b * |c|) ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_pow
    (mul_nonneg hb (abs_nonneg _)), ← ENNReal.ofReal_mul ha]

/-! ### Velocity Sobolev bound -/

/-- The coordinate map `ℝ^{Fin 3} → ℝ³`. -/
def psiLin : (Fin 3 → ℝ) →ₗ[ℝ] Vel 3 where
  toFun z := WithLp.toLp 2 z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- See `psiLin`. -/
def psi : (Fin 3 → ℝ) →L[ℝ] Vel 3 := LinearMap.toContinuousLinearMap psiLin

/-- `psi z` equals `WithLp.toLp 2 z`. -/
theorem psi_apply (z : Fin 3 → ℝ) : psi z = WithLp.toLp 2 z := rfl

/-- `psi` pushes `volume` forward to `volume`. -/
theorem measurePreserving_psi : MeasurePreserving psi volume volume :=
  PiLp.volume_preserving_toLp (Fin 3)

/-- **Velocity Sobolev bound**: `⟨V⟩ᵐ |h(V)| ≤ 4ᵐ Σ_T (∫ ⟨W⟩^{2m} (∂_T h)²)^{1/2}`, with
`∂_T h = D^{|T|} h (e_T)`. -/
theorem velSob {h : Vel 3 → ℝ} (hh : ContDiff ℝ ∞ h) (m : ℕ) (V : Vel 3) :
    ENNReal.ofReal (bracket V ^ m) * ‖h V‖ₑ ≤ ENNReal.ofReal (4 ^ m) * ∑ T : Finset (Fin 3),
      (∫⁻ W, ENNReal.ofReal (bracket W ^ (2 * m) * iteratedFDeriv ℝ T.card h W
        (fun j ↦ EuclideanSpace.single (T.equivFin.symm j : Fin 3) (1 : ℝ)) ^ 2)) ^
          (1 / 2 : ℝ) := by
  set v : (Fin 3 → ℝ) → ℝ := fun y ↦ h (psi y) with hv_def
  have hv : ContDiff ℝ ∞ v := hh.comp psi.contDiff
  have hpdS : ∀ (T : Finset (Fin 3)) y,
      iteratedFDeriv ℝ T.card v y (fun j ↦ Pi.single (T.equivFin.symm j : Fin 3) (1 : ℝ)) =
        iteratedFDeriv ℝ T.card h (psi y)
          (fun j ↦ EuclideanSpace.single (T.equivFin.symm j : Fin 3) (1 : ℝ)) := by
    intro T y
    rw [show v = h ∘ psi from rfl, psi.iteratedFDeriv_comp_right hh y (by exact_mod_cast le_top),
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rfl
  set W : (Fin 3 → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (bracket (psi y) ^ m) with hW_def
  have hWm : Measurable W :=
    ((continuous_bracket.comp psi.continuous).pow m).measurable.ennreal_ofReal
  set z : Fin 3 → ℝ := fun i ↦ V i
  have hz : psi z = V := rfl
  have hK : ∀ y ∈ Icc z (z + 1), W z ≤ ENNReal.ofReal (4 ^ m) * W y := by
    intro y hy
    rw [hW_def, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (bracket_pos _).le (bracket_le_four_mul ?_) m
    refine PhaseEmbedding.norm_sub_le_two fun i ↦ ?_
    have h1 : z i ≤ y i := hy.1 i
    have h2 : y i ≤ z i + 1 := hy.2 i
    simp only [psi_apply, PiLp.toLp_apply]
    rw [abs_le]; constructor <;> linarith
  have key := PDEResLib.mul_enorm_le_sum_sqrt_setLIntegral_Icc_iteratedFDeriv hv hWm z hK
  rw [hW_def, hv_def] at key
  simp only [hz] at key
  refine key.trans ?_
  gcongr with T
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  have hF : Measurable fun W' : Vel 3 ↦ ENNReal.ofReal (bracket W' ^ (2 * m) *
      iteratedFDeriv ℝ T.card h W'
        (fun j ↦ EuclideanSpace.single (T.equivFin.symm j : Fin 3) (1 : ℝ)) ^ 2) :=
    ((((continuous_bracket).pow _).mul
      ((PDEResLib.contDiff_iteratedFDeriv_apply hh _ _).continuous.pow 2)).measurable
      ).ennreal_ofReal
  rw [← measurePreserving_psi.lintegral_comp hF]
  refine lintegral_congr fun y ↦ ?_
  rw [hpdS, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (bracket_pow_nonneg _ _),
    ← ENNReal.ofReal_pow (mul_nonneg (bracket_pow_nonneg _ _) (abs_nonneg _))]
  congr 1
  rw [mul_pow, sq_abs, ← pow_mul, mul_comm m 2]

/-- `(∑ i ∈ s, a i ^ (1 / 2 : ℝ)) ^ 2` is bounded above by `s.card * ∑ i ∈ s, a i`. -/
theorem sum_sqrt_sq_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i ^ (1 / 2 : ℝ)) ^ 2 ≤ s.card * ∑ i ∈ s, a i := by
  have h := ENNReal.inner_le_Lp_mul_Lq s (fun _ ↦ (1 : ℝ≥0∞)) (fun i ↦ a i ^ (1 / 2 : ℝ))
    Real.HolderConjugate.two_two
  simp only [one_mul, ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have e : ∀ i, (a i ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a i := fun i ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [e] at h
  calc (∑ i ∈ s, a i ^ (1 / 2 : ℝ)) ^ 2
      ≤ ((s.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * (∑ i ∈ s, a i) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = s.card * ∑ i ∈ s, a i := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- **Velocity Sobolev bound, squared**:
`⟨V⟩^{2m} h(V)² ≤ 8 · 16ᵐ Σ_T ∫ ⟨W⟩^{2m} (∂_T h)²`, with `∂_T h = D^{|T|} h (e_T)`. -/
theorem velSob_sq {h : Vel 3 → ℝ} (hh : ContDiff ℝ ∞ h) (m : ℕ) (V : Vel 3) :
    ENNReal.ofReal (bracket V ^ (2 * m) * h V ^ 2) ≤ ENNReal.ofReal (8 * 16 ^ m) *
      ∑ T : Finset (Fin 3), ∫⁻ W, ENNReal.ofReal (bracket W ^ (2 * m) *
        iteratedFDeriv ℝ T.card h W
          (fun j ↦ EuclideanSpace.single (T.equivFin.symm j : Fin 3) (1 : ℝ)) ^ 2) := by
  have h1 := velSob hh m V
  have e : ENNReal.ofReal (bracket V ^ (2 * m) * h V ^ 2) =
      (ENNReal.ofReal (bracket V ^ m) * ‖h V‖ₑ) ^ 2 := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (bracket_pow_nonneg _ _),
      ← ENNReal.ofReal_pow (mul_nonneg (bracket_pow_nonneg _ _) (abs_nonneg _)), mul_pow, sq_abs,
      ← pow_mul, mul_comm m 2]
  rw [e]
  calc (ENNReal.ofReal (bracket V ^ m) * ‖h V‖ₑ) ^ 2
      ≤ (ENNReal.ofReal (4 ^ m) * ∑ T : Finset (Fin 3),
          (∫⁻ W, ENNReal.ofReal (bracket W ^ (2 * m) * iteratedFDeriv ℝ T.card h W
            (fun j ↦ EuclideanSpace.single (T.equivFin.symm j : Fin 3) (1 : ℝ)) ^ 2)) ^
              (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ ≤ ENNReal.ofReal (4 ^ m) ^ 2 * ((Finset.univ : Finset (Finset (Fin 3))).card *
          ∑ T : Finset (Fin 3), ∫⁻ W, ENNReal.ofReal (bracket W ^ (2 * m) *
            iteratedFDeriv ℝ T.card h W
              (fun j ↦ EuclideanSpace.single (T.equivFin.symm j : Fin 3) (1 : ℝ)) ^ 2)) := by
        rw [mul_pow]; gcongr; exact sum_sqrt_sq_le _ _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        rw [show ((2 ^ 3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [← pow_mul, pow_mul, show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul,
          ← pow_mul]; ring_nf

/-- Count indices with decidable equality (as in `CollisionSmoothPhase`). -/
local instance (priority := high) idxBEq'' : BEq PhaseEmbedding.Idx := instBEqOfDecidableEq

/-- `∂_T` of a velocity slice of `∂^α_X ∂^β_V g` is `∂^α_X ∂^{β + 1_T}_V g`, with
`∂_T = D^{|T|} (e_T)`. -/
theorem iteratedFDeriv_pdXV_single {g : PhaseFn} (hg : Sm g) (T : Finset (Fin 3)) (α β : MI)
    (X V : Vel 3) :
    iteratedFDeriv ℝ T.card (pdXV α β g X) V
        (fun j ↦ EuclideanSpace.single (T.equivFin.symm j : Fin 3) (1 : ℝ)) =
      pdXV α (β + cnt T.toList) g X V := by
  have hS : Sm (pdXV α β g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  have hnd : (List.ofFn fun j ↦ (T.equivFin.symm j : Fin 3)).Nodup :=
    List.nodup_ofFn.2 (Subtype.val_injective.comp T.equivFin.symm.injective)
  have hcnt : cnt (List.ofFn fun j ↦ (T.equivFin.symm j : Fin 3)) = cnt T.toList := by
    funext i
    simp only [cnt]
    rw [hnd.count, T.nodup_toList.count]
    congr 1
    simp only [List.mem_ofFn, Finset.mem_toList, eq_iff_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (T.equivFin.symm j).property,
      fun hi ↦ ⟨T.equivFin ⟨i, hi⟩, by simp⟩⟩
  change iteratedFDeriv ℝ T.card (fun u ↦ jointFn (pdXV α β g) (X, u)) V _ = _
  rw [iteratedFDeriv_slice_apply (G := jointFn (pdXV α β g)) hS]
  have he : ∀ i : Fin 3, ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)
      (EuclideanSpace.single i (1 : ℝ)) = PhaseEmbedding.ed (.inr i) := fun i ↦ by
    rw [PhaseEmbedding.ed_inr]; rfl
  simp_rw [he]
  rw [iteratedFDeriv_jointFn_ed_eq_pdXV hS, Background.FMAux.pdXV_pdXV hg]
  have hl : (List.ofFn fun j ↦ (Sum.inr (T.equivFin.symm j : Fin 3) : PhaseEmbedding.Idx)) =
      (List.ofFn fun j ↦ (T.equivFin.symm j : Fin 3)).map Sum.inr := by
    rw [List.map_ofFn]; rfl
  rw [hl]
  have h0 : (fun i ↦ ((List.ofFn fun j ↦ (T.equivFin.symm j : Fin 3)).map Sum.inr).count
      (Sum.inl i : PhaseEmbedding.Idx)) = 0 := by
    funext i
    exact List.count_eq_zero.2 (by simp)
  have h1 : (fun i ↦ ((List.ofFn fun j ↦ (T.equivFin.symm j : Fin 3)).map Sum.inr).count
      (Sum.inr i : PhaseEmbedding.Idx)) = cnt (List.ofFn fun j ↦ (T.equivFin.symm j : Fin 3)) := by
    funext i
    exact List.count_map_of_injective _ _ Sum.inr_injective _
  rw [h0, h1, hcnt, add_zero]

/-! ### Scaled phase-space Sobolev bound -/

open PhaseEmbedding in
/-- **Change of variables** `(x, v) ↦ (X₀ + lam • x, V₀ + v)` on phase space: the integral is
multiplied by `(lam ^ 3)⁻¹`. -/
private theorem lintegral_comp_add_Lr {lam : ℝ} (hlam0 : 0 < lam) (X₀ V₀ : Vel 3)
    {F : Vel 3 × Vel 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q : Vel 3 × Vel 3, F ((X₀, V₀) + Lr lam 1 q) =
      ENNReal.ofReal ((lam ^ 3)⁻¹) * ∫⁻ q : Vel 3 × Vel 3, F q := by
  have hm : Measurable fun q : Vel 3 × Vel 3 ↦ F ((X₀, V₀) + Lr lam 1 q) :=
    hF.comp (measurable_const.add (Lr lam 1).continuous.measurable)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable, lintegral_prod _ hF.aemeasurable]
  have hin : ∀ x : Vel 3, ∫⁻ v : Vel 3, F ((X₀, V₀) + Lr lam 1 (x, v)) =
      ∫⁻ v, F (X₀ + lam • x, v) := by
    intro x
    have e : ∀ v : Vel 3, (X₀, V₀) + Lr lam 1 (x, v) = (X₀ + lam • x, V₀ + v) := by
      intro v; simp [Lr]
    simp_rw [e]
    exact lintegral_add_left_eq_self (fun v ↦ F (X₀ + lam • x, v)) V₀
  simp_rw [hin]
  have := VelScaling.lintegral_resc hlam0 X₀ (fun x ↦ ∫⁻ v, F (x, v))
  simpa [VelScaling.resc, finrank_euclideanSpace_fin] using this

open PhaseEmbedding in
/-- **Scaled Sobolev bound**: for `g ∈ IsPhaseRegular w`,
`⟨X⟩^{w+3} ⟨V⟩^{2m} g(X, V)²` is bounded on phase space. -/
theorem sup_of_regular {w : ℝ} {g : PhaseFn} (hg : IsPhaseRegular w g) (m : ℕ) :
    ∃ C, ∀ X V, bracket X ^ (w + 3) * bracket V ^ (2 * m) * g X V ^ 2 ≤ C := by
  have hgS : Sm g := hg.1
  set G : Vel 3 × Vel 3 → ℝ := jt g with hG
  have hGc : ContDiff ℝ ∞ G := hgS
  -- the counts of a list of coordinate directions
  set aX : List Idx → MI := fun l i ↦ l.count (.inl i)
  set aV : List Idx → MI := fun l i ↦ l.count (.inr i)
  -- the coordinates of `T`, listed by `T.equivFin`
  set sT : ∀ T : Finset Idx, Fin T.card → Idx := fun T j ↦ (T.equivFin.symm j : Idx)
  set tl : Finset Idx → List Idx := fun T ↦ List.ofFn (sT T)
  set F : Finset Idx → Vel 3 × Vel 3 → ℝ≥0∞ := fun T q ↦ ENNReal.ofReal
    (bracket q.1 ^ (w + 2 * (aX (tl T)).abs) * bracket q.2 ^ (2 * m) *
      pdXV (aX (tl T)) (aV (tl T)) g q.1 q.2 ^ 2) with hF
  have hFm : ∀ T, Measurable (F T) := fun T ↦ by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    have h1 : Continuous fun q : Vel 3 × Vel 3 ↦ bracket q.1 ^ (w + 2 * (aX (tl T)).abs) :=
      (continuous_bracket.comp continuous_fst).rpow_const fun q ↦
        Or.inl (bracket_pos _).ne'
    have h2 : Sm (pdXV (aX (tl T)) (aV (tl T)) g) := by rw [pdXV_eq hgS]; exact hgS.ddLs _
    exact (h1.mul ((continuous_bracket.comp continuous_snd).pow _)).mul
      (h2.continuous.pow 2)
  have hFfin : ∀ T, ∫⁻ q, F T q < ⊤ := fun T ↦ by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hFm T).aemeasurable]
    exact hg.2 _ _ _
  set K₁ : ℝ := 2 ^ |w|
  set B : Finset Idx → ℝ≥0∞ := fun T ↦ ENNReal.ofReal (64 * K₁) * ∫⁻ q, F T q
  have hB : ∀ T, B T < ⊤ := fun T ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFfin T)
  set Ctot : ℝ≥0∞ := ENNReal.ofReal (4 ^ m) * ∑ T : Finset Idx, B T ^ (1 / 2 : ℝ)
  have hCtot : Ctot ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2
    fun T _ ↦ ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hB T).ne)).ne
  refine ⟨Ctot.toReal ^ 2, fun X₀ V₀ ↦ ?_⟩
  have hJ0 := bracket_pos X₀
  set lam : ℝ := bracket X₀ / 4 with hlam
  have hlam0 : 0 < lam := by positivity
  set L : (Idx → ℝ) →L[ℝ] Vel 3 × Vel 3 := (Lr lam 1).comp phi
  set u : (Idx → ℝ) → ℝ := fun y ↦ G ((X₀, V₀) + L y) with hu_def
  have hu : ContDiff ℝ ∞ u := hGc.comp (contDiff_const.add L.contDiff)
  set κ : Idx → ℝ := fun k ↦ Sum.elim (fun _ ↦ lam) (fun _ ↦ 1) k
  have hLed : ∀ k, L (Pi.single k 1) = κ k • ed k := by
    intro k
    change Lr lam 1 (ed k) = _
    rcases k with i | i
    · rw [ed_inl]; ext <;> simp [Lr, PhaseEmbedding.eX, κ]
    · rw [ed_inr]; ext <;> simp [Lr, PhaseEmbedding.eV, κ]
  have hprod : ∀ l : List Idx, (l.map κ).prod = lam ^ (aX l).abs := by
    intro l
    induction l with
    | nil => simp [aX, MI.abs]
    | cons k l ih =>
      rw [List.map_cons, List.prod_cons, ih]
      have : (aX (k :: l)).abs = (aX l).abs + (if k.isLeft then 1 else 0) := by
        simp only [aX, MI.abs, List.count_cons]
        rcases k with i | i
        · simp [Finset.sum_add_distrib]
        · simp
      rw [this]
      rcases k with i | i <;> simp [κ, pow_succ, mul_comm]
  set D : Finset Idx → (Idx → ℝ) → ℝ := fun T y ↦
    iteratedFDeriv ℝ T.card u y (fun j ↦ Pi.single (sT T j) (1 : ℝ))
  have hpdS : ∀ T y, D T y =
      lam ^ (aX (tl T)).abs * pdXV (aX (tl T)) (aV (tl T)) g
        (((X₀, V₀) + L y).1) (((X₀, V₀) + L y).2) := by
    intro T y
    have hGa : ContDiff ℝ ∞ fun x ↦ G ((X₀, V₀) + x) := hGc.comp (contDiff_const.add contDiff_id)
    have e : u = (fun x ↦ G ((X₀, V₀) + x)) ∘ L := rfl
    simp only [D]
    rw [e, L.iteratedFDeriv_comp_right hGa y (by exact_mod_cast le_top),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
    simp only [hLed, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    have hp : ∏ j, κ (sT T j) = lam ^ (aX (tl T)).abs := by
      rw [← hprod, List.map_ofFn, List.prod_ofFn]; rfl
    rw [hp]
    congr 1
    exact iteratedFDeriv_jointFn_ed_eq_pdXV hgS (sT T) _ _
  set W : (Idx → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (bracket (V₀ + (phi y).2) ^ m) with hW_def
  have hWm : Measurable W :=
    ((continuous_bracket.comp (continuous_const.add
      (continuous_snd.comp phi.continuous))).pow m).measurable.ennreal_ofReal
  have hK : ∀ y ∈ Icc (0 : Idx → ℝ) (0 + 1), W 0 ≤ ENNReal.ofReal (4 ^ m) * W y := by
    intro y hy
    rw [hW_def, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (bracket_pos _).le (bracket_le_four_mul ?_) m
    have := norm_snd_sub_le hy
    simpa using this
  have key := PDEResLib.mul_enorm_le_sum_sqrt_setLIntegral_Icc_iteratedFDeriv hu hWm 0 hK
  -- the bound on each cube integral
  have hcube : ∀ T : Finset Idx, ENNReal.ofReal (bracket X₀ ^ (w + 3)) *
      ∫⁻ y in Icc (0 : Idx → ℝ) (0 + 1), (W y * ‖D T y‖ₑ) ^ 2 ≤ B T := by
    intro T
    set t := (aX (tl T)).abs
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpt : ∀ y ∈ Icc (0 : Idx → ℝ) (0 + 1), ENNReal.ofReal (bracket X₀ ^ (w + 3)) *
        (W y * ‖D T y‖ₑ) ^ 2 ≤
          ENNReal.ofReal (K₁ * bracket X₀ ^ 3) * F T ((X₀, V₀) + L y) := by
      intro y hy
      have hy1 : ‖(phi y).1‖ ≤ 2 := by simpa using norm_fst_sub_le hy
      set X := X₀ + lam • (phi y).1 with hX
      set V := V₀ + (phi y).2
      have hXV : (X₀, V₀) + L y = (X, V) := by
        simp [L, Lr, hX, V]
      have hnear : ‖X - X₀‖ ≤ bracket X₀ / 2 := by
        rw [hX, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam0.le, hlam]
        nlinarith
      have hJX := bracket_pos X
      have hw1 := bracket_rpow_le_of_near hnear w
      have hlamX : lam ≤ bracket X := by
        have := bracket_le_add_norm_sub X₀ X
        rw [norm_sub_rev] at this
        rw [hlam]; linarith
      have hl2 : lam ^ (2 * t) ≤ bracket X ^ (2 * t) := pow_le_pow_left₀ hlam0.le hlamX _
      rw [hpdS, hXV, hW_def]
      simp only [hF]
      rw [ofReal_mul_enorm_sq (Real.rpow_nonneg hJ0.le _) (bracket_pow_nonneg _ _),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg hJ0.le 3))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsplit : bracket X₀ ^ (w + 3) = bracket X₀ ^ w * bracket X₀ ^ (3 : ℕ) := by
        rw [Real.rpow_add hJ0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsplit2 : bracket X ^ (w + 2 * (t : ℝ)) = bracket X ^ w * bracket X ^ (2 * t) := by
        rw [Real.rpow_add hJX, ← Real.rpow_natCast]; push_cast; ring_nf
      have hfV : bracket V ^ m * |lam ^ t * pdXV (aX (tl T)) (aV (tl T)) g X V| =
          lam ^ t * (bracket V ^ m * |pdXV (aX (tl T)) (aV (tl T)) g X V|) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; ring
      rw [hfV, hsplit, hsplit2]
      set P := pdXV (aX (tl T)) (aV (tl T)) g X V
      have e2 : (lam ^ t * (bracket V ^ m * |P|)) ^ 2 = lam ^ (2 * t) * (bracket V ^ (2 * m) *
          P ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs, ← pow_mul, ← pow_mul, mul_comm t 2, mul_comm m 2]
      rw [e2]
      have hP : 0 ≤ bracket V ^ (2 * m) * P ^ 2 := mul_nonneg (bracket_pow_nonneg _ _) (sq_nonneg _)
      calc bracket X₀ ^ w * bracket X₀ ^ 3 * (lam ^ (2 * t) * (bracket V ^ (2 * m) * P ^ 2))
          ≤ (K₁ * bracket X ^ w) * bracket X₀ ^ 3 * (bracket X ^ (2 * t) * (bracket V ^ (2 * m) *
              P ^ 2)) := by
            gcongr
        _ = K₁ * bracket X₀ ^ 3 * (bracket X ^ w * bracket X ^ (2 * t) * bracket V ^ (2 * m) *
            P ^ 2) := by ring
    calc ∫⁻ y in Icc (0 : Idx → ℝ) (0 + 1), ENNReal.ofReal (bracket X₀ ^ (w + 3)) *
          (W y * ‖D T y‖ₑ) ^ 2
        ≤ ∫⁻ y in Icc (0 : Idx → ℝ) (0 + 1), ENNReal.ofReal (K₁ * bracket X₀ ^ 3) *
            F T ((X₀, V₀) + L y) := setLIntegral_mono' measurableSet_Icc hpt
      _ ≤ ∫⁻ y, ENNReal.ofReal (K₁ * bracket X₀ ^ 3) * F T ((X₀, V₀) + L y) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (K₁ * bracket X₀ ^ 3) * ∫⁻ q : Vel 3 × Vel 3,
            F T ((X₀, V₀) + Lr lam 1 q) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have hm : Measurable fun q : Vel 3 × Vel 3 ↦ F T ((X₀, V₀) + Lr lam 1 q) :=
            (hFm T).comp (measurable_const.add (Lr lam 1).continuous.measurable)
          exact measurePreserving_phi.lintegral_comp hm
      _ = ENNReal.ofReal (K₁ * bracket X₀ ^ 3) * (ENNReal.ofReal ((lam ^ 3)⁻¹) *
            ∫⁻ q : Vel 3 × Vel 3, F T q) := by
          congr 1
          exact lintegral_comp_add_Lr hlam0 X₀ V₀ (hFm T)
      _ = B T := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg hJ0.le 3))]
          congr 2
          rw [hlam]; field_simp; ring
  -- assemble
  have key2 : ENNReal.ofReal (bracket X₀ ^ ((w + 3) / 2)) * (W 0 * ‖u 0‖ₑ) ≤ Ctot := by
    calc ENNReal.ofReal (bracket X₀ ^ ((w + 3) / 2)) * (W 0 * ‖u 0‖ₑ)
        ≤ ENNReal.ofReal (bracket X₀ ^ ((w + 3) / 2)) * (ENNReal.ofReal (4 ^ m) *
            ∑ T : Finset Idx, (∫⁻ y in Icc (0 : Idx → ℝ) (0 + 1),
              (W y * ‖D T y‖ₑ) ^ 2) ^ (1 / 2 : ℝ)) := by gcongr
      _ = ENNReal.ofReal (4 ^ m) * ∑ T : Finset Idx, (ENNReal.ofReal (bracket X₀ ^ (w + 3)) *
            ∫⁻ y in Icc (0 : Idx → ℝ) (0 + 1), (W y * ‖D T y‖ₑ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos
            (Real.rpow_pos_of_pos hJ0 _), ← Real.rpow_mul hJ0.le]
          congr 3; ring
      _ ≤ Ctot := mul_le_mul_right (Finset.sum_le_sum fun T _ ↦
          ENNReal.rpow_le_rpow (hcube T) (by norm_num)) _
  have hu0 : u 0 = g X₀ V₀ := by simp [hu_def, hG]
  have hW0 : W 0 = ENNReal.ofReal (bracket V₀ ^ m) := by simp [hW_def]
  rw [hu0, hW0, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (bracket_pow_nonneg _ _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hJ0.le _)] at key2
  have h3 := (ENNReal.ofReal_le_iff_le_toReal hCtot).1 key2
  have h0 : 0 ≤ bracket X₀ ^ ((w + 3) / 2) * (bracket V₀ ^ m * |g X₀ V₀|) :=
    mul_nonneg (Real.rpow_nonneg hJ0.le _) (mul_nonneg (bracket_pow_nonneg _ _) (abs_nonneg _))
  have hsq : (bracket X₀ ^ ((w + 3) / 2)) ^ 2 = bracket X₀ ^ (w + 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
  calc bracket X₀ ^ (w + 3) * bracket V₀ ^ (2 * m) * g X₀ V₀ ^ 2
      = (bracket X₀ ^ ((w + 3) / 2) * (bracket V₀ ^ m * |g X₀ V₀|)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, ← pow_mul, mul_comm m 2, hsq]; ring
    _ ≤ Ctot.toReal ^ 2 := pow_le_pow_left₀ h0 h3 2

/-! ### The classes -/

/-- Derivatives of phase-regular functions, with the gained weight. -/
theorem regular_pdXV' {w : ℝ} {g : PhaseFn} (hg : IsPhaseRegular w g) (α β : MI) :
    IsPhaseRegular (w + 2 * α.abs) (pdXV α β g) := by
  have hS : Sm g := hg.1
  refine ⟨(show Sm (pdXV α β g) by rw [pdXV_eq hS]; exact hS.ddLs _), fun α' β' m ↦ ?_⟩
  have e : ∀ (X : Vel 3) (V : Vel 3), bracket X ^ (w + 2 * α.abs + 2 * α'.abs) * bracket V ^ m *
      pdXV α' β' (pdXV α β g) X V ^ 2 = bracket X ^ (w + 2 * (α + α').abs) * bracket V ^ m *
      pdXV (α + α') (β + β') g X V ^ 2 := by
    intro X V
    have hS' : Sm (pdXV α β g) := by rw [pdXV_eq hS]; exact hS.ddLs _
    rw [pdXV_eq hS' α' β', lst_eq, ddL_append, ddL_eV_pdXV hS, ddL_eX_pdXV hS, cnt_lX, cnt_lX,
      miabs_add]
    push_cast; ring_nf
  simp_rw [e]
  exact hg.2 _ _ _

/-- The uniform (sup) version of the phase-regularity class: `SupReg w A` asks
`⟨X⟩^{w+2|α|} ⟨V⟩ᵐ (∂^α_X ∂^β_V A)² ≤ C`. -/
def SupReg (w : ℝ) (A : PhaseFn) : Prop :=
  Sm A ∧ ∀ (α β : MI) (m : ℕ), ∃ C : ℝ, ∀ X V,
    bracket X ^ (w + 2 * α.abs) * bracket V ^ m * pdXV α β A X V ^ 2 ≤ C

/-- **Phase-regular functions are uniformly bounded with `⟨X⟩³` gained**. -/
theorem supReg_of_regular {w : ℝ} {g : PhaseFn} (hg : IsPhaseRegular w g) :
    SupReg (w + 3) g := by
  refine ⟨hg.1, fun α β m ↦ ?_⟩
  obtain ⟨C, hC⟩ := sup_of_regular (regular_pdXV' hg α β) m
  refine ⟨C, fun X V ↦ le_trans ?_ (hC X V)⟩
  have h1 : bracket X ^ (w + 3 + 2 * α.abs) = bracket X ^ (w + 2 * α.abs + 3) := by ring_nf
  rw [h1]
  have hJ := one_le_bracket V
  have h2 : bracket V ^ m ≤ bracket V ^ (2 * m) := pow_le_pow_right₀ hJ (by omega)
  have h3 : 0 ≤ bracket X ^ (w + 2 * α.abs + 3) := Real.rpow_nonneg (bracket_pos X).le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h3) (sq_nonneg _)

end CollWt

end KineticTheory.Implosion
