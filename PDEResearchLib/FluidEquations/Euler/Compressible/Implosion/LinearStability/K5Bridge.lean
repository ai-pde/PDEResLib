import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Bracket
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Weighted

/-!
# `L_E` as a K5 symmetric hyperbolic system; generation in `Hᵏ_{⟨X⟩^η}`

The limiting operator `L_E` (3.10) is a symmetric hyperbolic system on `ℂ⁵`
(`HyperbolicEquations.SymmetricSystem 3 5`, `LEsys`): `L_E W = −(Σₖ Aₖ ∂ₖW + B W)` with
`Aₖ = (c̄_x Xₖ + Ūₖ) Id + C̄(e_k ⊗ e_P + e_P ⊗ e_k)` (linearly growing, self-adjoint) and
`B = −Z` (bounded, with bounded derivatives, by (3.1a)).

* `LEsys_op`: `(LEsys P).op = L_E`;
* the weight `⟨X⟩^η` is `PDEResLib.ContinuousWeight.bracketRpow R3 η`; `contDiff_bracketRpow`,
  `exists_norm_iteratedFDeriv_bracketRpow_le`: it is smooth with `‖Dʲ⟨X⟩^η‖ ≲ ⟨X⟩^η` (symbol
  bounds from `Bracket.lean`);
* `LEsys_regular_coeffBound`: K5's `Regular` and `CoeffBound` (any order `k`) for `L_E`, from
  (3.1a) (`DBnd`/`DB`: derivative bounds closed under the algebra of the entries of `Aₖ`, `Z`);
* `LEsys_weight`: `|Aₖ||∇⟨X⟩^η| ≲ ⟨X⟩^η`, `|Aₖ||Dʲ log⟨X⟩^η| ≲ 1`;
* `exists_c0Semigroup_LE_hkw` — **generation** of `L_E` in
  `Hᵏ_{⟨X⟩^η}(ℝ³; ℂ⁵) = WeightedWkpSpace volume (bracketRpow R3 η) 2 k St5` (all fields, not only
  radial ones), by K5's `SymmetricSystem.exists_c0Semigroup_hkw`. **Proved** (no sorry);
* `exists_stable_splitting_LE_hkw` — finite-codimension stability in `Hᵏ_{⟨X⟩^η}` from an energy
  inequality with a localized lower-order term, by K5's
  `SymmetricSystem.exists_stable_splitting_hkw`.

**Relation to §4.** BCGJVY work in `X^{2k}_η` (radial fields, norm `‖ΔᵏW φ₁^{2k}‖ + ϖ‖W‖` with
the graded weight `φ₁^{4k}⟨X⟩^η`), not in `Hᵏ_{⟨X⟩^η}` (all derivatives, the single weight
`⟨X⟩^η`). The K5 splitting theorem therefore does not apply to the paper's spaces directly, and
its energy hypothesis in `Hᵏ_{⟨X⟩^η}` for non-radial fields is *not* implied by the paper's
repulsivity (3.1b): at top order the damping is `c̄_x + min(∂_ξŪ, Ū/ξ)` (the symmetric part of
`∇(c̄_x X + Ū)`), and the coupling `∇C̄` enters with a dimensional factor. It is kept as a
hypothesis.
-/

open PDEResLib (bracket bracket_pos contDiff_bracket one_le_bracket ContinuousWeight
  WeightedWkpSpace)
open Real Set MeasureTheory TopologicalSpace Distributions
open scoped ContDiff

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open HyperbolicEquations

variable (P : ImplodingProfile)

/-- `L_E` as a symmetric hyperbolic system on `ℂ⁵` (K5). -/
def LEsys : SymmetricSystem 3 5 where
  A k := Acoef (limBg P) 0 k
  B X := -Zcoef (limBg P) 0 X
  contDiff_A k := by
    have ha := contDiff_aFun (coeffSmooth_limBg P) k
    have hc : ContDiff ℝ ∞ (soundField P.C) := P.contDiff_sound
    refine LinearStability.contDiff_matOf' fun i j => ?_
    unfold aMat
    split_ifs
    · exact ha.add hc
    · simp only [add_zero]; exact ha
    · simp only [zero_add]; exact hc
    · exact contDiff_const
  contDiff_B := (LinearStability.contDiff_matOf' fun i j => contDiff_zEnt (coeffSmooth_limBg P) i
      j).neg
  isSelfAdjoint_A k X := isSelfAdjoint_matOf (aMat_symm k _ _)

/-- `(LEsys P).op W` equals `LE P W`. -/
theorem LEsys_op (W : R3 → St5) : (LEsys P).op W = LE P W := by
  funext X
  simp only [SymmetricSystem.op, LEsys, LE, opE, neg_apply, neg_add,
    neg_neg]

/-- If `a ≤ b`, then `gsq X ^ a` is bounded above by `gsq X ^ b`. -/
theorem gsq_rpow_le_of_le {a b : ℝ} (hab : a ≤ b) (X : R3) : gsq X ^ a ≤ gsq X ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_gsq X) hab

/-- The weight `⟨X⟩^η` is smooth. -/
theorem contDiff_bracketRpow (η : ℝ) : ContDiff ℝ ∞ (ContinuousWeight.bracketRpow R3 η) :=
  contDiff_bracket.rpow_const_of_ne fun X => (bracket_pos X).ne'

/-- `‖Dʲ⟨X⟩^η‖ ≲ ⟨X⟩^η` for every `j`. -/
theorem exists_norm_iteratedFDeriv_bracketRpow_le (η : ℝ) (j : ℕ) :
    ∃ C, ∀ X : R3, ‖iteratedFDeriv ℝ j (ContinuousWeight.bracketRpow R3 η) X‖ ≤
      C * ContinuousWeight.bracketRpow R3 η X := by
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_gpow_le j (η / 2)
  refine ⟨|C|, fun X => ?_⟩
  have e : bracket X ^ η = gsq X ^ (η / 2) := congrFun (bracket_rpow_eq_gsq η) X
  change ‖iteratedFDeriv ℝ j (fun X => bracket X ^ η) X‖ ≤ |C| * bracket X ^ η
  rw [bracket_rpow_eq_gsq, e]
  refine (hC X).trans ?_
  have hp : 0 ≤ gsq X ^ (η / 2 - j / 2) := (Real.rpow_pos_of_pos (gsq_pos X) _).le
  calc C * gsq X ^ (η / 2 - j / 2) ≤ |C| * gsq X ^ (η / 2 - j / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hp
    _ ≤ |C| * gsq X ^ (η / 2) :=
        mul_le_mul_of_nonneg_left (gsq_rpow_le_of_le (by
          have : (0 : ℝ) ≤ j / 2 := by positivity
          linarith) X) (abs_nonneg C)

/-- The norm of `matOf M` is bounded above by `∑ i, ∑ j, |M i j|`. -/
theorem norm_matOf_le (M : Fin 5 → Fin 5 → ℝ) : ‖matOf M‖ ≤ ∑ i, ∑ j, |M i j| := by
  unfold matOf
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (LinearStability.norm_elem_le' i j)

/-- `‖Aₖ(X)‖ ≲ ⟨X⟩` (linear growth of the principal symbol). -/
theorem exists_norm_LEsys_A_le : ∃ KA : ℝ, 0 ≤ KA ∧ ∀ l X,
    ‖(LEsys P).A l X‖ ≤ KA * gsq X ^ ((1 : ℝ) / 2) := by
  obtain ⟨K, hK1, hb⟩ := exists_profile_bounds P
  refine ⟨25 * (P.cx + 2 * K), by have := cx_pos P; positivity, fun l X => ?_⟩
  obtain ⟨-, b2, -, b4⟩ := hb X
  have hj1 := one_le_bracket X
  have hg1 : 1 ≤ gsq X ^ ((1 : ℝ) / 2) := Real.one_le_rpow (one_le_gsq X) (by norm_num)
  have hX := norm_le_gsq_rpow X
  have hU : ‖velField P.U X‖ ≤ K := b2.trans (mul_le_of_le_one_right (by linarith)
    (Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith [P.one_lt_r])))
  have hC : |soundField P.C X| ≤ K := b4.trans (mul_le_of_le_one_right (by linarith)
    (Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith [P.one_lt_r])))
  have ha : |P.cx * X l + velField P.U X l| ≤ P.cx * gsq X ^ ((1 : ℝ) / 2) + K := by
    have h1 : |X l| ≤ ‖X‖ := by simpa using PiLp.norm_apply_le X l
    have h2 : |velField P.U X l| ≤ ‖velField P.U X‖ := by
      simpa using PiLp.norm_apply_le (velField P.U X) l
    have hcx := cx_pos P
    calc |P.cx * X l + velField P.U X l| ≤ |P.cx * X l| + |velField P.U X l| := abs_add_le _ _
      _ ≤ P.cx * gsq X ^ ((1 : ℝ) / 2) + K := by
        rw [abs_mul, abs_of_pos hcx]
        nlinarith
  have hent : ∀ i j, |aMat l (P.cx * X l + velField P.U X l) (soundField P.C X) i j| ≤
      (P.cx + 2 * K) * gsq X ^ ((1 : ℝ) / 2) := fun i j => by
    unfold aMat
    have hcx := cx_pos P
    have e1 : |P.cx * X l + velField P.U X l| + |soundField P.C X| ≤
        (P.cx + 2 * K) * gsq X ^ ((1 : ℝ) / 2) := by nlinarith
    split_ifs <;> simp only [add_zero, zero_add, abs_zero] <;>
      first
      | exact (abs_add_le _ _).trans e1
      | linarith [abs_nonneg (soundField P.C X)]
      | linarith [abs_nonneg (P.cx * X l + velField P.U X l)]
      | positivity
  calc ‖(LEsys P).A l X‖ ≤ ∑ i, ∑ j, |aMat l (P.cx * X l + velField P.U X l)
        (soundField P.C X) i j| := norm_matOf_le _
    _ ≤ 25 * ((P.cx + 2 * K) * gsq X ^ ((1 : ℝ) / 2)) := sum_abs_le_of_le hent
    _ = _ := by ring

/-! ### Derivative bounds of the coefficients -/

/-- `f` is smooth with `‖Dʲf‖ ≤ C` for `lo ≤ j ≤ k`. -/
def DBnd (lo k : ℕ) (f : R3 → ℝ) (C : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ j, lo ≤ j → j ≤ k → ∀ X, ‖iteratedFDeriv ℝ j f X‖ ≤ C

namespace DBnd

variable {lo k : ℕ} {f g : R3 → ℝ} {C D : ℝ}

/-- If `f` is smooth with derivatives of orders `lo` through `k` bounded by `C` and `C ≤ D`, then
`f` is smooth with derivatives of orders `lo` through `k` bounded by `D`. -/
theorem mono (h : DBnd lo k f C) (hCD : C ≤ D) : DBnd lo k f D :=
  ⟨h.1, fun j h1 h2 X => (h.2 j h1 h2 X).trans hCD⟩

/-- Assume `f` is smooth with derivatives of orders `lo` through `k` bounded by `C` and `g` is
smooth with derivatives of orders `lo` through `k` bounded by `D`. Then the map `fun X => f X + g
X` is smooth with derivatives of orders `lo` through `k` bounded by `C + D`. -/
theorem add (hf : DBnd lo k f C) (hg : DBnd lo k g D) : DBnd lo k (fun X => f X + g X) (C + D) := by
  refine ⟨hf.1.add hg.1, fun j h1 h2 X => ?_⟩
  rw [show (fun X => f X + g X) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.1.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j h1 h2 X) (hg.2 j h1 h2 X))

/-- If `f` is smooth with derivatives of orders `lo` through `k` bounded by `C`, then the map `fun
X => c * f X` is smooth with derivatives of orders `lo` through `k` bounded by `|c| * C`. -/
theorem const_mul (hf : DBnd lo k f C) (c : ℝ) : DBnd lo k (fun X => c * f X) (|c| * C) := by
  refine ⟨contDiff_const.mul hf.1, fun j h1 h2 X => ?_⟩
  rw [show (fun X => c * f X) = fun X => c • f X from rfl,
    iteratedFDeriv_const_smul_apply' (hf.1.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 j h1 h2 X) (abs_nonneg c)

/-- If `f` is smooth with derivatives of orders `lo` through `k` bounded by `C`, then the map `fun
X => -f X` is smooth with derivatives of orders `lo` through `k` bounded by `C`. -/
theorem neg (hf : DBnd lo k f C) : DBnd lo k (fun X => -f X) C := by
  have := hf.const_mul (-1)
  simp only [neg_mul, one_mul, abs_neg, abs_one] at this
  exact this

/-- Assume `f` is smooth with derivatives of orders `lo` through `k` bounded by `C` and `g` is
smooth with derivatives of orders `lo` through `k` bounded by `D`. Then the map `fun X => f X - g
X` is smooth with derivatives of orders `lo` through `k` bounded by `C + D`. -/
theorem sub (hf : DBnd lo k f C) (hg : DBnd lo k g D) : DBnd lo k (fun X => f X - g X) (C + D) := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

/-- The map `fun _ => c` is smooth with derivatives of orders `lo` through `k` bounded by the
absolute value of `c`. -/
theorem const (c : ℝ) : DBnd lo k (fun _ => c) |c| := by
  refine ⟨contDiff_const, fun j _ _ X => ?_⟩
  rcases j with _ | j
  · simp
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp

/-- Assume `h` is smooth, `‖L‖ ≤ 1`, and `∀ j, lo ≤ j → j ≤ k → ∀ X, ‖iteratedFDeriv ℝ j h X‖ ≤
c`. Then `L ∘ h` is smooth with derivatives of orders `lo` through `k` bounded by `c`. -/
theorem comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : R3 → F}
    (hh : ContDiff ℝ ∞ h) (L : F →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) {c : ℝ}
    (hb : ∀ j, lo ≤ j → j ≤ k → ∀ X, ‖iteratedFDeriv ℝ j h X‖ ≤ c) : DBnd lo k (L ∘ h) c := by
  refine ⟨L.contDiff.comp hh, fun j h1 h2 X => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left (N := ∞) hh.contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  have := hb j h1 h2 X
  have h0 : 0 ≤ c := (norm_nonneg _).trans this
  calc ‖L‖ * ‖iteratedFDeriv ℝ j h X‖ ≤ 1 * c :=
        mul_le_mul hL this (norm_nonneg _) zero_le_one
    _ = c := one_mul c

end DBnd

/-- `∃ C, DBnd lo k f C`. -/
def DB (lo k : ℕ) (f : R3 → ℝ) : Prop := ∃ C, DBnd lo k f C

namespace DB
variable {lo k : ℕ} {f g : R3 → ℝ}
/-- Assume `f` is smooth with uniformly bounded derivatives of orders `lo` through `k` and `g` is
smooth with uniformly bounded derivatives of orders `lo` through `k`. Then the map `fun X => f X +
g X` is smooth with uniformly bounded derivatives of orders `lo` through `k`. -/
theorem add (hf : DB lo k f) (hg : DB lo k g) : DB lo k (fun X => f X + g X) :=
  let ⟨_, h1⟩ := hf; let ⟨_, h2⟩ := hg; ⟨_, h1.add h2⟩
/-- Assume `f` is smooth with uniformly bounded derivatives of orders `lo` through `k` and `g` is
smooth with uniformly bounded derivatives of orders `lo` through `k`. Then the map `fun X => f X -
g X` is smooth with uniformly bounded derivatives of orders `lo` through `k`. -/
theorem sub (hf : DB lo k f) (hg : DB lo k g) : DB lo k (fun X => f X - g X) :=
  let ⟨_, h1⟩ := hf; let ⟨_, h2⟩ := hg; ⟨_, h1.sub h2⟩
/-- If `f` is smooth with uniformly bounded derivatives of orders `lo` through `k`, then the map
`fun X => -f X` is smooth with uniformly bounded derivatives of orders `lo` through `k`. -/
theorem neg (hf : DB lo k f) : DB lo k (fun X => -f X) := let ⟨_, h1⟩ := hf; ⟨_, h1.neg⟩
/-- If `f` is smooth with uniformly bounded derivatives of orders `lo` through `k`, then the map
`fun X => c * f X` is smooth with uniformly bounded derivatives of orders `lo` through `k`. -/
theorem const_mul (hf : DB lo k f) (c : ℝ) : DB lo k (fun X => c * f X) :=
  let ⟨_, h1⟩ := hf; ⟨_, h1.const_mul c⟩
/-- The map `fun _ => c` is smooth with uniformly bounded derivatives of orders `lo` through `k`.
-/
theorem const (c : ℝ) : DB lo k (fun _ => c) := ⟨_, DBnd.const c⟩
/-- If `f` is smooth with uniformly bounded derivatives of orders `lo` through `k`, then the map
`fun X => f X * c` is smooth with uniformly bounded derivatives of orders `lo` through `k`. -/
theorem mul_const (hf : DB lo k f) (c : ℝ) : DB lo k (fun X => f X * c) := by
  have := hf.const_mul c; simpa [mul_comm] using this
/-- If `f` is smooth with uniformly bounded derivatives of orders `lo` through `k` and `∀ X, f X =
g X`, then `g` is smooth with uniformly bounded derivatives of orders `lo` through `k`. -/
theorem of_eq (hf : DB lo k f) (h : ∀ X, f X = g X) : DB lo k g := by
  rw [show g = f from (funext h).symm]; exact hf
end DB


/-- Uniform bounds on the derivatives of the profile up to order `k` (from (3.1a)). -/
theorem exists_profile_deriv_bounds (k : ℕ) : ∃ KK : ℝ, ∀ j, j ≤ k → ∀ X,
    ‖iteratedFDeriv ℝ j (velField P.U) X‖ ≤ KK ∧ ‖iteratedFDeriv ℝ j (soundField P.C) X‖ ≤ KK := by
  choose Kv hKv using P.vel_decay
  choose Ks hKs using P.sound_decay
  refine ⟨∑ j ∈ Finset.range (k + 1), (|Kv j| + |Ks j|), fun j hj X => ?_⟩
  have hjr : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  have hle : |Kv j| + |Ks j| ≤ ∑ j ∈ Finset.range (k + 1), (|Kv j| + |Ks j|) :=
    Finset.single_le_sum (f := fun j => |Kv j| + |Ks j|) (fun _ _ => by positivity) hjr
  have hj1 : 1 ≤ bracket X := one_le_bracket X
  have hp : bracket X ^ (-P.r + 1 - j) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hj1 (by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith [P.one_lt_r])
  have hp0 : 0 ≤ bracket X ^ (-P.r + 1 - j) := (Real.rpow_pos_of_pos (by linarith) _).le
  constructor
  · calc ‖iteratedFDeriv ℝ j (velField P.U) X‖ ≤ Kv j * bracket X ^ (-P.r + 1 - j) := hKv j X
      _ ≤ |Kv j| * 1 := mul_le_mul (le_abs_self _) hp hp0 (abs_nonneg _)
      _ ≤ _ := by linarith [abs_nonneg (Ks j)]
  · calc ‖iteratedFDeriv ℝ j (soundField P.C) X‖ ≤ Ks j * bracket X ^ (-P.r + 1 - j) := hKs j X
      _ ≤ |Ks j| * 1 := mul_le_mul (le_abs_self _) hp hp0 (abs_nonneg _)
      _ ≤ _ := by linarith [abs_nonneg (Kv j)]

/-- The norm of `(EuclideanSpace.proj a : R3 →L[ℝ] ℝ)` is bounded above by `1`. -/
theorem norm_proj_le (a : Fin 3) : ‖(EuclideanSpace.proj a : R3 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using PiLp.norm_apply_le v a

/-- The map `fun X => fderiv ℝ (velField P.U) X (e3 b) a` is smooth with uniformly bounded
derivatives of orders `0` through `k`. -/
theorem db_gU (k : ℕ) (a b : Fin 3) : DB 0 k fun X => fderiv ℝ (velField P.U) X (e3 b) a := by
  obtain ⟨KK, hKK⟩ := exists_profile_deriv_bounds P (k + 1)
  set L : (R3 →L[ℝ] R3) →L[ℝ] ℝ := (EuclideanSpace.proj a : R3 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ R3 (e3 b))
  have hL : ‖L‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    have h1 := norm_proj_le a
    have h2 : ‖ContinuousLinearMap.apply ℝ R3 (e3 b)‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => by
        rw [ContinuousLinearMap.apply_apply, mul_comm]; exact T.le_opNorm _).trans
        (by simp [e3])
    nlinarith [norm_nonneg (ContinuousLinearMap.apply ℝ R3 (e3 b))])
  refine ⟨KK, DBnd.comp_clm (P.contDiff_vel.fderiv_right (m := ∞) le_rfl) L hL
    fun j _ hj X => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact (hKK (j + 1) (by omega) X).1

/-- The map `fun X => fderiv ℝ (soundField P.C) X (e3 a)` is smooth with uniformly bounded
derivatives of orders `0` through `k`. -/
theorem db_dC (k : ℕ) (a : Fin 3) : DB 0 k fun X => fderiv ℝ (soundField P.C) X (e3 a) := by
  obtain ⟨KK, hKK⟩ := exists_profile_deriv_bounds P (k + 1)
  set L : (R3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e3 a)
  have hL : ‖L‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => by
      rw [ContinuousLinearMap.apply_apply, mul_comm]; exact T.le_opNorm _).trans (by simp [e3])
  refine ⟨KK, DBnd.comp_clm (P.contDiff_sound.fderiv_right (m := ∞) le_rfl) L hL
    fun j _ hj X => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact (hKK (j + 1) (by omega) X).2

/-- The map `fun X => velField P.U X a` is smooth with uniformly bounded derivatives of orders `0`
through `k`. -/
theorem db_vel (k : ℕ) (a : Fin 3) : DB 0 k fun X => velField P.U X a := by
  obtain ⟨KK, hKK⟩ := exists_profile_deriv_bounds P k
  exact ⟨KK, DBnd.comp_clm P.contDiff_vel (EuclideanSpace.proj a) (norm_proj_le a)
    fun j _ hj X => (hKK j hj X).1⟩

/-- `soundField P.C` is smooth with uniformly bounded derivatives of orders `0` through `k`. -/
theorem db_sound (k : ℕ) : DB 0 k (soundField P.C) := by
  obtain ⟨KK, hKK⟩ := exists_profile_deriv_bounds P k
  exact ⟨KK, P.contDiff_sound, fun j _ hj X => (hKK j hj X).2⟩

/-- `fun X : R3 => c * X a` is smooth with uniformly bounded derivatives of orders `1` through
`k`. -/
theorem db_coord (k : ℕ) (a : Fin 3) (c : ℝ) : DB 1 k fun X : R3 => c * X a := by
  set L : R3 →L[ℝ] ℝ := c • (EuclideanSpace.proj a : R3 →L[ℝ] ℝ)
  refine ⟨‖L‖, L.contDiff, fun j hj _ X => ?_⟩
  refine (norm_iteratedFDeriv_clm_le L j X).trans ?_
  have : gsq X ^ ((1 - (j : ℝ)) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_gsq X) (by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith)
  nlinarith [norm_nonneg L, (Real.rpow_pos_of_pos (gsq_pos X) ((1 - (j : ℝ)) / 2)).le]

/-- If `f` is smooth with uniformly bounded derivatives of orders `lo` through `k` and `lo ≤ lo'`,
then `f` is smooth with uniformly bounded derivatives of orders `lo'` through `k`. -/
theorem DB.lower {lo k : ℕ} {f : R3 → ℝ} (h : DB lo k f) {lo' : ℕ} (hlo : lo ≤ lo') :
    DB lo' k f :=
  let ⟨C, h1, h2⟩ := h; ⟨C, h1, fun j hj hjk X => h2 j (hlo.trans hj) hjk X⟩

/-- Matrices with entrywise derivative bounds. -/
theorem db_matOf {lo k : ℕ} {M : R3 → Fin 5 → Fin 5 → ℝ} (hM : ∀ i l, DB lo k fun X => M X i l) :
    ∃ C, ContDiff ℝ ∞ (fun X => matOf (M X)) ∧ ∀ j, lo ≤ j → j ≤ k → ∀ X,
      ‖iteratedFDeriv ℝ j (fun X => matOf (M X)) X‖ ≤ C := by
  choose C hC using hM
  refine ⟨∑ i, ∑ l, C i l, LinearStability.contDiff_matOf' fun i l => (hC i l).1, fun j h1 h2 X =>
      ?_⟩
  exact (LinearStability.norm_iteratedFDeriv_matOf_sum_le (fun i l => (hC i l).1) j X).trans
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => (hC i l).2 j h1 h2 X)


/-- The map `fun X => div3 (velField P.U) X` is smooth with uniformly bounded derivatives of
orders `0` through `k`. -/
theorem db_div (k : ℕ) : DB 0 k fun X => div3 (velField P.U) X := by
  refine ((db_gU P k 0 0).add (db_gU P k 1 1)).add (db_gU P k 2 2) |>.of_eq fun X => ?_
  simp [div3, Fin.sum_univ_three, e3]

/-- The map `fun X => aMat q (P.cx * X q + velField P.U X q) (soundField P.C X) i m` is smooth
with uniformly bounded derivatives of orders `1` through `k`. -/
theorem db_A (k : ℕ) (i m : Fin 5) (q : Fin 3) :
    DB 1 k fun X => aMat q (P.cx * X q + velField P.U X q) (soundField P.C X) i m := by
  have ha : DB 1 k fun X => P.cx * X q + velField P.U X q :=
    (db_coord k q P.cx).add ((db_vel P k q).lower (Nat.zero_le 1))
  have hc := (db_sound P k).lower (Nat.zero_le 1)
  unfold aMat
  split_ifs
  · exact ha.add hc
  · exact ha.of_eq fun X => by ring
  · exact hc.of_eq fun X => by ring
  · exact (DB.const 0).of_eq fun X => by ring

/-- The map `fun X => zEnt (limBg P) 0 X i m` is smooth with uniformly bounded derivatives of
orders `0` through `k`. -/
theorem db_Z (k : ℕ) (i m : Fin 5) : DB 0 k fun X => zEnt (limBg P) 0 X i m := by
  have hz : ∀ X, zMat (fun a b => fderiv ℝ (velField P.U) X (e3 b) a) (div3 (velField P.U) X) 0
      (fun a => fderiv ℝ (soundField P.C) X (e3 a)) (fun a => fderiv ℝ (soundField P.C) X (e3 a))
      1 (fun _ => 0) P.cv i m = zEnt (limBg P) 0 X i m := fun X => by
    simp only [zEnt, limBg_EC, limBg_EU]
    rw [show (limBg P).C X / (limBg P).Cs 0 X = 1 from div_self (P.soundField_pos X).ne']
    simp only [PiLp.zero_apply]
    rfl
  refine DB.of_eq ?_ hz
  have hd := db_div P k
  have hg := db_gU P k
  have hc := db_dC P k
  unfold zMat
  by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (m : ℕ) < 3 <;>
    simp only [hi, hj, dite_true, dite_false]
  · by_cases hij : i = m <;> simp only [hij, if_true, if_false]
    · exact (((DB.const _).sub (hd.const_mul _)).sub (DB.const 0)).sub (hg _ _)
    · exact (DB.const 0).sub (hg _ _)
  · by_cases hj3 : m = 3 <;> simp only [hj3, if_true, if_false]
    · exact (((hc _).const_mul (-2)).add (((hc _).const_mul (3 * 1))))
    · exact (hc _).const_mul (3 * 1)
  · by_cases hi3 : i = 3 <;> simp only [hi3, if_true, if_false]
    · exact (hc _).neg.sub ((DB.const 0).const_mul _)
    · exact (DB.const 0).const_mul _
  · by_cases hi3 : i = 3 <;> by_cases hj3 : m = 3 <;> simp only [hi3, hj3, if_true, if_false]
    · exact ((DB.const _).sub hd).sub ((DB.const 0).const_mul 2)
    · exact DB.const 0
    · exact (DB.const 0).const_mul 2
    · exact (DB.const _).sub hd

/-- The K5 hypotheses `Regular` and `CoeffBound` (order `k`) for `L_E`, from (3.1a). -/
theorem LEsys_regular_coeffBound (k : ℕ) :
    ∃ C : ℝ, (LEsys P).Regular C ∧ (∀ j, CoeffBound ((LEsys P).A j) k C) ∧
      CoeffBound (LEsys P).B k C := by
  have hA : ∀ q : Fin 3, ∃ C, ContDiff ℝ ∞ (fun X => matOf (fun i m =>
      aMat q (P.cx * X q + velField P.U X q) (soundField P.C X) i m)) ∧
      ∀ j, 1 ≤ j → j ≤ max k 1 → ∀ X, ‖iteratedFDeriv ℝ j (fun X => matOf (fun i m =>
        aMat q (P.cx * X q + velField P.U X q) (soundField P.C X) i m)) X‖ ≤ C :=
    fun q => db_matOf fun i m => db_A P (max k 1) i m q
  choose CA hcA hbA using hA
  obtain ⟨CB, hcB, hbB⟩ := db_matOf (lo := 0) (k := k) fun i m => db_Z P k i m
  set C := ∑ q, |CA q| + |CB|
  have hCA : ∀ q, CA q ≤ C := fun q => (le_abs_self _).trans (by
    have := Finset.single_le_sum (f := fun q => |CA q|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ q)
    have := abs_nonneg CB
    simp only [C]; linarith)
  have hCB : CB ≤ C := (le_abs_self _).trans (by
    have : 0 ≤ ∑ q, |CA q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [C]; linarith)
  have hC0 : 0 ≤ C := by
    have : 0 ≤ ∑ q, |CA q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have := abs_nonneg CB
    simp only [C]; linarith
  have hBeq : (LEsys P).B = fun X => -matOf (fun i m => zEnt (limBg P) 0 X i m) := rfl
  have hBn : ∀ j X, ‖iteratedFDeriv ℝ j (LEsys P).B X‖ =
      ‖iteratedFDeriv ℝ j (fun X => matOf (fun i m => zEnt (limBg P) 0 X i m)) X‖ := by
    intro j X
    rw [hBeq, show (fun X => -matOf (fun i m => zEnt (limBg P) 0 X i m)) =
      -(fun X => matOf (fun i m => zEnt (limBg P) 0 X i m)) from rfl, iteratedFDeriv_neg_apply,
      norm_neg]
  refine ⟨C, ⟨hC0, fun q X => ?_, fun X => ?_⟩,
    fun q => ⟨contDiff_infty.1 ((LEsys P).contDiff_A q) k,
      fun j h1 h2 X => (hbA q j h1 (h2.trans (le_max_left _ _)) X).trans (hCA q)⟩,
    ⟨contDiff_infty.1 (LEsys P).contDiff_B k, fun j h1 h2 X => by
      rw [hBn]; exact (hbB j (Nat.zero_le _) h2 X).trans hCB⟩⟩
  · rw [← norm_iteratedFDeriv_one]
    exact (hbA q 1 le_rfl (le_max_right _ _) X).trans (hCA q)
  · have := hBn 0 X
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at this
    rw [this]
    have h0 := hbB 0 le_rfl (Nat.zero_le _) X
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans hCB

/-- Compatibility of `⟨X⟩^η` with the linear growth of `Aₖ`: `|Aₖ||∇W| ≲ W` and
`|Aₖ||Dʲ log W| ≲ 1` (`1 ≤ j ≤ k + 1`). -/
theorem LEsys_weight (η : ℝ) (k : ℕ) :
    ∃ C : ℝ, (∀ j x, ‖(LEsys P).A j x‖ * ‖fderiv ℝ (ContinuousWeight.bracketRpow R3 η) x‖ ≤
        C * ContinuousWeight.bracketRpow R3 η x) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∀ l x,
        ‖(LEsys P).A l x‖ *
          ‖iteratedFDeriv ℝ j (fun y => Real.log (ContinuousWeight.bracketRpow R3 η y)) x‖ ≤
            C := by
  obtain ⟨KA, hKA, hA⟩ := exists_norm_LEsys_A_le P
  obtain ⟨C1, hC1⟩ := norm_iteratedFDeriv_gpow_le 1 (η / 2)
  have hL : ∀ j ∈ Finset.range (k + 2), ∃ C : ℝ, 1 ≤ j → ∀ x : R3,
      ‖iteratedFDeriv ℝ j (fun x => Real.log (gsq x)) x‖ ≤ C * gsq x ^ (-((j : ℝ) / 2)) :=
    fun j _ => if hj : 1 ≤ j then (norm_iteratedFDeriv_log_le j hj).imp fun _ h _ => h
      else ⟨0, fun h => absurd h hj⟩
  choose! CL hCL using hL
  set SL := ∑ j ∈ Finset.range (k + 2), |CL j|
  refine ⟨KA * |C1| + KA * (|η / 2| * SL), fun l x => ?_, fun j hj hjk l x => ?_⟩
  · have hw : ⇑(ContinuousWeight.bracketRpow R3 η) = fun X => gsq X ^ (η / 2) :=
      bracket_rpow_eq_gsq η
    rw [hw, ← norm_iteratedFDeriv_one]
    have h1 := hC1 x
    have hA' := hA l x
    have hg := gsq_pos x
    have hexp : gsq x ^ ((1 : ℝ) / 2) * gsq x ^ (η / 2 - ((1 : ℕ) : ℝ) / 2) = gsq x ^ (η / 2) := by
      rw [← Real.rpow_add hg]; congr 1; push_cast; ring
    have hp : 0 ≤ gsq x ^ (η / 2) := (Real.rpow_pos_of_pos hg _).le
    have hp2 : 0 ≤ gsq x ^ (η / 2 - ((1 : ℕ) : ℝ) / 2) := (Real.rpow_pos_of_pos hg _).le
    calc ‖(LEsys P).A l x‖ * ‖iteratedFDeriv ℝ 1 (fun X => gsq X ^ (η / 2)) x‖
        ≤ (KA * gsq x ^ ((1 : ℝ) / 2)) * (|C1| * gsq x ^ (η / 2 - ((1 : ℕ) : ℝ) / 2)) :=
          mul_le_mul hA' (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp2))
            (norm_nonneg _) (by positivity)
      _ = KA * |C1| * gsq x ^ (η / 2) := by rw [← hexp]; ring
      _ ≤ (KA * |C1| + KA * (|η / 2| * SL)) * gsq x ^ (η / 2) := by
          gcongr
          have : 0 ≤ SL := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have : 0 ≤ KA * (|η / 2| * SL) := by positivity
          linarith
  · have hw : (fun y => Real.log (ContinuousWeight.bracketRpow R3 η y)) =
        fun y => (η / 2) • Real.log (gsq y) := by
      funext y
      change Real.log (bracket y ^ η) = _
      rw [congrFun (bracket_rpow_eq_gsq η) y, Real.log_rpow (gsq_pos y), smul_eq_mul]
    rw [hw, iteratedFDeriv_const_smul_apply' ((contDiff_gsq.log fun y =>
      (gsq_pos y).ne').contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs]
    have hjr : j ∈ Finset.range (k + 2) := Finset.mem_range.2 (by omega)
    have h1 := hCL j hjr hj x
    have hg := gsq_pos x
    have hle : gsq x ^ ((1 : ℝ) / 2) * gsq x ^ (-((j : ℝ) / 2)) ≤ 1 := by
      rw [← Real.rpow_add hg]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_gsq x) (by
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        linarith)
    have hCj : |CL j| ≤ SL := Finset.single_le_sum (f := fun j => |CL j|)
      (fun _ _ => abs_nonneg _) hjr
    have hp : 0 ≤ gsq x ^ (-((j : ℝ) / 2)) := (Real.rpow_pos_of_pos hg _).le
    have hp1 : 0 ≤ gsq x ^ ((1 : ℝ) / 2) := (Real.rpow_pos_of_pos hg _).le
    have hb : ‖iteratedFDeriv ℝ j (fun x => Real.log (gsq x)) x‖ ≤
        SL * gsq x ^ (-((j : ℝ) / 2)) :=
      h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCj) hp)
    have hSL : 0 ≤ SL := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc ‖(LEsys P).A l x‖ * (|η / 2| * ‖iteratedFDeriv ℝ j (fun x => Real.log (gsq x)) x‖)
        ≤ (KA * gsq x ^ ((1 : ℝ) / 2)) * (|η / 2| * (SL * gsq x ^ (-((j : ℝ) / 2)))) :=
          mul_le_mul (hA l x) (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
            (by positivity) (by positivity)
      _ = KA * (|η / 2| * SL) * (gsq x ^ ((1 : ℝ) / 2) * gsq x ^ (-((j : ℝ) / 2))) := by ring
      _ ≤ KA * (|η / 2| * SL) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ KA * |C1| + KA * (|η / 2| * SL) := by
          have : 0 ≤ KA * |C1| := by positivity
          linarith

/-- **Generation of `L_E` in `Hᵏ_{⟨X⟩^η}(ℝ³; ℂ⁵)`** (K5 `exists_c0Semigroup_hkw`). -/
theorem exists_c0Semigroup_LE_hkw (k : ℕ) (η : ℝ) :
    ∃ (T : C0Semigroup ℂ
        (WeightedWkpSpace (volume : Measure R3) (ContinuousWeight.bracketRpow R3 η) 2 k St5))
      (M om : ℝ),
      T.generator = ((LEsys P).preOpHk k (ContinuousWeight.bracketRpow R3 η)).closure ∧
        T.IsBound M om := by
  obtain ⟨C1, hreg, hA, hB⟩ := LEsys_regular_coeffBound P k
  obtain ⟨C2, hW1, hW2⟩ := LEsys_weight P η k
  set C := max C1 C2
  have h1 : C1 ≤ C := le_max_left _ _
  have h2 : C2 ≤ C := le_max_right _ _
  refine (LEsys P).exists_c0Semigroup_hkw (HkWeighted.regular_mono hreg h1)
    (fun j => HkWeighted.coeffBound_mono (hA j) h1) (HkWeighted.coeffBound_mono hB h1)
    (ContinuousWeight.bracketRpow R3 η) (contDiff_bracketRpow η)
    (fun i _ => exists_norm_iteratedFDeriv_bracketRpow_le η i) (fun j x => (hW1 j x).trans ?_)
    (fun j hj hjk l x => (hW2 j hj hjk l x).trans h2)
  exact mul_le_mul_of_nonneg_right h2 (PDEResLib.bracket_rpow_pos x η).le

/-- **Finite-codimension stability of `L_E` in `Hᵏ_{⟨X⟩^η}`** (K5 `exists_stable_splitting_hkw`),
from the energy inequality `Re⟨L_E U, U⟩_{Hᵏ} ≤ −λ‖U‖²_{Hᵏ} + K‖χU‖²_{H^{k−1}}` on test fields. -/
theorem exists_stable_splitting_LE_hkw {k : ℕ} (hk : 1 ≤ k) (η : ℝ)
    (T : C0Semigroup ℂ
      (WeightedWkpSpace (volume : Measure R3) (ContinuousWeight.bracketRpow R3 η) 2 k St5))
    (hT : T.generator = ((LEsys P).preOpHk k (ContinuousWeight.bracketRpow R3 η)).closure)
    (χ : R3 → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ)
    {lam K : ℝ} (hK : 0 ≤ K)
    (hdiss : ∀ U : 𝓓((⊤ : Opens R3), St5),
      RCLike.re (hkInner k (ContinuousWeight.bracketRpow R3 η) (LE P (U : R3 → St5))
          (U : R3 → St5)) ≤
        -lam * hkNormSq k (ContinuousWeight.bracketRpow R3 η) (U : R3 → St5) +
          K * hkNormSq (k - 1) (ContinuousWeight.bracketRpow R3 η)
            (smulTest χ hχ.1 U : R3 → St5))
    {ω' : ℝ} (hω' : -lam < ω') :
    ∃ Q : WeightedWkpSpace (volume : Measure R3) (ContinuousWeight.bracketRpow R3 η) 2 k St5 →L[ℂ]
        WeightedWkpSpace (volume : Measure R3) (ContinuousWeight.bracketRpow R3 η) 2 k St5,
      Q * Q = Q ∧
      FiniteDimensional ℂ (LinearMap.range (Q :
        WeightedWkpSpace (volume : Measure R3) (ContinuousWeight.bracketRpow R3 η) 2 k St5 →ₗ[ℂ]
          WeightedWkpSpace (volume : Measure R3) (ContinuousWeight.bracketRpow R3 η) 2 k St5)) ∧
      (∀ t : ℝ, 0 ≤ t → Commute (T t) Q) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, Q x = 0 → ‖T t x‖ ≤ C * Real.exp (ω' * t) * ‖x‖) ∧
      (Spectral.spectrum T.generator ∩ {z : ℂ | ω' < z.re}).Finite := by
  refine (LEsys P).exists_stable_splitting_hkw hk (ContinuousWeight.bracketRpow R3 η) T hT χ hχ hK
    (fun U => ?_) hω'
  rw [LEsys_op]
  exact hdiss U

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
