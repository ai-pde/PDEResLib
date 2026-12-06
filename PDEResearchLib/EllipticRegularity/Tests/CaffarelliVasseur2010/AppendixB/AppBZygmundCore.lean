import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Zygmund's theorem in a real normed space (generic core)

Let `V` be a real normed space, `0 < γ`, and `g : V → ℝ` with
`|g(x + w) + g(x − w) − 2g(x)| ≤ M‖w‖^{1+γ}` whenever `‖x‖ + ‖w‖ ≤ ρ`, and `g` bounded on the
closed ball `B̄(0, ρ)`. Then there is a continuous linear `ℓ` with
`|g(v) − g(0) − ℓ v| ≤ M/(1 − 2^{−γ}) ‖v‖^{1+γ}` on `B̄(0, ρ)` (`exists_taylor`).

Proof: the dyadic quotients `D_k(v) = 2^k (g(2^{−k}v) − g(0))` satisfy
`|D_{k+1}(v) − D_k(v)| ≤ M‖v‖^{1+γ} 2^{−γk}` (a second difference centred at `2^{−k−1}v`), so they
converge geometrically to `L(v)`, with the Taylor bound at `k = 0`. `L` is additive because the
mixed difference `g(x+y) − g(x) − g(y) + g(0)` is a difference of two second differences centred at
`(x+y)/2`, hence `O((‖x‖+‖y‖)^{1+γ})`, and `L` is bounded on the ball, hence continuous and
`ℝ`-linear.

Globally (`exists_contDiffOn_one_and_fderiv_holder_of_isOpen`): if this holds around every point of
an open set `U` with uniform constants, then `f ∈ C¹(U)` with bounded, `γ`-Hölder `fderiv`.
-/

open Filter Topology Set Metric

noncomputable section

namespace CaffarelliVasseur2010.Zygmund

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An additive map `V → ℝ` that is bounded on a closed ball about `0` is continuous. -/
lemma continuous_addHom_of_bdd (A : V →+ ℝ) {ρ B : ℝ} (hρ : 0 < ρ)
    (hA : ∀ v, ‖v‖ ≤ ρ → |A v| ≤ B) : Continuous A := by
  refine continuous_of_continuousAt_zero A (Metric.continuousAt_iff.2 fun ε hε => ?_)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hA 0 (by simp [hρ.le]))
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hB hε.le) hn
  refine ⟨ρ / n, div_pos hρ hn0, fun {x} hx => ?_⟩
  rw [dist_zero_right, lt_div_iff₀ hn0] at hx
  have h1 := hA ((n : ℝ) • x) (by rw [norm_smul, Real.norm_natCast]; linarith)
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h1
  rw [dist_eq_norm, map_zero, sub_zero, Real.norm_eq_abs]
  have := (div_lt_iff₀ hε).1 hn
  nlinarith

/-- Dyadic scaling arithmetic: `2^k (r/2^{k+1})^{1+γ} ≤ r^{1+γ} (2^{−γ})^k`. -/
lemma scale_bound {γ r : ℝ} (hγ : 0 < γ) (hr : 0 ≤ r) (k : ℕ) :
    (2 : ℝ) ^ k * (r / 2 ^ (k + 1)) ^ (1 + γ) ≤ r ^ (1 + γ) * ((2 : ℝ) ^ (-γ)) ^ k := by
  have h2 : (0 : ℝ) < 2 := two_pos
  rw [Real.div_rpow hr (by positivity), ← Real.rpow_natCast 2 (k + 1), ← Real.rpow_mul h2.le,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) k, ← Real.rpow_mul h2.le, ← Real.rpow_natCast 2 k]
  calc (2 : ℝ) ^ (k : ℝ) * (r ^ (1 + γ) / 2 ^ (((k + 1 : ℕ) : ℝ) * (1 + γ)))
      = r ^ (1 + γ) * (2 ^ (k : ℝ) / 2 ^ (((k + 1 : ℕ) : ℝ) * (1 + γ))) := by ring
    _ = r ^ (1 + γ) * 2 ^ ((k : ℝ) - ((k + 1 : ℕ) : ℝ) * (1 + γ)) := by rw [Real.rpow_sub h2]
    _ ≤ r ^ (1 + γ) * 2 ^ (-γ * k) := by
        gcongr
        · exact one_le_two
        · push_cast; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- `2^{−γ} ∈ (0, 1)` for `γ > 0`. -/
lemma two_rpow_neg_lt_one {γ : ℝ} (hγ : 0 < γ) : (2 : ℝ) ^ (-γ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

/-- For every `r`, eventually `r / 2^k ≤ ρ`. -/
lemma exists_dyadic_small {ρ : ℝ} (hρ : 0 < ρ) (r : ℝ) : ∃ m : ℕ, ∀ k ≥ m, r / 2 ^ k ≤ ρ := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / ρ) one_lt_two
  refine ⟨m, fun k hk => ?_⟩
  have h1 : (2 : ℝ) ^ m ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
  rw [div_lt_iff₀ hρ] at hm
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Dyadic difference quotient `D_k(v) = 2^k (g(2^{−k} v) − g(0))`. -/
def dq (g : V → ℝ) (k : ℕ) (v : V) : ℝ := (2 : ℝ) ^ k * (g (((2 : ℝ) ^ k)⁻¹ • v) - g 0)

/-- Shifting the dyadic index: `D_{k+m}(v) = 2^m D_k(2^{−m} v)`. -/
lemma dq_shift (g : V → ℝ) (k m : ℕ) (v : V) :
    dq g (k + m) v = 2 ^ m * dq g k (((2 : ℝ) ^ m)⁻¹ • v) := by
  simp only [dq, smul_smul, ← mul_inv, ← pow_add]
  ring

/-- The limit `L(v) = lim_k D_k(v)` of the dyadic difference quotients. -/
def dlim (g : V → ℝ) (v : V) : ℝ := limUnder atTop fun k => dq g k v

section Pointwise

variable {g : V → ℝ} {ρ M γ : ℝ}

/-- Mixed differences are controlled by two second differences centred at `(x+y)/2`. -/
lemma mixed_bound (hM : 0 ≤ M) (hγ : 0 < γ)
    (hz : ∀ x w : V, ‖x‖ + ‖w‖ ≤ ρ → |g (x + w) + g (x - w) - 2 * g x| ≤ M * ‖w‖ ^ (1 + γ))
    {x y : V} (hxy : ‖x‖ + ‖y‖ ≤ ρ) :
    |g (x + y) - g x - g y + g 0| ≤ 2 * M * ((‖x‖ + ‖y‖) / 2) ^ (1 + γ) := by
  set m : V := (1 / 2 : ℝ) • (x + y)
  set d : V := (1 / 2 : ℝ) • (x - y)
  have hm : ‖m‖ ≤ (‖x‖ + ‖y‖) / 2 := by
    simp only [m, norm_smul]; norm_num; linarith [norm_add_le x y]
  have hd : ‖d‖ ≤ (‖x‖ + ‖y‖) / 2 := by
    simp only [d, norm_smul]; norm_num; linarith [norm_sub_le x y]
  have h1 := hz m m (by linarith)
  have h2 := hz m d (by linarith)
  have e1 : m + m = x + y := by simp only [m]; module
  have e2 : m + d = x := by simp only [m, d]; module
  have e3 : m - d = y := by simp only [m, d]; module
  rw [e1, sub_self] at h1
  rw [e2, e3] at h2
  have p1 : ‖m‖ ^ (1 + γ) ≤ ((‖x‖ + ‖y‖) / 2) ^ (1 + γ) :=
    Real.rpow_le_rpow (norm_nonneg _) hm (by linarith)
  have p2 : ‖d‖ ^ (1 + γ) ≤ ((‖x‖ + ‖y‖) / 2) ^ (1 + γ) :=
    Real.rpow_le_rpow (norm_nonneg _) hd (by linarith)
  have : g (x + y) - g x - g y + g 0 =
      (g (x + y) + g 0 - 2 * g m) - (g x + g y - 2 * g m) := by ring
  rw [this]
  calc _ ≤ |g (x + y) + g 0 - 2 * g m| + |g x + g y - 2 * g m| := abs_sub _ _
    _ ≤ M * ‖m‖ ^ (1 + γ) + M * ‖d‖ ^ (1 + γ) := add_le_add h1 h2
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left p1 hM, mul_le_mul_of_nonneg_left p2 hM]

/-- One dyadic step: `|D_{k+1}(v) − D_k(v)| ≤ M‖v‖^{1+γ} (2^{−γ})^k` for `‖v‖ ≤ ρ`. -/
lemma dq_step (hM : 0 ≤ M) (hγ : 0 < γ)
    (hz : ∀ x w : V, ‖x‖ + ‖w‖ ≤ ρ → |g (x + w) + g (x - w) - 2 * g x| ≤ M * ‖w‖ ^ (1 + γ))
    {v : V} (hv : ‖v‖ ≤ ρ) (k : ℕ) :
    |dq g (k + 1) v - dq g k v| ≤ M * ‖v‖ ^ (1 + γ) * ((2 : ℝ) ^ (-γ)) ^ k := by
  set w : V := ((2 : ℝ) ^ (k + 1))⁻¹ • v
  have hw2 : w + w = ((2 : ℝ) ^ k)⁻¹ • v := by
    simp only [w, ← two_smul ℝ, smul_smul, pow_succ]; congr 1; field_simp
  have hnw : ‖w‖ = ‖v‖ / 2 ^ (k + 1) := by
    simp only [w, norm_smul, norm_inv, norm_pow, Real.norm_two]; ring
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hw : ‖w‖ + ‖w‖ ≤ ρ := by
    rw [hnw, pow_succ]
    have : ‖v‖ / (2 ^ k * 2) + ‖v‖ / (2 ^ k * 2) = ‖v‖ / 2 ^ k := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  have h := hz w w hw
  rw [sub_self] at h
  have e : dq g (k + 1) v - dq g k v = -(2 ^ k * (g (w + w) + g 0 - 2 * g w)) := by
    have e1 : dq g (k + 1) v = 2 ^ (k + 1) * (g w - g 0) := rfl
    have e2 : dq g k v = 2 ^ k * (g (w + w) - g 0) := by rw [hw2]; rfl
    rw [e1, e2, pow_succ]; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
  calc (2 : ℝ) ^ k * |g (w + w) + g 0 - 2 * g w| ≤ 2 ^ k * (M * ‖w‖ ^ (1 + γ)) := by gcongr
    _ = M * (2 ^ k * (‖v‖ / 2 ^ (k + 1)) ^ (1 + γ)) := by rw [hnw]; ring
    _ ≤ M * (‖v‖ ^ (1 + γ) * ((2 : ℝ) ^ (-γ)) ^ k) :=
        mul_le_mul_of_nonneg_left (scale_bound hγ (norm_nonneg v) k) hM
    _ = _ := by ring

/-- On the ball, `D_k(v)` converges, with `|g(v) − g(0) − lim| ≤ M/(1 − 2^{−γ}) ‖v‖^{1+γ}`. -/
lemma dq_tendsto_ball (hM : 0 ≤ M) (hγ : 0 < γ)
    (hz : ∀ x w : V, ‖x‖ + ‖w‖ ≤ ρ → |g (x + w) + g (x - w) - 2 * g x| ≤ M * ‖w‖ ^ (1 + γ))
    {v : V} (hv : ‖v‖ ≤ ρ) :
    ∃ a, Tendsto (fun k => dq g k v) atTop (𝓝 a) ∧
      |g v - g 0 - a| ≤ M / (1 - (2 : ℝ) ^ (-γ)) * ‖v‖ ^ (1 + γ) := by
  have hstep : ∀ n, dist (dq g n v) (dq g (n + 1) v) ≤
      M * ‖v‖ ^ (1 + γ) * ((2 : ℝ) ^ (-γ)) ^ n := fun n => by
    rw [dist_comm, Real.dist_eq]; exact dq_step hM hγ hz hv n
  have hθ := two_rpow_neg_lt_one hγ
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hθ hstep)
  refine ⟨a, ha, ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto₀ _ _ hθ hstep ha
  rw [Real.dist_eq] at h
  have h0 : dq g 0 v = g v - g 0 := by simp [dq]
  rw [h0] at h
  calc _ ≤ M * ‖v‖ ^ (1 + γ) / (1 - (2 : ℝ) ^ (-γ)) := h
    _ = _ := by ring

/-- The dyadic quotients converge for every `v` (rescale into the ball). -/
lemma tendsto_dq (hρ : 0 < ρ) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hz : ∀ x w : V, ‖x‖ + ‖w‖ ≤ ρ → |g (x + w) + g (x - w) - 2 * g x| ≤ M * ‖w‖ ^ (1 + γ))
    (v : V) : Tendsto (fun k => dq g k v) atTop (𝓝 (dlim g v)) := by
  obtain ⟨m, hm⟩ := exists_dyadic_small hρ ‖v‖
  have hv : ‖((2 : ℝ) ^ m)⁻¹ • v‖ ≤ ρ := by
    rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_eq_div]; exact hm m le_rfl
  obtain ⟨a, ha, -⟩ := dq_tendsto_ball hM hγ hz hv
  have h : Tendsto (fun k => dq g (k + m) v) atTop (𝓝 (2 ^ m * a)) := by
    simp_rw [dq_shift]; exact ha.const_mul _
  exact tendsto_nhds_limUnder ⟨_, (tendsto_add_atTop_iff_nat m).1 h⟩

/-- Taylor bound for the limit `L = dlim g` on the ball. -/
lemma taylor_dlim (hρ : 0 < ρ) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hz : ∀ x w : V, ‖x‖ + ‖w‖ ≤ ρ → |g (x + w) + g (x - w) - 2 * g x| ≤ M * ‖w‖ ^ (1 + γ))
    {v : V} (hv : ‖v‖ ≤ ρ) :
    |g v - g 0 - dlim g v| ≤ M / (1 - (2 : ℝ) ^ (-γ)) * ‖v‖ ^ (1 + γ) := by
  obtain ⟨a, ha, h⟩ := dq_tendsto_ball hM hγ hz hv
  rwa [tendsto_nhds_unique (tendsto_dq hρ hM hγ hz v) ha]

/-- The limit `L = dlim g` is additive. -/
lemma dlim_add (hρ : 0 < ρ) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hz : ∀ x w : V, ‖x‖ + ‖w‖ ≤ ρ → |g (x + w) + g (x - w) - 2 * g x| ≤ M * ‖w‖ ^ (1 + γ))
    (a b : V) : dlim g (a + b) = dlim g a + dlim g b := by
  have hlim := ((tendsto_dq hρ hM hγ hz (a + b)).sub (tendsto_dq hρ hM hγ hz a)).sub
    (tendsto_dq hρ hM hγ hz b)
  set r := ‖a‖ + ‖b‖
  obtain ⟨m, hm⟩ := exists_dyadic_small hρ r
  have hθ := two_rpow_neg_lt_one hγ
  have h0 : Tendsto (fun k => dq g k (a + b) - dq g k a - dq g k b) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) hθ).const_mul (2 * M * r ^ (1 + γ))).trans (by simp))
    filter_upwards [eventually_ge_atTop m] with k hk
    set x : V := ((2 : ℝ) ^ k)⁻¹ • a
    set y : V := ((2 : ℝ) ^ k)⁻¹ • b
    have hxy : ‖x‖ + ‖y‖ = r / 2 ^ k := by
      simp only [x, y, r, norm_smul, norm_inv, norm_pow, Real.norm_two]; ring
    have e : dq g k (a + b) - dq g k a - dq g k b = 2 ^ k * (g (x + y) - g x - g y + g 0) := by
      simp only [dq, x, y, smul_add]; ring
    have hb := mixed_bound hM hγ hz (hxy ▸ hm k hk)
    rw [hxy, div_div, ← pow_succ] at hb
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    calc (2 : ℝ) ^ k * |g (x + y) - g x - g y + g 0|
        ≤ 2 ^ k * (2 * M * (r / 2 ^ (k + 1)) ^ (1 + γ)) := by gcongr
      _ = 2 * M * (2 ^ k * (r / 2 ^ (k + 1)) ^ (1 + γ)) := by ring
      _ ≤ 2 * M * (r ^ (1 + γ) * ((2 : ℝ) ^ (-γ)) ^ k) :=
          mul_le_mul_of_nonneg_left (scale_bound hγ (by positivity) k) (by positivity)
      _ = _ := by ring
  have := tendsto_nhds_unique hlim h0
  linarith

/-- **Pointwise Zygmund**: a first-order Taylor expansion with `O(‖v‖^{1+γ})` remainder. -/
theorem exists_taylor {B : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hz : ∀ x w : V, ‖x‖ + ‖w‖ ≤ ρ → |g (x + w) + g (x - w) - 2 * g x| ≤ M * ‖w‖ ^ (1 + γ))
    (hb : ∀ v : V, ‖v‖ ≤ ρ → |g v - g 0| ≤ B) :
    ∃ ℓ : V →L[ℝ] ℝ, ∀ v : V, ‖v‖ ≤ ρ →
      |g v - g 0 - ℓ v| ≤ M / (1 - (2 : ℝ) ^ (-γ)) * ‖v‖ ^ (1 + γ) := by
  let A : V →+ ℝ := AddMonoidHom.mk' (dlim g) (dlim_add hρ hM hγ hz)
  have hK : 0 ≤ M / (1 - (2 : ℝ) ^ (-γ)) :=
    div_nonneg hM (by linarith [two_rpow_neg_lt_one hγ])
  have hA : Continuous A := by
    refine continuous_addHom_of_bdd A hρ (B := B + M / (1 - (2 : ℝ) ^ (-γ)) * ρ ^ (1 + γ))
      fun v hv => ?_
    have h1 := taylor_dlim hρ hM hγ hz hv
    have h2 : ‖v‖ ^ (1 + γ) ≤ ρ ^ (1 + γ) := Real.rpow_le_rpow (norm_nonneg _) hv (by linarith)
    have h3 := hb v hv
    show |dlim g v| ≤ _
    have : dlim g v = (g v - g 0) - (g v - g 0 - dlim g v) := by ring
    rw [this]
    calc _ ≤ |g v - g 0| + |g v - g 0 - dlim g v| := abs_sub _ _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h2 hK]
  exact ⟨A.toRealLinearMap hA, fun v hv => taylor_dlim hρ hM hγ hz hv⟩

end Pointwise

section Global

variable {f : V → ℝ} {U : Set V} {ρ M B γ : ℝ}

omit [NormedSpace ℝ V] in
/-- `‖h‖^{1+γ} = o(h)` as `h → 0`, for `γ > 0`. -/
lemma isLittleO_norm_rpow (hγ : 0 < γ) :
    (fun h : V => ‖h‖ ^ (1 + γ)) =o[𝓝 0] fun h => h := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun h : V => ‖h‖ ^ γ) (𝓝 0) (𝓝 0) := by
    have := ((continuous_norm (E := V)).rpow_const fun _ => Or.inr hγ.le).tendsto 0
    simpa [Real.zero_rpow hγ.ne'] using this
  filter_upwards [ht.eventually (Iic_mem_nhds hc)] with h hh
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_add' (norm_nonneg h) (by linarith),
    Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg h)

/-- A first-order Taylor bound with `O(‖v‖^{1+γ})` remainder gives the Fréchet derivative. -/
lemma hasFDerivAt_of_taylor {p : V} {ℓ : V →L[ℝ] ℝ} {K : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (h : ∀ v : V, ‖v‖ ≤ ρ → |f (p + v) - f p - ℓ v| ≤ K * ‖v‖ ^ (1 + γ)) :
    HasFDerivAt f ℓ p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound K ?_).trans_isLittleO (isLittleO_norm_rpow hγ)
  filter_upwards [closedBall_mem_nhds (0 : V) hρ] with v hv
  rw [mem_closedBall, dist_zero_right] at hv
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact h v hv

/-- Two Taylor expansions at `p`, `q` with `2‖q − p‖ ≤ ρ` give
`‖ℓ_q − ℓ_p‖ ≤ 6K 2^γ ‖q − p‖^γ` (compare at scale `‖q − p‖`). -/
lemma norm_sub_le_of_taylor {p q : V} {ℓp ℓq : V →L[ℝ] ℝ} {K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hγ : 0 < γ)
    (hp : ∀ v : V, ‖v‖ ≤ ρ → |f (p + v) - f p - ℓp v| ≤ K * ‖v‖ ^ (1 + γ))
    (hq : ∀ v : V, ‖v‖ ≤ ρ → |f (q + v) - f q - ℓq v| ≤ K * ‖v‖ ^ (1 + γ))
    (hpq : 2 * ‖q - p‖ ≤ ρ) :
    ‖ℓq - ℓp‖ ≤ 6 * K * 2 ^ γ * ‖q - p‖ ^ γ := by
  set h := ‖q - p‖ with hh
  rcases (norm_nonneg (q - p)).eq_or_lt with h0 | hpos
  · have : q = p := by rw [← sub_eq_zero, ← norm_eq_zero]; exact h0.symm
    subst this
    simp only [(hasFDerivAt_of_taylor hρ hγ hq).unique (hasFDerivAt_of_taylor hρ hγ hp), sub_self,
      norm_zero]
    positivity
  have key : ∀ v ∈ closedBall (0 : V) h, ‖(ℓq - ℓp) v‖ ≤ 3 * K * (2 * h) ^ (1 + γ) := by
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    have hb : ‖q - p + v‖ ≤ 2 * h := (norm_add_le _ _).trans (by linarith)
    have h1 := hq v (by linarith)
    have h2 := hp (q - p + v) (by linarith)
    have h3 := hp (q - p) (by linarith)
    rw [show p + (q - p + v) = q + v by abel, map_add] at h2
    rw [show p + (q - p) = q by abel] at h3
    have r1 : ‖v‖ ^ (1 + γ) ≤ (2 * h) ^ (1 + γ) :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by linarith)
    have r2 : ‖q - p + v‖ ^ (1 + γ) ≤ (2 * h) ^ (1 + γ) :=
      Real.rpow_le_rpow (norm_nonneg _) hb (by linarith)
    have r3 : h ^ (1 + γ) ≤ (2 * h) ^ (1 + γ) :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by linarith)
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    have : ℓq v - ℓp v = (f (q + v) - f p - (ℓp (q - p) + ℓp v)) - (f q - f p - ℓp (q - p))
        - (f (q + v) - f q - ℓq v) := by ring
    rw [this]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left r1 hK, mul_le_mul_of_nonneg_left r2 hK,
      mul_le_mul_of_nonneg_left r3 hK]
  refine (ContinuousLinearMap.opNorm_bound_of_ball_bound hpos _ _ key).trans (le_of_eq ?_)
  rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow (by norm_num) hpos.le]
  field_simp
  ring

/-- **Zygmund's theorem** on an open set of a real normed space: uniform second-difference
bounds `O(‖w‖^{1+γ})` and uniform oscillation bounds on balls of radius `ρ` about the points of `U`
give `f ∈ C¹(U)` with bounded, `γ`-Hölder `fderiv`. -/
theorem exists_contDiffOn_one_and_fderiv_holder_of_isOpen (hU : IsOpen U) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hγ : 0 < γ) (hz : ∀ p ∈ U, ∀ x w : V, ‖x‖ + ‖w‖ ≤ ρ →
      |f (p + x + w) + f (p + x - w) - 2 * f (p + x)| ≤ M * ‖w‖ ^ (1 + γ))
    (hb : ∀ p ∈ U, ∀ v : V, ‖v‖ ≤ ρ → |f (p + v) - f p| ≤ B) :
    ∃ C, ContDiffOn ℝ 1 f U ∧ (∀ p ∈ U, ‖fderiv ℝ f p‖ ≤ C) ∧
      ∀ p ∈ U, ∀ q ∈ U, ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ C * dist p q ^ γ := by
  set K := M / (1 - (2 : ℝ) ^ (-γ))
  have hK : 0 ≤ K := div_nonneg hM (by linarith [two_rpow_neg_lt_one hγ])
  have hex : ∀ p ∈ U, ∃ ℓ : V →L[ℝ] ℝ, ∀ v : V, ‖v‖ ≤ ρ →
      |f (p + v) - f p - ℓ v| ≤ K * ‖v‖ ^ (1 + γ) := by
    intro p hp
    have := exists_taylor (g := fun v => f (p + v)) hρ hM hγ
      (fun x w hxw => by simpa only [add_assoc, add_sub_assoc] using hz p hp x w hxw)
      (fun v hv => by simpa only [add_zero] using hb p hp v hv)
    simpa only [add_zero] using this
  choose! ℓ hℓ using hex
  have hd : ∀ p ∈ U, HasFDerivAt f (ℓ p) p := fun p hp => hasFDerivAt_of_taylor hρ hγ (hℓ p hp)
  have hfd : ∀ p ∈ U, fderiv ℝ f p = ℓ p := fun p hp => (hd p hp).fderiv
  set C₀ := (B + K * ρ ^ (1 + γ)) / ρ
  have hn : ∀ p ∈ U, ‖ℓ p‖ ≤ C₀ := by
    intro p hp
    refine ContinuousLinearMap.opNorm_bound_of_ball_bound hρ _ (ℓ p) fun v hv => ?_
    rw [mem_closedBall, dist_zero_right] at hv
    have h1 := hℓ p hp v hv
    have h2 := hb p hp v hv
    have h3 : ‖v‖ ^ (1 + γ) ≤ ρ ^ (1 + γ) := Real.rpow_le_rpow (norm_nonneg _) hv (by linarith)
    rw [Real.norm_eq_abs]
    have : ℓ p v = (f (p + v) - f p) - (f (p + v) - f p - ℓ p v) := by ring
    rw [this]
    calc _ ≤ |f (p + v) - f p| + |f (p + v) - f p - ℓ p v| := abs_sub _ _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h3 hK]
  set C := max C₀ (max (6 * K * 2 ^ γ) (2 * C₀ * (2 / ρ) ^ γ))
  have hhol : ∀ p ∈ U, ∀ q ∈ U, ‖ℓ p - ℓ q‖ ≤ C * dist p q ^ γ := by
    intro p hp q hq
    rw [dist_eq_norm, norm_sub_rev (ℓ p), norm_sub_rev p q]
    have hpow : 0 ≤ ‖q - p‖ ^ γ := by positivity
    by_cases hnear : 2 * ‖q - p‖ ≤ ρ
    · calc _ ≤ 6 * K * 2 ^ γ * ‖q - p‖ ^ γ :=
            norm_sub_le_of_taylor hρ hK hγ (hℓ p hp) (hℓ q hq) hnear
        _ ≤ C * ‖q - p‖ ^ γ :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hpow
    · push Not at hnear
      have h1 : 1 ≤ (2 / ρ) ^ γ * ‖q - p‖ ^ γ := by
        rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact Real.one_le_rpow (by rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith) hγ.le
      have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (hn p hp)
      calc ‖ℓ q - ℓ p‖ ≤ ‖ℓ q‖ + ‖ℓ p‖ := norm_sub_le _ _
        _ ≤ 2 * C₀ := by linarith [hn p hp, hn q hq]
        _ ≤ 2 * C₀ * ((2 / ρ) ^ γ * ‖q - p‖ ^ γ) := le_mul_of_one_le_right (by positivity) h1
        _ = 2 * C₀ * (2 / ρ) ^ γ * ‖q - p‖ ^ γ := by ring
        _ ≤ C * ‖q - p‖ ^ γ :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hpow
  have hcont : ContinuousOn (fderiv ℝ f) U := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun q => C * dist q p ^ γ) (𝓝 p) (𝓝 0) := by
      have := (continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
        fun _ => Or.inr hγ.le)).tendsto p (f := fun q : V => C * dist q p ^ γ)
      simpa [Real.zero_rpow hγ.ne'] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hU.mem_nhds hp] with q hq
    rw [hfd q hq, hfd p hp]; exact hhol q hq p hp
  refine ⟨C, ?_, fun p hp => (hfd p hp).symm ▸ (hn p hp).trans (le_max_left _ _),
    fun p hp q hq => by rw [hfd p hp, hfd q hq]; exact hhol p hp q hq⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.2 hcont⟩

end Global

end CaffarelliVasseur2010.Zygmund
