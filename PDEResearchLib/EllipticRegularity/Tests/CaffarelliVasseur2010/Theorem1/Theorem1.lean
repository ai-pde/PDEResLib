import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Basic
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem1.Thm1Embedding
import PDEResearchLib.EllipticRegularity.Abstract.Iteration

/-!
# Caffarelli–Vasseur, Theorem 1: from `L²` to `L^∞`

If `θ` and `−θ` satisfy the level-set energy inequalities, then

  `sup_x |θ(T, x)| ≤ C* ‖θ(0)‖_{L²} / T^{N/2}`,  `T > 0`,

with `C* = C*(N, c)`. Proof (§2): De Giorgi iteration in time on the levels `C_k = M(1 − 2^{−k})`
and times `T_k = t₀(1 − 2^{−k})`, with the energy `U_k = sup_{t ≥ T_k} ∫ θ_k² + 2c ∫∫ [θ_k]²_{Ḣ^{1/2}}`,
the parabolic embedding `L^∞(L²) ∩ L²(Ḣ^{1/2}) ⊂ L^{2(N+1)/N}`, and scaling.

## Formal proof

We track the constants instead of rescaling. Fix `T > 0`, `M > 0`, and write `λₖ = M(1 − 2^{−k})`,
`τₖ = T(1 − 2^{−k})`. The energy (`Thm1_U`) is taken on the window `(τₖ, T]` only:
`Uₖ = sup_{t ∈ (τₖ, T]} ∫ (θ(t) − λₖ)₊² + c ∫_{τₖ}^T halfEnergy((θ(s) − λₖ)₊) ds`.

* **Averaging in time** (`Thm1_U_le`): the energy inequality from almost every
  `s ∈ (τₖ, τₖ₊₁)` gives `Uₖ₊₁ ≤ 2 ∫ (θ(s) − λₖ₊₁)₊²`, hence
  `Uₖ₊₁ ≤ 2^{k+2} T^{−1} ∫_{τₖ}^{τₖ₊₁} ∫ (θ − λₖ₊₁)₊²`;
* **Level gap** (`Thm1_sq_le_rpow`): `(θ − λₖ₊₁)₊² ≤ (2^{k+1}/M)^{2/N} (θ − λₖ)₊^{2+2/N}`;
* **Parabolic embedding** (`Thm1_parabolic`): `∫_{τₖ}^T ∫ (θ − λₖ)₊^{2+2/N} ≤ C Uₖ^{1/N} Uₖ / c`.

So `Uₖ₊₁ ≤ C₀ bᵏ Uₖ^{1+1/N}` with `C₀ = 4·2^{2/N} C / (c T M^{2/N})`, `b = 2^{1+2/N}`, and
`U₀ ≤ 2‖θ(0)‖₂²` (`t₁ = 0`). If `M² Tᴺ ≳ ‖θ(0)‖₂²`, then `Uₖ → 0`
(`EllipticRegularity.tendsto_zero_of_recurrence`), and `∫ (θ(T) − M)₊² ≤ Uₖ` forces `θ(T) ≤ M`
(`Thm1_ae_le`). The same for `−θ` gives Theorem 1 with `M = C* ‖θ(0)‖₂ T^{−N/2}`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Energies -/

/-- The energy `∫ (θ(t) − λ)₊²` at level `λ` and time `t`. -/
def Thm1_energy (θ : ℝ → E → ℝ) (lam t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (max (θ t x - lam) 0 ^ 2)

/-- The De Giorgi energy on the time window `(a, T]`:
`sup_{t ∈ (a, T]} ∫ (θ(t) − λ)₊² + c ∫_a^T halfEnergy((θ(s) − λ)₊) ds`. -/
def Thm1_U (c : ℝ) (θ : ℝ → E → ℝ) (lam a T : ℝ) : ℝ≥0∞ :=
  (⨆ t ∈ Set.Ioc a T, Thm1_energy θ lam t) +
    ENNReal.ofReal c * ∫⁻ s in Set.Ioc a T, halfEnergy (fun x => max (θ s x - lam) 0)

/-- **Energy from a starting time**: if the level-set inequality holds from `s ≤ a` to every later
time, then `U(a, T) ≤ 2 ∫ (θ(s) − λ)₊²`. -/
theorem Thm1_U_le {c : ℝ} {θ : ℝ → E → ℝ} {lam s a T : ℝ} (hsa : s ≤ a)
    (h : ∀ t, s < t → LevelSetEnergyAt c θ lam s t) :
    Thm1_U c θ lam a T ≤ 2 * Thm1_energy θ lam s := by
  rw [two_mul]
  refine add_le_add (iSup₂_le fun t ht => le_trans le_self_add (h t (hsa.trans_lt ht.1))) ?_
  rcases lt_or_ge s T with hsT | hTs
  · refine le_trans ?_ (le_trans le_add_self (h T hsT))
    gcongr
  · rw [Set.Ioc_eq_empty (not_lt.2 (hTs.trans hsa)), Measure.restrict_empty, lintegral_zero_measure,
      mul_zero]
    exact zero_le

/-- `(v − λ)₊² ≤ v²` for `λ ≥ 0`. -/
theorem Thm1_max_sub_sq_le {v lam : ℝ} (hlam : 0 ≤ lam) : max (v - lam) 0 ^ 2 ≤ v ^ 2 := by
  rcases le_total (v - lam) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg v
  · rw [max_eq_left h]; exact pow_le_pow_left₀ h (by linarith) 2

/-- **Initial energy**: `∫ (θ(0) − λ)₊² ≤ ‖θ(0)‖₂²` for `λ ≥ 0`. -/
theorem Thm1_energy_zero_le (θ : ℝ → E → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Thm1_energy θ lam 0 ≤ eLpNorm (θ 0) 2 volume ^ 2 := by
  have h := PDEResLib.eLpNorm_rpow_toReal_eq_lintegral (ν := volume) (f := θ 0) two_ne_zero
    ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  rw [h]
  refine lintegral_mono fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  exact ENNReal.ofReal_le_ofReal (Thm1_max_sub_sq_le hlam)

/-- **Zero energy above a level**: `∫ (θ(T) − M)₊² = 0` gives `θ(T) ≤ M` a.e. -/
theorem Thm1_ae_le_of_energy_eq_zero {θ : ℝ → E → ℝ} {M T : ℝ} (hm : Measurable (θ T))
    (h : Thm1_energy θ M T = 0) : ∀ᵐ x, θ T x ≤ M := by
  have hmeas : Measurable fun x => ENNReal.ofReal (max (θ T x - M) 0 ^ 2) :=
    (((hm.sub_const M).max measurable_const).pow_const 2).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 h] with x hx
  have : max (θ T x - M) 0 ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
  have : max (θ T x - M) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  linarith [le_max_left (θ T x - M) 0]

/-- **Level gap**: for `δ > 0`, `κ ≥ 0`, `(v − (λ + δ))₊² ≤ δ^{−κ} |(v − λ)₊|^{2+κ}`. -/
theorem Thm1_sq_le_rpow {v lam δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ) :
    max (v - (lam + δ)) 0 ^ 2 ≤ δ ^ (-κ) * |max (v - lam) 0| ^ (2 + κ) := by
  rcases le_total (v - (lam + δ)) 0 with h | h
  · rw [max_eq_right h]; norm_num; positivity
  set w := v - lam
  have hw : δ ≤ w := by simp only [w]; linarith
  have hw0 : 0 < w := hδ.trans_le hw
  rw [max_eq_left h, max_eq_left hw0.le, abs_of_pos hw0, Real.rpow_add hw0, Real.rpow_two]
  calc (v - (lam + δ)) ^ 2 ≤ w ^ 2 * 1 := by
        rw [mul_one]; exact pow_le_pow_left₀ h (by simp only [w]; linarith) 2
    _ ≤ w ^ 2 * (w / δ) ^ κ := by
        gcongr; exact Real.one_le_rpow ((one_le_div hδ).2 hw) hκ
    _ = δ ^ (-κ) * (w ^ 2 * w ^ κ) := by
        rw [Real.div_rpow hw0.le hδ.le, Real.rpow_neg hδ.le]; ring

/-! ### One step of the iteration -/

/-- **One De Giorgi step in time**: for levels `0 ≤ λ' < λ` and times `0 ≤ a < a' ≤ T`,
`U(λ, a') ≤ 2 (λ − λ')^{−2/N} (C/c) (a' − a)^{−1} U(λ', a)^{1+1/N}`, where `C` is the constant of
the parabolic embedding `hpar`. -/
theorem Thm1_step (hN : 0 < N) {c Ce : ℝ} (hc : 0 < c) (hCe : 0 < Ce)
    (hpar : ∀ (f : ℝ → E → ℝ) (I : Set ℝ), MeasurableSet I → ∀ A : ℝ≥0∞, A ≠ ⊤ →
      (∀ s ∈ I, Measurable (f s)) → (∀ s ∈ I, ∫⁻ x, ENNReal.ofReal (f s x ^ 2) ≤ A) →
      ∫⁻ s in I, ∫⁻ x, ENNReal.ofReal (|f s x| ^ (2 + 2 / (N : ℝ))) ≤
        ENNReal.ofReal Ce * A ^ (1 / (N : ℝ)) * ∫⁻ s in I, halfEnergy (f s))
    {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ)) (hθ : LevelSetEnergy c θ)
    {lam' lam a a' T : ℝ} (hlam' : 0 ≤ lam') (hlam : lam' < lam) (ha : 0 ≤ a) (haa : a < a')
    (haT : a' ≤ T) (hfin : Thm1_U c θ lam' a T ≠ ⊤) :
    Thm1_U c θ lam a' T ≤ ENNReal.ofReal (2 * (lam - lam') ^ (-(2 / (N : ℝ))) * (Ce / c) / (a' - a)) *
      Thm1_U c θ lam' a T ^ (1 + 1 / (N : ℝ)) := by
  set U' := Thm1_U c θ lam' a T
  set δ := lam - lam'
  have hδ : 0 < δ := sub_pos.2 hlam
  have hg : 0 < a' - a := sub_pos.2 haa
  have hκ : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
  -- averaging the energy inequality over `s ∈ (a, a')`
  have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo a a'),
      Thm1_U c θ lam a' T ≤ 2 * Thm1_energy θ lam s := by
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (show Set.Ioo a a' ⊆ Set.Ioi 0 from fun s hs => ha.trans_lt hs.1)
      (hθ lam (hlam'.trans hlam.le)).2
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with s hs hs'
    exact Thm1_U_le hs'.2.le hs
  have hA : Thm1_U c θ lam a' T * ENNReal.ofReal (a' - a) ≤
      2 * ∫⁻ s in Set.Ioo a a', Thm1_energy θ lam s := by
    calc Thm1_U c θ lam a' T * ENNReal.ofReal (a' - a)
        = ∫⁻ _ in Set.Ioo a a', Thm1_U c θ lam a' T := by rw [setLIntegral_const, Real.volume_Ioo]
      _ ≤ ∫⁻ s in Set.Ioo a a', 2 * Thm1_energy θ lam s := lintegral_mono_ae hae
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofNat_ne_top
  -- the level gap
  have hB : ∫⁻ s in Set.Ioo a a', Thm1_energy θ lam s ≤ ENNReal.ofReal (δ ^ (-(2 / (N : ℝ)))) *
      ∫⁻ s in Set.Ioc a T, ∫⁻ x, ENNReal.ofReal (|max (θ s x - lam') 0| ^ (2 + 2 / (N : ℝ))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono fun s => ?_)
      (lintegral_mono_set (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right haT)))
    rw [Thm1_energy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Thm1_sq_le_rpow (v := θ s x) (lam := lam') hδ hκ
    rwa [show lam' + δ = lam by ring] at h
  -- the parabolic embedding at level `λ'`
  have hC : ∫⁻ s in Set.Ioc a T, ∫⁻ x, ENNReal.ofReal (|max (θ s x - lam') 0| ^ (2 + 2 / (N : ℝ)))
      ≤ ENNReal.ofReal (Ce / c) * U' ^ (1 + 1 / (N : ℝ)) := by
    refine (hpar (fun s x => max (θ s x - lam') 0) (Set.Ioc a T) measurableSet_Ioc U' hfin
      (fun s _ => (hθm.of_uncurry_left.sub_const _).max measurable_const)
      (fun s hs => le_trans (le_iSup₂ (f := fun t _ => Thm1_energy θ lam' t) s hs)
        le_self_add)).trans ?_
    have hH : ENNReal.ofReal c *
        ∫⁻ s in Set.Ioc a T, halfEnergy (fun x => max (θ s x - lam') 0) ≤ U' := le_add_self
    have e : ENNReal.ofReal Ce = ENNReal.ofReal (Ce / c) * ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hc.ne']
    rw [e, ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity), ENNReal.rpow_one]
    calc ENNReal.ofReal (Ce / c) * ENNReal.ofReal c * U' ^ (1 / (N : ℝ)) *
          ∫⁻ s in Set.Ioc a T, halfEnergy (fun x => max (θ s x - lam') 0)
        = ENNReal.ofReal (Ce / c) * U' ^ (1 / (N : ℝ)) * (ENNReal.ofReal c *
          ∫⁻ s in Set.Ioc a T, halfEnergy (fun x => max (θ s x - lam') 0)) := by ring
      _ ≤ ENNReal.ofReal (Ce / c) * U' ^ (1 / (N : ℝ)) * U' := by gcongr
      _ = _ := by ring
  -- combine and divide by `a' − a`
  calc Thm1_U c θ lam a' T
      = Thm1_U c θ lam a' T * ENNReal.ofReal (a' - a) * ENNReal.ofReal (a' - a)⁻¹ := by
        rw [mul_assoc, ← ENNReal.ofReal_mul hg.le, mul_inv_cancel₀ hg.ne', ENNReal.ofReal_one,
          mul_one]
    _ ≤ 2 * (ENNReal.ofReal (δ ^ (-(2 / (N : ℝ)))) *
          (ENNReal.ofReal (Ce / c) * U' ^ (1 + 1 / (N : ℝ)))) * ENNReal.ofReal (a' - a)⁻¹ := by
        refine mul_le_mul_left (hA.trans ?_) _
        gcongr
        exact hB.trans (by gcongr)
    _ = _ := by
        rw [div_eq_mul_inv (2 * δ ^ (-(2 / (N : ℝ))) * (Ce / c)) (a' - a),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-! ### The iteration -/

/-- `((2^{k+1})⁻¹ x)`-type gap: `(M (2^{k+1})⁻¹)^{−κ} = (M^κ)⁻¹ (2^κ)^{k+1}` for `M > 0`. -/
theorem Thm1_rpow_gap {M κ : ℝ} (hM : 0 < M) (k : ℕ) :
    (M * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-κ) = (M ^ κ)⁻¹ * ((2 : ℝ) ^ κ) ^ (k + 1) := by
  rw [Real.rpow_neg (by positivity), Real.mul_rpow hM.le (by positivity),
    Real.inv_rpow (by positivity), mul_inv, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  ring_nf

/-- **Theorem 1 at a fixed level**: there is `K = K(N, c)` such that `θ(T) ≤ M` a.e. whenever
`K ‖θ(0)‖₂² ≤ M² Tᴺ` (`M, T > 0`). -/
theorem Thm1_ae_le (hN : 0 < N) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ → E → ℝ, Measurable (Function.uncurry θ) → LevelSetEnergy c θ →
      ∀ T : ℝ, 0 < T → ∀ M : ℝ, 0 < M → eLpNorm (θ 0) 2 volume ≠ ⊤ →
      K * (eLpNorm (θ 0) 2 volume).toReal ^ 2 ≤ M ^ 2 * T ^ N → ∀ᵐ x, θ T x ≤ M := by
  obtain ⟨Ce, hCe, hpar⟩ := Thm1_parabolic hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set κ : ℝ := 2 / (N : ℝ)
  set ε : ℝ := 1 / (N : ℝ)
  have hε : 0 < ε := by positivity
  set b : ℝ := 2 * 2 ^ κ
  have hb : 1 < b := by
    have : (1 : ℝ) ≤ 2 ^ κ := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  set A : ℝ := 4 * 2 ^ κ * Ce / c
  have hA : 0 < A := by positivity
  refine ⟨2 * A ^ N * b ^ (N ^ 2), by positivity, fun θ hθm hθ T hT M hM hfin hK => ?_⟩
  set n₀ := (eLpNorm (θ 0) 2 volume).toReal
  have hn₀ : eLpNorm (θ 0) 2 volume ^ 2 = ENNReal.ofReal (n₀ ^ 2) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  -- levels `λₖ = M(1 − 2^{−k})`, times `τₖ = T(1 − 2^{−k})`, energies `Uₖ`
  set lam : ℕ → ℝ := fun k => M * (1 - ((2 : ℝ) ^ k)⁻¹)
  set τ : ℕ → ℝ := fun k => T * (1 - ((2 : ℝ) ^ k)⁻¹)
  set U : ℕ → ℝ≥0∞ := fun k => Thm1_U c θ (lam k) (τ k) T
  have hinv : ∀ k : ℕ, 0 < ((2 : ℝ) ^ k)⁻¹ ∧ ((2 : ℝ) ^ k)⁻¹ ≤ 1 := fun k =>
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => mul_nonneg hM.le (by linarith [hinv k])
  have hlamM : ∀ k, lam k ≤ M := fun k => by
    simp only [lam]; nlinarith [hinv k]
  have hτ0 : ∀ k, 0 ≤ τ k := fun k => mul_nonneg hT.le (by linarith [hinv k])
  have hτT : ∀ k, τ k < T := fun k => by
    simp only [τ]; nlinarith [hinv k]
  have hgap : ∀ (X : ℝ) (k : ℕ), X * (1 - ((2 : ℝ) ^ (k + 1))⁻¹) - X * (1 - ((2 : ℝ) ^ k)⁻¹) =
      X * ((2 : ℝ) ^ (k + 1))⁻¹ := fun X k => by rw [pow_succ]; field_simp; ring
  -- `Uₖ ≤ 2 ‖θ(0)‖₂²`
  have hUle : ∀ k, U k ≤ 2 * ENNReal.ofReal (n₀ ^ 2) := fun k =>
    (Thm1_U_le (hτ0 k) ((hθ _ (hlam0 k)).1)).trans
      (by rw [← hn₀]; gcongr; exact Thm1_energy_zero_le θ (hlam0 k))
  have hUfin : ∀ k, U k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) (hUle k)
  -- the recurrence `U_{k+1} ≤ C₀ bᵏ U_k^{1+ε}`
  set C₀ : ℝ := A / (T * M ^ κ)
  have hC₀ : 0 < C₀ := by positivity
  have hrecE : ∀ k : ℕ, U (k + 1) ≤ ENNReal.ofReal (C₀ * b ^ k) * U k ^ (1 + ε) := fun k => by
    have hstep := Thm1_step hN hc hCe hpar hθm hθ (lam' := lam k) (lam := lam (k + 1))
      (a := τ k) (a' := τ (k + 1)) (T := T) (hlam0 k)
      (by simp only [lam]; nlinarith [hinv (k + 1), hgap M k])
      (hτ0 k) (by simp only [τ]; nlinarith [hinv (k + 1), hgap T k]) (hτT (k + 1)).le (hUfin k)
    refine hstep.trans_eq ?_
    congr 2
    simp only [lam, τ]
    rw [hgap M k, hgap T k, Thm1_rpow_gap hM]
    simp only [C₀, A, b, pow_succ, mul_pow]
    field_simp
    ring
  -- the real sequence `Yₖ = Uₖ`
  set Y : ℕ → ℝ := fun k => (U k).toReal
  have hrec : ∀ k : ℕ, Y (k + 1) ≤ C₀ * b ^ k * Y k ^ (1 + ε) := fun k => by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hUfin k))) (hrecE k)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow] at h
  have hinit : Y 0 ≤ C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2) := by
    have hY0 : Y 0 ≤ 2 * n₀ ^ 2 := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
        (hUle 0)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h
    have e1 : -1 / ε = -((N : ℕ) : ℝ) := by simp only [ε]; field_simp
    have e2 : -1 / ε ^ 2 = -(((N ^ 2 : ℕ)) : ℝ) := by simp only [ε]; push_cast; field_simp
    have e3 : (M ^ κ) ^ N = M ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le, show κ * (N : ℝ) = 2 by simp only [κ]; field_simp,
        Real.rpow_two]
    rw [e1, e2, Real.rpow_neg hC₀.le, Real.rpow_neg (by positivity), Real.rpow_natCast,
      Real.rpow_natCast]
    simp only [C₀]
    rw [div_pow, mul_pow, e3, inv_div, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    calc Y 0 * (A ^ N * b ^ (N ^ 2)) ≤ 2 * n₀ ^ 2 * (A ^ N * b ^ (N ^ 2)) := by gcongr
      _ = 2 * A ^ N * b ^ (N ^ 2) * n₀ ^ 2 := by ring
      _ ≤ M ^ 2 * T ^ N := hK
      _ = _ := by ring
  have hY : Tendsto Y atTop (𝓝 0) := EllipticRegularity.tendsto_zero_of_recurrence hC₀ hb hε
    (fun k => ENNReal.toReal_nonneg) hrec hinit
  -- `∫ (θ(T) − M)₊² ≤ Uₖ → 0`
  have hEU : ∀ k, Thm1_energy θ M T ≤ U k := fun k => by
    refine le_trans ?_ (le_trans (le_iSup₂ (f := fun t _ => Thm1_energy θ (lam k) t) T
      ⟨hτT k, le_rfl⟩) le_self_add)
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith [hlamM k]) le_rfl) 2
  have hE0 : (Thm1_energy θ M T).toReal ≤ 0 :=
    ge_of_tendsto' hY fun k => ENNReal.toReal_mono (hUfin k) (hEU k)
  have hE : Thm1_energy θ M T = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hE0 ENNReal.toReal_nonneg) with h | h
    · exact h
    · exact absurd h (ne_top_of_le_ne_top (hUfin 0) (hEU 0))
  exact Thm1_ae_le_of_energy_eq_zero hθm.of_uncurry_left hE

/-! ### Theorem 1 -/

variable (N) in
/-- **Theorem 1** (Caffarelli–Vasseur): `L²` to `L^∞`. -/
theorem theorem1 (hN : 0 < N) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ → E → ℝ, Measurable (Function.uncurry θ) →
      LevelSetEnergy c θ → LevelSetEnergy c (fun t x => -θ t x) →
      ∀ T : ℝ, 0 < T → ∀ᵐ x, ENNReal.ofReal |θ T x| ≤
        ENNReal.ofReal (C * T ^ (-((N : ℝ) / 2))) * eLpNorm (θ 0) 2 volume := by
  obtain ⟨K, hK, hmain⟩ := Thm1_ae_le hN hc
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, fun θ hθm hθ hθ' T hT => ?_⟩
  have hTN : 0 < T ^ (-((N : ℝ) / 2)) := Real.rpow_pos_of_pos hT _
  rcases eq_or_ne (eLpNorm (θ 0) 2 volume) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact ae_of_all _ fun _ => le_top
  have hθm' : Measurable (Function.uncurry fun t x => -θ t x) := hθm.neg
  have hneg : eLpNorm (fun x => -θ 0 x) 2 volume = eLpNorm (θ 0) 2 volume :=
    eLpNorm_neg (θ 0) 2 volume
  set n₀ := (eLpNorm (θ 0) 2 volume).toReal
  rcases (ENNReal.toReal_nonneg : 0 ≤ n₀).eq_or_lt with hn0 | hn0
  · -- `θ(0) = 0`: the energy at level `0` vanishes at time `T`, for `θ` and `−θ`
    have h0 : eLpNorm (θ 0) 2 volume = 0 := by
      rw [← ENNReal.ofReal_toReal hfin, ← hn0, ENNReal.ofReal_zero]
    have hz : ∀ φ : ℝ → E → ℝ, Measurable (Function.uncurry φ) → LevelSetEnergy c φ →
        eLpNorm (φ 0) 2 volume = 0 → ∀ᵐ x, φ T x ≤ 0 := fun φ hm hφ hφ0 =>
      Thm1_ae_le_of_energy_eq_zero hm.of_uncurry_left (le_antisymm ((le_self_add.trans
        ((hφ 0 le_rfl).1 T hT)).trans ((Thm1_energy_zero_le φ le_rfl).trans
          (by rw [hφ0]; simp))) zero_le)
    filter_upwards [hz θ hθm hθ h0, hz _ hθm' hθ' (hneg.trans h0)] with x h1 h2
    rw [show θ T x = 0 by linarith]
    simp
  -- `M = √K ‖θ(0)‖₂ T^{−N/2}` satisfies `K ‖θ(0)‖₂² ≤ M² Tᴺ`
  set M := Real.sqrt K * T ^ (-((N : ℝ) / 2)) * n₀
  have hM : 0 < M := by positivity
  have hKM : K * n₀ ^ 2 ≤ M ^ 2 * T ^ N := by
    have hT1 : (T ^ (-((N : ℝ) / 2))) ^ 2 * T ^ N = 1 := by
      rw [← Real.rpow_natCast T N, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hT.le,
        ← Real.rpow_add hT]
      norm_num
    refine le_of_eq ?_
    calc K * n₀ ^ 2 = Real.sqrt K ^ 2 * ((T ^ (-((N : ℝ) / 2))) ^ 2 * T ^ N) * n₀ ^ 2 := by
          rw [hT1, Real.sq_sqrt hK.le, mul_one]
      _ = M ^ 2 * T ^ N := by simp only [M]; ring
  have hKM' : K * (eLpNorm (fun x => -θ 0 x) 2 volume).toReal ^ 2 ≤ M ^ 2 * T ^ N := by
    rw [hneg]; exact hKM
  filter_upwards [hmain θ hθm hθ T hT M hM hfin hKM,
    hmain _ hθm' hθ' T hT M hM (hneg ▸ hfin) hKM'] with x h1 h2
  calc ENNReal.ofReal |θ T x| ≤ ENNReal.ofReal M :=
        ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, h1⟩)
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]

end CaffarelliVasseur2010
