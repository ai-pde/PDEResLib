import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.MacroProduct
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Sobolev
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpCauchyLimit
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence
import PDEResearchLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Lemma 6.1 on the macroscopic Sobolev domain

Lemma 6.1 of the paper (p. 991): for `N ≥ 3` and `|α| ≤ N`,
`‖∂^α(A²)‖_{L²(ℝ³)} ≲ ‖∇_x A‖_{H^{N−1}} ‖A‖_{H^{N−1}}`. `MacroProduct` proves it for smooth
compactly supported functions. This file extends it to every `A ∈ H^N(ℝ³)` given by its weak
derivatives: approximate `A` by test functions in all partial derivatives up to order `N`, show that
the derivatives of the squares form a Cauchy sequence (by the difference-of-squares factorization
and the smooth estimate), and identify the limits as the weak derivatives of `A²`.

## Main results

* `exists_testFunction_spatialPartials`: smooth compact approximation in all partials.
* `eLpNorm_multiDeriv_square_sub_le`, `ae_eq_square_of_tendsto_eLpNorm`: the Cauchy argument and the
  identification of the limit.
* `exists_weakPartialDeriv_square_le`: Lemma 6.1 for a real coefficient in `H^N(ℝ³)`.
* `exists_weakPartialDeriv_productTerm_le`: the bound for each term of the Leibniz expansion.
-/

open Filter MeasureTheory PDEResLib Set MultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Three-coordinate derivative multi-indices. -/
local notation "A" => Fin 3 → ℕ
/-- Local notation for `weakPartialDeriv (volume : Measure V) (⊤ : Opens V)`. -/
local notation "Wkd" => weakPartialDeriv (volume : Measure V) (⊤ : Opens V)

/-- A classical multi-index derivative is an iterated Fréchet derivative along coordinate vectors.
-/
private theorem multiDeriv_eq_iterated {f : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (t : Fin j → Fin 3) :
    multiDeriv (multiIndexOf t) f =
      fun x => iteratedFDeriv ℝ j f x (fun i => EuclideanSpace.single (t i) 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [← Fin.cons_self_tail t, multiIndexOf_cons, multiDeriv_add_single hf, ih]
    funext x
    change fderiv ℝ _ x (EuclideanSpace.single (t 0) 1) = _
    rw [← iteratedFDeriv_succ_apply_cons
      ((hf.differentiable_iteratedFDeriv (m := j) (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j))) x)]
    congr 1
    funext i
    refine Fin.cases ?_ (fun a => ?_) i <;> simp

/-- Classical multi-index derivatives are additive and respect differences. -/
private theorem multiDeriv_add_sub {f g : V → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : A) :
    multiDeriv a (f + g) = multiDeriv a f + multiDeriv a g ∧
      multiDeriv a (f - g) = multiDeriv a f - multiDeriv a g := by
  let j := ∑ i, a i
  let t := multiIndexTuple a
  have ha : multiIndexOf t = a := multiIndexOf_multiIndexTuple a
  rw [← ha, multiDeriv_eq_iterated (f := f + g) (hf.add hg),
    multiDeriv_eq_iterated (f := f - g) (hf.sub hg),
    multiDeriv_eq_iterated hf, multiDeriv_eq_iterated hg]
  have hf' : ContDiff ℝ j f := hf.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  have hg' : ContDiff ℝ j g := hg.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  constructor
  · rw [iteratedFDeriv_add hf' hg']
    rfl
  · rw [iteratedFDeriv_sub hf' hg']
    rfl

/-- Smooth compact approximation in every spatial partial derivative of
an integer Sobolev function. -/
theorem exists_testFunction_spatialPartials {N : ℕ} {f : V → ℝ}
    (hf : MemWkp volume ⊤ 2 N f) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens V), ℝ), ∀ a : A, order a ≤ N →
      Tendsto (fun n => eLpNorm (multiDeriv a (φ n) - Wkd a f) 2 volume) atTop (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := hf.exists_testFunction_tendsto (by norm_num) (by norm_num)
  refine ⟨φ, fun a ha => ?_⟩
  let j := ∑ i, a i
  let t := multiIndexTuple a
  let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) ℝ
    (fun i => EuclideanSpace.single (t i) 1)
  have hle (n : ℕ) :
      eLpNorm (multiDeriv a (φ n) - Wkd a f) 2 volume ≤
        ENNReal.ofReal ‖T‖ * eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x -
          weakIteratedFDeriv volume ⊤ j f x) 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ‖T‖) ?_ 2
    refine ae_of_all _ fun x => ?_
    have he := congrFun (multiDeriv_eq_iterated (φ n).contDiff j t) x
    rw [multiIndexOf_multiIndexTuple] at he
    rw [Pi.sub_apply, he]
    change ‖T (iteratedFDeriv ℝ j (φ n) x) -
      T (weakIteratedFDeriv volume ⊤ j f x)‖ ≤ _
    rw [← map_sub]
    exact T.le_opNorm _
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖T‖)
    (hφ j ha) (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hlim) (fun _ => bot_le) hle

/-- Every derivative of a smooth compactly supported function is in `L²`. -/
private theorem memLp_multiDeriv_of_compact {f : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (a : A) : MemLp (multiDeriv a f) 2 volume :=
  (contDiff_multiDeriv hf a).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_multiDeriv hfc a)

/-- The classical derivative `∂^{a+eᵢ} f` is the weak derivative of `∂^a f` in the direction `eᵢ`.
-/
private theorem hasWeakLineDeriv_multiDeriv {f : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : A) (i : Fin 3) :
    HasWeakLineDeriv volume ⊤ (multiDeriv a f) (EuclideanSpace.single i 1)
      (multiDeriv (a + Pi.single i 1) f) := by
  rw [multiDeriv_add_single hf]
  exact hasWeakLineDeriv_of_contDiffOn (μ := volume) (Ω := ⊤)
    ((contDiff_multiDeriv hf a).of_le (m := 1) (by simp)).contDiffOn _

/-- Strong `L²` convergence implies convergence of the norms. -/
private theorem tendsto_eLpNorm_two {u : ℕ → V → ℝ} {v : V → ℝ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hv : MemLp v 2 volume)
    (h : Tendsto (fun n => eLpNorm (u n - v) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n) 2 volume) atTop (𝓝 (eLpNorm v 2 volume)) := by
  have hr := L2Convergence.tendsto_toReal_eLpNorm_two hu hv h
  simpa only [ENNReal.ofReal_toReal (hu _).eLpNorm_ne_top,
    ENNReal.ofReal_toReal hv.eLpNorm_ne_top] using ENNReal.tendsto_ofReal hr

/-- The difference-of-squares factorization controls the Cauchy sequence of derivatives. -/
private theorem eLpNorm_multiDeriv_square_sub_le
    {N : ℕ} {φ : ℕ → 𝓓((⊤ : Opens V), ℝ)} (a : A) (ha : order a ≤ N) (C : ℝ≥0∞)
    (hprod : ∀ {f g : V → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g → ∀ a : A, order a ≤ N →
      let E (h : V → ℝ) := spatialDerivativeSum (spatialOrders (N - 1))
        (fun b => multiDeriv b h)
      let G (h : V → ℝ) := spatialDerivativeSum (spatialPositiveOrders N)
        (fun b => multiDeriv b h)
      eLpNorm (multiDeriv a (f * g)) 2 volume ≤ C * (E f * G g + G f * E g)) :
    let u (n : ℕ) := (φ n : V → ℝ)
    let M (n : ℕ) (b : A) := multiDeriv b (u n)
    let S := spatialOrders N
    let E := spatialDerivativeSum S
    let d (p : ℕ × ℕ) := E fun b => M p.1 b - M p.2 b
    let s (p : ℕ × ℕ) := E fun b => M p.1 b + M p.2 b
    (∀ p, s p ≤ E (M p.1) + E (M p.2)) → ∀ p,
      eLpNorm (multiDeriv a (u p.1 * u p.1) - multiDeriv a (u p.2 * u p.2)) 2 volume ≤
        C * (2 * (d p * (E (M p.1) + E (M p.2)))) := by
  intro u M S E d s hs p
  let f := u p.1 - u p.2
  let g := u p.1 + u p.2
  have h1 := (φ p.1).contDiff
  have h2 := (φ p.2).contDiff
  have hcf := (φ p.1).hasCompactSupport.sub (φ p.2).hasCompactSupport
  have hcg := (φ p.1).hasCompactSupport.add (φ p.2).hasCompactSupport
  have he : f * g = u p.1 * u p.1 - u p.2 * u p.2 := by
    dsimp [f, g]
    ring
  have h := hprod (f := f) (g := g) (h1.sub h2) hcf (h1.add h2) hcg a ha
  dsimp only at h
  have he' := (multiDeriv_add_sub (f := u p.1 * u p.1)
    (g := u p.2 * u p.2) (h1.mul h1) (h2.mul h2) a).2
  rw [he, he'] at h
  have hsub₁ : spatialOrders (N - 1) ⊆ S := fun b hb =>
    mem_ofOrderLE.mpr ((mem_ofOrderLE.mp hb).trans (Nat.sub_le _ _))
  have hsub₂ : spatialPositiveOrders N ⊆ S := Finset.erase_subset _ _
  have hdf (b : A) : multiDeriv b f = M p.1 b - M p.2 b :=
    (multiDeriv_add_sub h1 h2 b).2
  have hdg (b : A) : multiDeriv b g = M p.1 b + M p.2 b :=
    (multiDeriv_add_sub h1 h2 b).1
  have hle (S' : Finset A) (hS' : S' ⊆ S) (v : A → V → ℝ) :
      spatialDerivativeSum S' v ≤ E v :=
    Finset.sum_le_sum_of_subset_of_nonneg hS' (fun _ _ _ => bot_le)
  refine h.trans ?_
  simp only [hdf, hdg, two_mul]
  apply mul_le_mul_right
  exact add_le_add (mul_le_mul' (hle _ hsub₁ _) ((hle _ hsub₂ _).trans (hs p)))
    (mul_le_mul' (hle _ hsub₂ _) ((hle _ hsub₁ _).trans (hs p)))

/-- If smooth approximants converge in all derivatives of order `≤ N`, then every derivative of
order `≤ N` of their squares converges in `L²`. -/
private theorem tendsto_multiDeriv_square {N : ℕ} (hN : 3 ≤ N)
    {φ : ℕ → 𝓓((⊤ : Opens V), ℝ)} {D : A → V → ℝ}
    (hD : ∀ a, order a ≤ N → MemLp (D a) 2 volume)
    (hφ : ∀ a, order a ≤ N →
      Tendsto (fun n => eLpNorm (multiDeriv a (φ n) - D a) 2 volume) atTop (𝓝 0))
    (a : A) (ha : order a ≤ N) :
    ∃ v : V → ℝ, MemLp v 2 volume ∧
      Tendsto (fun n => eLpNorm (multiDeriv a ((φ n : V → ℝ) * φ n) - v) 2 volume)
        atTop (𝓝 0) := by
  obtain ⟨C, hC, hprod⟩ := exists_compact_macroProduct_le N hN
  let u (n : ℕ) : V → ℝ := φ n
  let M (n : ℕ) (b : A) := multiDeriv b (u n)
  let S := spatialOrders N
  let E (D : A → V → ℝ) := spatialDerivativeSum S D
  have hM (n : ℕ) (b : A) : MemLp (M n b) 2 volume :=
    memLp_multiDeriv_of_compact (φ n).contDiff (φ n).hasCompactSupport b
  have hnorm : Tendsto (fun n => E (M n)) atTop (𝓝 (E D)) := by
    exact tendsto_finsetSum _ fun b hb =>
      tendsto_eLpNorm_two (fun n => hM n b) (hD b (mem_ofOrderLE.mp hb))
        (hφ b (mem_ofOrderLE.mp hb))
  have hfin : E D ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun b hb => (hD b (mem_ofOrderLE.mp hb)).eLpNorm_ne_top
  let U : Filter (ℕ × ℕ) := atTop
  have hf₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) U atTop := by
    change Tendsto _ atTop atTop
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hf₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) U atTop := by
    change Tendsto _ atTop atTop
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  let d (p : ℕ × ℕ) := E (fun b => M p.1 b - M p.2 b)
  let s (p : ℕ × ℕ) := E (fun b => M p.1 b + M p.2 b)
  have hd : Tendsto d U (𝓝 0) := by
    have ht : Tendsto (fun n => E (fun b => M n b - D b)) atTop (𝓝 0) := by
      simpa only [E, M, u, spatialDerivativeSum, Finset.sum_const_zero] using
        (tendsto_finsetSum S fun b hb => hφ b (mem_ofOrderLE.mp hb))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ht.comp hf₁).add (ht.comp hf₂)) (fun _ => bot_le) ?_
    intro p
    change (∑ b ∈ S, eLpNorm (M p.1 b - M p.2 b) 2 volume) ≤ _
    dsimp only [E, spatialDerivativeSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    have he : M p.1 b - M p.2 b = (M p.1 b - D b) - (M p.2 b - D b) := by abel
    rw [he]
    exact eLpNorm_sub_le
      ((hM p.1 b).1.sub (hD b (mem_ofOrderLE.mp hb)).1)
      ((hM p.2 b).1.sub (hD b (mem_ofOrderLE.mp hb)).1) (by norm_num)
  have hs (p : ℕ × ℕ) : s p ≤ E (M p.1) + E (M p.2) := by
    change ∑ b ∈ S, eLpNorm (M p.1 b + M p.2 b) 2 volume ≤ _
    unfold E spatialDerivativeSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => eLpNorm_add_le (hM p.1 b).1 (hM p.2 b).1 (by norm_num)
  have hbound (p : ℕ × ℕ) :
      eLpNorm (multiDeriv a (u p.1 * u p.1) - multiDeriv a (u p.2 * u p.2)) 2 volume ≤
        C * (2 * (d p * (E (M p.1) + E (M p.2)))) := by
    exact @eLpNorm_multiDeriv_square_sub_le N φ a ha C hprod hs p
  have hpair : Tendsto
      (fun p : ℕ × ℕ => eLpNorm (multiDeriv a (u p.1 * u p.1) -
        multiDeriv a (u p.2 * u p.2)) 2 volume) U (𝓝 0) := by
    have ht := ENNReal.Tendsto.mul hd (Or.inr (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩))
      ((hnorm.comp hf₁).add (hnorm.comp hf₂)) (Or.inr ENNReal.zero_ne_top)
    rw [zero_mul] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => bot_le) hbound
    simpa only [mul_zero, Function.comp_apply] using
      (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul ht (a := 2) (Or.inr (by simp)))
        (a := C) (Or.inr hC))
  refine LpCauchyLimit.exists_memLp_tendsto_eLpNorm_sub (fun n =>
    memLp_multiDeriv_of_compact ((φ n).contDiff.mul (φ n).contDiff)
      ((φ n).hasCompactSupport.mul_left) a) ?_
  intro ε hε
  obtain ⟨p, hp⟩ := eventually_atTop.mp (hpair.eventually (gt_mem_nhds hε))
  exact ⟨max p.1 p.2, fun m n hm hn =>
    hp (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩⟩

/-- Weak derivatives pass to strong `L²` limits of both the functions and their derivatives. -/
private theorem hasWeakLineDeriv_of_strongL2 {u v : ℕ → V → ℝ} {f g : V → ℝ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hv : ∀ n, MemLp (v n) 2 volume)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hL : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0))
    (hL' : Tendsto (fun n => eLpNorm (v n - g) 2 volume) atTop (𝓝 0))
    (i : Fin 3) (h : ∀ n, HasWeakLineDeriv volume ⊤ (u n) (EuclideanSpace.single i 1) (v n)) :
    HasWeakLineDeriv volume ⊤ f (EuclideanSpace.single i 1) g := by
  let μ := (volume : Measure V).restrict ((⊤ : Opens V) : Set V)
  have hμ : μ = volume := by simp [μ]
  have hu' (n : ℕ) : MemLp (u n) 2 μ := hμ.symm ▸ hu n
  have hv' (n : ℕ) : MemLp (v n) 2 μ := hμ.symm ▸ hv n
  have hf' : MemLp f 2 μ := hμ.symm ▸ hf
  have hg' : MemLp g 2 μ := hμ.symm ▸ hg
  have H := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu' f hf').mpr (by simpa only [hμ] using hL)
  have G := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv' g hg').mpr (by simpa only [hμ] using hL')
  have hw := hasWeakLineDeriv_of_weakTendsto (μ := volume) (Ω := (⊤ : Opens V))
    (fun L => (L.continuous.tendsto _).comp H) (fun L => (L.continuous.tendsto _).comp G)
    (fun n => (h n).congr_ae (hu' n).coeFn_toLp.symm (hv' n).coeFn_toLp.symm)
  exact hw.congr_ae hf'.coeFn_toLp hg'.coeFn_toLp

/-- Adding a coordinate increases the order by one. -/
private theorem order_add_single (a : A) (i : Fin 3) :
    order (a + Pi.single i 1) = order a + 1 := by
  simp [order, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']

/-- Strong convergence of the approximants identifies the limit of their squares. -/
private theorem ae_eq_square_of_tendsto_eLpNorm {u : ℕ → V → ℝ} {f g : V → ℝ}
    (hu : ∀ n, AEStronglyMeasurable (u n) volume) (hf : AEStronglyMeasurable f volume)
    (hZ : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0))
    (hu₂ : ∀ n, AEStronglyMeasurable (u n * u n) volume)
    (hg : AEStronglyMeasurable g volume)
    (hG : Tendsto (fun n => eLpNorm (u n * u n - g) 2 volume) atTop (𝓝 0)) :
    g =ᵐ[volume] f * f := by
  obtain ⟨m, hm, hpt⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    hu hf hZ).exists_seq_tendsto_ae
  have ht : ∀ᵐ x ∂(volume : Measure V),
      Tendsto (fun n => (u (m n) * u (m n)) x) atTop (𝓝 ((f * f) x)) := by
    filter_upwards [hpt] with x hx
    exact hx.mul hx
  exact L2Convergence.ae_eq_of_tendsto_eLpNorm_of_tendsto_ae (by norm_num)
    (fun n => hu₂ (m n)) hg (hG.comp hm.tendsto_atTop) ht

/-- Lemma 6.1 (p. 991) for a real macroscopic coefficient `f ∈ H^N(ℝ³)`, `N ≥ 3`: `f² ∈ H^N(ℝ³)` and
`‖∂^α(f²)‖_{L²} ≤ C ‖f‖_{H^{N−1}} ‖∇f‖_{H^{N−1}}` for `|α| ≤ N`. The two norms are written as the
equivalent finite sums of partial-derivative norms over all orders `≤ N − 1` and over the positive
orders `≤ N`. -/
theorem exists_weakPartialDeriv_square_le (N : ℕ) (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : V → ℝ}, MemWkp volume ⊤ 2 N f →
      MemWkp volume ⊤ 2 N (f * f) ∧ ∀ a : A, order a ≤ N →
        eLpNorm (Wkd a (f * f)) 2 volume ≤
          C * (spatialDerivativeSum (spatialOrders (N - 1)) (fun b => Wkd b f) *
            spatialDerivativeSum (spatialPositiveOrders N) (fun b => Wkd b f)) := by
  obtain ⟨C, hC, hprod⟩ := exists_compact_macroProduct_le N hN
  refine ⟨2 * C, ENNReal.mul_ne_top (by simp) hC, ?_⟩
  intro f hf
  obtain ⟨φ, hφ⟩ := exists_testFunction_spatialPartials hf
  let u (n : ℕ) : V → ℝ := φ n
  let F (n : ℕ) (a : A) := multiDeriv a (u n * u n)
  have hmem (a : A) (ha : order a ≤ N) : MemLp (Wkd a f) 2 volume := by
    simpa only [restrict_top_eq] using hf.memLp_weakPartialDeriv ha
  have hF (n : ℕ) (a : A) : MemLp (F n a) 2 volume :=
    memLp_multiDeriv_of_compact ((φ n).contDiff.mul (φ n).contDiff)
      ((φ n).hasCompactSupport.mul_left) a
  have hex (a : A) : ∃ v : V → ℝ, order a ≤ N → MemLp v 2 volume ∧
      Tendsto (fun n => eLpNorm (F n a - v) 2 volume) atTop (𝓝 0) := by
    by_cases ha : order a ≤ N
    · obtain ⟨v, hv⟩ := tendsto_multiDeriv_square hN hmem hφ a ha
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose D hD using hex
  have hz : order (0 : A) ≤ N := by simp [order]
  have hZ : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0) := by
    simpa only [multiDeriv_zero, weakPartialDeriv_zero] using hφ 0 hz
  have hm (n : ℕ) : MemLp (u n) 2 volume :=
    (φ n).continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport
  have hfLp : MemLp f 2 volume := by
    simpa only [weakPartialDeriv_zero] using hmem 0 hz
  have hF₀ : D 0 =ᵐ[volume] f * f := by
    refine ae_eq_square_of_tendsto_eLpNorm (fun n => (hm n).1) hfLp.1 hZ
      (fun n => (hm n).1.mul (hm n).1) (hD 0 hz).1.1 ?_
    simpa only [F, multiDeriv_zero] using (hD 0 hz).2
  let G (a : A) := if a = 0 then f * f else D a
  classical
  have hG (a : A) : G a =ᵐ[volume] D a := by
    by_cases h : a = 0
    · subst a
      simpa only [G, if_pos rfl] using hF₀.symm
    · simp only [G, if_neg h]; rfl
  have hline (a : A) (ha : order a < N) (i : Fin 3) :
      HasWeakLineDeriv volume ⊤ (G a) (EuclideanSpace.single i 1) (G (a + Pi.single i 1)) := by
    have hb : order (a + Pi.single i 1) ≤ N := by rw [order_add_single]; omega
    refine (hasWeakLineDeriv_of_strongL2 (fun n => hF n a) (fun n => hF n _)
      (hD a ha.le).1 (hD _ hb).1 (hD a ha.le).2 (hD _ hb).2 i (fun n => ?_)).congr_ae
      (by simpa only [restrict_top_eq] using (hG a).symm)
      (by simpa only [restrict_top_eq] using (hG (a + Pi.single i 1)).symm)
    exact hasWeakLineDeriv_multiDeriv ((φ n).contDiff.mul (φ n).contDiff) a i
  have hzero : G 0 = f * f := by simp [G]
  have hsq : MemWkp volume ⊤ 2 N (f * f) :=
    memWkp_iff_exists_multiIndex.mpr ⟨G, hzero, hline, fun a ha => by
      rw [restrict_top_eq]
      exact (hD a ha).1.ae_eq (hG a).symm⟩
  refine ⟨hsq, fun a ha => ?_⟩
  have hag := hsq.hasWeakFTaylorSeriesUpTo.ae_eq_apply_single_of_partials
    (g := fun _ s => G (multiIndexOf s)) (fun s => by simpa using hzero)
    (fun j hj i s => by
      rw [multiIndexOf_cons]
      exact hline _ (by simpa only [order, sum_multiIndexOf] using hj) i)
    ha (multiIndexTuple a)
  have hEq : Wkd a (f * f) =ᵐ[volume] D a := by
    have he : multiIndexOf (multiIndexTuple a) = a := multiIndexOf_multiIndexTuple a
    rw [restrict_top_eq] at hag
    exact hag.symm.trans (he.symm ▸ hG a)
  rw [eLpNorm_congr_ae hEq]
  have hNorm (b : A) (hb : order b ≤ N) :
      Tendsto (fun n => eLpNorm (multiDeriv b (u n)) 2 volume) atTop
        (𝓝 (eLpNorm (Wkd b f) 2 volume)) :=
    tendsto_eLpNorm_two (fun n => memLp_multiDeriv_of_compact (φ n).contDiff
      (φ n).hasCompactSupport b) (hmem b hb) (hφ b hb)
  let E := spatialOrders (N - 1)
  let S := spatialPositiveOrders N
  have hE (b : A) (hb : b ∈ E) : order b ≤ N :=
    (mem_ofOrderLE.mp hb).trans (Nat.sub_le _ _)
  have hS (b : A) (hb : b ∈ S) : order b ≤ N :=
    mem_ofOrderLE.mp (Finset.mem_of_mem_erase hb)
  have hE' := tendsto_finsetSum E (fun b hb => hNorm b (hE b hb))
  have hS' := tendsto_finsetSum S (fun b hb => hNorm b (hS b hb))
  have ht := ENNReal.Tendsto.mul hE'
    (Or.inr (ENNReal.sum_ne_top.mpr fun b hb => (hmem b (hS b hb)).eLpNorm_ne_top)) hS'
    (Or.inr (ENNReal.sum_ne_top.mpr fun b hb => (hmem b (hE b hb)).eLpNorm_ne_top))
  apply le_of_tendsto_of_tendsto (tendsto_eLpNorm_two (fun n => hF n a) (hD a ha).1 (hD a ha).2)
    (ENNReal.Tendsto.const_mul ht (a := 2 * C) (Or.inr (ENNReal.mul_ne_top (by simp) hC)))
  refine Eventually.of_forall fun n => ?_
  have hh := hprod (φ n).contDiff (φ n).hasCompactSupport (φ n).contDiff
    (φ n).hasCompactSupport a ha
  simpa only [F, E, S, spatialDerivativeSum, two_mul, add_mul, mul_add, mul_comm, mul_left_comm,
    mul_assoc] using hh

/-- Each differentiated product in Lemma 6.1 is controlled on the
weak spatial Sobolev domain. -/
theorem exists_weakPartialDeriv_productTerm_le (N : ℕ) (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, MemWkp volume ⊤ 2 N f →
      MemWkp volume ⊤ 2 N g → ∀ a b : A, order a + order b ≤ N →
        let E (h : V → ℝ) := spatialDerivativeSum (spatialOrders (N - 1)) (fun d => Wkd d h)
        let G (h : V → ℝ) := spatialDerivativeSum (spatialPositiveOrders N) (fun d => Wkd d h)
        eLpNorm (Wkd a f * Wkd b g) 2 volume ≤ C * (E f * G g + G f * E g) := by
  obtain ⟨C, hC, hBound⟩ := exists_compact_macroProductTerm_le N hN
  refine ⟨C, hC, fun {f g} hf hg a b hab => ?_⟩
  intro E G
  obtain ⟨φ, hφ⟩ := exists_testFunction_spatialPartials hf
  obtain ⟨ψ, hψ⟩ := exists_testFunction_spatialPartials hg
  let U (n : ℕ) (a : A) := multiDeriv a (φ n)
  let V' (n : ℕ) (a : A) := multiDeriv a (ψ n)
  have hU (n : ℕ) (a : A) : MemLp (U n a) 2 volume :=
    memLp_multiDeriv_of_compact (φ n).contDiff (φ n).hasCompactSupport a
  have hV (n : ℕ) (a : A) : MemLp (V' n a) 2 volume :=
    memLp_multiDeriv_of_compact (ψ n).contDiff (ψ n).hasCompactSupport a
  have hF {d : A} (hd : order d ≤ N) : MemLp (Wkd d f) 2 volume := by
    simpa only [restrict_top_eq] using hf.memLp_weakPartialDeriv hd
  have hG {d : A} (hd : order d ≤ N) : MemLp (Wkd d g) 2 volume := by
    simpa only [restrict_top_eq] using hg.memLp_weakPartialDeriv hd
  have ha : order a ≤ N := by omega
  have hb : order b ≤ N := by omega
  obtain ⟨m, hm, hm'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => (hU n a).1) (hF ha).1 (hφ a ha)).exists_seq_tendsto_ae
  obtain ⟨n, hn, hn'⟩ := ((tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun k => (hV k b).1) (hG hb).1 (hψ b hb)).comp hm.tendsto_atTop).exists_seq_tendsto_ae
  let k := m ∘ n
  have hk : Tendsto k atTop atTop := hm.tendsto_atTop.comp hn.tendsto_atTop
  have hProd : ∀ᵐ x ∂(volume : Measure V),
      Tendsto (fun j => U (k j) a x * V' (k j) b x) atTop (𝓝 (Wkd a f x * Wkd b g x)) := by
    filter_upwards [hm', hn'] with x hx hy
    exact (hx.comp hn.tendsto_atTop).mul hy
  let R := spatialOrders (N - 1)
  let S := spatialPositiveOrders N
  have hR {d : A} (hd : d ∈ R) : order d ≤ N :=
    (mem_ofOrderLE.mp hd).trans (Nat.sub_le _ _)
  have hS {d : A} (hd : d ∈ S) : order d ≤ N :=
    mem_ofOrderLE.mp (Finset.mem_of_mem_erase hd)
  have hNorm (d : A) (hd : order d ≤ N) :
      Tendsto (fun j => eLpNorm (U j d) 2 volume) atTop (𝓝 (eLpNorm (Wkd d f) 2 volume)) :=
    tendsto_eLpNorm_two (fun j => hU j d) (hF hd) (hφ d hd)
  have hNorm' (d : A) (hd : order d ≤ N) :
      Tendsto (fun j => eLpNorm (V' j d) 2 volume) atTop (𝓝 (eLpNorm (Wkd d g) 2 volume)) :=
    tendsto_eLpNorm_two (fun j => hV j d) (hG hd) (hψ d hd)
  have hEu := tendsto_finsetSum R fun d hd => hNorm d (hR hd)
  have hEv := tendsto_finsetSum R fun d hd => hNorm' d (hR hd)
  have hGu := tendsto_finsetSum S fun d hd => hNorm d (hS hd)
  have hGv := tendsto_finsetSum S fun d hd => hNorm' d (hS hd)
  have hE₁ : E f ≠ ⊤ := ENNReal.sum_ne_top.mpr fun d hd => (hF (hR hd)).eLpNorm_ne_top
  have hE₂ : E g ≠ ⊤ := ENNReal.sum_ne_top.mpr fun d hd => (hG (hR hd)).eLpNorm_ne_top
  have hG₁ : G f ≠ ⊤ := ENNReal.sum_ne_top.mpr fun d hd => (hF (hS hd)).eLpNorm_ne_top
  have hG₂ : G g ≠ ⊤ := ENNReal.sum_ne_top.mpr fun d hd => (hG (hS hd)).eLpNorm_ne_top
  have hE := ENNReal.Tendsto.mul hEu (Or.inr hG₂) hGv (Or.inr hE₁)
  have hG' := ENNReal.Tendsto.mul hGu (Or.inr hE₂) hEv (Or.inr hG₁)
  have hC' := ENNReal.Tendsto.const_mul (hE.add hG') (a := C) (Or.inr hC)
  refine le_of_forall_gt_imp_ge_of_dense fun B hB => ?_
  refine Lp.eLpNorm_le_of_ae_tendsto ?_ (fun j => (hU (k j) a).1.mul (hV (k j) b).1) hProd
  filter_upwards [(hC'.comp hk).eventually (gt_mem_nhds hB)] with j hj
  exact (hBound (φ (k j)).contDiff (φ (k j)).hasCompactSupport
    (ψ (k j)).contDiff (ψ (k j)).hasCompactSupport a b hab).trans hj.le

end KineticTheory.Boltzmann.AMUXY.JFA
