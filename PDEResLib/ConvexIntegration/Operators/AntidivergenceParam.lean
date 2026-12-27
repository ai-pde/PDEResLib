import PDEResLib.ConvexIntegration.Operators.BilinearAntidivergence

/-!
# Antidivergence of a family depending smoothly on a parameter

If `H : ℝ → (Fin d → ℝ) → ℝ` is jointly smooth in `(t, x)`, then so are
`(t, x) ↦ avg j (H t) x`, `prim j (H t) x`, `avgUpTo k (H t) x`, `antidiv (H t) x` and the bilinear
antidivergence `bilinearAntidiv (F t) (G t) x` (`contDiff_antidiv_param`,
`contDiff_bilinearAntidiv_param`). This is Remark 2.5 of Modena–Székelyhidi: the correctors built
with the antidivergence are smooth in space-time.

The proofs reuse the parametric-integral smoothness with parameter space `ℝ × (Fin d → ℝ)`.
-/

open MeasureTheory Set Torus
open scoped ContDiff

namespace Torus

variable {d : ℕ}

/-- Slices of a jointly smooth family are smooth. -/
theorem contDiff_slice_of_uncurry {H : ℝ → (Fin d → ℝ) → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (t : ℝ) : ContDiff ℝ ∞ (H t) :=
  hH.comp (contDiff_const.prodMk contDiff_id)

/-- If the uncurried form of `H` is smooth, then `fun p : ℝ × (Fin d → ℝ) => avg j (H p.1) p.2` is
smooth. -/
theorem contDiff_avg_param {H : ℝ → (Fin d → ℝ) → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (j : Fin d) : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => avg j (H p.1) p.2 := by
  have : (fun p : ℝ × (Fin d → ℝ) => avg j (H p.1) p.2) = fun p => ∫ s in Icc (0 : ℝ) 1,
      (fun q : (ℝ × (Fin d → ℝ)) × ℝ => Function.uncurry H (q.1.1, q.1.2 + q.2 • unitVec j))
        (p, s) := rfl
  rw [this]
  exact ParametricIntegral.contDiff_integral_Icc_smooth
    (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.smul contDiff_const))))

/-- If the uncurried form of `H` is smooth, then `fun p : ℝ × (Fin d → ℝ) => prim j (H p.1) p.2`
is smooth. -/
theorem contDiff_prim_param {H : ℝ → (Fin d → ℝ) → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (j : Fin d) : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => prim j (H p.1) p.2 := by
  have : (fun p : ℝ × (Fin d → ℝ) => prim j (H p.1) p.2) = fun p => ∫ s in Icc (0 : ℝ) 1,
      (fun q : (ℝ × (Fin d → ℝ)) × ℝ => (q.1.2 j) •
        Function.uncurry H (q.1.1, q.1.2 + (q.1.2 j * (q.2 - 1)) • unitVec j)) (p, s) := by
    funext p
    exact prim_eq_integral_Icc p.2
  rw [this]
  refine ParametricIntegral.contDiff_integral_Icc_smooth (X := ℝ × (Fin d → ℝ)) (E := ℝ)
    (Φ := fun q : (ℝ × (Fin d → ℝ)) × ℝ => (q.1.2 j) •
      Function.uncurry H (q.1.1, q.1.2 + (q.1.2 j * (q.2 - 1)) • unitVec j)) ?_
  have hc : ContDiff ℝ ∞ fun q : (ℝ × (Fin d → ℝ)) × ℝ => q.1.2 j := by
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × (Fin d → ℝ)) × ℝ => q.1.2 :=
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × (Fin d → ℝ) → Fin d → ℝ)).comp
        (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : (ℝ × (Fin d → ℝ)) × ℝ → ℝ × (Fin d → ℝ)))
    exact (contDiff_apply ℝ (fun _ => ℝ) j).comp h1
  exact hc.smul (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).add ((hc.mul (contDiff_snd.sub contDiff_const)).smul
      contDiff_const))))

/-- If the uncurried form of `H` is smooth, then `fun p : ℝ × (Fin d → ℝ) => avgUpTo k (H p.1)
p.2` is smooth. -/
theorem contDiff_avgUpTo_param {H : ℝ → (Fin d → ℝ) → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (k : ℕ) : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => avgUpTo k (H p.1) p.2 := by
  induction k with
  | zero => exact hH
  | succ k ih =>
    by_cases hk : k < d
    · simp_rw [avgUpTo_succ_of_lt hk]
      exact contDiff_avg_param (H := fun t => avgUpTo k (H t)) ih _
    · simp_rw [avgUpTo_succ_of_le (not_lt.1 hk)]
      exact ih

/-- If the uncurried form of `H` is smooth, then `fun p : ℝ × (Fin d → ℝ) => antidivCoeff (H p.1)
j p.2` is smooth. -/
theorem contDiff_antidivCoeff_param {H : ℝ → (Fin d → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ (Function.uncurry H)) (j : Fin d) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => antidivCoeff (H p.1) j p.2 :=
  (contDiff_avgUpTo_param hH j).sub (contDiff_avgUpTo_param hH (j + 1))

/-- The antidivergence of a jointly smooth family is jointly smooth. -/
theorem contDiff_antidiv_param {H : ℝ → (Fin d → ℝ) → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H)) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => antidiv (H p.1) p.2 :=
  contDiff_pi.2 fun j => contDiff_prim_param (H := fun t => antidivCoeff (H t) j)
    (contDiff_antidivCoeff_param hH j) j

/-- `(t, x) ↦ ∂ᵢ (F t) x` is jointly smooth. -/
theorem contDiff_pd_param {F : ℝ → (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (i : Fin d) : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => pd i (F p.1) p.2 := by
  have hd : Differentiable ℝ (Function.uncurry F) := hF.differentiable (by simp)
  have h1 : ∀ p : ℝ × (Fin d → ℝ), pd i (F p.1) p.2
      = fderiv ℝ (Function.uncurry F) p (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ) (Pi.single i 1)) := by
    intro p
    have h2 : HasFDerivAt (fun y : Fin d → ℝ => (p.1, y))
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) p.2 := hasFDerivAt_prodMk_right p.1 p.2
    have h3 := (hd (p.1, p.2)).hasFDerivAt.comp p.2 h2
    have h4 : F p.1 = Function.uncurry F ∘ fun y : Fin d → ℝ => (p.1, y) := rfl
    rw [pd, h4, h3.fderiv]
    rfl
  simp_rw [h1]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hF.fderiv_right (m := ∞) (by simp))

/-- If the uncurried form of `F` is smooth and the uncurried form of `G` is smooth, then `fun p :
ℝ × (Fin d → ℝ) => dotProduct (grad (F p.1) p.2) (G p.1 p.2)` is smooth. -/
theorem contDiff_dotProduct_grad_param {F : ℝ → (Fin d → ℝ) → ℝ} {G : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => dotProduct (grad (F p.1) p.2) (G p.1 p.2) := by
  simp only [dotProduct, grad_apply]
  exact ContDiff.sum fun i _ => (contDiff_pd_param hF i).mul ((contDiff_apply ℝ (fun _ => ℝ) i).comp hG)

/-- The bilinear antidivergence of a jointly smooth pair is jointly smooth. -/
theorem contDiff_bilinearAntidiv_param {F H : ℝ → (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (hH : ContDiff ℝ ∞ (Function.uncurry H)) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => bilinearAntidiv (F p.1) (H p.1) p.2 := by
  have hA := contDiff_antidiv_param hH
  have hw : ContDiff ℝ ∞ (Function.uncurry fun t y =>
      dotProduct (grad (F t) y) (antidiv (H t) y)) :=
    contDiff_dotProduct_grad_param (G := fun t => antidiv (H t)) hF hA
  have hm : ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => F p.1 p.2 • antidiv (H p.1) p.2) :=
    hF.smul hA
  have hB : ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) =>
      antidiv (fun y => dotProduct (grad (F p.1) y) (antidiv (H p.1) y)) p.2) :=
    contDiff_antidiv_param (H := fun t y => dotProduct (grad (F t) y) (antidiv (H t) y)) hw
  simp only [bilinearAntidiv]
  exact hm.sub hB

end Torus
