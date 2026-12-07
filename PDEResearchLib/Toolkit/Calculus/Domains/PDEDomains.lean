import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Module.Connected
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.GeneralizedDivergence

open Real Set Metric Filter Function Pointwise InnerProductSpace
open scoped BigOperators Topology Classical
open GeneralizedDivergenceStandalone


/-- Three-dimensional real Euclidean space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)


/-- The real linear isometry separating the last coordinate of three-dimensional Euclidean space
from the first two. -/
noncomputable def E_to_EN2 : E ≃ₗᵢ[ℝ] EN 2 :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun (x : E) =>
        WithLp.equiv 2 (EM 2 × ℝ) |>.symm (
          WithLp.equiv 2 (Fin 2 → ℝ) |>.symm (fun (i : Fin 2) => x (Fin.castSucc i)),
          x (Fin.last 2)
        )
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      norm_map' := fun x => by
        change ‖WithLp.toLp 2 (WithLp.toLp 2 (fun (i : Fin 2) => x.ofLp (Fin.castSucc i)), x.ofLp (Fin.last 2))‖ = ‖x‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        let lhs := WithLp.toLp 2 (WithLp.toLp 2 (fun (i : Fin 2) => x.ofLp (Fin.castSucc i)), x.ofLp (Fin.last 2))
        have h_lhs : ‖lhs‖^2 = ⟪lhs, lhs⟫_ℝ := (real_inner_self_eq_norm_sq lhs).symm
        have h_rhs : ‖x‖^2 = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
        change ‖lhs‖^2 = ‖x‖^2
        rw [h_lhs, h_rhs]
        change (∑ i : Fin 2, ⟪x.ofLp (Fin.castSucc i), x.ofLp (Fin.castSucc i)⟫_ℝ) + ⟪x.ofLp (Fin.last 2), x.ofLp (Fin.last 2)⟫_ℝ =
               ∑ i : Fin 3, ⟪x.ofLp i, x.ofLp i⟫_ℝ
        symm
        rw [Fin.sum_univ_castSucc] }
    (by
      intro y
      let y_prod := WithLp.equiv 2 (EM 2 × ℝ) y
      let v := WithLp.equiv 2 (Fin 2 → ℝ) y_prod.1
      let c := y_prod.2
      use WithLp.equiv 2 (Fin 3 → ℝ) |>.symm (fun i => if h : i.val < 2 then v ⟨i.val, h⟩ else c)
      change (WithLp.equiv 2 (EM 2 × ℝ)).symm _ = (WithLp.equiv 2 (EM 2 × ℝ)).symm y_prod
      congr 1
      ext i
      · have h_lt : (Fin.castSucc i).val < 2 := i.isLt
        simp; try rfl
        aesop
      · have h_nlt : ¬((Fin.last 2).val < 2) := by decide
        simp; try rfl
    )
/-!
### Domain Definitions
-/


/-- The field `n` is an outward unit normal of `s` in the split Euclidean coordinates. -/
def IsOutwardUnitNormal (s : Set E) (n : E → E) : Prop :=
  IsOutwardNormal (E_to_EN2 '' s) (fun y => E_to_EN2 (n (E_to_EN2.symm y)))

namespace PDEDomain

/-- The boundary of `E_to_EN2 '' s` equals `E_to_EN2 '' frontier s`. -/
lemma image_frontier (s : Set E) :
    frontier (E_to_EN2 '' s) = E_to_EN2 '' frontier s := by
  exact (E_to_EN2.toHomeomorph.image_frontier s).symm

/-- If `s` is open, then `E_to_EN2 '' s` is open. -/
lemma isOpen_image {s : Set E} (hs : IsOpen s) : IsOpen (E_to_EN2 '' s) := by
  exact E_to_EN2.toHomeomorph.isOpenMap s hs

end PDEDomain

/-- A set admitting an outward unit normal field continuous on its frontier. -/
class HasDivergenceTheoremDomain (s : Set E) : Prop where
  /-- There exists `n : E → E` such that `IsOutwardUnitNormal s n` and `n` is continuous on
  `frontier s`. -/
  has_normal : ∃ n : E → E, IsOutwardUnitNormal s n ∧ ContinuousOn n (frontier s)

/-- A connected open set with a continuous outward unit normal on its frontier and unique
differentiability on its closure. -/
class HasPDEDomain (s : Set E) extends HasDivergenceTheoremDomain s where
  /-- `s` is open. -/
  is_open : IsOpen s
  /-- `s` is connected. -/
  is_connected : IsConnected s
  /-- Differentiation within the closure of the domain is unique. -/
  unique_diff : UniqueDiffOn ℝ (closure s)
