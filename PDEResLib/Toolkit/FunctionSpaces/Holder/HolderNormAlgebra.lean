import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderSeminorm
import PDEResLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

/-!
# Algebra of Hölder norms: sums, products, boundary values

For the extended-real Hölder quantities of `HolderSeminorm` (`supENorm`, `holderSeminorm γ`,
`holderENorm γ = supENorm + holderSeminorm γ`) on a set `A` of a metric space we record:

* `le_supENorm`, `supENorm_le`, `supENorm_le_holderENorm`, `holderSeminorm_le_holderENorm`;
* `supENorm_add_le`, `supENorm_sub_le`, `holderSeminorm_add_le`, `holderSeminorm_sub_le`,
  `holderENorm_add_le`, `holderENorm_sub_le` — subadditivity (triangle inequality);
* `supENorm_mul_le`, `holderSeminorm_mul_le`, `holderENorm_mul_le` — the **Hölder product
  inequality** `‖fg‖_{C^{0,γ}(A)} ≤ ‖f‖_{C^{0,γ}(A)} ‖g‖_{C^{0,γ}(A)}` (with constant `1` for the
  norm `‖·‖_{C⁰} + [·]_γ`);
* `enorm_le_supENorm_of_continuousOn_closure` — for `u` continuous on `Ā`, the values of `u` on
  `Ā` (in particular on `∂A`) are bounded by `sup_A |u|`.
-/

open ENNReal Filter Topology

namespace HolderSpace

section SupNorm

variable {X : Type*} {A : Set X} {u v : X → ℝ}

/-- The value of `u` at a point of `A` is bounded above by its sup norm on `A`. -/
theorem le_supENorm {x : X} (hx : x ∈ A) : ‖u x‖ₑ ≤ supENorm u A :=
  le_iSup₂_of_le x hx le_rfl

/-- A pointwise bound for `u` on `A` bounds its sup norm on `A`. -/
theorem supENorm_le {M : ℝ≥0∞} (h : ∀ x ∈ A, ‖u x‖ₑ ≤ M) : supENorm u A ≤ M :=
  iSup₂_le h

/-- The sup norm is monotone in the pointwise norm. -/
theorem supENorm_mono_fun (h : ∀ x ∈ A, ‖u x‖ₑ ≤ ‖v x‖ₑ) : supENorm u A ≤ supENorm v A :=
  supENorm_le fun x hx => (h x hx).trans (le_supENorm hx)

/-- The triangle inequality for the sup norm. -/
theorem supENorm_add_le : supENorm (fun x => u x + v x) A ≤ supENorm u A + supENorm v A :=
  supENorm_le fun _ hx => (enorm_add_le _ _).trans (add_le_add (le_supENorm hx) (le_supENorm hx))

/-- The triangle inequality for the sup norm of a difference. -/
theorem supENorm_sub_le : supENorm (fun x => u x - v x) A ≤ supENorm u A + supENorm v A :=
  supENorm_le fun _ hx => (enorm_sub_le).trans (add_le_add (le_supENorm hx) (le_supENorm hx))

/-- The sup norm is unchanged under negation. -/
theorem supENorm_neg : supENorm (fun x => -u x) A = supENorm u A := by
  unfold supENorm; simp only [enorm_neg]

/-- The sup norm is submultiplicative. -/
theorem supENorm_mul_le : supENorm (fun x => u x * v x) A ≤ supENorm u A * supENorm v A :=
  supENorm_le fun x hx => by
    rw [enorm_mul]; exact mul_le_mul' (le_supENorm hx) (le_supENorm hx)

end SupNorm

variable {X : Type*} [MetricSpace X] {A : Set X} {γ : ℝ} {u v : X → ℝ}

/-- The sup norm is bounded above by the Hölder norm. -/
theorem supENorm_le_holderENorm : supENorm u A ≤ holderENorm γ u A := le_self_add

/-- The Hölder seminorm is bounded above by the Hölder norm. -/
theorem holderSeminorm_le_holderENorm : holderSeminorm γ u A ≤ holderENorm γ u A := le_add_self

/-! ### Subadditivity -/

/-- The triangle inequality for the Hölder seminorm. -/
theorem holderSeminorm_add_le :
    holderSeminorm γ (fun x => u x + v x) A ≤ holderSeminorm γ u A + holderSeminorm γ v A := by
  refine holderSeminorm_le fun x hx y hy hxy => ?_
  calc edist (u x + v x) (u y + v y) / edist x y ^ γ
      ≤ (edist (u x) (u y) + edist (v x) (v y)) / edist x y ^ γ := by
        gcongr
        exact edist_add_add_le _ _ _ _
    _ = edist (u x) (u y) / edist x y ^ γ + edist (v x) (v y) / edist x y ^ γ := ENNReal.add_div
    _ ≤ holderSeminorm γ u A + holderSeminorm γ v A :=
        add_le_add (le_holderSeminorm hx hy hxy) (le_holderSeminorm hx hy hxy)

/-- The Hölder seminorm is unchanged under negation. -/
theorem holderSeminorm_neg : holderSeminorm γ (fun x => -u x) A = holderSeminorm γ u A := by
  unfold holderSeminorm; simp only [edist_neg_neg]

/-- The triangle inequality for the Hölder seminorm of a difference. -/
theorem holderSeminorm_sub_le :
    holderSeminorm γ (fun x => u x - v x) A ≤ holderSeminorm γ u A + holderSeminorm γ v A := by
  have h := holderSeminorm_add_le (γ := γ) (A := A) (u := u) (v := fun x => -v x)
  simp only [holderSeminorm_neg, ← sub_eq_add_neg] at h
  exact h

/-- The triangle inequality for the Hölder norm. -/
theorem holderENorm_add_le :
    holderENorm γ (fun x => u x + v x) A ≤ holderENorm γ u A + holderENorm γ v A := by
  unfold holderENorm
  calc supENorm (fun x => u x + v x) A + holderSeminorm γ (fun x => u x + v x) A
      ≤ (supENorm u A + supENorm v A) + (holderSeminorm γ u A + holderSeminorm γ v A) :=
        add_le_add supENorm_add_le holderSeminorm_add_le
    _ = _ := by ring

/-- The triangle inequality for the Hölder norm of a difference. -/
theorem holderENorm_sub_le :
    holderENorm γ (fun x => u x - v x) A ≤ holderENorm γ u A + holderENorm γ v A := by
  unfold holderENorm
  calc supENorm (fun x => u x - v x) A + holderSeminorm γ (fun x => u x - v x) A
      ≤ (supENorm u A + supENorm v A) + (holderSeminorm γ u A + holderSeminorm γ v A) :=
        add_le_add supENorm_sub_le holderSeminorm_sub_le
    _ = _ := by ring

/-- The Hölder norm is unchanged under negation. -/
theorem holderENorm_neg : holderENorm γ (fun x => -u x) A = holderENorm γ u A := by
  unfold holderENorm; rw [supENorm_neg, holderSeminorm_neg]

/-! ### The Hölder product inequality -/

/-- `[fg]_γ ≤ ‖f‖_{C⁰} [g]_γ + ‖g‖_{C⁰} [f]_γ`. -/
theorem holderSeminorm_mul_le :
    holderSeminorm γ (fun x => u x * v x) A
      ≤ supENorm u A * holderSeminorm γ v A + supENorm v A * holderSeminorm γ u A := by
  refine holderSeminorm_le fun x hx y hy hxy => ?_
  have hsplit : edist (u x * v x) (u y * v y)
      ≤ ‖u x‖ₑ * edist (v x) (v y) + ‖v y‖ₑ * edist (u x) (u y) := by
    rw [edist_eq_enorm_sub, edist_eq_enorm_sub, edist_eq_enorm_sub, ← enorm_mul, ← enorm_mul]
    calc ‖u x * v x - u y * v y‖ₑ = ‖u x * (v x - v y) + v y * (u x - u y)‖ₑ := by ring_nf
      _ ≤ ‖u x * (v x - v y)‖ₑ + ‖v y * (u x - u y)‖ₑ := enorm_add_le _ _
  calc edist (u x * v x) (u y * v y) / edist x y ^ γ
      ≤ (‖u x‖ₑ * edist (v x) (v y) + ‖v y‖ₑ * edist (u x) (u y)) / edist x y ^ γ := by
        gcongr
    _ = ‖u x‖ₑ * (edist (v x) (v y) / edist x y ^ γ)
          + ‖v y‖ₑ * (edist (u x) (u y) / edist x y ^ γ) := by
        rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
    _ ≤ supENorm u A * holderSeminorm γ v A + supENorm v A * holderSeminorm γ u A :=
        add_le_add (mul_le_mul' (le_supENorm hx) (le_holderSeminorm hx hy hxy))
          (mul_le_mul' (le_supENorm hy) (le_holderSeminorm hx hy hxy))

/-- **Hölder product inequality**: `‖fg‖_{C^{0,γ}(A)} ≤ ‖f‖_{C^{0,γ}(A)} ‖g‖_{C^{0,γ}(A)}`. -/
theorem holderENorm_mul_le :
    holderENorm γ (fun x => u x * v x) A ≤ holderENorm γ u A * holderENorm γ v A := by
  unfold holderENorm
  calc supENorm (fun x => u x * v x) A + holderSeminorm γ (fun x => u x * v x) A
      ≤ supENorm u A * supENorm v A
          + (supENorm u A * holderSeminorm γ v A + supENorm v A * holderSeminorm γ u A) :=
        add_le_add supENorm_mul_le holderSeminorm_mul_le
    _ ≤ supENorm u A * supENorm v A + supENorm u A * holderSeminorm γ v A
          + holderSeminorm γ u A * supENorm v A + holderSeminorm γ u A * holderSeminorm γ v A := by
        rw [mul_comm (supENorm v A)]
        calc _ = supENorm u A * supENorm v A + supENorm u A * holderSeminorm γ v A
              + holderSeminorm γ u A * supENorm v A := by ring
          _ ≤ _ := le_self_add
    _ = (supENorm u A + holderSeminorm γ u A) * (supENorm v A + holderSeminorm γ v A) := by ring

/-! ### Boundary values of continuous functions -/

/-- For `u` continuous on `Ā`, `|u x| ≤ sup_A |u|` for every `x ∈ Ā` (in particular on `∂A`). -/
theorem enorm_le_supENorm_of_continuousOn_closure (hu : ContinuousOn u (closure A)) {x : X}
    (hx : x ∈ closure A) : ‖u x‖ₑ ≤ supENorm u A := by
  haveI : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h1 : Tendsto u (𝓝[A] x) (𝓝 (u x)) :=
    ((hu x hx).tendsto).mono_left (nhdsWithin_mono x subset_closure)
  have h2 : Tendsto (fun y => ‖u y‖ₑ) (𝓝[A] x) (𝓝 ‖u x‖ₑ) :=
    (continuous_enorm.tendsto _).comp h1
  exact le_of_tendsto h2 (eventually_nhdsWithin_of_forall fun y hy => le_supENorm hy)

end HolderSpace
