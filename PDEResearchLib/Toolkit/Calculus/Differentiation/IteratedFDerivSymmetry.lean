import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetry of iterated derivatives

For a map `f : E → F` between real normed spaces that is `C^j` at `x`, the iterated derivative
`D^j f x` is a symmetric multilinear map: `D^j f x (v ∘ σ) = D^j f x v` for every permutation
`σ` of the directions (`PDEResLib.iteratedFDeriv_comp_perm_of_contDiff`). Mathlib has this only
for analytic functions (`ContDiffAt.iteratedFDeriv_comp_perm`, with smoothness `ω`).

All pointwise statements assume only the finite smoothness they need at the point
(`ContDiffAt ℝ m f x`), or the differentiability of `D^j f` at the point.

## Main results

* `PDEResLib.contDiff_iteratedFDeriv_apply`: `y ↦ D^j f y t` is `C^∞` for `f` of class `C^∞`.
* `PDEResLib.fderiv_fderiv_apply_comm`: second derivatives commute, `∂_a ∂_b g = ∂_b ∂_a g`.
* `PDEResLib.iteratedFDeriv_succ_apply_cons`: `D^{j+1} f x (a, w) = ∂_a [D^j f (·) w] x`.
* `PDEResLib.iteratedFDeriv_comp_perm_of_contDiff`: **symmetry of iterated derivatives**.
* `PDEResLib.iteratedFDeriv_iteratedFDeriv_apply`: `Dⁿ [Dᵏ f(·)(w)](x)(u) = Dⁿ⁺ᵏ f(x)(u, w)`,
  and `PDEResLib.iteratedFDeriv_fderiv_apply_comm`: `Dⁿ (∂ᵥ f) = ∂ᵥ Dⁿ f`.
* `PDEResLib.iteratedFDeriv_get_eq_of_perm`, `PDEResLib.iteratedFDeriv_eq_of_perm`: iterated
  derivatives along lists (resp. tuples) of directions that are permutations of each other agree;
  `PDEResLib.iteratedFDeriv_ofFn_get`, `PDEResLib.iteratedFDeriv_apply_cast`: reindexing glue.

## Implementation notes

The symmetry is proved by induction on the order: adjacent transpositions generate the
symmetric group (`Equiv.Perm.mclosure_swap_castSucc_succ`); the first two directions commute by
the symmetry of second derivatives (`ContDiffAt.isSymmSndFDerivAt`), the later ones by the
induction hypothesis, which holds on a neighbourhood of `x` (`ContDiffAt.eventually`), so that
the derivatives at `x` of the two sides agree (`Filter.EventuallyEq.fderiv_eq`).
-/

open scoped ContDiff Topology

namespace PDEResLib

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The function `y ↦ D^j f y t` is `C^∞` for `f` of class `C^∞`. -/
theorem contDiff_iteratedFDeriv_apply {f : E → F} (hf : ContDiff ℝ ∞ f) (j : ℕ)
    (t : Fin j → E) : ContDiff ℝ ∞ fun y => iteratedFDeriv ℝ j f y t :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F t).contDiff.comp
    (hf.iteratedFDeriv_right (m := ∞) (by exact_mod_cast le_top))

/-- **Second derivatives commute**: `∂_a (∂_b g) = ∂_b (∂_a g)` at a point where `g` is
`C²`. -/
theorem fderiv_fderiv_apply_comm {g : E → F} {x : E} (hg : ContDiffAt ℝ 2 g x) (a b : E) :
    fderiv ℝ (fun y => fderiv ℝ g y b) x a = fderiv ℝ (fun y => fderiv ℝ g y a) x b := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply h2 (differentiableAt_const _),
    fderiv_clm_apply h2 (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hg.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq a b

/-- `D^{j+1} f x (a, w) = ∂_a [D^j f (·) w] x` when `D^j f` is differentiable at `x`. -/
theorem iteratedFDeriv_succ_apply_cons {f : E → F} {j : ℕ} {x : E}
    (hf : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x) (a : E) (w : Fin j → E) :
    iteratedFDeriv ℝ (j + 1) f x (Fin.cons a w) =
      fderiv ℝ (fun y => iteratedFDeriv ℝ j f y w) x a := by
  rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hf]
  simp

/-- **Symmetry of iterated derivatives** at a point where `f` is `C^j`:
`D^j f x (v ∘ σ) = D^j f x v` for every permutation `σ` of the directions. -/
theorem iteratedFDeriv_comp_perm_of_contDiff {f : E → F} {j : ℕ} {x : E}
    (hf : ContDiffAt ℝ j f x) (v : Fin j → E) (σ : Equiv.Perm (Fin j)) :
    iteratedFDeriv ℝ j f x (v ∘ σ) = iteratedFDeriv ℝ j f x v := by
  induction j generalizing x with
  | zero =>
    rw [Subsingleton.elim σ 1]
    rfl
  | succ j ih =>
    have hf' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (j + 1 : ℕ) f y := hf.eventually (by simp)
    -- invariance under the adjacent transpositions
    have hswap : ∀ (i : Fin j) (v : Fin (j + 1) → E),
        iteratedFDeriv ℝ (j + 1) f x (v ∘ Equiv.swap i.castSucc i.succ) =
          iteratedFDeriv ℝ (j + 1) f x v := by
      intro i v
      cases j with
      | zero => exact i.elim0
      | succ j =>
        have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) f) x :=
          hf.differentiableAt_iteratedFDeriv (by norm_cast; omega)
        induction i using Fin.cases with
        | zero =>
          -- the first two directions: second derivatives commute
          set t : Fin j → E := fun m => v m.succ.succ
          have e1 : v = Fin.cons (v 0) (Fin.cons (v 1) t) := by
            funext m
            exact Fin.cases rfl (fun m => Fin.cases rfl (fun m => rfl) m) m
          have e2 : v ∘ Equiv.swap (0 : Fin (j + 1)).castSucc (0 : Fin (j + 1)).succ =
              Fin.cons (v 1) (Fin.cons (v 0) t) := by
            funext m
            refine Fin.cases ?_ (fun m => Fin.cases ?_ (fun m => ?_) m) m
            · simp
            · simp
            · simp only [Function.comp_apply, Fin.cons_succ]
              rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
          have hev : ∀ a, (fun y => iteratedFDeriv ℝ (j + 1) f y (Fin.cons a t)) =ᶠ[𝓝 x]
              fun y => fderiv ℝ (fun z => iteratedFDeriv ℝ j f z t) y a := fun a =>
            hf'.mono fun y hy => iteratedFDeriv_succ_apply_cons
              (hy.differentiableAt_iteratedFDeriv (by norm_cast; omega)) a t
          have hg : ContDiffAt ℝ 2 (fun y => iteratedFDeriv ℝ j f y t) x :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F t).contDiff.contDiffAt.comp
              x (hf.iteratedFDeriv_right (by norm_cast; omega))
          rw [e2]
          conv_rhs => rw [e1]
          rw [iteratedFDeriv_succ_apply_cons hd, iteratedFDeriv_succ_apply_cons hd,
            (hev _).fderiv_eq, (hev _).fderiv_eq]
          exact fderiv_fderiv_apply_comm hg _ _
        | succ i =>
          -- later directions: symmetry of the lower-order derivative near `x`
          set t : Fin (j + 1) → E := fun m => v m.succ
          have e1 : v = Fin.cons (v 0) t := by
            funext m
            exact Fin.cases rfl (fun m => rfl) m
          have e2 : v ∘ Equiv.swap i.succ.castSucc i.succ.succ =
              Fin.cons (v 0) (t ∘ Equiv.swap i.castSucc i.succ) := by
            funext m
            refine Fin.cases ?_ (fun m => ?_) m
            · simp only [Function.comp_apply, Fin.cons_zero]
              rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
            · simp only [Function.comp_apply, Fin.cons_succ, t, ← Fin.succ_castSucc]
              rw [← (Fin.succ_injective _).swap_apply]
          rw [e2]
          conv_rhs => rw [e1]
          rw [iteratedFDeriv_succ_apply_cons hd, iteratedFDeriv_succ_apply_cons hd]
          have hev : (fun y => iteratedFDeriv ℝ (j + 1) f y (t ∘ Equiv.swap i.castSucc i.succ))
              =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ (j + 1) f y t :=
            hf'.mono fun y hy => ih (hy.of_le (by norm_cast; omega)) t _
          rw [hev.fderiv_eq]
    -- adjacent transpositions generate all permutations
    let M : Submonoid (Equiv.Perm (Fin (j + 1))) :=
      { carrier := {σ | ∀ v : Fin (j + 1) → E,
          iteratedFDeriv ℝ (j + 1) f x (v ∘ σ) = iteratedFDeriv ℝ (j + 1) f x v}
        one_mem' := fun v => rfl
        mul_mem' := fun {σ τ} hσ hτ v => by
          simp only [Set.mem_setOf_eq, Equiv.Perm.coe_mul] at hσ hτ ⊢
          exact (hτ (v ∘ σ)).trans (hσ v) }
    have hM : Submonoid.closure (Set.range fun i : Fin j => Equiv.swap i.castSucc i.succ) ≤ M :=
      Submonoid.closure_le.2 (Set.range_subset_iff.2 fun i v => hswap i v)
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hM
    exact hM (Submonoid.mem_top σ) v

end Symmetry

/-! ### Tuples and lists of directions -/

section Tuples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Reindexing the directions along `Fin.cast`: `D^m f x (v ∘ Fin.cast h) = D^n f x v`. -/
theorem iteratedFDeriv_apply_cast {f : E → F} {m n : ℕ} (h : m = n) (x : E)
    (v : Fin n → E) : iteratedFDeriv ℝ m f x (v ∘ Fin.cast h) = iteratedFDeriv ℝ n f x v := by
  subst h; rfl

/-- `Dⁿ [Dᵏ f(·)(w)](x)(u) = Dⁿ⁺ᵏ f(x)(u, w)` at a point where `f` is `C^{n+k}`. -/
theorem iteratedFDeriv_iteratedFDeriv_apply {f : E → F} {k n : ℕ} {x : E}
    (hf : ContDiffAt ℝ (n + k) f x) (w : Fin k → E) (u : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => iteratedFDeriv ℝ k f y w) x u =
      iteratedFDeriv ℝ (n + k) f x (Fin.append u w) := by
  induction n generalizing x with
  | zero =>
    rw [Fin.append_left_nil u w rfl, iteratedFDeriv_apply_cast]
    simp
  | succ n ih =>
    have hg : ContDiffAt ℝ (n + 1 : ℕ) (fun y => iteratedFDeriv ℝ k f y w) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F w).contDiff.contDiffAt.comp
        x (hf.iteratedFDeriv_right le_rfl)
    have hev : (fun y => iteratedFDeriv ℝ n (fun z => iteratedFDeriv ℝ k f z w) y (Fin.tail u))
        =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ (n + k) f y (Fin.append (Fin.tail u) w) :=
      (hf.eventually (by exact_mod_cast ENat.coe_ne_top (n + 1 + k))).mono fun y hy =>
        ih (hy.of_le (by norm_cast; omega)) _
    rw [← Fin.cons_self_tail u,
      iteratedFDeriv_succ_apply_cons (hg.differentiableAt_iteratedFDeriv (m := n)
        (by norm_cast; omega)), Fin.append_cons, iteratedFDeriv_apply_cast,
      iteratedFDeriv_succ_apply_cons (hf.differentiableAt_iteratedFDeriv (m := n + k)
        (by norm_cast; omega)), hev.fderiv_eq]

/-- `Dⁿ (∂ᵥ f) = ∂ᵥ Dⁿ f` at a point where `f` is `C^{n+1}`. -/
theorem iteratedFDeriv_fderiv_apply_comm {f : E → F} {n : ℕ} {x : E}
    (hf : ContDiffAt ℝ (n + 1) f x) (v : E) (w : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x w =
      fderiv ℝ (fun y => iteratedFDeriv ℝ n f y w) x v := by
  have h1 : iteratedFDeriv ℝ (n + 1) f x (Fin.snoc w v) =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x w := by
    rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
    have e : (fun y => fderiv ℝ f y v) = ContinuousLinearMap.apply ℝ F v ∘ fderiv ℝ f := rfl
    rw [e, (ContinuousLinearMap.apply ℝ F v).iteratedFDeriv_comp_left hf.fderiv_right_succ
      le_rfl]
    rfl
  rw [← h1, ← iteratedFDeriv_succ_apply_cons (hf.differentiableAt_iteratedFDeriv (m := n)
    (by norm_cast; omega)), Fin.snoc_eq_cons_rotate]
  exact iteratedFDeriv_comp_perm_of_contDiff (by exact_mod_cast hf) _ (finRotate (n + 1))

/-- The iterated derivative along the list `List.ofFn v` is the one along `v`. -/
theorem iteratedFDeriv_ofFn_get {f : E → F} {n : ℕ} (v : Fin n → E) (x : E) :
    iteratedFDeriv ℝ (List.ofFn v).length f x (fun k => (List.ofFn v).get k) =
      iteratedFDeriv ℝ n f x v := by
  have h : (List.ofFn v).length = n := List.length_ofFn
  have e : (fun k => (List.ofFn v).get k) = v ∘ Fin.cast h := funext (List.get_ofFn v)
  rw [e, iteratedFDeriv_apply_cast]

/-- Iterated derivatives along permuted lists of directions agree at a point where `f` is
`C^j`, `j` being the common length. -/
theorem iteratedFDeriv_get_eq_of_perm {f : E → F} {l l' : List E} {x : E}
    (hf : ContDiffAt ℝ l.length f x) (h : l.Perm l') :
    iteratedFDeriv ℝ l.length f x (fun k => l.get k) =
      iteratedFDeriv ℝ l'.length f x (fun k => l'.get k) := by
  have hcons : ∀ (a : E) (l : List E),
      (fun k => (a :: l).get k) = Fin.cons a (fun k => l.get k) :=
    fun a l => funext fun k => Fin.cases rfl (fun k => rfl) k
  induction h generalizing x with
  | nil => rfl
  | @cons a l₁ l₂ p ih =>
    simp only [hcons]
    have h₁ : ContDiffAt ℝ (l₁.length + 1 : ℕ) f x := hf
    have h₂ : ContDiffAt ℝ (l₂.length + 1 : ℕ) f x := by rwa [← p.length_eq]
    refine ((iteratedFDeriv_succ_apply_cons
      (h₁.differentiableAt_iteratedFDeriv (by norm_cast; omega)) a _).trans ?_).trans
      (iteratedFDeriv_succ_apply_cons
        (h₂.differentiableAt_iteratedFDeriv (by norm_cast; omega)) a _).symm
    have hev : (fun y => iteratedFDeriv ℝ l₁.length f y (fun k => l₁.get k)) =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ l₂.length f y (fun k => l₂.get k) :=
      (h₁.eventually (by simp)).mono fun y hy => ih (hy.of_le (by norm_cast; omega))
    rw [hev.fderiv_eq]
  | swap a b l =>
    simp only [hcons]
    have e : (Fin.cons b (Fin.cons a fun k => l.get k) : Fin (l.length + 2) → E) =
        (Fin.cons a (Fin.cons b fun k => l.get k)) ∘ Equiv.swap 0 1 := by
      funext k
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
      · simp
      · simp
      · simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
    exact (congrArg _ e).trans (iteratedFDeriv_comp_perm_of_contDiff hf _ _)
  | trans p₁ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ (by rwa [← p₁.length_eq]))

/-- Iterated derivatives along tuples of directions that are permutations of each other agree
at a point where `f` is `C^k`, `k` being the common length. -/
theorem iteratedFDeriv_eq_of_perm {f : E → F} {k k' : ℕ} {v : Fin k → E} {w : Fin k' → E}
    {x : E} (hf : ContDiffAt ℝ k f x) (h : (List.ofFn v).Perm (List.ofFn w)) :
    iteratedFDeriv ℝ k f x v = iteratedFDeriv ℝ k' f x w := by
  rw [← iteratedFDeriv_ofFn_get v, ← iteratedFDeriv_ofFn_get w]
  exact iteratedFDeriv_get_eq_of_perm (by rwa [List.length_ofFn]) h

end Tuples

end PDEResLib
