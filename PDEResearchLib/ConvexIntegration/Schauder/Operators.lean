import PDEResearchLib.ConvexIntegration.Schauder.Periodic
import PDEResearchLib.ConvexIntegration.Schauder.InverseLaplacian

/-!
# Schauder theory on the torus, VII: operators of order `0` and `−1`

On smooth periodic functions on `Fin (n + 1) → ℝ`, with `α ∈ (0, 1)`:

* `exists_holder_pd_pd_invLap`: `[∂ᵢ∂ⱼ Δ⁻¹ f]_α ≤ C [f]_α` (order `0`);
* `leray`: the Leray projector `P v = v − ∇Δ⁻¹ div v` on vector fields, with `div (P v) = 0` and
  `[ (P v)ᵢ ]_α ≤ C Σₖ [vₖ]_α`;
* `symInvDiv`: for `d = n + 1 ≥ 2`, the traceless symmetric inverse divergence
  `R v = a (∇Pw + (∇Pw)ᵀ) + b (∇w + (∇w)ᵀ) + c (div w) Id`, `w = Δ⁻¹(v − ⨍v)`, with
  `a = (d−2)/(2(d−1))`, `b = d/(2(d−1))`, `c = −1/(d−1)` (for `d = 3` the operator of
  De Lellis–Székelyhidi): `R v` is symmetric, trace free, `div (R v) = v − ⨍ v`, and
  `[∂ₖ (R v)ᵢⱼ]_α ≤ C Σₗ [vₗ]_α` (order `−1`).

Matrix fields are functions `x ↦ (i j ↦ ·)`; `div` of a matrix field is taken row-wise:
`(div R)ᵢ = Σⱼ ∂ⱼ Rᵢⱼ`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal NNReal ContDiff

namespace Schauder

/-! ### Elementary helpers -/

section helpers

variable {d : ℕ}

/-- If `f` is smooth, then `f` is differentiable. -/
theorem smooth_differentiable {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

/-- If `f` is smooth, then `f` is twice continuously differentiable. -/
theorem smooth_contDiff_two {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f :=
  hf.of_le (WithTop.coe_le_coe.2 le_top)

/-- If `v` is smooth, then the map `fun y => v y k` is smooth. -/
theorem contDiff_coord' {v : (Fin d → ℝ) → Fin d → ℝ} (hv : ContDiff ℝ ∞ v) (k : Fin d) :
    ContDiff ℝ ∞ (fun y => v y k) :=
  contDiff_pi.1 hv k

/-- `eHolderNorm α (fun x => f x + g x)` is bounded above by `eHolderNorm α f + eHolderNorm α g`.
-/
theorem eHolderNorm_add_le' {α : ℝ≥0} (f g : (Fin d → ℝ) → ℝ) :
    eHolderNorm α (fun x => f x + g x) ≤ eHolderNorm α f + eHolderNorm α g :=
  eHolderNorm_add_le

/-- `eHolderNorm α (fun x => c * f x)` equals `‖c‖₊ * eHolderNorm α f`. -/
theorem eHolderNorm_const_mul {α : ℝ≥0} (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    eHolderNorm α (fun x => c * f x) = ‖c‖₊ * eHolderNorm α f := by
  rw [← eHolderNorm_smul]; rfl

/-- `eHolderNorm α (fun x => f x - g x)` is bounded above by `eHolderNorm α f + eHolderNorm α g`.
-/
theorem eHolderNorm_sub_le' {α : ℝ≥0} (f g : (Fin d → ℝ) → ℝ) :
    eHolderNorm α (fun x => f x - g x) ≤ eHolderNorm α f + eHolderNorm α g := by
  have h : (fun x => f x - g x) = fun x => f x + (-1) * g x := by funext x; ring
  rw [h]
  refine (eHolderNorm_add_le' _ _).trans ?_
  rw [eHolderNorm_const_mul]; simp

/-- `eHolderNorm α (fun x => ∑ k ∈ s, F k x)` is bounded above by `∑ k ∈ s, eHolderNorm α (F k)`.
-/
theorem eHolderNorm_sum_le {α : ℝ≥0} {δ : Type*} (s : Finset δ) (F : δ → (Fin d → ℝ) → ℝ) :
    eHolderNorm α (fun x => ∑ k ∈ s, F k x) ≤ ∑ k ∈ s, eHolderNorm α (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (eHolderNorm_const (X := Fin d → ℝ) α (0 : ℝ)).le
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (eHolderNorm_add_le' _ _).trans (by gcongr)

/-- `eHolderNorm α (fun _ : Fin d → ℝ => c)` vanishes. -/
theorem eHolderNorm_fun_const {α : ℝ≥0} (c : ℝ) : eHolderNorm α (fun _ : Fin d → ℝ => c) = 0 :=
  eHolderNorm_const (X := Fin d → ℝ) α c

/-- `eHolderNorm α (fun x => f x - c)` equals `eHolderNorm α f`. -/
theorem eHolderNorm_sub_const {α : ℝ≥0} (f : (Fin d → ℝ) → ℝ) (c : ℝ) :
    eHolderNorm α (fun x => f x - c) = eHolderNorm α f := by
  apply le_antisymm
  · have := eHolderNorm_sub_le' (α := α) f (fun _ => c)
    rwa [eHolderNorm_fun_const, add_zero] at this
  · have := eHolderNorm_add_le' (α := α) (fun x => f x - c) (fun _ => c)
    simp only [sub_add_cancel] at this
    rwa [eHolderNorm_fun_const, add_zero] at this

/-- If `f` is differentiable and `g` is differentiable, then the partial derivative of `fun y => f
y + g y` in direction `i` is given pointwise by `fun y => pd i f y + pd i g y`. -/
theorem pd_fun_add {f g : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin d) : pd i (fun y => f y + g y) = fun y => pd i f y + pd i g y :=
  pd_add hf hg i

/-- If `f` is differentiable and `g` is differentiable, then the partial derivative of `fun y => f
y - g y` in direction `i` is given pointwise by `fun y => pd i f y - pd i g y`. -/
theorem pd_fun_sub {f g : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin d) : pd i (fun y => f y - g y) = fun y => pd i f y - pd i g y :=
  pd_sub hf hg i

/-- If `f` is differentiable, then the partial derivative of `fun y => c * f y` in direction `i`
is given pointwise by `fun y => c * pd i f y`. -/
theorem pd_fun_const_mul {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (i : Fin d) :
    pd i (fun y => c * f y) = fun y => c * pd i f y :=
  pd_const_smul hf c i

/-- If `f` is differentiable, then the partial derivative of `fun y => f y - c` in direction `i`
equals the partial derivative of `f` in direction `i`. -/
theorem pd_fun_sub_const {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (i : Fin d) :
    pd i (fun y => f y - c) = pd i f := by
  rw [pd_fun_sub hf (differentiable_const c), pd_const]
  funext y; simp

/-- The partial derivative of `fun y => if p then f y else 0` in direction `i` is given pointwise
by `fun y => if p then pd i f y else 0`. -/
theorem pd_fun_ite {f : (Fin d → ℝ) → ℝ} (p : Prop) [Decidable p] (i : Fin d) :
    pd i (fun y => if p then f y else 0) = fun y => if p then pd i f y else 0 := by
  funext y
  by_cases hp : p <;> simp [hp, pd_const]

/-- The Laplacian of a finite sum of smooth functions. -/
theorem lap_sum {δ : Type*} (s : Finset δ) {F : δ → (Fin d → ℝ) → ℝ}
    (hF : ∀ k ∈ s, ContDiff ℝ ∞ (F k)) :
    lap (fun x => ∑ k ∈ s, F k x) = fun x => ∑ k ∈ s, lap (F k) x := by
  funext x
  have h1 : ∀ i, pd i (fun x => ∑ k ∈ s, F k x) = fun x => ∑ k ∈ s, pd i (F k) x := fun i =>
    pd_sum s (fun k hk => smooth_differentiable (hF k hk)) i
  have h2 : ∀ i, pd i (fun x => ∑ k ∈ s, pd i (F k) x)
      = fun x => ∑ k ∈ s, pd i (pd i (F k)) x := fun i =>
    pd_sum s (fun k hk => smooth_differentiable (contDiff_pd_smooth (hF k hk) i)) i
  simp only [Schauder.lap, h1, h2]
  exact Finset.sum_comm

end helpers

variable {n : ℕ}

/-- `[∂ᵢ∂ⱼ Δ⁻¹ f]_α ≤ C [f]_α` for smooth periodic zero-mean `f`. -/
theorem exists_holder_pd_pd_invLap {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ f : (Fin (n + 1) → ℝ) → ℝ, Admissible f → ∀ i j,
      eHolderNorm α (pd i (pd j (invLap f))) ≤ C * eHolderNorm α f := by
  obtain ⟨C, hC⟩ := exists_eHolderNorm_pd_pd_le_mul_eHolderNorm_lap (n := n) hα0 hα1
  refine ⟨C, fun f hf i j => ?_⟩
  have h := hC (invLap f) (admissible_invLap f).1 (admissible_invLap f).2.1 i j
  rwa [lap_invLap hf] at h

/-- The mean of a function on the torus. -/
noncomputable def mean (f : (Fin (n + 1) → ℝ) → ℝ) : ℝ := ∫ x, f x ∂(vol (Fin (n + 1)))

/-- A smooth periodic function minus its mean is admissible. -/
theorem admissible_sub_mean {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : IsPeriodic f) : Admissible (fun y => f y - mean f) := by
  refine ⟨hf.sub contDiff_const, fun m x => by simp only [hp m x], ?_⟩
  rw [integral_sub (integrable_vol_of_continuous hf.continuous) (integrable_const _)]
  simp [mean]

/-- The divergence of a smooth periodic vector field is admissible. -/
theorem admissible_div {w : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hw : ContDiff ℝ ∞ w)
    (hp : IsPeriodic w) : Admissible (div w) :=
  ⟨contDiff_div_smooth hw, hp.div, Torus.integral_div_eq_zero (hw.of_le (by simp)) hp⟩

/-- The Leray projector `P v = v − ∇Δ⁻¹ div v`. -/
noncomputable def leray (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun i => v x i - pd i (invLap (div v)) x

variable {v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- If `w` is smooth, then the partial derivative of `fun y => leray w y i` in direction `j` is
given pointwise by `fun y => pd j (fun y => w y i) y - pd j (pd i (invLap (div w))) y`. -/
theorem pd_leray_apply {w : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hw : ContDiff ℝ ∞ w)
    (i j : Fin (n + 1)) :
    pd j (fun y => leray w y i)
      = fun y => pd j (fun y => w y i) y - pd j (pd i (invLap (div w))) y :=
  pd_fun_sub (smooth_differentiable (contDiff_coord' hw i))
    (smooth_differentiable (contDiff_pd_smooth (admissible_invLap _).1 i)) j

/-- If `v` is smooth and `v` is periodic, then `div (leray v) x` vanishes. -/
theorem div_leray (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v) (x : Fin (n + 1) → ℝ) :
    div (leray v) x = 0 := by
  have hl : ∑ i, pd i (pd i (invLap (div v))) x = div v x :=
    congrFun (lap_invLap (admissible_div hv hp)) x
  have : div (leray v) x
      = ∑ i, (pd i (fun y => v y i) x - pd i (pd i (invLap (div v))) x) :=
    Finset.sum_congr rfl fun i _ => by rw [pd_leray_apply hv i i]
  rw [this, Finset.sum_sub_distrib, hl]
  exact sub_self _

/-- `Δ⁻¹ div v = Σₖ ∂ₖ Δ⁻¹ (vₖ − ⨍ vₖ)`. -/
theorem invLap_div_eq (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v) :
    invLap (div v)
      = fun x => ∑ k, pd k (invLap (fun y => v y k - mean (fun z => v z k))) x := by
  set W : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
    fun k => invLap (fun y => v y k - mean (fun z => v z k)) with hW
  have hWs : ∀ k, ContDiff ℝ ∞ (W k) := fun k => (admissible_invLap _).1
  have hWp : ∀ k, IsPeriodic (W k) := fun k => (admissible_invLap _).2.1
  have hlapW : ∀ k, lap (W k) = fun y => v y k - mean (fun z => v z k) := fun k =>
    lap_invLap (admissible_sub_mean (contDiff_coord' hv k) (hp.apply k))
  apply invLap_eq_of
  · refine ⟨ContDiff.sum fun k _ => contDiff_pd_smooth (hWs k) k,
      IsPeriodic.sum Finset.univ fun k _ => (hWp k).pd k, ?_⟩
    rw [integral_finsetSum _ fun k _ =>
      integrable_vol_of_continuous (contDiff_pd_smooth (hWs k) k).continuous]
    exact Finset.sum_eq_zero fun k _ =>
      Torus.integral_pd_eq_zero ((hWs k).of_le (by simp)) (hWp k) k
  · rw [lap_sum _ fun k _ => contDiff_pd_smooth (hWs k) k]
    funext x
    unfold Torus.div
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pd_lap (hWs k), hlapW k, pd_fun_sub_const (smooth_differentiable (contDiff_coord' hv k))]

/-- If `v` is smooth and `v` is periodic, then the map `fun x => leray v x i` is given pointwise
by `fun x => v x i - ∑ k, pd i (pd k (invLap (fun y => v y k - mean (fun z => v z k)))) x`. -/
theorem leray_apply_eq (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v) (i : Fin (n + 1)) :
    (fun x => leray v x i) = fun x => v x i
      - ∑ k, pd i (pd k (invLap (fun y => v y k - mean (fun z => v z k)))) x := by
  funext x
  simp only [leray]
  rw [invLap_div_eq hv hp, pd_sum _ (fun k _ => smooth_differentiable
    (contDiff_pd_smooth (admissible_invLap _).1 k))]

/-- The Leray projection on smooth periodic vector fields is bounded componentwise in the Hölder
norm for exponents strictly between zero and one. -/
theorem exists_holder_leray {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, ContDiff ℝ ∞ v → IsPeriodic v → ∀ i,
      eHolderNorm α (fun x => leray v x i) ≤ C * ∑ k, eHolderNorm α (fun x => v x k) := by
  obtain ⟨C₀, hC₀⟩ := exists_holder_pd_pd_invLap (n := n) hα0 hα1
  refine ⟨1 + C₀, fun v hv hp i => ?_⟩
  rw [leray_apply_eq hv hp i]
  set S := ∑ k, eHolderNorm α (fun x => v x k)
  have hk : ∀ k, eHolderNorm α
      (pd i (pd k (invLap (fun y => v y k - mean (fun z => v z k)))))
      ≤ C₀ * eHolderNorm α (fun x => v x k) := fun k => by
    have := hC₀ _ (admissible_sub_mean (contDiff_coord' hv k) (hp.apply k)) i k
    rwa [eHolderNorm_sub_const] at this
  have hi : eHolderNorm α (fun x => v x i) ≤ S :=
    Finset.single_le_sum (f := fun k => eHolderNorm α (fun x => v x k))
      (fun _ _ => zero_le) (Finset.mem_univ i)
  calc _ ≤ eHolderNorm α (fun x => v x i) + eHolderNorm α (fun x =>
          ∑ k, pd i (pd k (invLap (fun y => v y k - mean (fun z => v z k)))) x) :=
        eHolderNorm_sub_le' _ _
    _ ≤ S + ∑ k, C₀ * eHolderNorm α (fun x => v x k) :=
        add_le_add hi ((eHolderNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk k))
    _ = (1 + C₀ : ℝ≥0) * S := by
        rw [← Finset.mul_sum, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]

/-- `w = Δ⁻¹(v − ⨍ v)` componentwise. -/
noncomputable def invLapVec (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun i => invLap (fun y => v y i - mean (fun z => v z i)) x

/-- The map `fun y => invLapVec v y k` is smooth. -/
theorem contDiff_invLapVec_apply (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ContDiff ℝ ∞ (fun y => invLapVec v y k) :=
  (admissible_invLap _).1

/-- `invLapVec v` is smooth. -/
theorem contDiff_invLapVec (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    ContDiff ℝ ∞ (invLapVec v) :=
  contDiff_pi.2 fun k => contDiff_invLapVec_apply v k

/-- `invLapVec v` is periodic. -/
theorem isPeriodic_invLapVec (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    IsPeriodic (invLapVec v) :=
  IsPeriodic.pi (F := fun k y => invLapVec v y k) fun _ => (admissible_invLap _).2.1

/-- The divergence of the componentwise inverse Laplacian is admissible for admissible vector
data. -/
theorem admissible_div_invLapVec (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    Admissible (div (invLapVec v)) :=
  admissible_div (contDiff_invLapVec v) (isPeriodic_invLapVec v)

/-- **The traceless symmetric inverse divergence** `R v`. -/
noncomputable def symInvDiv (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) : ℝ :=
  let d : ℝ := n + 1
  let w := invLapVec v
  let Pw := leray w
  (d - 2) / (2 * (d - 1)) * (pd j (fun y => Pw y i) x + pd i (fun y => Pw y j) x)
    + d / (2 * (d - 1)) * (pd j (fun y => w y i) x + pd i (fun y => w y j) x)
    - 1 / (d - 1) * (if i = j then div w x else 0)

/-- `symInvDiv v x` is symmetric in its last two arguments. -/
theorem symInvDiv_symm (x : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    symInvDiv v x i j = symInvDiv v x j i := by
  unfold symInvDiv
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, if_false]
    ring

/-- The coefficient `a = (d − 2)/(2(d − 1))`. -/
noncomputable def coefA (n : ℕ) : ℝ := ((n : ℝ) + 1 - 2) / (2 * ((n : ℝ) + 1 - 1))

/-- Explicit form of `R v` (using `a + b = 1`): with `φ = Δ⁻¹ div w`,
`Rᵢⱼ = ∂ⱼwᵢ + ∂ᵢwⱼ − 2a ∂ᵢ∂ⱼφ − c δᵢⱼ div w`. -/
theorem symInvDiv_eq (hn : 1 ≤ n) (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    symInvDiv v x i j = pd j (fun y => invLapVec v y i) x + pd i (fun y => invLapVec v y j) x
      - 2 * coefA n * pd i (pd j (invLap (div (invLapVec v)))) x
      - 1 / ((n : ℝ) + 1 - 1) * (if i = j then div (invLapVec v) x else 0) := by
  have hφ : ContDiff ℝ ∞ (invLap (div (invLapVec v))) := (admissible_invLap _).1
  unfold symInvDiv
  simp only
  rw [pd_leray_apply (contDiff_invLapVec v) i j, pd_leray_apply (contDiff_invLapVec v) j i,
    pd_comm (smooth_contDiff_two hφ) j i]
  have hn' : ((n : ℝ) + 1 - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    intro h; linarith
  have hb : ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1 - 1))
      = 1 - ((n : ℝ) + 1 - 2) / (2 * ((n : ℝ) + 1 - 1)) := by
    field_simp; ring
  rw [hb, coefA]
  ring

/-- Assume `1 ≤ n`, `v` is smooth, and `v` is periodic. Then `∑ i, symInvDiv v x i i` vanishes. -/
theorem trace_symInvDiv (hn : 1 ≤ n) (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v)
    (x : Fin (n + 1) → ℝ) : ∑ i, symInvDiv v x i i = 0 := by
  have hl : ∑ i, pd i (pd i (invLap (div (invLapVec v)))) x = div (invLapVec v) x :=
    congrFun (lap_invLap (admissible_div_invLapVec v)) x
  have hd : ∑ i, pd i (fun y => invLapVec v y i) x = div (invLapVec v) x := rfl
  simp only [symInvDiv_eq hn, if_true]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hl, hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, coefA]
  have hn' : ((n : ℝ) + 1 - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    intro h; linarith
  field_simp
  push_cast
  ring

/-- `∂ₖ Rᵢⱼ` in terms of second derivatives of `w` and third derivatives of `φ`. -/
theorem pd_symInvDiv (hn : 1 ≤ n) (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (i j k : Fin (n + 1)) :
    pd k (fun y => symInvDiv v y i j) = fun y =>
      pd k (pd j (fun y => invLapVec v y i)) y + pd k (pd i (fun y => invLapVec v y j)) y
      - 2 * coefA n * pd k (pd i (pd j (invLap (div (invLapVec v))))) y
      - 1 / ((n : ℝ) + 1 - 1) * (if i = j then pd k (div (invLapVec v)) y else 0) := by
  have hw := contDiff_invLapVec_apply v
  have hφ : ContDiff ℝ ∞ (invLap (div (invLapVec v))) := (admissible_invLap _).1
  have hD : ContDiff ℝ ∞ (div (invLapVec v)) := contDiff_div_smooth (contDiff_invLapVec v)
  have hite : ContDiff ℝ ∞ (fun y => if i = j then div (invLapVec v) y else 0) := by
    by_cases h : i = j
    · simpa [h] using hD
    · simpa [h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin (n + 1) → ℝ => (0 : ℝ)))
  have e : (fun y => symInvDiv v y i j) = fun y =>
      pd j (fun y => invLapVec v y i) y + pd i (fun y => invLapVec v y j) y
      - 2 * coefA n * pd i (pd j (invLap (div (invLapVec v)))) y
      - 1 / ((n : ℝ) + 1 - 1) * (if i = j then div (invLapVec v) y else 0) := by
    funext y; exact symInvDiv_eq hn v y i j
  have d1 := smooth_differentiable (contDiff_pd_smooth (hw i) j)
  have d2 := smooth_differentiable (contDiff_pd_smooth (hw j) i)
  have d3 := smooth_differentiable (contDiff_pd_smooth (contDiff_pd_smooth hφ j) i)
  have d4 := smooth_differentiable hite
  rw [e]
  simp (disch := fun_prop) only [pd_fun_sub, pd_fun_add, pd_fun_const_mul, pd_fun_ite]

/-- `div (R v) = v − ⨍ v`. -/
theorem div_symInvDiv (hn : 1 ≤ n) (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v)
    (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ j, pd j (fun y => symInvDiv v y i j) x = v x i - mean (fun z => v z i) := by
  set w := invLapVec v with hwdef
  set φ := invLap (div w) with hφdef
  have hw := contDiff_invLapVec_apply v
  have hφ : ContDiff ℝ ∞ φ := (admissible_invLap _).1
  -- `Σⱼ ∂ⱼ∂ⱼ wᵢ = vᵢ − ⨍ vᵢ`
  have h1 : ∑ j, pd j (pd j (fun y => w y i)) x = v x i - mean (fun z => v z i) :=
    congrFun (lap_invLap (admissible_sub_mean (contDiff_coord' hv i) (hp.apply i))) x
  -- `Σⱼ ∂ⱼ∂ᵢ wⱼ = ∂ᵢ div w`
  have h2 : ∑ j, pd j (pd i (fun y => w y j)) x = pd i (div w) x := by
    have : pd i (div w) = fun y => ∑ j, pd i (pd j (fun y => w y j)) y :=
      pd_sum _ (fun j _ => smooth_differentiable (contDiff_pd_smooth (hw j) j)) i
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by rw [pd_comm (smooth_contDiff_two (hw j)) j i]
  -- `Σⱼ ∂ⱼ∂ᵢ∂ⱼ φ = ∂ᵢ Δφ = ∂ᵢ div w`
  have h3 : ∑ j, pd j (pd i (pd j φ)) x = pd i (div w) x := by
    have hl : lap φ = div w := lap_invLap (admissible_div_invLapVec v)
    rw [← hl, pd_lap hφ]
    exact Finset.sum_congr rfl fun j _ => by
      rw [pd_comm (smooth_contDiff_two hφ) i j]
  simp only [pd_symInvDiv hn]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ i), h1, h2, h3, coefA]
  have hn' : ((n : ℝ) + 1 - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    intro h; linarith
  field_simp
  ring

/-- `R` is of order `−1`: `[∂ₖ (R v)ᵢⱼ]_α ≤ C Σₗ [vₗ]_α`. -/
theorem exists_holder_pd_symInvDiv (hn : 1 ≤ n) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, ContDiff ℝ ∞ v → IsPeriodic v →
      ∀ i j k, eHolderNorm α (pd k (fun x => symInvDiv v x i j))
        ≤ C * ∑ l, eHolderNorm α (fun x => v x l) := by
  obtain ⟨C₀, hC₀⟩ := exists_holder_pd_pd_invLap (n := n) hα0 hα1
  set A : ℝ := 2 * coefA n
  set c : ℝ := 1 / ((n : ℝ) + 1 - 1)
  refine ⟨2 * C₀ + ‖A‖₊ * (C₀ * C₀) + ‖c‖₊ * C₀, fun v hv hp i j k => ?_⟩
  set S := ∑ l, eHolderNorm α (fun x => v x l)
  have hw := contDiff_invLapVec_apply v
  have hD := admissible_div_invLapVec v
  -- second derivatives of `w`
  have hw2' : ∀ a b l, eHolderNorm α (pd a (pd b (fun y => invLapVec v y l)))
      ≤ C₀ * eHolderNorm α (fun x => v x l) := by
    intro a b l
    have := hC₀ _ (admissible_sub_mean (contDiff_coord' hv l) (hp.apply l)) a b
    rwa [eHolderNorm_sub_const] at this
  have hw2 : ∀ a b l, eHolderNorm α (pd a (pd b (fun y => invLapVec v y l))) ≤ C₀ * S := by
    intro a b l
    refine (hw2' a b l).trans ?_
    gcongr
    exact Finset.single_le_sum (f := fun l => eHolderNorm α (fun x => v x l))
      (fun _ _ => zero_le) (Finset.mem_univ l)
  -- first derivatives of `div w`
  have hDb : ∀ a, eHolderNorm α (pd a (div (invLapVec v))) ≤ C₀ * S := by
    intro a
    have e : pd a (div (invLapVec v))
        = fun y => ∑ l, pd a (pd l (fun y => invLapVec v y l)) y :=
      pd_sum _ (fun l _ => smooth_differentiable (contDiff_pd_smooth (hw l) l)) a
    rw [e, Finset.mul_sum]
    exact (eHolderNorm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hw2' a l l)
  -- third derivatives of `φ = Δ⁻¹ div w`
  have hφ3 : eHolderNorm α (pd k (pd i (pd j (invLap (div (invLapVec v))))))
      ≤ C₀ * (C₀ * S) := by
    rw [pd_invLap hD j]
    have hDj : Admissible (pd j (div (invLapVec v))) :=
      ⟨contDiff_pd_smooth hD.1 j, hD.2.1.pd j,
        Torus.integral_pd_eq_zero (hD.1.of_le (by simp)) hD.2.1 j⟩
    exact (hC₀ _ hDj k i).trans (by gcongr; exact hDb j)
  have hite : eHolderNorm α (fun y => if i = j then pd k (div (invLapVec v)) y else 0)
      ≤ C₀ * S := by
    by_cases h : i = j
    · simp only [h, if_true]; exact hDb k
    · simp only [h, if_false, eHolderNorm_fun_const]; exact zero_le
  rw [pd_symInvDiv hn v i j k]
  have b1 : eHolderNorm α (fun y =>
      pd k (pd j (fun y => invLapVec v y i)) y + pd k (pd i (fun y => invLapVec v y j)) y
      - 2 * coefA n * pd k (pd i (pd j (invLap (div (invLapVec v))))) y
      - 1 / ((n : ℝ) + 1 - 1) * (if i = j then pd k (div (invLapVec v)) y else 0))
      ≤ eHolderNorm α (pd k (pd j (fun y => invLapVec v y i)))
        + eHolderNorm α (pd k (pd i (fun y => invLapVec v y j)))
        + ‖A‖₊ * eHolderNorm α (pd k (pd i (pd j (invLap (div (invLapVec v))))))
        + ‖c‖₊ * eHolderNorm α (fun y => if i = j then pd k (div (invLapVec v)) y else 0) := by
    refine (eHolderNorm_sub_le' _ _).trans ?_
    rw [eHolderNorm_const_mul]
    gcongr
    refine (eHolderNorm_sub_le' _ _).trans ?_
    rw [eHolderNorm_const_mul]
    gcongr
    exact eHolderNorm_add_le' _ _
  refine b1.trans ?_
  calc _ ≤ C₀ * S + C₀ * S + ‖A‖₊ * (C₀ * (C₀ * S)) + ‖c‖₊ * (C₀ * S) := by
        gcongr
        exacts [hw2 _ _ _, hw2 _ _ _]
    _ = ((2 * C₀ + ‖A‖₊ * (C₀ * C₀) + ‖c‖₊ * C₀ : ℝ≥0) : ℝ≥0∞) * S := by
        push_cast; ring

/-- If `v` is smooth and `v` is periodic, then the map `fun x => symInvDiv v x i j` is smooth. -/
theorem contDiff_symInvDiv (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v) (i j : Fin (n + 1)) :
    ContDiff ℝ ∞ (fun x => symInvDiv v x i j) := by
  have hw := contDiff_invLapVec_apply v
  have hφ : ContDiff ℝ ∞ (invLap (div (invLapVec v))) := (admissible_invLap _).1
  have hP : ∀ a, ContDiff ℝ ∞ (fun y => leray (invLapVec v) y a) := fun a =>
    (hw a).sub (contDiff_pd_smooth hφ a)
  have hite : ContDiff ℝ ∞ (fun y => if i = j then div (invLapVec v) y else 0) := by
    by_cases h : i = j
    · simpa [h] using contDiff_div_smooth (contDiff_invLapVec v)
    · simpa [h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin (n + 1) → ℝ => (0 : ℝ)))
  unfold symInvDiv
  exact ((contDiff_const.mul ((contDiff_pd_smooth (hP i) j).add (contDiff_pd_smooth (hP j) i))).add
    (contDiff_const.mul ((contDiff_pd_smooth (hw i) j).add (contDiff_pd_smooth (hw j) i)))).sub
    (contDiff_const.mul hite)

/-- If `v` is smooth and `v` is periodic, then the map `fun x => symInvDiv v x i j` is periodic.
-/
theorem isPeriodic_symInvDiv (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v) (i j : Fin (n + 1)) :
    IsPeriodic (fun x => symInvDiv v x i j) := by
  have hwp := isPeriodic_invLapVec v
  have hφp : IsPeriodic (invLap (div (invLapVec v))) := (admissible_invLap _).2.1
  have hPp : ∀ a, IsPeriodic (fun y => leray (invLapVec v) y a) := fun a m x => by
    simp only [leray, hwp m x, (hφp.pd a) m x]
  have h1 : ∀ a b, IsPeriodic (pd b (fun y => leray (invLapVec v) y a)) := fun a b => (hPp a).pd b
  have h2 : ∀ a b, IsPeriodic (pd b (fun y => invLapVec v y a)) := fun a b => (hwp.apply a).pd b
  have h3 : IsPeriodic (div (invLapVec v)) := hwp.div
  intro m x
  unfold symInvDiv
  simp only [h1 _ _ m x, h2 _ _ m x, h3 m x]

end Schauder
