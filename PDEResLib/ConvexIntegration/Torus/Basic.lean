import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The flat torus `𝕋^ι = ℝ^ι / ℤ^ι`: periodic functions and the unit cube

Functions on the flat torus are modelled as functions on `ℝ^ι = ι → ℝ` that are `ℤ^ι`-periodic
(`Torus.IsPeriodic`), and integrals over the torus as integrals over the periodicity cell

  `cube ι = [0,1)^ι = Set.pi univ (fun _ => Ico 0 1)`,

which is a fundamental domain for the translation action of the lattice `ℤ^ι`
(`Torus.isAddFundamentalDomain_cube`, from Mathlib's `ZSpan.isAddFundamentalDomain`).

Main results:

* `Torus.latticePt`, `Torus.lattice`, `Torus.mem_lattice_iff`: the lattice `ℤ^ι ⊆ ℝ^ι`;
* `Torus.IsPeriodic` and its closure properties (`IsPeriodic.add_left`, `IsPeriodic.nsmul`, …);
* `Torus.volume_cube`: `|[0,1)^ι| = 1`, so `volume.restrict (cube ι)` is a probability measure;
* **translation invariance**: for periodic `f`,
  `∫⁻ x in cube, f (x₀ + x) = ∫⁻ x in cube, f x` (`setLIntegral_cube_add_left`) and the Bochner
  version `setIntegral_cube_add_left`, together with `integrableOn_cube_add_left_iff`;
* **dilation invariance**: for periodic `f` and `n ≠ 0`,
  `∫⁻ x in cube, f (n • x) = ∫⁻ x in cube, f x` (`setLIntegral_cube_nsmul`) and the Bochner
  version `setIntegral_cube_nsmul`. This is the change of variables `y = n x` followed by the
  decomposition of `[0,n)^ι` into the `n^|ι|` translates of the cube by `{0,…,n-1}^ι`
  (`nsmul_cube_eq_biUnion`).

These are the two invariances behind all the `L^p` estimates of oscillating and concentrating
building blocks in convex-integration schemes (`‖g(λ ·)‖_{L^p(𝕋^ι)} = ‖g‖_{L^p(𝕋^ι)}` for `λ ∈ ℕ`).
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Torus

variable {ι : Type*}

/-! ### The lattice `ℤ^ι` -/

/-- The lattice point `m ∈ ℤ^ι` as a vector of `ℝ^ι`. -/
def latticePt (m : ι → ℤ) : ι → ℝ := fun i => (m i : ℝ)

/-- `latticePt m i` equals `m i`. -/
@[simp] lemma latticePt_apply (m : ι → ℤ) (i : ι) : latticePt m i = m i := rfl

/-- `latticePt (0 : ι → ℤ)` vanishes. -/
@[simp] lemma latticePt_zero : latticePt (0 : ι → ℤ) = 0 := by ext i; simp [latticePt]

/-- `latticePt` preserves addition. -/
lemma latticePt_add (m m' : ι → ℤ) : latticePt (m + m') = latticePt m + latticePt m' := by
  ext i; simp [latticePt]

/-- `latticePt` commutes with negation. -/
lemma latticePt_neg (m : ι → ℤ) : latticePt (-m) = -latticePt m := by ext i; simp [latticePt]

/-- `latticePt` preserves subtraction. -/
lemma latticePt_sub (m m' : ι → ℤ) : latticePt (m - m') = latticePt m - latticePt m' := by
  ext i; simp [latticePt]

/-- `latticePt (n • m)` equals `(n : ℝ) • latticePt m`. -/
lemma latticePt_nsmul (n : ℕ) (m : ι → ℤ) : latticePt (n • m) = (n : ℝ) • latticePt m := by
  ext i; simp [latticePt]

/-- `latticePt (ι := ι)` is injective. -/
lemma latticePt_injective : Function.Injective (latticePt (ι := ι)) := by
  intro m m' h
  ext i
  have := congrFun h i
  simpa [latticePt] using this

section lattice

variable [Fintype ι]

/-- The lattice `ℤ^ι ⊆ ℝ^ι`, as the `ℤ`-span of the standard basis (an additive subgroup). -/
noncomputable abbrev lattice (ι : Type*) [Fintype ι] : AddSubgroup (ι → ℝ) :=
  (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))).toAddSubgroup

/-- `x` belongs to `lattice ι` if and only if there exists `m : ι → ℤ` such that `x` equals
`latticePt m`. -/
lemma mem_lattice_iff {x : ι → ℝ} : x ∈ lattice ι ↔ ∃ m : ι → ℤ, x = latticePt m := by
  rw [Submodule.mem_toAddSubgroup, Module.Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, Int.coe_castRingHom]
  constructor
  · intro h
    choose m hm using h
    exact ⟨m, funext fun i => (hm i).symm⟩
  · rintro ⟨m, rfl⟩ i
    exact ⟨m i, rfl⟩

/-- `latticePt m` belongs to `lattice ι`. -/
lemma latticePt_mem (m : ι → ℤ) : latticePt m ∈ lattice ι := mem_lattice_iff.2 ⟨m, rfl⟩

/-- `ℤ^ι ≃ lattice ι`. -/
noncomputable def latticeEquiv : (ι → ℤ) ≃ lattice ι where
  toFun m := ⟨latticePt m, latticePt_mem m⟩
  invFun z := (mem_lattice_iff.1 z.2).choose
  left_inv m := latticePt_injective (mem_lattice_iff.1 (latticePt_mem m)).choose_spec.symm
  right_inv z := Subtype.ext (mem_lattice_iff.1 z.2).choose_spec.symm

/-- The period lattice has at most countably many elements. -/
instance : Countable (lattice ι) := Countable.of_equiv _ (latticeEquiv (ι := ι))

/-- `z +ᵥ x` equals `(z : ι → ℝ) + x`. -/
lemma lattice_vadd_eq (z : lattice ι) (x : ι → ℝ) : z +ᵥ x = (z : ι → ℝ) + x := rfl

end lattice

/-! ### Periodic functions -/

/-- `f : ℝ^ι → α` is `ℤ^ι`-periodic. -/
def IsPeriodic {α : Type*} (f : (ι → ℝ) → α) : Prop :=
  ∀ (m : ι → ℤ) (x : ι → ℝ), f (x + latticePt m) = f x

namespace IsPeriodic

variable {α β : Type*} {f : (ι → ℝ) → α}

/-- `(fun _ : ι → ℝ => a)` is periodic. -/
lemma const (a : α) : IsPeriodic (fun _ : ι → ℝ => a) := fun _ _ => rfl

/-- If `f` is periodic, then `g ∘ f` is periodic. -/
lemma comp (hf : IsPeriodic f) (g : α → β) : IsPeriodic (g ∘ f) := fun m x => by
  simp [Function.comp, hf m x]

/-- If `f` is periodic, then the map `fun x => g (f x)` is periodic. -/
lemma comp' (hf : IsPeriodic f) (g : α → β) : IsPeriodic (fun x => g (f x)) := hf.comp g

/-- If `f` is periodic, then `f (latticePt m + x)` equals `f x`. -/
lemma latticePt_add (hf : IsPeriodic f) (m : ι → ℤ) (x : ι → ℝ) :
    f (latticePt m + x) = f x := by
  rw [add_comm]; exact hf m x

/-- If `f` is periodic, then `f (x - latticePt m)` equals `f x`. -/
lemma sub_latticePt (hf : IsPeriodic f) (m : ι → ℤ) (x : ι → ℝ) :
    f (x - latticePt m) = f x := by
  rw [sub_eq_add_neg, ← latticePt_neg]; exact hf (-m) x

/-- If `f` is periodic, then `f (z +ᵥ x)` equals `f x`. -/
lemma lattice_vadd [Fintype ι] (hf : IsPeriodic f) (z : lattice ι) (x : ι → ℝ) :
    f (z +ᵥ x) = f x := by
  obtain ⟨m, hm⟩ := mem_lattice_iff.1 z.2
  rw [lattice_vadd_eq, hm, hf.latticePt_add]

/-- A translate of a periodic function is periodic. -/
lemma add_left (hf : IsPeriodic f) (x₀ : ι → ℝ) : IsPeriodic (fun x => f (x₀ + x)) :=
  fun m x => by show f (x₀ + (x + latticePt m)) = f (x₀ + x); rw [← add_assoc]; exact hf m _

/-- A translate of a periodic function is periodic. -/
lemma add_right (hf : IsPeriodic f) (x₀ : ι → ℝ) : IsPeriodic (fun x => f (x + x₀)) :=
  fun m x => by show f (x + latticePt m + x₀) = f (x + x₀); rw [add_right_comm]; exact hf m _

/-- If `f` is periodic, then the map `fun x => f (x - x₀)` is periodic. -/
lemma sub_right (hf : IsPeriodic f) (x₀ : ι → ℝ) : IsPeriodic (fun x => f (x - x₀)) :=
  fun m x => by
    show f (x + latticePt m - x₀) = f (x - x₀)
    rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]; exact hf m _

/-- If `f` is periodic, then the map `fun x => f (-x)` is periodic. -/
lemma neg (hf : IsPeriodic f) : IsPeriodic (fun x => f (-x)) :=
  fun m x => by show f (-(x + latticePt m)) = f (-x); rw [neg_add, ← latticePt_neg]; exact hf (-m) _

/-- The dilate `x ↦ f (n • x)`, `n ∈ ℕ`, of a periodic function is periodic. -/
lemma nsmul (hf : IsPeriodic f) (n : ℕ) : IsPeriodic (fun x => f ((n : ℝ) • x)) :=
  fun m x => by
    show f ((n : ℝ) • (x + latticePt m)) = f ((n : ℝ) • x)
    rw [smul_add, ← latticePt_nsmul]; exact hf _ _

/-- The dilate `x ↦ f (n • x)`, `n ∈ ℤ`, of a periodic function is periodic. -/
lemma zsmul (hf : IsPeriodic f) (n : ℤ) : IsPeriodic (fun x => f ((n : ℝ) • x)) :=
  fun m x => by
    have : (n : ℝ) • latticePt m = latticePt (n • m) := by ext i; simp [latticePt]
    show f ((n : ℝ) • (x + latticePt m)) = f ((n : ℝ) • x)
    rw [smul_add, this]; exact hf _ _

section pointwise

variable {g : (ι → ℝ) → α}

/-- If `f` is periodic and `g` is periodic, then `f + g` is periodic. -/
lemma add [Add α] (hf : IsPeriodic f) (hg : IsPeriodic g) : IsPeriodic (f + g) :=
  fun m x => by simp [hf m x, hg m x]

/-- If `f` is periodic and `g` is periodic, then `f - g` is periodic. -/
lemma sub [Sub α] (hf : IsPeriodic f) (hg : IsPeriodic g) : IsPeriodic (f - g) :=
  fun m x => by simp [hf m x, hg m x]

/-- If `f` is periodic and `g` is periodic, then `f * g` is periodic. -/
lemma mul [Mul α] (hf : IsPeriodic f) (hg : IsPeriodic g) : IsPeriodic (f * g) :=
  fun m x => by simp [hf m x, hg m x]

/-- If `f` is periodic, then `-f` is periodic. -/
lemma neg' [Neg α] (hf : IsPeriodic f) : IsPeriodic (-f) :=
  fun m x => by simp [hf m x]

/-- If `f` is periodic, then `c • f` is periodic. -/
lemma smul {R : Type*} [SMul R α] (hf : IsPeriodic f) (c : R) : IsPeriodic (c • f) :=
  fun m x => by simp [hf m x]

/-- If `f` is periodic, then the map `fun x => ‖f x‖` is periodic. -/
lemma norm [Norm α] (hf : IsPeriodic f) : IsPeriodic (fun x => ‖f x‖) := hf.comp' _

/-- If `F` is periodic, then the map `fun x => F x j` is periodic. -/
lemma apply {δ : Type*} {F : (ι → ℝ) → δ → α} (hF : IsPeriodic F) (j : δ) :
    IsPeriodic (fun x => F x j) := hF.comp' (fun v => v j)

/-- If `∀ j, IsPeriodic (F j)`, then `fun x j => F j x` is periodic. -/
lemma pi {δ : Type*} {F : δ → (ι → ℝ) → α} (hF : ∀ j, IsPeriodic (F j)) :
    IsPeriodic (fun x j => F j x) := fun m x => by
  funext j; exact hF j m x

/-- If `∀ j ∈ s, IsPeriodic (F j)`, then `(fun x => ∑ j ∈ s, F j x)` is periodic. -/
lemma sum {δ : Type*} [AddCommMonoid α] (s : Finset δ) {F : δ → (ι → ℝ) → α}
    (hF : ∀ j ∈ s, IsPeriodic (F j)) : IsPeriodic (fun x => ∑ j ∈ s, F j x) := fun m x => by
  simp only
  exact Finset.sum_congr rfl fun j hj => hF j hj m x

end pointwise

end IsPeriodic

/-! ### The unit cube `[0,1)^ι` and the fundamental-domain property -/

variable [Fintype ι]

/-- The unit cube `[0,1)^ι`, a fundamental domain for the lattice `ℤ^ι`. -/
def cube (ι : Type*) [Fintype ι] : Set (ι → ℝ) := Set.pi univ fun _ => Ico (0 : ℝ) 1

/-- `x` belongs to `cube ι` if and only if for every `i`, `x i` is nonnegative and `x i` is
strictly less than `1`. -/
lemma mem_cube_iff {x : ι → ℝ} : x ∈ cube ι ↔ ∀ i, 0 ≤ x i ∧ x i < 1 := by
  simp [cube, Set.mem_pi]

/-- `cube ι` is measurable. -/
lemma measurableSet_cube : MeasurableSet (cube ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- The volume of `cube ι` equals one. -/
@[simp] lemma volume_cube : volume (cube ι) = 1 := by
  have : cube ι = Set.pi univ fun i => Ico ((0 : ι → ℝ) i) ((1 : ι → ℝ) i) := rfl
  rw [this, Real.volume_pi_Ico]
  simp

/-- `volume.restrict (cube ι)` has total mass one. -/
instance : IsProbabilityMeasure (volume.restrict (cube ι)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_cube]⟩

/-- `cube ι` is a fundamental domain for the additive action of `lattice ι` with respect to
`volume`. -/
lemma isAddFundamentalDomain_cube : IsAddFundamentalDomain (lattice ι) (cube ι) volume := by
  have := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ ι) (volume : Measure (ι → ℝ))
  rwa [ZSpan.fundamentalDomain_pi_basisFun] at this

/-- Every translate `x₀ + [0,1)^ι` of the cube is a fundamental domain. -/
lemma isAddFundamentalDomain_vadd_cube (x₀ : ι → ℝ) :
    IsAddFundamentalDomain (lattice ι) (x₀ +ᵥ cube ι) volume :=
  isAddFundamentalDomain_cube.vadd_of_comm x₀

/-! ### Translation invariance of integrals over the cube -/

section translation

omit [Fintype ι] in
/-- `(fun x => x₀ + x) ⁻¹' (x₀ +ᵥ s)` equals `s`. -/
lemma preimage_addLeft_vadd (x₀ : ι → ℝ) (s : Set (ι → ℝ)) :
    (fun x => x₀ + x) ⁻¹' (x₀ +ᵥ s) = s := by
  ext x
  simp only [Set.mem_preimage]
  rw [← vadd_eq_add]
  exact Set.vadd_mem_vadd_set_iff

/-- `∫⁻_{[0,1)^ι} f(x₀ + x) dx = ∫⁻_{[0,1)^ι} f(x) dx` for periodic `f` (no measurability needed). -/
theorem setLIntegral_cube_add_left {f : (ι → ℝ) → ℝ≥0∞} (hf : IsPeriodic f) (x₀ : ι → ℝ) :
    ∫⁻ x in cube ι, f (x₀ + x) = ∫⁻ x in cube ι, f x := by
  have h1 : ∫⁻ x in cube ι, f (x₀ + x) = ∫⁻ x in x₀ +ᵥ cube ι, f x := by
    have := (measurePreserving_add_left (volume : Measure (ι → ℝ)) x₀).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft x₀).measurableEmbedding f (x₀ +ᵥ cube ι)
    simpa [preimage_addLeft_vadd] using this
  rw [h1]
  exact (isAddFundamentalDomain_vadd_cube x₀).setLIntegral_eq isAddFundamentalDomain_cube f
    hf.lattice_vadd

/-- If `f` is periodic, then `∫⁻ x in cube ι, f (x + x₀)` is the integral `∫⁻ x in cube ι, f x`.
-/
theorem setLIntegral_cube_add_right {f : (ι → ℝ) → ℝ≥0∞} (hf : IsPeriodic f) (x₀ : ι → ℝ) :
    ∫⁻ x in cube ι, f (x + x₀) = ∫⁻ x in cube ι, f x := by
  simp_rw [add_comm _ x₀]; exact setLIntegral_cube_add_left hf x₀

variable {E : Type*} [NormedAddCommGroup E]

/-- Integrability over a translate of the cube is the same as over the cube. -/
theorem integrableOn_vadd_cube_iff {f : (ι → ℝ) → E} (hf : IsPeriodic f) (x₀ : ι → ℝ) :
    IntegrableOn f (x₀ +ᵥ cube ι) ↔ IntegrableOn f (cube ι) :=
  (isAddFundamentalDomain_vadd_cube x₀).integrableOn_iff isAddFundamentalDomain_cube
    hf.lattice_vadd

/-- If `f` is periodic, then `fun x => f (x₀ + x)` is integrable on `cube ι` if and only if `f` is
integrable on `cube ι`. -/
theorem integrableOn_cube_add_left_iff {f : (ι → ℝ) → E} (hf : IsPeriodic f) (x₀ : ι → ℝ) :
    IntegrableOn (fun x => f (x₀ + x)) (cube ι) ↔ IntegrableOn f (cube ι) := by
  have hemb := (MeasurableEquiv.addLeft x₀).measurableEmbedding
  have hmp := (measurePreserving_add_left (volume : Measure (ι → ℝ)) x₀).restrict_preimage_emb hemb
    (x₀ +ᵥ cube ι)
  have key := hmp.integrable_comp_emb hemb (g := f)
  rw [preimage_addLeft_vadd] at key
  exact key.trans (integrableOn_vadd_cube_iff hf x₀)

variable [NormedSpace ℝ E]

/-- `∫_{[0,1)^ι} f(x₀ + x) dx = ∫_{[0,1)^ι} f(x) dx` for periodic `f` (both sides are `0` if `f` is
not integrable on the cube). -/
theorem setIntegral_cube_add_left {f : (ι → ℝ) → E} (hf : IsPeriodic f) (x₀ : ι → ℝ) :
    ∫ x in cube ι, f (x₀ + x) = ∫ x in cube ι, f x := by
  have h1 : ∫ x in cube ι, f (x₀ + x) = ∫ x in x₀ +ᵥ cube ι, f x := by
    have := (measurePreserving_add_left (volume : Measure (ι → ℝ)) x₀).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft x₀).measurableEmbedding f (x₀ +ᵥ cube ι)
    simpa [preimage_addLeft_vadd] using this
  rw [h1]
  exact (isAddFundamentalDomain_vadd_cube x₀).setIntegral_eq isAddFundamentalDomain_cube
    hf.lattice_vadd

/-- If `f` is periodic, then `∫ x in cube ι, f (x + x₀)` is the integral `∫ x in cube ι, f x`. -/
theorem setIntegral_cube_add_right {f : (ι → ℝ) → E} (hf : IsPeriodic f) (x₀ : ι → ℝ) :
    ∫ x in cube ι, f (x + x₀) = ∫ x in cube ι, f x := by
  simp_rw [add_comm _ x₀]; exact setIntegral_cube_add_left hf x₀

end translation

/-! ### Dilation invariance of integrals over the cube -/

section dilation

variable [DecidableEq ι]

/-- The finite box `{0, …, n-1}^ι ⊆ ℤ^ι`. -/
noncomputable def box (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) n

/-- `m` belongs to `box ι n` if and only if for every `i`, `m i` is nonnegative and `m i` is
strictly less than `n`. -/
lemma mem_box_iff {n : ℕ} {m : ι → ℤ} : m ∈ box ι n ↔ ∀ i, 0 ≤ m i ∧ m i < n := by
  simp [box, Fintype.mem_piFinset]

/-- `(box ι n).card` equals `n ^ Fintype.card ι`. -/
lemma card_box (n : ℕ) : (box ι n).card = n ^ Fintype.card ι := by
  simp [box, Fintype.card_piFinset, Int.card_Ico]

omit [DecidableEq ι] in
/-- If `n ≠ 0`, then `x` belongs to `(n : ℝ) • cube ι` if and only if for every `i`, `x i` is
nonnegative and `x i` is strictly less than `n`. -/
lemma mem_nsmul_cube_iff {n : ℕ} (hn : n ≠ 0) {x : ι → ℝ} :
    x ∈ (n : ℝ) • cube ι ↔ ∀ i, 0 ≤ x i ∧ x i < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    obtain ⟨h0, h1⟩ := mem_cube_iff.1 hy i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨by positivity, by nlinarith⟩
  · intro h
    refine ⟨fun i => x i / n, ?_, ?_⟩
    · rw [mem_cube_iff]
      intro i
      obtain ⟨h0, h1⟩ := h i
      exact ⟨by positivity, by rwa [div_lt_one hn']⟩
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp

/-- `[0,n)^ι` is the disjoint union of the translates of the cube by `{0,…,n-1}^ι`. -/
lemma nsmul_cube_eq_biUnion {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) • cube ι = ⋃ m ∈ box ι n, latticePt m +ᵥ cube ι := by
  ext x
  rw [mem_nsmul_cube_iff hn, Set.mem_iUnion₂]
  constructor
  · intro h
    refine ⟨fun i => ⌊x i⌋, ?_, ?_⟩
    · rw [mem_box_iff]
      intro i
      obtain ⟨h0, h1⟩ := h i
      exact ⟨Int.floor_nonneg.2 h0, Int.floor_lt.2 (by exact_mod_cast h1)⟩
    · rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_cube_iff]
      intro i
      simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, latticePt_apply]
      rw [neg_add_eq_sub, Int.self_sub_floor]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rintro ⟨m, hm, hx⟩
    rw [mem_box_iff] at hm
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_cube_iff] at hx
    intro i
    obtain ⟨hm0, hm1⟩ := hm i
    obtain ⟨hx0, hx1⟩ := hx i
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, latticePt_apply] at hx0 hx1
    have hm0' : (0 : ℝ) ≤ m i := by exact_mod_cast hm0
    have hm1' : (m i : ℝ) + 1 ≤ n := by exact_mod_cast hm1
    constructor <;> linarith

omit [DecidableEq ι] in
/-- Distinct lattice translates of the cube are disjoint. -/
lemma pairwise_disjoint_latticePt_vadd_cube :
    Pairwise fun m m' : ι → ℤ => Disjoint (latticePt m +ᵥ cube ι) (latticePt m' +ᵥ cube ι) := by
  intro m m' hne
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hne
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_cube_iff] at hx hx'
  ext i
  obtain ⟨h0, h1⟩ := hx i
  obtain ⟨h0', h1'⟩ := hx' i
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, latticePt_apply] at h0 h1 h0' h1'
  have e1 : ⌊x i⌋ = m i := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have e2 : ⌊x i⌋ = m' i := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [← e1, ← e2]

omit [DecidableEq ι] in
/-- `latticePt m +ᵥ cube ι` is measurable. -/
lemma measurableSet_latticePt_vadd_cube (m : ι → ℤ) : MeasurableSet (latticePt m +ᵥ cube ι) :=
  measurableSet_cube.const_vadd _

omit [DecidableEq ι] in
/-- `∫⁻_{[0,n)^ι} f = n^|ι| ∫⁻_{[0,1)^ι} f` for periodic `f`. -/
theorem setLIntegral_nsmul_cube {f : (ι → ℝ) → ℝ≥0∞} (hf : IsPeriodic f) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x in (n : ℝ) • cube ι, f x = (n : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x in cube ι, f x := by
  classical
  rw [nsmul_cube_eq_biUnion hn,
    lintegral_biUnion_finset (pairwise_disjoint_latticePt_vadd_cube.set_pairwise _)
      (fun m _ => measurableSet_latticePt_vadd_cube m) f]
  have h : ∀ m ∈ box ι n, ∫⁻ x in latticePt m +ᵥ cube ι, f x = ∫⁻ x in cube ι, f x := fun m _ =>
    (isAddFundamentalDomain_vadd_cube _).setLIntegral_eq isAddFundamentalDomain_cube f
      hf.lattice_vadd
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_box, nsmul_eq_mul]
  push_cast
  rfl

omit [DecidableEq ι] in
/-- If `n ≠ 0`, then `(fun x : ι → ℝ => (n : ℝ) • x) ⁻¹' ((n : ℝ) • cube ι)` equals `cube ι`. -/
lemma preimage_nsmul_nsmul_cube {n : ℕ} (hn : n ≠ 0) :
    (fun x : ι → ℝ => (n : ℝ) • x) ⁻¹' ((n : ℝ) • cube ι) = cube ι := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  ext x
  rw [Set.mem_preimage, mem_nsmul_cube_iff hn, mem_cube_iff]
  refine forall_congr' fun i => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_nonneg_iff_of_pos_left hn', mul_lt_iff_lt_one_right hn']

omit [DecidableEq ι] in
/-- The pushforward of Lebesgue measure under `x ↦ n • x` is `n^{-|ι|}` times Lebesgue measure. -/
lemma map_nsmul_volume {n : ℕ} (hn : n ≠ 0) :
    Measure.map (fun x : ι → ℝ => (n : ℝ) • x) volume
      = ((n : ℝ≥0∞) ^ Fintype.card ι)⁻¹ • (volume : Measure (ι → ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hn'' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Measure.map_addHaar_smul (μ := volume) hn', Module.finrank_fintype_fun_eq_card,
    abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hn''.le,
    ENNReal.ofReal_natCast]

end dilation

section dilation'

/-- The dilation `x ↦ n • x` as a measurable equivalence of `ℝ^ι`. -/
noncomputable def nsmulEquiv (n : ℕ) (hn : n ≠ 0) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  (Homeomorph.smulOfNeZero (n : ℝ) (by exact_mod_cast hn)).toMeasurableEquiv

/-- If `n ≠ 0`, then `nsmulEquiv n hn x` equals `(n : ℝ) • x`. -/
lemma nsmulEquiv_apply (n : ℕ) (hn : n ≠ 0) (x : ι → ℝ) : nsmulEquiv n hn x = (n : ℝ) • x := rfl

/-- **Dilation invariance**: `∫⁻_{[0,1)^ι} f(n x) dx = ∫⁻_{[0,1)^ι} f(x) dx` for periodic `f` and
`n ≠ 0` (no measurability needed). -/
theorem setLIntegral_cube_nsmul {f : (ι → ℝ) → ℝ≥0∞} (hf : IsPeriodic f) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x in cube ι, f ((n : ℝ) • x) = ∫⁻ x in cube ι, f x := by
  set e := nsmulEquiv (ι := ι) n hn with he
  have hemb := e.measurableEmbedding
  have hpre : e ⁻¹' ((n : ℝ) • cube ι) = cube ι := preimage_nsmul_nsmul_cube hn
  have hmap : Measure.map e volume
      = ((n : ℝ≥0∞) ^ Fintype.card ι)⁻¹ • (volume : Measure (ι → ℝ)) := map_nsmul_volume hn
  have h1 : ∫⁻ x in cube ι, f ((n : ℝ) • x) = ∫⁻ y in (n : ℝ) • cube ι, f y ∂(Measure.map e volume) := by
    rw [hemb.restrict_map, hemb.lintegral_map, hpre]
    rfl
  rw [h1, hmap, Measure.restrict_smul, lintegral_smul_measure, setLIntegral_nsmul_cube hf hn,
    smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

/-- If `f` is periodic and `n ≠ 0`, then `∫⁻ x in cube ι, f (fun i => n * x i)` is the integral
`∫⁻ x in cube ι, f x`. -/
theorem setLIntegral_cube_nsmul' {f : (ι → ℝ) → ℝ≥0∞} (hf : IsPeriodic f) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x in cube ι, f (fun i => n * x i) = ∫⁻ x in cube ι, f x :=
  setLIntegral_cube_nsmul hf hn

variable {E : Type*} [NormedAddCommGroup E]

/-- Multiplication by a nonzero natural number preserves null sets under pullback for the
specified restricted measures. -/
lemma quasiMeasurePreserving_nsmul {n : ℕ} (hn : n ≠ 0) :
    QuasiMeasurePreserving (fun x : ι → ℝ => (n : ℝ) • x) (volume.restrict (cube ι))
      volume := by
  have h : QuasiMeasurePreserving (fun x : ι → ℝ => (n : ℝ) • x) volume volume := by
    refine ⟨(measurable_const_smul _).aemeasurable, ?_⟩
    rw [map_nsmul_volume hn]
    exact (Measure.AbsolutelyContinuous.refl _).smul_left _
  exact h.mono_left (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Integrability of the dilate `x ↦ f (n x)` over the cube is the same as that of `f`. -/
theorem integrableOn_cube_nsmul_iff {f : (ι → ℝ) → E} (hf : IsPeriodic f)
    (hfm : AEStronglyMeasurable f volume) {n : ℕ} (hn : n ≠ 0) :
    IntegrableOn (fun x => f ((n : ℝ) • x)) (cube ι) ↔ IntegrableOn f (cube ι) := by
  have hnorm : ∫⁻ x in cube ι, ‖f ((n : ℝ) • x)‖ₑ = ∫⁻ x in cube ι, ‖f x‖ₑ :=
    setLIntegral_cube_nsmul (hf.comp' fun v => ‖v‖ₑ) hn
  constructor
  · rintro ⟨-, hfin⟩
    refine ⟨hfm.restrict, ?_⟩
    rw [HasFiniteIntegral, ← hnorm]; exact hfin
  · rintro ⟨-, hfin⟩
    refine ⟨hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_nsmul hn), ?_⟩
    rw [HasFiniteIntegral, hnorm]; exact hfin

/-- **Dilation invariance** for real-valued periodic `f`:
`∫_{[0,1)^ι} f(n x) dx = ∫_{[0,1)^ι} f(x) dx`, `n ≠ 0`. -/
theorem setIntegral_cube_nsmul {f : (ι → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfm : AEStronglyMeasurable f volume) {n : ℕ} (hn : n ≠ 0) :
    ∫ x in cube ι, f ((n : ℝ) • x) = ∫ x in cube ι, f x := by
  by_cases hint : IntegrableOn f (cube ι)
  · have hint' : IntegrableOn (fun x => f ((n : ℝ) • x)) (cube ι) :=
      (integrableOn_cube_nsmul_iff hf hfm hn).2 hint
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint']
    rw [setLIntegral_cube_nsmul (hf.comp' fun v => ENNReal.ofReal v) hn,
      setLIntegral_cube_nsmul (hf.comp' fun v => ENNReal.ofReal (-v)) hn]
  · have hint' : ¬ IntegrableOn (fun x => f ((n : ℝ) • x)) (cube ι) := fun h =>
      hint ((integrableOn_cube_nsmul_iff hf hfm hn).1 h)
    rw [integral_undef hint, integral_undef hint']

end dilation'

/-! ### The closed cube `[0,1]^ι` -/

/-- `cube ι` is contained in `Icc (0 : ι → ℝ) 1`. -/
lemma cube_subset_Icc : cube ι ⊆ Icc (0 : ι → ℝ) 1 := fun x hx => by
  rw [mem_cube_iff] at hx
  exact ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩

/-- `cube ι` agrees with `Icc (0 : ι → ℝ) 1` almost everywhere with respect to `volume`. -/
lemma cube_ae_eq_Icc : cube ι =ᵐ[volume] Icc (0 : ι → ℝ) 1 := by
  have : cube ι = Set.pi univ fun i => Ico ((0 : ι → ℝ) i) ((1 : ι → ℝ) i) := rfl
  rw [this]
  exact Measure.univ_pi_Ico_ae_eq_Icc

/-- `(volume : Measure (ι → ℝ)).restrict (cube ι)` equals `volume.restrict (Icc 0 1)`. -/
lemma restrict_cube_eq_restrict_Icc :
    (volume : Measure (ι → ℝ)).restrict (cube ι) = volume.restrict (Icc 0 1) :=
  Measure.restrict_congr_set cube_ae_eq_Icc

/-- Integrals over `[0,1)^ι` and over `[0,1]^ι` agree. -/
lemma setIntegral_cube_eq_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι → ℝ) → E) : ∫ x in cube ι, f x = ∫ x in Icc (0 : ι → ℝ) 1, f x :=
  setIntegral_congr_set cube_ae_eq_Icc

/-- `∫⁻ x in cube ι, f x` is the integral `∫⁻ x in Icc (0 : ι → ℝ) 1, f x`. -/
lemma setLIntegral_cube_eq_Icc (f : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x in cube ι, f x = ∫⁻ x in Icc (0 : ι → ℝ) 1, f x :=
  setLIntegral_congr cube_ae_eq_Icc

/-- A continuous function is integrable over the cube. -/
lemma integrableOn_cube_of_continuous {E : Type*} [NormedAddCommGroup E] {f : (ι → ℝ) → E}
    (hf : Continuous f) : IntegrableOn f (cube ι) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set cube_subset_Icc

/-! ### The fractional part `ℝ^ι → [0,1)^ι` -/

/-- The coordinatewise fractional part `fract x ∈ [0,1)^ι`, with `x - fract x ∈ ℤ^ι`. -/
noncomputable def fract (x : ι → ℝ) : ι → ℝ := fun i => Int.fract (x i)

/-- The coordinatewise floor `⌊x⌋ ∈ ℤ^ι`. -/
noncomputable def floor (x : ι → ℝ) : ι → ℤ := fun i => ⌊x i⌋

omit [Fintype ι] in
/-- `fract x i` equals `Int.fract (x i)`. -/
@[simp] lemma fract_apply (x : ι → ℝ) (i : ι) : fract x i = Int.fract (x i) := rfl

omit [Fintype ι] in
/-- `floor x i` equals `⌊x i⌋`. -/
@[simp] lemma floor_apply (x : ι → ℝ) (i : ι) : floor x i = ⌊x i⌋ := rfl

/-- `fract x` belongs to `cube ι`. -/
lemma fract_mem_cube (x : ι → ℝ) : fract x ∈ cube ι :=
  mem_cube_iff.2 fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

omit [Fintype ι] in
/-- `fract x + latticePt (floor x)` equals `x`. -/
lemma fract_add_latticePt_floor (x : ι → ℝ) : fract x + latticePt (floor x) = x := by
  ext i; simp [Int.fract_add_floor]

omit [Fintype ι] in
/-- `x - fract x` equals `latticePt (floor x)`. -/
lemma sub_fract (x : ι → ℝ) : x - fract x = latticePt (floor x) :=
  (eq_sub_of_add_eq' (fract_add_latticePt_floor x)).symm

/-- If `x ∈ cube ι`, then `fract x` equals `x`. -/
lemma fract_eq_self_of_mem_cube {x : ι → ℝ} (hx : x ∈ cube ι) : fract x = x := by
  rw [mem_cube_iff] at hx
  ext i
  exact Int.fract_eq_self.2 (hx i)

omit [Fintype ι] in
/-- A periodic function is determined by its values on the cube: `f (fract x) = f x`. -/
lemma IsPeriodic.apply_fract {α : Type*} {f : (ι → ℝ) → α} (hf : IsPeriodic f) (x : ι → ℝ) :
    f (fract x) = f x := by
  conv_rhs => rw [← fract_add_latticePt_floor x]
  exact (hf _ _).symm

/-- The range of a periodic function is its image of the cube. -/
lemma IsPeriodic.range_eq_image_cube {α : Type*} {f : (ι → ℝ) → α} (hf : IsPeriodic f) :
    Set.range f = f '' cube ι := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fract x, fract_mem_cube x, hf.apply_fract x⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩

/-- A continuous periodic function is bounded (by its supremum over the compact cube `[0,1]^ι`). -/
lemma IsPeriodic.exists_bound {E : Type*} [NormedAddCommGroup E] {f : (ι → ℝ) → E}
    (hf : IsPeriodic f) (hc : Continuous f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [← hf.apply_fract x]
  exact hC _ (cube_subset_Icc (fract_mem_cube x))

/-- Pointwise bounds for a periodic function need only be checked on the cube. -/
lemma IsPeriodic.forall_of_forall_mem_cube {α : Type*} {f : (ι → ℝ) → α} (hf : IsPeriodic f)
    {P : α → Prop} (h : ∀ x ∈ cube ι, P (f x)) (x : ι → ℝ) : P (f x) := by
  rw [← hf.apply_fract x]; exact h _ (fract_mem_cube x)

end Torus
