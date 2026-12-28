import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Main

/-!
# Refining the finite-rank splitting of `e^{sL_E}`

Part B's hyperbolic decomposition (§4.3.3, `macro_linear_stability`) gives a finite-rank
projection `Q` commuting with `e^{sL_E}` with decay `e^{−λ_s s}` on `ker Q`, but says nothing
about the eigenvalues of `L_E` on `ran Q`. For `A₂` (9.4) we need them in `{Re z > −λ'}` with
`λ_s < λ' < min(λ_η, (2/3)ω)`: then `ran Q` is smooth (`unstable_smooth`, needs `Re z > −λ_η`)
and `‖e^{−sL_E}‖ ≲ e^{λ's}` on `ran Q` (`unstable_backward`, needs `λ' < (2/3)ω`).

* `forward_decay_of_spec`: on a finite-dimensional invariant subspace of `D(A)` on which every
  eigenvalue of `A` has `Re z ≤ −λ`, `‖T t f‖ ≤ C e^{−λ_s t}‖f‖` for every `λ_s < λ` (Gelfand,
  part B's `fd_pow_bound`);
* `exists_refined_splitting`: split `ran Q` into the generalized eigenspaces of `A|ran Q` with
  `Re z > −λ'` and `Re z ≤ −λ'`; the projection `Q'` onto the first along the second and `ker Q`
  is again a splitting at the rate `λ_s`, and every eigenvalue on `ran Q'` has `Re z > −λ'`.
-/

open Real Set Filter Topology

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open FluidEquations.CompressibleEuler.Implosion.LinearStability (fd_pow_bound)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : C0Semigroup ℂ H)

/-- Eigenvalues of `T 1` on an invariant finite-dimensional subspace of `D(A)` are `e^z`,
`z` an eigenvalue of `A` with an eigenvector in the subspace. -/
theorem exists_gen_eigen_of_T1 (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (hD : ∀ f ∈ W, f ∈ T.generator.domain)
    (hAW : ∀ x : T.generator.domain, (x : H) ∈ W → T.generator x ∈ W)
    {ν : ℂ} {v : H} (hv : v ∈ W) (hv0 : v ≠ 0) (hvν : T 1 v = ν • v) :
    ∃ (z : ℂ) (x : T.generator.domain), (x : H) ≠ 0 ∧ (x : H) ∈ W ∧
      T.generator x = z • (x : H) ∧ ν = Complex.exp z := by
  set W' : Submodule ℂ H := W ⊓ LinearMap.ker ((T 1 : H →ₗ[ℂ] H) - ν • LinearMap.id)
  have hW'W : W' ≤ W := inf_le_left
  have hmemW : ∀ x, x ∈ W' ↔ x ∈ W ∧ T 1 x = ν • x := fun x ↦ by
    simp only [W', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe, sub_eq_zero]
  have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_of_le hW'W
  have : Nontrivial W' := nontrivial_of_ne (⟨v, (hmemW v).2 ⟨hv, hvν⟩⟩ : W') 0
    (fun h ↦ hv0 (congrArg Subtype.val h))
  have hAW' : ∀ x : W', T.generator ⟨(x : H), hD x (hW'W x.property)⟩ ∈ W' := by
    intro x
    have hx := (hmemW x).1 x.property
    refine (hmemW _).2 ⟨hAW _ hx.1, ?_⟩
    rw [← T.generator_apply_apply _ zero_le_one]
    have : (⟨T 1 (x : H), T.apply_mem_domain (hD x (hW'W x.property)) zero_le_one⟩ :
        T.generator.domain) = ν • ⟨(x : H), hD x (hW'W x.property)⟩ := Subtype.ext hx.2
    rw [this, LinearPMap.map_smul]
  let B : W' →ₗ[ℂ] W' :=
    { toFun := fun x ↦ ⟨T.generator ⟨(x : H), hD x (hW'W x.property)⟩, hAW' x⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change T.generator ⟨(x : H) + y, _⟩ = T.generator ⟨(x : H), _⟩ +
          T.generator ⟨(y : H), _⟩
        rw [← LinearPMap.map_add]; rfl)
      map_smul' := fun c x ↦ Subtype.ext (by
        change T.generator ⟨c • (x : H), _⟩ = c • T.generator ⟨(x : H), _⟩
        rw [← LinearPMap.map_smul]; rfl) }
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue B
  obtain ⟨u, hu⟩ := hz.exists_hasEigenvector
  have hBu : B u = z • u := Module.End.mem_eigenspace_iff.1 hu.1
  have hu0 : (u : H) ≠ 0 := fun h ↦ hu.2 (Subtype.ext h)
  have hAu : T.generator ⟨(u : H), hD u (hW'W u.property)⟩ = z • (u : H) := congrArg Subtype.val hBu
  have hexp := T.apply_eq_exp_smul_of_eigen ⟨(u : H), hD u (hW'W u.property)⟩ hAu zero_le_one
  have hνu := ((hmemW u).1 u.property).2
  simp only [Complex.ofReal_one, one_mul] at hexp
  refine ⟨z, ⟨(u : H), hD u (hW'W u.property)⟩, hu0, hW'W u.property, hAu, ?_⟩
  have h0 : (ν - Complex.exp z) • (u : H) = 0 := by
    rw [sub_smul, ← hνu, ← hexp, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hu0)

/-- **Forward decay on a stable finite-dimensional invariant subspace.** -/
theorem forward_decay_of_spec (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (hD : ∀ f ∈ W, f ∈ T.generator.domain) (hTW : ∀ t : ℝ, 0 ≤ t → ∀ f ∈ W, T t f ∈ W)
    (hAW : ∀ x : T.generator.domain, (x : H) ∈ W → T.generator x ∈ W) {lam lamS : ℝ}
    (hlt : lamS < lam)
    (hspec : ∀ (z : ℂ) (x : T.generator.domain), (x : H) ≠ 0 → (x : H) ∈ W →
      T.generator x = z • (x : H) → z.re ≤ -lam) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ f ∈ W, ‖T t f‖ ≤ C * Real.exp (-lamS * t) * ‖f‖ := by
  by_cases hWt : Nontrivial W
  swap
  · refine ⟨0, fun t ht f hf ↦ ?_⟩
    rw [not_nontrivial_iff_subsingleton] at hWt
    have : (⟨f, hf⟩ : W) = 0 := Subsingleton.elim _ _
    have hf0 : f = 0 := congrArg Subtype.val this
    simp [hf0]
  set a : W →L[ℂ] W := LinearMap.toContinuousLinearMap
    ((T 1 : H →ₗ[ℂ] H).restrict fun x hx ↦ hTW 1 zero_le_one x hx)
  have ha_apply : ∀ x : W, ((a x : W) : H) = T 1 x := fun x ↦ rfl
  have hev : ∀ μ : ℂ, ∀ w : W, w ≠ 0 → a w = μ • w → ‖μ‖ < Real.exp (-lamS) := by
    intro μ w hw haw
    have hw' : (w : H) ≠ 0 := fun h ↦ hw (Subtype.ext h)
    obtain ⟨z, x, hx0, hxW, hxz, hμ⟩ := exists_gen_eigen_of_T1 T W hD hAW w.property hw'
      (by rw [← ha_apply, haw]; rfl)
    have hre := hspec z x hx0 hxW hxz
    rw [hμ, Complex.norm_exp]
    exact Real.exp_lt_exp.2 (by linarith)
  obtain ⟨C0, hC0⟩ := fd_pow_bound a (Real.exp_pos (-lamS)) hev
  obtain ⟨M, om, hM, hom, hb⟩ := T.exists_isBound
  have hC00 : 0 ≤ C0 := by
    have h := (norm_nonneg _).trans (hC0 0)
    simpa using h
  refine ⟨C0 * M * Real.exp |om| * Real.exp |lamS|, fun t ht f hf ↦ ?_⟩
  set n : ℕ := ⌊t⌋₊
  have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
  have hnt' : t < n + 1 := Nat.lt_floor_add_one t
  set τ : ℝ := t - n
  have hτ0 : 0 ≤ τ := by simp only [τ]; linarith
  have hτ1 : τ ≤ 1 := by simp only [τ]; linarith
  set fv : W := ⟨f, hf⟩
  have hpow : ∀ m : ℕ, ((a ^ m) fv : H) = T m f := by
    intro m
    induction m with
    | zero => simp [fv]
    | succ m ih =>
      rw [pow_succ']
      change ((a ((a ^ m) fv) : W) : H) = _
      rw [ha_apply, ih]
      push_cast
      rw [add_comm, C0Semigroup.map_add_apply T zero_le_one (Nat.cast_nonneg m)]
  have hTt : T t f = T τ (T n f) := by
    rw [← C0Semigroup.map_add_apply T hτ0 (Nat.cast_nonneg n)]; congr 2; simp only [τ]; ring
  have hn : ‖T n f‖ ≤ C0 * Real.exp (-lamS) ^ n * ‖f‖ := by
    rw [← hpow n]
    refine ((a ^ n).le_opNorm fv).trans ?_
    exact mul_le_mul_of_nonneg_right (hC0 n) (norm_nonneg _)
  have hτb : ‖T τ (T n f)‖ ≤ M * Real.exp |om| * ‖T n f‖ := by
    refine ((T τ).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hb τ hτ0).trans ?_)
      (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      rcases le_total 0 om with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith)) (by linarith)
  have hexpn : Real.exp (-lamS) ^ n ≤ Real.exp |lamS| * Real.exp (-lamS * t) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rcases le_total 0 lamS with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  rw [hTt]
  have hM0 : 0 ≤ M * Real.exp |om| := by positivity
  calc ‖T τ (T n f)‖ ≤ M * Real.exp |om| * ‖T n f‖ := hτb
    _ ≤ M * Real.exp |om| * (C0 * Real.exp (-lamS) ^ n * ‖f‖) :=
        mul_le_mul_of_nonneg_left hn hM0
    _ ≤ M * Real.exp |om| * (C0 * (Real.exp |lamS| * Real.exp (-lamS * t)) * ‖f‖) := by
        gcongr
    _ = C0 * M * Real.exp |om| * Real.exp |lamS| * Real.exp (-lamS * t) * ‖f‖ := by ring

/-! ### The refined splitting -/

/-- A map commuting with `A` preserves `⨆_{z ∈ s} E_A(z)` (generalized eigenspaces). -/
theorem map_biSup_maxGen_le {V : Type*} [AddCommGroup V] [Module ℂ V] {A g : Module.End ℂ V}
    (h : Commute A g) (s : Set ℂ) :
    (⨆ z ∈ s, A.maxGenEigenspace z).map g ≤ ⨆ z ∈ s, A.maxGenEigenspace z := by
  rw [Submodule.map_iSup]
  refine iSup_mono fun z ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_mono fun _ ↦ ?_
  exact Submodule.map_le_iff_le_comap.2 fun x hx ↦
    Module.End.mapsTo_maxGenEigenspace_of_comm h z hx

/-- A map preserving both summands of a direct sum commutes with the projection. -/
theorem projection_comm {V : Type*} [AddCommGroup V] [Module ℂ V] {p q : Submodule ℂ V}
    (hc : IsCompl p q) {g : V →ₗ[ℂ] V} (hp : p.map g ≤ p) (hq : q.map g ≤ q) (v : V) :
    p.projection q hc (g v) = g (p.projection q hc v) := by
  have hv : v ∈ p ⊔ q := by rw [hc.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  have hga : g a ∈ p := hp ⟨a, ha, rfl⟩
  have hgb : g b ∈ q := hq ⟨b, hb, rfl⟩
  rw [map_add g, map_add, Submodule.projection_apply_of_mem_left hc hga,
    Submodule.projection_apply_of_mem_right hc hgb, map_add,
    Submodule.projection_apply_of_mem_left hc ha, Submodule.projection_apply_of_mem_right hc hb,
    add_zero, add_zero]

/-- **The refined splitting**: from a splitting `Q` at rate `λ_s`, a splitting `Q'` at the same
rate with `ran Q' ⊂ ran Q` and all eigenvalues of `A` on `ran Q'` in `{Re z > −λ'}`
(`λ_s < λ'`). -/
theorem exists_refined_splitting (Q : H →L[ℂ] H) (hQ : Q * Q = Q)
    (hfin : FiniteDimensional ℂ (LinearMap.range (Q : H →ₗ[ℂ] H)))
    (hcomm : ∀ t : ℝ, 0 ≤ t → Commute (T t) Q) (hdom : ∀ x : H, Q x ∈ T.generator.domain)
    {lamS lam' : ℝ} (hlt : lamS < lam')
    (hdec : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : H, Q x = 0 →
      ‖T t x‖ ≤ C * Real.exp (-lamS * t) * ‖x‖) :
    ∃ Q' : H →L[ℂ] H, Q' * Q' = Q' ∧
      FiniteDimensional ℂ (LinearMap.range (Q' : H →ₗ[ℂ] H)) ∧
      (∀ t : ℝ, 0 ≤ t → Commute (T t) Q') ∧ (∀ x : H, Q' x ∈ T.generator.domain) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : H, Q' x = 0 →
        ‖T t x‖ ≤ C * Real.exp (-lamS * t) * ‖x‖) ∧
      (∀ x, Q' x ∈ LinearMap.range (Q : H →ₗ[ℂ] H)) ∧
      ∀ (z : ℂ) (x : T.generator.domain), (x : H) ≠ 0 → Q' x = x →
        T.generator x = z • (x : H) → -lam' < z.re := by
  set V : Submodule ℂ H := LinearMap.range (Q : H →ₗ[ℂ] H)
  have := hfin
  have hVc : IsClosed (V : Set H) := Submodule.isClosed_of_finiteDimensional V
  have hQV : ∀ f, f ∈ V → Q f = f := by
    rintro _ ⟨y, rfl⟩
    change (Q * Q) y = Q y
    rw [hQ]
  have hD : ∀ f ∈ V, f ∈ T.generator.domain := fun f hf ↦ by
    rw [← hQV f hf]; exact hdom f
  have hTV : ∀ t : ℝ, 0 ≤ t → ∀ f ∈ V, T t f ∈ V := fun t ht f hf ↦ by
    refine ⟨T t f, ?_⟩
    have := congrArg (fun S : H →L[ℂ] H ↦ S f) (hcomm t ht).eq
    change T t (Q f) = Q (T t f) at this
    change Q (T t f) = T t f
    rw [← this, hQV f hf]
  have hAV : ∀ x : T.generator.domain, (x : H) ∈ V → T.generator x ∈ V := by
    intro x hx
    have h := T.hasGenAt_generator x
    refine hVc.mem_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with h' hh'
    exact V.smul_mem _ (V.sub_mem (hTV h' (le_of_lt hh') _ hx) hx)
  -- `A` and `T t` on `V`
  let A : Module.End ℂ V :=
    { toFun := fun v ↦ ⟨T.generator ⟨v, hD v v.property⟩, hAV _ v.property⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change T.generator ⟨(x : H) + y, _⟩ = T.generator ⟨(x : H), _⟩ +
          T.generator ⟨(y : H), _⟩
        rw [← LinearPMap.map_add]; rfl)
      map_smul' := fun c x ↦ Subtype.ext (by
        change T.generator ⟨c • (x : H), _⟩ = c • T.generator ⟨(x : H), _⟩
        rw [← LinearPMap.map_smul]; rfl) }
  have hA : ∀ v : V, (A v : H) = T.generator ⟨v, hD v v.property⟩ := fun v ↦ rfl
  let Tt : ℝ → Module.End ℂ V := fun t ↦
    if ht : 0 ≤ t then (T t : H →ₗ[ℂ] H).restrict (hTV t ht) else 0
  have hTt : ∀ t (ht : 0 ≤ t) (v : V), (Tt t v : H) = T t v := fun t ht v ↦ by
    simp only [Tt, dite_eq_left ht]; rfl
  have hcommA : ∀ t, 0 ≤ t → Commute A (Tt t) := fun t ht ↦ by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    change (A (Tt t v) : H) = (Tt t (A v) : H)
    have e1 : (A (Tt t v) : H) = T.generator ⟨T t v, T.apply_mem_domain (hD v v.property) ht⟩ := by
      rw [hA]
      congr 1
      exact Subtype.ext (hTt t ht v)
    rw [e1, hTt t ht, hA]
    exact T.generator_apply_apply ⟨v, hD v v.property⟩ ht
  -- the generalized eigenspaces
  set s : Set ℂ := {z | -lam' < z.re}
  set Vp : Submodule ℂ V := ⨆ z ∈ s, A.maxGenEigenspace z
  set Vm : Submodule ℂ V := ⨆ z ∈ sᶜ, A.maxGenEigenspace z
  have hc : IsCompl Vp Vm := by
    refine ⟨(Module.End.independent_maxGenEigenspace A).disjoint_biSup_biSup
      disjoint_compl_right, codisjoint_iff.2 ?_⟩
    have h := iSup_split (fun z ↦ A.maxGenEigenspace z) (· ∈ s)
    rw [Module.End.iSup_maxGenEigenspace_eq_top] at h
    exact h.symm
  have hpm : ∀ g : Module.End ℂ V, Commute A g → Vp.map g ≤ Vp ∧ Vm.map g ≤ Vm := fun g h ↦
    ⟨map_biSup_maxGen_le h s, map_biSup_maxGen_le h sᶜ⟩
  set prj : V →ₗ[ℂ] V := Vp.projection Vm hc
  have hprjT : ∀ t, 0 ≤ t → ∀ v, prj (Tt t v) = Tt t (prj v) := fun t ht v ↦
    projection_comm hc (hpm _ (hcommA t ht)).1 (hpm _ (hcommA t ht)).2 v
  -- the eigenvector argument
  have heig : ∀ (z : ℂ) (v : V), A v = z • v → v ∈ A.maxGenEigenspace z := fun z v h ↦
    Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 h)
  have hdisj : ∀ v : V, v ∈ Vp → v ∈ Vm → v = 0 := fun v h1 h2 ↦
    (Submodule.disjoint_def.1 hc.disjoint) v h1 h2
  -- the projection `Q'`
  let QV : H →L[ℂ] V := Q.codRestrict V fun x ↦ LinearMap.mem_range_self _ x
  set Q' : H →L[ℂ] H := V.subtypeL.comp ((LinearMap.toContinuousLinearMap prj).comp QV)
  have hQ' : ∀ x, Q' x = (prj (QV x) : H) := fun x ↦ rfl
  have hQVv : ∀ v : V, QV v = v := fun v ↦ Subtype.ext (hQV v v.property)
  have hprjp : ∀ v, prj (prj v) = prj v := fun v ↦
    Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc v)
  have hQ'V : ∀ x, Q' x ∈ V := fun x ↦ (prj (QV x)).property
  have hQ'Q' : ∀ x, Q' (Q' x) = Q' x := fun x ↦ by
    rw [hQ' (Q' x), show QV (Q' x) = prj (QV x) from
      (hQVv ⟨_, hQ'V x⟩).trans rfl, hprjp]
    rfl
  refine ⟨Q', ContinuousLinearMap.ext hQ'Q', ?_, ?_, fun x ↦ hD _ (hQ'V x), ?_,
    hQ'V, ?_⟩
  · exact Submodule.finiteDimensional_of_le
      (show LinearMap.range (Q' : H →ₗ[ℂ] H) ≤ V from by rintro _ ⟨x, rfl⟩; exact hQ'V x)
  · -- commutation
    intro t ht
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change T t (Q' x) = Q' (T t x)
    have hQT : QV (T t x) = Tt t (QV x) := Subtype.ext (by
      rw [hTt t ht]
      change Q (T t x) = T t (Q x)
      exact (congrArg (fun S : H →L[ℂ] H ↦ S x) (hcomm t ht).eq).symm)
    rw [hQ', hQ', hQT, hprjT t ht, hTt t ht]
  · -- decay
    obtain ⟨C, hC⟩ := hdec
    set Wm : Submodule ℂ H := Vm.map V.subtype
    have : FiniteDimensional ℂ Wm := inferInstance
    have hWmV : ∀ y ∈ Wm, ∃ v : V, v ∈ Vm ∧ (v : H) = y := fun y hy ↦ by
      obtain ⟨v, hv, rfl⟩ := hy; exact ⟨v, hv, rfl⟩
    have hDm : ∀ f ∈ Wm, f ∈ T.generator.domain := fun f hf ↦ by
      obtain ⟨v, -, rfl⟩ := hWmV f hf; exact hD v v.property
    have hTm : ∀ t : ℝ, 0 ≤ t → ∀ f ∈ Wm, T t f ∈ Wm := fun t ht f hf ↦ by
      obtain ⟨v, hv, rfl⟩ := hWmV f hf
      exact ⟨Tt t v, (hpm _ (hcommA t ht)).2 ⟨v, hv, rfl⟩, hTt t ht v⟩
    have hAm : ∀ x : T.generator.domain, (x : H) ∈ Wm → T.generator x ∈ Wm := by
      intro x hx
      obtain ⟨v, hv, hvx⟩ := hWmV _ hx
      refine ⟨A v, (hpm _ (Commute.refl A)).2 ⟨v, hv, rfl⟩, ?_⟩
      rw [Submodule.subtype_apply, hA]
      congr 1
      exact Subtype.ext hvx
    have hspec : ∀ (z : ℂ) (x : T.generator.domain), (x : H) ≠ 0 → (x : H) ∈ Wm →
        T.generator x = z • (x : H) → z.re ≤ -lam' := by
      intro z x hx0 hx hxz
      obtain ⟨v, hv, hvx⟩ := hWmV _ hx
      by_contra hre
      push Not at hre
      have hAv : A v = z • v := Subtype.ext (by
        rw [hA, Submodule.coe_smul]
        have e : (⟨(v : H), hD v v.property⟩ : T.generator.domain) = x := Subtype.ext hvx
        rw [e, hxz, hvx])
      have hvp : v ∈ Vp := (le_biSup (fun z ↦ A.maxGenEigenspace z) (show z ∈ s from hre))
        (heig z v hAv)
      have := hdisj v hvp hv
      exact hx0 (by rw [← hvx, this]; rfl)
    obtain ⟨Cm, hCm⟩ := forward_decay_of_spec T Wm hDm hTm hAm hlt hspec
    refine ⟨|C| * (1 + ‖Q‖) + |Cm| * ‖Q‖, fun t ht x hx ↦ ?_⟩
    have hQx : QV x ∈ Vm := by
      have : prj (QV x) = 0 := Subtype.ext (by rw [← hQ']; exact hx)
      exact (Submodule.projection_apply_eq_zero_iff hc).1 this
    have h1 : Q (x - Q x) = 0 := by
      rw [map_sub, show Q (Q x) = (Q * Q) x from rfl, hQ, sub_self]
    have hb1 := hC t ht (x - Q x) h1
    have hb2 := hCm t ht (Q x) ⟨QV x, hQx, rfl⟩
    have hsplit : T t x = T t (x - Q x) + T t (Q x) := by rw [← map_add, sub_add_cancel]
    have hn1 : ‖x - Q x‖ ≤ (1 + ‖Q‖) * ‖x‖ := by
      refine (norm_sub_le _ _).trans ?_
      have := Q.le_opNorm x
      linarith
    have hn2 : ‖Q x‖ ≤ ‖Q‖ * ‖x‖ := Q.le_opNorm x
    have he := (Real.exp_pos (-lamS * t)).le
    have hb1' : ‖T t (x - Q x)‖ ≤ |C| * Real.exp (-lamS * t) * ((1 + ‖Q‖) * ‖x‖) :=
      hb1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) he) hn1
        (norm_nonneg _) (by positivity))
    have hb2' : ‖T t (Q x)‖ ≤ |Cm| * Real.exp (-lamS * t) * (‖Q‖ * ‖x‖) :=
      hb2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self Cm) he) hn2
        (norm_nonneg _) (by positivity))
    rw [hsplit]
    calc ‖T t (x - Q x) + T t (Q x)‖ ≤ ‖T t (x - Q x)‖ + ‖T t (Q x)‖ := norm_add_le _ _
      _ ≤ |C| * Real.exp (-lamS * t) * ((1 + ‖Q‖) * ‖x‖) +
            |Cm| * Real.exp (-lamS * t) * (‖Q‖ * ‖x‖) := add_le_add hb1' hb2'
      _ = (|C| * (1 + ‖Q‖) + |Cm| * ‖Q‖) * Real.exp (-lamS * t) * ‖x‖ := by ring
  · -- the eigenvalues on `ran Q'`
    intro z x hx0 hxQ hxz
    have hxV : (x : H) ∈ V := by rw [← hxQ]; exact hQ'V x
    set v : V := ⟨x, hxV⟩
    have hvp : v ∈ Vp := by
      have : prj v = v := Subtype.ext (by
        rw [show ((prj v : V) : H) = Q' x from by rw [hQ', show QV x = v from hQVv v]]
        exact hxQ)
      rw [← this]; exact Submodule.projection_apply_mem hc v
    have hAv : A v = z • v := Subtype.ext (by rw [hA, Submodule.coe_smul]; exact hxz)
    by_contra hre
    push Not at hre
    have hvm : v ∈ Vm := (le_biSup (fun z ↦ A.maxGenEigenspace z)
      (show z ∈ sᶜ from fun h ↦ absurd h (not_lt.2 hre))) (heig z v hAv)
    exact hx0 (congrArg Subtype.val (hdisj v hvp hvm))

end KineticTheory.Landau.Implosion.A2
