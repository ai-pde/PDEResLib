import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.Solution
import PDEResearchLib.KineticTheory.Implosion.Calculus.SymbolCalculus

/-!
# Construction (BCGJVY (9.28)–(9.34)): smoothness away from the origin

Auxiliary results for `constructed_smooth_away` (`Theorem11.lean`).

* Generic (`PhaseSpace`): the norm of `Dⁿ g(X, V)` on `ℝ^{dx} × ℝ^{dv}` is bounded by its
  coordinate partials `∂^α_X ∂^β_V g`, `|α| + |β| = n` (`norm_iteratedFDeriv_le_pdXV`), and the
  rescaled version (`norm_iteratedFDeriv_rs_le`).
* `sa_Dab_sq_le`: pointwise `D_{α,β}` bounds of perturbations from `Y^N_{η̄}`
  (`phase_pointwise_le` + `SliceEmb.YkNormSq_Dab_le`).
* `sa_bd_basic_of_gauss`: Gaussian symbols (`SymCalc.GaussSym`) at the basic scales `(φ₁, C̄_s)`.
* `constructed_rs_bd`: the rescalings `F(s, X + φ₁Y, V + C̄_sW)` of the constructed solution have
  derivatives of order `≤ 16` bounded uniformly in `(s, X, V)`.
* `sa_smooth_away`: (9.28)–(9.34), the content of `constructed_smooth_away`: for `x ≠ 0` the
  physical scaling `(x, v) ↦ (e^{s/r}x, e^{−s(1−1/r)}v)` is `Lr(a/φ₁, b/C̄_s)` of bounded norm
  after the rescaling at the basic scales.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

open PDEResLib (bracket bracket_pos norm_le_bracket)

namespace KineticTheory.PhaseSpace

variable {dx dv : ℕ}

/-- The coordinate basis of `ℝ^{dx} × ℝ^{dv}`, indexed by `Fin dx ⊕ Fin dv`. -/
def bas : Fin dx ⊕ Fin dv → Vel dx × Vel dv := Sum.elim eX eV

/-- The coordinate of `v` along `bas c`. -/
def coord (c : Fin dx ⊕ Fin dv) (v : Vel dx × Vel dv) : ℝ := Sum.elim (fun i => v.1 i)
  (fun i => v.2 i) c

/-- The absolute value of `coord c v` is bounded above by the norm of `v`. -/
theorem abs_coord_le (c : Fin dx ⊕ Fin dv) (v : Vel dx × Vel dv) : |coord c v| ≤ ‖v‖ := by
  rcases c with i | i
  · exact ((PiLp.norm_apply_le v.1 i).trans (norm_fst_le v) : _)
  · exact ((PiLp.norm_apply_le v.2 i).trans (norm_snd_le v) : _)

/-- `v` expands as the sum `∑ c : Fin dx ⊕ Fin dv, coord c v • bas c`. -/
theorem eq_sum_coord (v : Vel dx × Vel dv) :
    v = ∑ c : Fin dx ⊕ Fin dv, coord c v • bas c := by
  rw [Fintype.sum_sum_type]
  refine Prod.ext ?_ ?_
  · simp only [coord, bas, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.fst_sum,
      Prod.smul_fst, eX, eV, smul_zero, Finset.sum_const_zero, add_zero]
    ext i; simp [Pi.single_apply]
  · simp only [coord, bas, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.snd_sum,
      Prod.smul_snd, eX, eV, smul_zero, Finset.sum_const_zero, zero_add]
    ext i; simp [Pi.single_apply]

/-- Iterated directional derivatives along basis vectors are coordinate partials. -/
theorem ddL_map_bas {g : PhaseFun dx dv} (hg : Sm g) (l : List (Fin dx ⊕ Fin dv)) :
    ∃ (α : Fin dx → ℕ) (β : Fin dv → ℕ), mabs α + mabs β = l.length ∧
      ddL (l.map bas) g = pdXV α β g := by
  induction l with
  | nil => exact ⟨0, 0, by simp [mabs], by rw [pdXV_zero]; rfl⟩
  | cons c l ih =>
    obtain ⟨α, β, hab, he⟩ := ih
    rw [List.map_cons, ddL_cons, he, List.length_cons]
    rcases c with i | i
    · refine ⟨α + Pi.single i 1, β, by rw [abs_add_single]; omega, ?_⟩
      exact dd_eX_pdXV hg α β i
    · refine ⟨α, β + Pi.single i 1, by rw [abs_add_single]; omega, ?_⟩
      show dd (eV i) (pdXV α β g) = pdXV α (β + Pi.single i 1) g
      rw [pdXV_eq hg, pdXV_eq hg, ← ddL_cons, ddL_perm hg (lst_perm_V2 α β i).symm]

/-- Values of `Dⁿ g` on basis vectors are coordinate partials of order `n`. -/
theorem iteratedFDeriv_bas {g : PhaseFun dx dv} (hg : Sm g) (n : ℕ)
    (r : Fin n → Fin dx ⊕ Fin dv) (p : Vel dx × Vel dv) :
    ∃ (α : Fin dx → ℕ) (β : Fin dv → ℕ), mabs α + mabs β = n ∧
      iteratedFDeriv ℝ n (jt g) p (fun k => bas (r k)) = pdXV α β g p.1 p.2 := by
  obtain ⟨α, β, hab, he⟩ := ddL_map_bas hg (List.ofFn r)
  refine ⟨α, β, by simpa using hab, ?_⟩
  rw [← he]
  have h := ddL_eq hg ((List.ofFn r).map bas) p.1 p.2
  rw [h]
  have key : ∀ (m : ℕ) (hm : m = n), iteratedFDeriv ℝ m (jt g) p
      (fun k => bas (r (Fin.cast hm k))) = iteratedFDeriv ℝ n (jt g) p (fun k => bas (r k)) := by
    rintro m rfl; rfl
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  exact (key _ (by simp)).symm

/-- **`‖Dⁿ g‖` from the coordinate partials**: if `|∂^α_X ∂^β_V g(p)| ≤ K` for `|α| + |β| = n`,
then `‖Dⁿ g(p)‖ ≤ (dx + dv)ⁿ K`. -/
theorem norm_iteratedFDeriv_le_pdXV {g : PhaseFun dx dv} (hg : Sm g) (n : ℕ)
    (p : Vel dx × Vel dv) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ α β, mabs α + mabs β = n → |pdXV α β g p.1 p.2| ≤ K) :
    ‖iteratedFDeriv ℝ n (jt g) p‖ ≤ (dx + dv : ℝ) ^ n * K := by
  classical
  set M := iteratedFDeriv ℝ n (jt g) p
  have hMb : ∀ r : Fin n → Fin dx ⊕ Fin dv, |M (fun k => bas (r k))| ≤ K := fun r => by
    obtain ⟨α, β, hab, he⟩ := iteratedFDeriv_bas hg n r p
    rw [he]; exact hK α β hab
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = fun j => ∑ c : Fin dx ⊕ Fin dv, coord c (v j) • bas c :=
    funext fun j => eq_sum_coord (v j)
  conv_lhs => rw [hv, M.map_sum]
  simp_rw [M.map_smul_univ]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ Fintype.piFinset fun _ : Fin n => (Finset.univ : Finset (Fin dx ⊕ Fin dv)),
        ‖(∏ j, coord (r j) (v j)) • M (fun j => bas (r j))‖
      ≤ ∑ r ∈ Fintype.piFinset fun _ : Fin n => (Finset.univ : Finset (Fin dx ⊕ Fin dv)),
        (∏ j, ‖v j‖) * K := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod]
        exact mul_le_mul (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          fun j _ => abs_coord_le _ _) (hMb r) (abs_nonneg _)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (dx + dv : ℝ) ^ n * K * ∏ j, ‖v j‖ := by
        rw [Finset.sum_const, Fintype.card_piFinset]
        simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Finset.prod_const,
          nsmul_eq_mul]
        push_cast; ring

/-- The partials of the rescaling `g(X + aY, V + bW)` at `0`. -/
theorem pdXV_resc_zero {g : PhaseFun dx dv} (hg : Sm g) (α : Fin dx → ℕ) (β : Fin dv → ℕ)
    (X : Vel dx) (V : Vel dv) (a b : ℝ) :
    pdXV α β (resc X V a b g) 0 0 = a ^ mabs α * b ^ mabs β * pdXV α β g X V := by
  set κ : Vel dx × Vel dv → ℝ := fun u => if u.2 = 0 then a else b with hκ
  have hmap : (lst α β).map (Lr a b) = (lst α β).map fun u => κ u • u :=
    List.map_congr_left fun u hu => Lr_mem_lst a b hu
  have hprod : ((lst α β).map κ).prod = a ^ mabs α * b ^ mabs β := by
    rw [map_lst_const α β (a := a) (b := b) (fun j => by simp [hκ, eX])
      (fun j => if_neg (eV_snd_ne_zero j)), List.prod_append, List.prod_replicate,
      List.prod_replicate]
  rw [pdXV_eq (hg.resc X V a b), ddL_resc hg, hmap, ddL_map_smul hg, hprod, pdXV_eq hg]
  simp [resc]

/-- **`‖Dⁿ‖` of a rescaling from weighted partials**: if
`|aᵅ bᵝ ∂^α_X ∂^β_V g(X, V)| ≤ K` for `|α| + |β| = n`, then
`‖Dⁿ_q g(X + a q₁, V + b q₂)|_{q=0}‖ ≤ (dx + dv)ⁿ K`. -/
theorem norm_iteratedFDeriv_rs_le {g : PhaseFun dx dv} (hg : Sm g) (n : ℕ) (X : Vel dx)
    (V : Vel dv) (a b : ℝ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ α β, mabs α + mabs β = n → |a ^ mabs α * b ^ mabs β * pdXV α β g X V| ≤ K) :
    ‖iteratedFDeriv ℝ n (rs g X V a b) 0‖ ≤ (dx + dv : ℝ) ^ n * K := by
  rw [rs_eq]
  refine norm_iteratedFDeriv_le_pdXV (hg.resc X V a b) n 0 hK0 fun α β hab => ?_
  rw [Prod.fst_zero, Prod.snd_zero, pdXV_resc_zero hg]
  exact hK α β hab

end KineticTheory.PhaseSpace

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion

/-- `⟨v⟩³² e^{−(5/12)|v|²} ≤ (192/5)¹⁶`. -/
theorem sa_bracket_pow_mul_exp_le (v : Vel 3) :
    bracket v ^ 32 * Real.exp (-(5 / 12) * ‖v‖ ^ 2) ≤ (192 / 5) ^ 16 := by
  set x := ‖v‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hj : bracket v ^ 32 = (1 + x) ^ 16 := by
    rw [show (32 : ℕ) = 2 * 16 by norm_num, pow_mul, bracket, Real.sq_sqrt (by positivity)]
  have h1 : 1 + x ≤ 192 / 5 * Real.exp (5 / 192 * x) := by
    have := Real.add_one_le_exp (5 / 192 * x); nlinarith
  have h2 : (1 + x) ^ 16 ≤ (192 / 5) ^ 16 * Real.exp (5 / 12 * x) := by
    calc (1 + x) ^ 16 ≤ (192 / 5 * Real.exp (5 / 192 * x)) ^ 16 :=
          pow_le_pow_left₀ (by positivity) h1 16
      _ = (192 / 5) ^ 16 * Real.exp (5 / 12 * x) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [hj]
  calc (1 + x) ^ 16 * Real.exp (-(5 / 12) * x)
      ≤ (192 / 5) ^ 16 * Real.exp (5 / 12 * x) * Real.exp (-(5 / 12) * x) := by gcongr
    _ = (192 / 5) ^ 16 := by rw [mul_assoc, ← Real.exp_add]; ring_nf; simp

/-- **Pointwise weighted derivatives of a perturbation** (weighted Sobolev embedding,
`phase_pointwise_le`, and `D_{α,β}: Y^{|α|+|β|+6} → Y⁶`, `SliceEmb.YkNormSq_Dab_le`): for
`|α| + |β| ≤ n`, `N ≥ n + 6` and `‖G‖²_{Y^N_{η̄}} ≤ A`,
`|D_{α,β}G(X, V)|² ≲ ⟨X⟩^{−(η̄+3)} C̄_s^{−3} A`, uniformly over siblings and `s ≥ 0`. -/
theorem sa_Dab_sq_le (B : Background) (Wt : SpatialWeight) {n N : ℕ} (hN : n + 6 ≤ N)
    {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn, PhaseCalc.Sm G →
      ∀ A : ℝ, 0 ≤ A → B'.YkNormSq Wt s ν N (etaBar B.r) G ≤ ENNReal.ofReal A →
      ∀ α β : MI, α.abs + β.abs ≤ n → ∀ X V,
        B'.Dab Wt s α β G X V ^ 2 ≤ K * bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹ * A :=
            by
  obtain ⟨Cp, hCp0, hCp⟩ := phase_pointwise_le B Wt (etaBar B.r) one_pos le_rfl (k := 6) le_rfl
  choose Kd hKd0 hKd using fun p : MI × MI => SliceEmb.YkNormSq_Dab_le B Wt (etaBar B.r) p.1 p.2 6
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ p ∈ miPairs n, Kd p := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun p _ => hKd0 p
  refine ⟨Cp * S, by positivity, fun B' hB s hs G hG A hA hGA α β hab X V => ?_⟩
  have hp : (α, β) ∈ miPairs n := PhaseCalc.mem_miPairs.2 hab
  have hKle : Kd (α, β) ≤ S := hS ▸ Finset.single_le_sum (fun p _ => hKd0 p) hp
  have h1 := hCp B' hB s hs (B'.Dab Wt s α β G) (Background.SpAux.contDiff_Dab B' Wt s α β hG) X V
  have h2 := hKd (α, β) B' hB s hs G hG
  have h3 := lwp_YkNormSq_one_le B' Wt s hν hν1 (k' := α.abs + β.abs + 6) (k := N) (by omega)
    (etaBar B.r) G
  have hJ := Real.rpow_nonneg (bracket_pos X).le (-(etaBar B.r + 3))
  have hc : 0 ≤ (B'.Cs s X ^ 3)⁻¹ := by have := B'.Cs_pos s X; positivity
  have h4 : ENNReal.ofReal (B'.Dab Wt s α β G X V ^ 2) ≤
      ENNReal.ofReal (Cp * bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹ * Kd (α, β) * A) :=
          by
    refine h1.trans ?_
    calc _ ≤ ENNReal.ofReal (Cp * bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹) *
          (ENNReal.ofReal (Kd (α, β)) * ENNReal.ofReal A) := by
          gcongr
          exact h2.trans (mul_le_mul_right (h3.trans hGA) _)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (hKd0 _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  rw [ENNReal.ofReal_le_ofReal_iff (by have := hKd0 (α, β); positivity)] at h4
  refine h4.trans ?_
  have : Cp * bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹ * Kd (α, β) * A =
      Kd (α, β) * (Cp * bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹ * A) := by ring
  rw [this, show Cp * S * bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹ * A =
    S * (Cp * bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹ * A) by ring]
  exact mul_le_mul_of_nonneg_right hKle (by positivity)

/-- **Gaussian symbols at the basic scales**: a symbol of order `m` at the Gaussian scales
`(φ₁⟨V̊⟩⁻², C̄_s⟨V̊⟩⁻¹)` has rescalings at the basic scales `(φ₁, C̄_s)` with derivatives of order
`≤ n` at `0` bounded by `⟨V̊⟩^{2n} K m`. -/
theorem sa_bd_basic_of_gauss {B : Background} {Wt : SpatialWeight}
    {m f : SymCalc.Idx → PhaseFn} (h : SymCalc.GaussSym B Wt m f) (n : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      BDn.BD n (bracket (B'.Vring s X V) ^ (2 * n) * (K * m (B', s) X V))
        (PhaseSpace.rs (f (B', s)) X V (Wt.φ X) (B'.Cs s X)) := by
  obtain ⟨K, hK, hbd⟩ := h.bd n
  refine ⟨K, hK, fun B' hB s hs X V => ?_⟩
  set j : SymCalc.Idx := (B', s) with hjdef
  have hj : Background.SpAux.Adm B j := ⟨hB, hs⟩
  have hφ := SymCalc.phi_pos Wt X
  have hC := B'.Cs_pos s X
  have hjv := SymCalc.one_le_jv j X V
  have hgX : 0 < SymCalc.gX Wt j X V := by
    have := SymCalc.jv_pos j X V; simp only [SymCalc.gX]; positivity
  have hgV : 0 < SymCalc.gV j X V := by
    have := SymCalc.jv_pos j X V; simp only [SymCalc.gV]; positivity
  have e := PhaseSpace.rs_comp_Lr (f j) X V hgX.ne' hgV.ne' (Wt.φ X) (B'.Cs s X)
  have hx : Wt.φ X / SymCalc.gX Wt j X V = SymCalc.jv j X V ^ 2 := by
    have := SymCalc.jv_pos j X V; simp only [SymCalc.gX]; field_simp
  have hv : B'.Cs s X / SymCalc.gV j X V = SymCalc.jv j X V := by
    have := SymCalc.jv_pos j X V; simp only [SymCalc.gV, hjdef]; field_simp
  have hL := PhaseSpace.norm_Lr_le (dx := 3) (dv := 3) (c := SymCalc.jv j X V ^ 2)
    (s := Wt.φ X / SymCalc.gX Wt j X V) (t := B'.Cs s X / SymCalc.gV j X V) (by positivity)
    (by rw [hx, abs_of_nonneg (by positivity)])
    (by rw [hv, abs_of_nonneg (by linarith)]; nlinarith)
  have H := (hbd j hj X V).comp_clm_le _ (by nlinarith) hL
  rw [e]
  convert H using 1
  rw [← pow_mul]; rfl

/-- `M = C̄_s³ M₁`. -/
theorem sa_M_eq (B' : Background) (s : ℝ) (X V : Vel 3) :
    B'.Cs s X ^ (3 : ℝ) * B'.M1 s X V = B'.M s X V := by
  have h : B'.M s X V = B'.rhoS s X * B'.M1 s X V := by
    unfold Background.M Background.M1 maxwellian; ring
  rw [h, Background.rhoS, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The critical weight against `M₁`: `M₁ ⟨X⟩^{−(η̄+3)} C̄_s^{−3} ≲ e^{−(5/6)|V̊|²}`, since
`C̄_s ≳ ⟨X⟩^{1−r}` and `η̄ + 3 = 6(r − 1)`. -/
theorem sa_M1_weight_le (B : Background) : ∃ c : ℝ, 0 < c ∧ ∀ B', B.Sibling B' → ∀ s X V,
    B'.M1 s X V * (bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹) ≤
      Background.muConst * (c ^ 6)⁻¹ * Real.exp (-(5 / 6) * ‖B'.Vring s X V‖ ^ 2) := by
  obtain ⟨cb, Kb, hcb, -, hb⟩ := Background.SpAux.Cs_bounds B
  refine ⟨cb, hcb, fun B' hB s X V => ?_⟩
  set C := B'.Cs s X with hCdef
  have hC : 0 < C := B'.Cs_pos s X
  have hj := bracket_pos X
  set J := bracket X ^ (-(etaBar B.r + 3)) with hJ
  have hJ0 : 0 < J := Real.rpow_pos_of_pos hj _
  have hlow := (hb B' hB s X).1
  have h6 : cb ^ 6 * J ≤ C ^ 6 := by
    have e : (cb * bracket X ^ (-B.r + 1)) ^ 6 = cb ^ 6 * J := by
      rw [mul_pow, hJ, ← Real.rpow_mul_natCast hj.le, etaBar]
      congr 2; push_cast; ring
    rw [← e]
    exact pow_le_pow_left₀ (by positivity) hlow 6
  have hM1 : B'.M1 s X V = Background.muConst * ((C ^ 3)⁻¹ *
      Real.exp (-(5 / 6) * ‖B'.Vring s X V‖ ^ 2)) := by
    have := SymCalc.M1_eq_exp (B', s) X V
    rw [this, Real.rpow_neg hC.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rfl
  rw [hM1]
  have hE := Real.exp_pos (-(5 / 6) * ‖B'.Vring s X V‖ ^ 2)
  have hmu := SymCalc.muConst_pos
  have key : (C ^ 3)⁻¹ * (J * (C ^ 3)⁻¹) ≤ (cb ^ 6)⁻¹ := by
    rw [show (C ^ 3)⁻¹ * (J * (C ^ 3)⁻¹) = J / C ^ 6 by field_simp,
      div_le_iff₀ (by positivity)]
    calc J = (cb ^ 6)⁻¹ * (cb ^ 6 * J) := by field_simp
      _ ≤ (cb ^ 6)⁻¹ * C ^ 6 := by gcongr
  calc Background.muConst * ((C ^ 3)⁻¹ * Real.exp (-(5 / 6) * ‖B'.Vring s X V‖ ^ 2)) *
        (J * (C ^ 3)⁻¹)
      = Background.muConst * Real.exp (-(5 / 6) * ‖B'.Vring s X V‖ ^ 2) *
          ((C ^ 3)⁻¹ * (J * (C ^ 3)⁻¹)) := by ring
    _ ≤ Background.muConst * Real.exp (-(5 / 6) * ‖B'.Vring s X V‖ ^ 2) * (cb ^ 6)⁻¹ := by
        gcongr
    _ = _ := by ring

/-- `√(Real.exp y)` equals the exponential of `y / 2`. -/
theorem sa_sqrt_exp (y : ℝ) : √(Real.exp y) = Real.exp (y / 2) := by
  rw [show Real.exp y = Real.exp (y / 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
    Real.sqrt_sq (Real.exp_pos _).le]

section Construction

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {Par : Parameters B (landau γ hγ hc ht)}
  (H : MacroStability B (landau γ hγ hc ht) Wt Par)

/-- **Weighted derivatives of the constructed solution are bounded** ((9.28)–(9.34) in
self-similar variables): the rescalings `(Y, W) ↦ F(s, X + φ₁(X)Y, V + C̄_s(X)W)` of
`F = M + M₁^{1/2}(F̃_m + F_M(W₁ + A₂W₁))` have derivatives of order `≤ 16` at `0` bounded
uniformly in `s ≥ 0` and `(X, V)`. `M`, `M₁^{1/2}` are Gaussian symbols (`gsym_M1`,
`gsym_sqrtM1`; the `⟨V̊⟩^{32}` loss is absorbed by the Gaussian), and the perturbation has
`|D_{α,β}F̃| ≲ ⟨X⟩^{−3(r−1)}C̄_s^{−3/2}` for `|α| + |β| ≤ 16` (`sa_Dab_sq_le`, with
`k ≥ k_L = 22`), which `M₁^{1/2} ≲ C̄_s^{−3/2}e^{−(5/12)|V̊|²}` and `C̄_s ≳ ⟨X⟩^{1−r}` turn into a
bound. -/
theorem constructed_rs_bd (hk : kL ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)} {C : ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, 0 ≤ s → ∀ X V, BDn.BD 16 K
      (PhaseSpace.rs (solF H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm s) X V (Wt.φ X)
        ((B.atScale (landau γ hγ hc ht) δ hR).Cs s X)) := by
  have ha : ∀ j X V, 0 ≤ SymCalc.gX Wt j X V ∧ SymCalc.gX Wt j X V ≤ Wt.φ X := fun j X V =>
    ⟨SymCalc.gX_nonneg Wt j X V, SymCalc.gX_le Wt j X V⟩
  have hMs : SymCalc.GaussSym B Wt (fun j X V => j.1.M j.2 X V) (fun j X V => j.1.M j.2 X V) :=
    (((SymCalc.sym_Cs_rpow B Wt (b := SymCalc.gV) ha 3).mul (SymCalc.gsym_M1 B Wt)).congr
      fun j _ X V => sa_M_eq j.1 j.2 X V).congr_order fun j _ X V => sa_M_eq j.1 j.2 X V
  obtain ⟨KM, hKM, hM⟩ := sa_bd_basic_of_gauss hMs 16
  obtain ⟨KS, hKS, hS⟩ := sa_bd_basic_of_gauss (SymCalc.gsym_sqrtM1 B Wt) 16
  obtain ⟨KD, hKD0, hKD⟩ := sa_Dab_sq_le B Wt (n := 16) (N := 2 * Par.k + 2)
    (by have := kL_eq; omega) Par.ν_pos Par.ν_le_one
  obtain ⟨KY, hKY0, hKY⟩ := constructed_Yn_le H C
  obtain ⟨cb, hcb, hWt⟩ := sa_M1_weight_le B
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (192 / 5) ^ 16 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ by positivity
  have hmu := SymCalc.muConst_pos
  refine ⟨KM * (Background.muConst * E) + 2 ^ 16 * KS * 6 ^ 16 *
    (√(KD * KY ^ 2) * √(Background.muConst * (cb ^ 6)⁻¹) * E), by positivity,
    fun s hs X V => ?_⟩
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hB : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  have hfam : IsMacroFamily (etaBar B.r) W1 := hcon.system.1
  have hA2 := (H.A2_solves W1 hfam).1
  have hWr : IsMacroRegular (etaBar B.r) (W1 s + H.A2 W1 s) :=
    Background.isMacroRegular_add_bs (hfam.2.1 s).1 (hA2.2.1 s).1
  obtain ⟨G, hGdef⟩ : ∃ G : PhaseFn,
      G = fun X V => Fm s X V + B'.FM s (W1 s + H.A2 W1 s) X V := ⟨_, rfl⟩
  have hsmG : PhaseCalc.Sm G := hGdef ▸
    (hcon.system.2.1.isPhaseRegular s).1.add (Background.FMAux.sm_FM B' s hWr.1)
  have hδ := hcon.delta_pos
  have hδl : δ ^ ell ≤ 1 := Real.rpow_le_one hδ.le hcon.delta_le ell_pos.le
  have hδl0 : 0 ≤ δ ^ ell := Real.rpow_nonneg hδ.le _
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (KY * δ ^ ell) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hAdef ▸ sq_nonneg _
  have hAle : A ≤ KY ^ 2 := by
    rw [hAdef]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hKY0 hδl) 2
  have hYG : B'.YkNormSq Wt s Par.ν (2 * Par.k + 2) (etaBar B.r) G ≤ ENNReal.ofReal A := by
    rw [hGdef, hAdef]; exact hKY δ hR W1 Fm hcon s hs
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ,
      R = √(KD * bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹ * A) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hRdef ▸ Real.sqrt_nonneg _
  have hG : BDn.BD 16 (6 ^ 16 * R) (PhaseSpace.rs G X V (Wt.φ X) (B'.Cs s X)) := by
    refine ⟨hsmG.resc _ _ _ _, fun i hi => ?_⟩
    have h := PhaseSpace.norm_iteratedFDeriv_rs_le hsmG i X V (Wt.φ X) (B'.Cs s X) hR0
      fun α β hab => by
        rw [← SymCalc.Dab_eq, hRdef]
        exact Real.abs_le_sqrt (hKD B' hB s hs G hsmG A hA0 hYG α β
          (by show PhaseSpace.mabs α + PhaseSpace.mabs β ≤ 16; omega) X V)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hR0)
    have e6 : ((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) = 6 := by norm_num
    rw [e6]
    exact pow_le_pow_right₀ (by norm_num) hi
  have hsum := (hM B' hB s hs X V).add ((hS B' hB s hs X V).mul hG)
  refine (hsum.congr ?_).mono ?_
  · funext q
    simp only [PhaseSpace.rs, solF, hGdef]
  -- the constant
  set v := B'.Vring s X V with hv
  have hpg := sa_bracket_pow_mul_exp_le v
  rw [← hE] at hpg
  have hj0 : 0 ≤ bracket v ^ (2 * 16) := by have := bracket_pos v; positivity
  have e32 : bracket v ^ (2 * 16) = bracket v ^ 32 := by norm_num
  have hexp : Real.exp (-(5 / 6) * ‖v‖ ^ 2) ≤ Real.exp (-(5 / 12) * ‖v‖ ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖v‖])
  have hMv : B'.M s X V ≤ Background.muConst * Real.exp (-(5 / 12) * ‖v‖ ^ 2) := by
    rw [Background.M_eq_mu, SymCalc.mu_eq_exp]
    exact mul_le_mul_of_nonneg_left hexp hmu.le
  have hM10 : 0 ≤ B'.M1 s X V := (B'.M1_pos s X V).le
  have hJc : 0 ≤ bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹ := by
    have := bracket_pos X; have := B'.Cs_pos s X; positivity
  have hSv : √(B'.M1 s X V) * R ≤
      √(KD * KY ^ 2) * √(Background.muConst * (cb ^ 6)⁻¹) *
        Real.exp (-(5 / 12) * ‖v‖ ^ 2) := by
    rw [hRdef, ← Real.sqrt_mul hM10]
    have h1 : B'.M1 s X V * (KD * bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹ * A) =
        (KD * A) * (B'.M1 s X V * (bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹)) := by ring
    have h2 : (KD * A) * (B'.M1 s X V * (bracket X ^ (-(etaBar B.r + 3)) * (B'.Cs s X ^ 3)⁻¹)) ≤
        (KD * KY ^ 2) * (Background.muConst * (cb ^ 6)⁻¹ * Real.exp (-(5 / 6) * ‖v‖ ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAle hKD0) (hWt B' hB s X V)
        (mul_nonneg hM10 hJc) (by positivity)
    rw [h1]
    refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (show 0 ≤ KD * KY ^ 2 by positivity),
      Real.sqrt_mul (show 0 ≤ Background.muConst * (cb ^ 6)⁻¹ by positivity), sa_sqrt_exp,
      show -(5 / 6) * ‖v‖ ^ 2 / 2 = -(5 / 12) * ‖v‖ ^ 2 by ring]
    ring
  have hsq0 : 0 ≤ √(B'.M1 s X V) := Real.sqrt_nonneg _
  have hj32 : 0 ≤ bracket v ^ 32 := by have := bracket_pos v; positivity
  have hP1 : bracket v ^ 32 * B'.M s X V ≤ Background.muConst * E :=
    calc bracket v ^ 32 * B'.M s X V
        ≤ bracket v ^ 32 * (Background.muConst * Real.exp (-(5 / 12) * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hMv hj32
      _ = Background.muConst * (bracket v ^ 32 * Real.exp (-(5 / 12) * ‖v‖ ^ 2)) := by ring
      _ ≤ Background.muConst * E := mul_le_mul_of_nonneg_left hpg hmu.le
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = √(KD * KY ^ 2) * √(Background.muConst * (cb ^ 6)⁻¹) :=
    ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := hQ ▸ by positivity
  rw [← hQ] at hSv
  have hP2 : bracket v ^ 32 * (√(B'.M1 s X V) * R) ≤ Q * E :=
    calc bracket v ^ 32 * (√(B'.M1 s X V) * R)
        ≤ bracket v ^ 32 * (Q * Real.exp (-(5 / 12) * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hSv hj32
      _ = Q * (bracket v ^ 32 * Real.exp (-(5 / 12) * ‖v‖ ^ 2)) := by ring
      _ ≤ Q * E := mul_le_mul_of_nonneg_left hpg hQ0
  show bracket v ^ (2 * 16) * (KM * B'.M s X V) +
      2 ^ 16 * (bracket v ^ (2 * 16) * (KS * √(B'.M1 s X V))) * (6 ^ 16 * R) ≤ _
  rw [e32, ← hQ]
  calc bracket v ^ 32 * (KM * B'.M s X V) +
        2 ^ 16 * (bracket v ^ 32 * (KS * √(B'.M1 s X V))) * (6 ^ 16 * R)
      = KM * (bracket v ^ 32 * B'.M s X V) +
          2 ^ 16 * KS * 6 ^ 16 * (bracket v ^ 32 * (√(B'.M1 s X V) * R)) := by ring
    _ ≤ KM * (Background.muConst * E) + 2 ^ 16 * KS * 6 ^ 16 * (Q * E) :=
        add_le_add (mul_le_mul_of_nonneg_left hP1 hKM)
          (mul_le_mul_of_nonneg_left hP2 (by positivity))

/-- **Smoothness away from the origin, uniformly up to `t = 1`** ((9.28)–(9.34)); the content of
`constructed_smooth_away`. With `s = −log(1 − t)`, `f(t, ·) = F(s, a ·, b ·)`,
`a = (1 − t)^{−1/r} = e^{s/r} ≥ 1`, `b = (1 − t)^{1−1/r} = a^{1−r}`. At `X₀ = a x`:
`a/φ₁(X₀) ≤ (c|x|)⁻¹` (`φ₁ ≳ ⟨X⟩ ≥ |X₀| = a|x|`) and `b/C̄_s(X₀) ≤ ⟨x⟩^{r−1}/c`
(`C̄_s ≳ ⟨X₀⟩^{1−r} ≥ a^{1−r}⟨x⟩^{1−r}`), so `Dʲf(t)(x, v)` is the `j`-th derivative at `0` of
the rescaling of `constructed_rs_bd` composed with `Lr(a/φ₁, b/C̄_s)`, of norm `≤ c₀`. -/
theorem sa_smooth_away (hk : kL ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)} {C : ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) :
    ∀ x : Vel 3, x ≠ 0 → ∀ v, ∀ j : ℕ, j ≤ 16 → ∃ K : ℝ, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j (fun p : Vel 3 × Vel 3 =>
        solf H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm t p.1 p.2) (x, v)‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := constructed_rs_bd H hk hcon
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφb⟩ := Background.SpAux.phi_bounds Wt
  obtain ⟨cb, Kb, hcb, -, hb⟩ := Background.SpAux.Cs_bounds B
  intro x hx v j hj
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hB : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hjx := bracket_pos x
  set c₀ := max 1 (max (cφ * ‖x‖)⁻¹ (bracket x ^ (B.r - 1) / cb)) with hc₀
  refine ⟨c₀ ^ 16 * K, fun t ht => ?_⟩
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
  set s := -Real.log (1 - t) with hsdef
  have hs : 0 ≤ s := neg_nonneg.2 (Real.log_nonpos h1t.le h1t1)
  have hr : 1 < B.r := B.P.one_lt_r
  have hr' : B'.r = B.r := rfl
  set a := (1 - t) ^ (-B'.cx) with hadef
  set b := (1 - t) ^ (-B'.cv) with hbdef
  have ha0 : 0 < a := Real.rpow_pos_of_pos h1t _
  have ha1 : 1 ≤ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1t h1t1
    (by simp only [Background.cx, hr']; have : 0 < 1 / B.r := (by positivity); linarith)
  have hb0 : 0 < b := Real.rpow_pos_of_pos h1t _
  set X₀ := a • x with hX₀
  set V₀ := b • v with hV₀
  set F := solF H B' W1 Fm s with hF
  have hf : (fun p : Vel 3 × Vel 3 => solf H B' W1 Fm t p.1 p.2) =
      fun p => F (a • p.1) (b • p.2) := by
    funext p; simp [solf, ssLift, hF, hadef, hbdef, hsdef]
  have hφ0 : 0 < Wt.φ X₀ := SymCalc.phi_pos Wt X₀
  have hC0 : 0 < B'.Cs s X₀ := B'.Cs_pos s X₀
  have e : (fun q : Vel 3 × Vel 3 => F (a • ((x, v) + q).1) (b • ((x, v) + q).2)) =
      fun q => PhaseSpace.rs F X₀ V₀ (Wt.φ X₀) (B'.Cs s X₀)
        (PhaseSpace.Lr (a / Wt.φ X₀) (b / B'.Cs s X₀) q) := by
    rw [← PhaseSpace.rs_comp_Lr F X₀ V₀ hφ0.ne' hC0.ne' a b]
    funext q
    simp [PhaseSpace.rs, hX₀, hV₀, smul_add]
  -- the two ratios
  have hax : a / Wt.φ X₀ ≤ (cφ * ‖x‖)⁻¹ := by
    have h1 : cφ * (a * ‖x‖) ≤ Wt.φ X₀ := by
      refine le_trans ?_ (hφb X₀).1
      refine mul_le_mul_of_nonneg_left ?_ hcφ.le
      calc a * ‖x‖ = ‖X₀‖ := by rw [hX₀, norm_smul, Real.norm_of_nonneg ha0.le]
        _ ≤ bracket X₀ := norm_le_bracket _
    rw [div_le_iff₀ hφ0]
    calc a = (cφ * ‖x‖)⁻¹ * (cφ * (a * ‖x‖)) := by field_simp
      _ ≤ (cφ * ‖x‖)⁻¹ * Wt.φ X₀ := by gcongr
  have hbx : b / B'.Cs s X₀ ≤ bracket x ^ (B.r - 1) / cb := by
    have hJ : bracket X₀ ≤ a * bracket x := by
      unfold bracket
      rw [show a * √(1 + ‖x‖ ^ 2) = √(a ^ 2 * (1 + ‖x‖ ^ 2)) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha0.le]]
      refine Real.sqrt_le_sqrt ?_
      rw [hX₀, norm_smul, Real.norm_of_nonneg ha0.le]
      nlinarith [sq_nonneg ‖x‖]
    have hab : a ^ (-B.r + 1) = b := by
      rw [hadef, hbdef, ← Real.rpow_mul h1t.le]
      congr 1
      simp only [Background.cx, Background.cv, hr']
      field_simp; ring
    have h2 : cb * (b * bracket x ^ (-B.r + 1)) ≤ B'.Cs s X₀ := by
      refine le_trans ?_ (hb B' hB s X₀).1
      gcongr
      rw [← hab, ← Real.mul_rpow ha0.le hjx.le]
      exact Real.rpow_le_rpow_of_nonpos (bracket_pos _) hJ (by linarith)
    have hp : 0 < bracket x ^ (-B.r + 1) := Real.rpow_pos_of_pos hjx _
    have hinv : bracket x ^ (B.r - 1) * bracket x ^ (-B.r + 1) = 1 := by
      rw [← Real.rpow_add hjx]; norm_num
    rw [div_le_div_iff₀ hC0 hcb]
    calc b * cb = bracket x ^ (B.r - 1) * (cb * (b * bracket x ^ (-B.r + 1))) := by
          rw [show bracket x ^ (B.r - 1) * (cb * (b * bracket x ^ (-B.r + 1))) =
            (bracket x ^ (B.r - 1) * bracket x ^ (-B.r + 1)) * (b * cb) by ring, hinv, one_mul]
      _ ≤ bracket x ^ (B.r - 1) * B'.Cs s X₀ := by gcongr
  have hL := PhaseSpace.norm_Lr_le (dx := 3) (dv := 3) (c := c₀)
    (s := a / Wt.φ X₀) (t := b / B'.Cs s X₀) (le_trans zero_le_one (le_max_left _ _))
    (by rw [abs_of_nonneg (by positivity)]
        exact hax.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (by rw [abs_of_nonneg (by positivity)]
        exact hbx.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have H := (hK s hs X₀ V₀).comp_clm_le _ (le_max_left _ _) hL
  rw [hf, ← add_zero (x, v), ← iteratedFDeriv_comp_add_left, e]
  exact H.2 j hj

end Construction

end KineticTheory.Landau.Implosion

end
