import PDEResearchLib.KineticTheory.Calculus.PhaseSpace.Partials
import PDEResearchLib.KineticTheory.Calculus.PhaseSpace.DerivBounds
import PDEResearchLib.KineticTheory.Implosion.Decomposition

/-!
# Phase-space calculus in dimension `3` (BCGJVY)

The `dx = dv = 3` specialization of `KineticTheory/Calculus/PhaseSpace/Partials.lean`, in the
notation of BCGJVY (arXiv 2602.05981) §2.4:

* multi-indices `α, β ∈ ℕ³` (`MI`, `MI.abs`, `MI.fact`) and the pairs `|α| + |β| ≤ k`
  (`miPairs`);
* `∂_{Xᵢ}`, `∂_{Vᵢ}` (`pdX`, `pdV`, definitionally `PhaseSpace.pdX`, `PhaseSpace.pdV`) and
  `∂^α_X ∂^β_V = (∂_{X₀})^{α₀}(∂_{X₁})^{α₁}(∂_{X₂})^{α₂}(∂_{V₀})^{β₀}(∂_{V₁})^{β₁}(∂_{V₂})^{β₂}`
  (`pdXV`, explicit; `pdXV_gen` identifies it with `PhaseSpace.pdXV`);
* the namespace `PhaseCalc`: the generic lemmas are exported from `KineticTheory.PhaseSpace`
  (so `PhaseCalc.dd_comm`, `PhaseCalc.Sm`, … name the generic declarations), and the lemmas
  involving the `d = 3` constants (`pdX`, `pdV`, `pdXV`, `lst`, `lX`, `cnt`, `MI.abs`) are
  restated here and proved from their generic versions through the bridges `pdX_gen`, `pdV_gen`,
  `pdXV_gen`, `lst_gen`, `lX_gen`, `cnt_gen`, `abs_gen`. (The `d = 3` constants are separate
  definitions so that the dimension is fixed at elaboration, e.g. in `pdV i (fun _ V => …)`, and
  so that `simp [pdXV]` unfolds to the explicit iterates.)

`BDn` (derivative bounds at a point) is `KineticTheory/Calculus/PhaseSpace/DerivBounds.lean`.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace KineticTheory.Implosion

/-! ### Multi-indices and weighted derivatives -/

/-- Multi-indices `α ∈ ℕ³`. -/
abbrev MI := Fin 3 → ℕ

/-- `|α| = α₁ + α₂ + α₃`. -/
def MI.abs (α : MI) : ℕ := ∑ i, α i

/-- `α! = α₁! α₂! α₃!`. -/
def MI.fact (α : MI) : ℕ := ∏ i, (α i).factorial

/-- The pairs `(α, β)` with `|α| + |β| ≤ k`. -/
def miPairs (k : ℕ) : Finset (MI × MI) :=
  ((Finset.univ : Finset ((Fin 3 → Fin (k + 1)) × (Fin 3 → Fin (k + 1)))).image
    fun p => ((fun i => (p.1 i : ℕ)), (fun i => (p.2 i : ℕ)))).filter
      fun p => p.1.abs + p.2.abs ≤ k

/-- `∂_{Xᵢ} g` (`PhaseSpace.pdX` at `dx = dv = 3`, `pdX_gen`). -/
def pdX (i : Fin 3) (g : PhaseFn) : PhaseFn :=
  fun X V => fderiv ℝ (fun Y => g Y V) X (EuclideanSpace.single i 1)

/-- `∂_{Vᵢ} g` (`PhaseSpace.pdV` at `dx = dv = 3`, `pdV_gen`). -/
def pdV (i : Fin 3) (g : PhaseFn) : PhaseFn :=
  fun X V => fderiv ℝ (g X) V (EuclideanSpace.single i 1)

/-- `∂^α_X ∂^β_V g`. -/
def pdXV (α β : MI) (g : PhaseFn) : PhaseFn :=
  (pdX 0)^[α 0] ((pdX 1)^[α 1] ((pdX 2)^[α 2]
    ((pdV 0)^[β 0] ((pdV 1)^[β 1] ((pdV 2)^[β 2] g)))))

namespace PhaseCalc

export PhaseSpace (jt Sm dd eX eV Sm.deriv Sm.iter Sm.diff iter_eq dd_comm
  dd_iter_comm ddL ddL_cons ddL_append ddL_replicate Sm.ddLs ddL_perm jt_add jt_smul Sm.add
  Sm.smul dd_add dd_smul ddL_add ddL_smul mulV contDiff_coordV Sm.mulV dd_mulV ddL_mulV
  iter_mulV mulX dX dXL contDiff_dX contDiff_dXL Sm.mulX dd_mulX mulX_add Sm.list_sum
  dd_list_sum partsNE ddL_mulX dXL_eq abs_dXL_le ddL_eV_mulX abs_le_sum_ite abs_mul_list_sum_le
  ddL_eq abs_ddL_le resc Lr jt_resc Sm.resc dd_resc ddL_resc dd_smul_dir ddL_map_smul
  fderiv_jt_apply dd_dd_eq sc sc_eq_dd Sm.sc dd_sc ddL_sc sc_mulX jtT SmT dt SmT.diff SmT.slice
  dd_eq_T hasDerivAt_T dt_eq_T SmT.dir SmT.ddLs SmT.dts dd_dt ddL_dt partsNR length_partsNR
  ddL_mulX' liftX dd_liftX ddL_liftX dXL_perm norm_le_sum_basis)

/-! ### The `d = 3` index lists and the bridges to `PhaseSpace` -/

/-- The list of directions of `∂^α_X ∂^β_V`. -/
def lst (α β : MI) : List (Vel 3 × Vel 3) :=
  List.replicate (α 0) (eX 0) ++ List.replicate (α 1) (eX 1) ++ List.replicate (α 2) (eX 2) ++
    List.replicate (β 0) (eV 0) ++ List.replicate (β 1) (eV 1) ++ List.replicate (β 2) (eV 2)

/-- `cnt t j` is the number of `j` in `t`. -/
def cnt (t : List (Fin 3)) : MI := fun j => t.count j

/-- The index list of `∂^α_X`. -/
def lX (α : MI) : List (Fin 3) :=
  List.replicate (α 0) 0 ++ List.replicate (α 1) 1 ++ List.replicate (α 2) 2

/-- The spatial partial derivative of `g` in direction `i` equals `PhaseSpace.pdX i g`. -/
theorem pdX_gen (i : Fin 3) (g : PhaseFn) : pdX i g = PhaseSpace.pdX i g := rfl

/-- `α.abs` equals `PhaseSpace.mabs α`. -/
theorem abs_gen (α : MI) : α.abs = PhaseSpace.mabs α := rfl

/-- `cnt t` equals `PhaseSpace.cnt t`. -/
theorem cnt_gen (t : List (Fin 3)) : cnt t = PhaseSpace.cnt t := rfl

/-- `lX α` equals `PhaseSpace.lX α`. -/
theorem lX_gen (α : MI) : lX α = PhaseSpace.lX α := by
  simp [lX, PhaseSpace.lX, List.finRange_succ]

/-- `lst α β` equals `PhaseSpace.lst α β`. -/
theorem lst_gen (α β : MI) : lst α β = PhaseSpace.lst α β := by
  simp [lst, PhaseSpace.lst, ← lX_gen, lX, List.map_replicate]

/-- `(List.replicate n i).foldr f x` equals `(f i)^[n] x`. -/
theorem foldr_replicate {γ : Type*} (f : Fin 3 → γ → γ) (n : ℕ) (i : Fin 3) (x : γ) :
    (List.replicate n i).foldr f x = (f i)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

/-- `pdXV α β g` equals `PhaseSpace.pdXV α β g`. -/
theorem pdXV_gen (α β : MI) (g : PhaseFn) : pdXV α β g = PhaseSpace.pdXV α β g := by
  simp only [pdXV, PhaseSpace.pdXV, ← lX_gen, lX, List.foldr_append, foldr_replicate]
  rfl

/-! ### The lemmas involving `pdXV`, `lst`, `lX`, `cnt`, `MI.abs` -/

/-- If `g` is jointly smooth, then the spatial partial derivative of `g` in direction `i` equals
`dd (eX i) g`. -/
theorem pdX_eq {g : PhaseFn} (hg : Sm g) (i : Fin 3) : pdX i g = dd (eX i) g :=
  PhaseSpace.pdX_eq hg i

/-- If `g` is jointly smooth, then the velocity partial derivative of `g` in direction `i` equals
`dd (eV i) g`. -/
theorem pdV_eq {g : PhaseFn} (hg : Sm g) (i : Fin 3) : pdV i g = dd (eV i) g :=
  PhaseSpace.pdV_eq hg i

/-- If `g` is jointly smooth, then `pdXV α β g` equals `ddL (lst α β) g`. -/
theorem pdXV_eq {g : PhaseFn} (hg : Sm g) (α β : MI) : pdXV α β g = ddL (lst α β) g := by
  rw [pdXV_gen, lst_gen]; exact PhaseSpace.pdXV_eq hg α β

/-- Increasing a spatial derivative count by one prepends the corresponding spatial direction up
to permutation. -/
theorem lst_perm_X (α β : MI) (i : Fin 3) :
    (lst (α + Pi.single i 1) β).Perm (eX i :: lst α β) := by
  rw [lst_gen, lst_gen]; exact PhaseSpace.lst_perm_X α β i

/-- All occurrences of a given velocity direction can be moved to the front of the phase
derivative word. -/
theorem lst_perm_V (α β : MI) (i : Fin 3) :
    (lst α β).Perm (List.replicate (β i) (eV i) ++ lst α (Function.update β i 0)) := by
  rw [lst_gen, lst_gen]; exact PhaseSpace.lst_perm_V α β i

/-- After removing one velocity derivative, the remaining copies of that direction can be moved to
the front of the derivative word. -/
theorem lst_perm_V' (α β : MI) (i : Fin 3) :
    (lst α (β - Pi.single i 1)).Perm
      (List.replicate (β i - 1) (eV i) ++ lst α (Function.update β i 0)) := by
  rw [lst_gen, lst_gen]; exact PhaseSpace.lst_perm_V' α β i

/-- If `u ∈ lst α (Function.update β i 0)`, then `u.2 i` vanishes. -/
theorem mem_lst_update {α β : MI} {i : Fin 3} {u : Vel 3 × Vel 3}
    (hu : u ∈ lst α (Function.update β i 0)) : u.2 i = 0 := by
  rw [lst_gen] at hu; exact PhaseSpace.mem_lst_update hu

/-- `dd (eᵢ in X)` after `∂^α_X ∂^β_V`. -/
theorem dd_eX_pdXV {g : PhaseFn} (hg : Sm g) (α β : MI) (i : Fin 3) :
    dd (eX i) (pdXV α β g) = pdXV (α + Pi.single i 1) β g := by
  simp only [pdXV_gen]; exact PhaseSpace.dd_eX_pdXV hg α β i

/-- If `g` is jointly smooth, then `pdXV α β (dd u g)` equals `dd u (pdXV α β g)`. -/
theorem pdXV_dd {g : PhaseFn} (hg : Sm g) (α β : MI) (u : Vel 3 × Vel 3) :
    pdXV α β (dd u g) = dd u (pdXV α β g) := by
  simp only [pdXV_gen]; exact PhaseSpace.pdXV_dd hg α β u

/-- If `f` is jointly smooth and `g` is jointly smooth, then `pdXV α β` preserves addition. -/
theorem pdXV_add {f g : PhaseFn} (hf : Sm f) (hg : Sm g) (α β : MI) :
    pdXV α β (f + g) = pdXV α β f + pdXV α β g := by
  simp only [pdXV_gen]; exact PhaseSpace.pdXV_add hf hg α β

/-- If `f` is jointly smooth, then `pdXV α β` preserves scalar multiplication. -/
theorem pdXV_smul {f : PhaseFn} (hf : Sm f) (c : ℝ) (α β : MI) :
    pdXV α β (c • f) = c • pdXV α β f := by
  simp only [pdXV_gen]; exact PhaseSpace.pdXV_smul hf c α β

/-- Leibniz for multiplication by `Vᵢ`: `∂^α∂^β(Vᵢ h) = Vᵢ ∂^α∂^β h + βᵢ ∂^α∂^{β−eᵢ} h`. -/
theorem pdXV_mulV {h : PhaseFn} (hh : Sm h) (i : Fin 3) (α β : MI) :
    pdXV α β (mulV i h) = mulV i (pdXV α β h) + (β i : ℝ) • pdXV α (β - Pi.single i 1) h := by
  simp only [pdXV_gen]; exact PhaseSpace.pdXV_mulV hh i α β

/-- `(α + Pi.single i 1).abs` equals `α.abs + 1`. -/
theorem abs_add_single (α : MI) (i : Fin 3) : (α + Pi.single i 1).abs = α.abs + 1 :=
  PhaseSpace.abs_add_single α i

/-- If `1 ≤ β i`, then `(β - Pi.single i 1).abs + 1` equals `β.abs`. -/
theorem abs_sub_single {β : MI} {i : Fin 3} (h : 1 ≤ β i) :
    (β - Pi.single i 1).abs + 1 = β.abs :=
  PhaseSpace.abs_sub_single h

/-- `∂^α∂^β` after `∂_{Xᵢ}`. -/
theorem pdXV_pdX {f : PhaseFn} (hf : Sm f) (α β : MI) (i : Fin 3) :
    pdXV α β (pdX i f) = pdXV (α + Pi.single i 1) β f := by
  simp only [pdXV_gen, pdX_gen]; exact PhaseSpace.pdXV_pdX hf α β i

/-- `cnt []` vanishes. -/
theorem cnt_nil : cnt [] = 0 := PhaseSpace.cnt_nil

/-- `cnt (i :: t)` equals `cnt t + Pi.single i 1`. -/
theorem cnt_cons (i : Fin 3) (t : List (Fin 3)) : cnt (i :: t) = cnt t + Pi.single i 1 :=
  PhaseSpace.cnt_cons i t

/-- For every `p ∈ partsNE l`, `p.1` differs from `[]` and `cnt p.1 + cnt p.2` equals `cnt l` and
`p.1.length` is bounded above by `l.length`. -/
theorem partsNE_spec (l : List (Fin 3)) : ∀ p ∈ partsNE l,
    p.1 ≠ [] ∧ cnt p.1 + cnt p.2 = cnt l ∧ p.1.length ≤ l.length :=
  PhaseSpace.partsNE_spec l

/-- If `cnt t = 0`, then `t` equals `[]`. -/
theorem cnt_eq_zero {t : List (Fin 3)} (h : cnt t = 0) : t = [] := PhaseSpace.cnt_eq_zero h

/-- `cnt (lX α)` equals `α`. -/
theorem cnt_lX (α : MI) : cnt (lX α) = α := by
  rw [cnt_gen, lX_gen]; exact PhaseSpace.cnt_lX α

/-- `lst α β` equals `(lX α).map eX ++ (lX β).map eV`. -/
theorem lst_eq (α β : MI) : lst α β = (lX α).map eX ++ (lX β).map eV := by
  rw [lst_gen, lX_gen, lX_gen]; rfl

/-- Increasing a velocity derivative count by one prepends that velocity direction up to
permutation. -/
theorem lst_perm_V2 (α β : MI) (i : Fin 3) :
    (lst α (β + Pi.single i 1)).Perm (eV i :: lst α β) := by
  rw [lst_gen, lst_gen]; exact PhaseSpace.lst_perm_V2 α β i

/-- If `f` is jointly smooth, then `ddL (t.map eX) (pdXV α β f)` equals `pdXV (α + cnt t) β f`. -/
theorem ddL_eX_pdXV {f : PhaseFn} (hf : Sm f) (t : List (Fin 3)) (α β : MI) :
    ddL (t.map eX) (pdXV α β f) = pdXV (α + cnt t) β f := by
  simp only [pdXV_gen]; exact PhaseSpace.ddL_eX_pdXV hf t α β

/-- If `f` is jointly smooth, then `ddL (t.map eV) (pdXV α β f)` equals `pdXV α (β + cnt t) f`. -/
theorem ddL_eV_pdXV {f : PhaseFn} (hf : Sm f) (t : List (Fin 3)) (α β : MI) :
    ddL (t.map eV) (pdXV α β f) = pdXV α (β + cnt t) f := by
  simp only [pdXV_gen]; exact PhaseSpace.ddL_eV_pdXV hf t α β

/-- `(α + β).abs` equals `α.abs + β.abs`. -/
theorem miabs_add (α β : MI) : (α + β).abs = α.abs + β.abs := PhaseSpace.miabs_add α β

/-- `(cnt t).abs` equals `t.length`. -/
theorem miabs_cnt (t : List (Fin 3)) : (cnt t).abs = t.length := PhaseSpace.miabs_cnt t

/-- `(lX α).length` equals `α.abs`. -/
theorem length_lX (α : MI) : (lX α).length = α.abs := by
  rw [lX_gen]; exact PhaseSpace.length_lX α

/-- `(lst α β).length` equals `α.abs + β.abs`. -/
theorem length_lst (α β : MI) : (lst α β).length = α.abs + β.abs := by
  rw [lst_gen]; exact PhaseSpace.length_lst α β

/-- If `u ∈ lst α β`, then the norm of `u` is bounded above by `1`. -/
theorem norm_mem_lst {α β : MI} {u : Vel 3 × Vel 3} (hu : u ∈ lst α β) : ‖u‖ ≤ 1 := by
  rw [lst_gen] at hu; exact PhaseSpace.norm_mem_lst hu

/-- **The rescaling identity**: `a^{|α|} b^{|β|} ∂^α_X ∂^β_V g(X₀, V₀)` is a value of the
`(|α|+|β|)`-th derivative at `0` of `(Y, W) ↦ g(X₀ + aY, V₀ + bW)`. -/
theorem abs_scaled_pdXV_le {g : PhaseFn} (hg : Sm g) (α β : MI) (X₀ V₀ : Vel 3) (a b : ℝ) :
    |a ^ α.abs * b ^ β.abs * pdXV α β g X₀ V₀| ≤
      ‖iteratedFDeriv ℝ (α.abs + β.abs) (jt (resc X₀ V₀ a b g)) 0‖ := by
  rw [pdXV_gen]; exact PhaseSpace.abs_scaled_pdXV_le hg α β X₀ V₀ a b

/-- `∂^α_X ∂^β_V (a X·∇_X + b V·∇_V) g = (a X·∇_X + b V·∇_V + a|α| + b|β|) ∂^α_X ∂^β_V g`. -/
theorem pdXV_sc {g : PhaseFn} (hg : Sm g) (a b : ℝ) (α β : MI) :
    pdXV α β (sc a b g) = sc a b (pdXV α β g) + (a * α.abs + b * β.abs) • pdXV α β g := by
  simp only [pdXV_gen]; exact PhaseSpace.pdXV_sc hg a b α β

/-- If `f` is jointly smooth in time, position, and velocity, then the map `fun τ => pdXV α β (f
τ)` is jointly smooth in time, position, and velocity. -/
theorem SmT.pdXVs {f : ℝ → PhaseFn} (hf : SmT f) (α β : MI) :
    SmT (fun τ => pdXV α β (f τ)) := by
  simp only [pdXV_gen]; exact PhaseSpace.SmT.pdXVs hf α β

/-- If `f` is jointly smooth in time, position, and velocity, then `pdXV α β (dt f s)` equals `dt
(fun τ => pdXV α β (f τ)) s`. -/
theorem pdXV_dt {f : ℝ → PhaseFn} (hf : SmT f) (s : ℝ) (α β : MI) :
    pdXV α β (dt f s) = dt (fun τ => pdXV α β (f τ)) s := by
  simp only [pdXV_gen]; exact PhaseSpace.pdXV_dt hf s α β

/-- For every `p ∈ partsNR l`, `p.2` differs from `[]` and `cnt p.1 + cnt p.2` equals `cnt l` and
`p.1.length` is strictly less than `l.length`. -/
theorem partsNR_spec (l : List (Fin 3)) : ∀ p ∈ partsNR l,
    p.2 ≠ [] ∧ cnt p.1 + cnt p.2 = cnt l ∧ p.1.length < l.length :=
  PhaseSpace.partsNR_spec l

/-- `∂^α_X ∂^β_V (w g) = (∂^α w) ∂^β_V g + Σ_{(s,t), t ≠ ∅} (∂^s w) ∂^t_X ∂^β_V g`. -/
theorem pdXV_mulX' {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w) {g : PhaseFn} (hg : Sm g) (α β : MI) :
    pdXV α β (mulX w g) = mulX (dXL (lX α) w) (pdXV 0 β g) +
      ((partsNR (lX α)).map fun p => mulX (dXL p.1 w) (pdXV (cnt p.2) β g)).sum := by
  simp only [pdXV_gen, lX_gen, cnt_gen]; exact PhaseSpace.pdXV_mulX' hw hg α β

/-- `X`-only phase functions are smooth (`PhaseSpace.Sm.liftX` at `dv = 3`). -/
theorem Sm.liftX {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w) : Sm (liftX (dv := 3) w) :=
  PhaseSpace.Sm.liftX hw

/-- A derivative word can be permuted into the canonical word determined by its coordinate
multiplicities. -/
theorem perm_lX_cnt (t : List (Fin 3)) : t.Perm (lX (cnt t)) := by
  rw [lX_gen, cnt_gen]; exact PhaseSpace.perm_lX_cnt t

/-! ### Multi-index pairs and free transport -/

/-- `p` belongs to `miPairs k` if and only if `p.1.abs + p.2.abs` is bounded above by `k`. -/
theorem mem_miPairs {k : ℕ} {p : MI × MI} : p ∈ miPairs k ↔ p.1.abs + p.2.abs ≤ k := by
  constructor
  · intro h; exact (Finset.mem_filter.1 h).2
  · intro h
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(fun i => ⟨p.1 i, ?_⟩, fun i => ⟨p.2 i, ?_⟩),
      Finset.mem_univ _, rfl⟩, h⟩
    · have : p.1 i ≤ p.1.abs := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    · have : p.2 i ≤ p.2.abs := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega

/-- `V·∇_X g = Σᵢ Vᵢ ∂_{Xᵢ} g`. -/
theorem freeTransport_eq_sum (g : PhaseFn) (X V : Vel 3) :
    freeTransport g X V = ∑ i, V i * pdX i g X V := by
  unfold freeTransport pdX
  set L := fderiv ℝ (fun Y => g Y V) X
  rw [show L V = L (∑ i, V i • EuclideanSpace.single i (1 : ℝ)) by
    rw [← Background.vec_eq_sum]]
  simp [map_sum, map_smul]

/-- `freeTransport g` equals `PhaseCalc.mulV 0 (pdX 0 g) + PhaseCalc.mulV 1 (pdX 1 g) +
PhaseCalc.mulV 2 (pdX 2 g)`. -/
theorem freeTransport_eq_mulV (g : PhaseFn) :
    freeTransport g = PhaseCalc.mulV 0 (pdX 0 g) + PhaseCalc.mulV 1 (pdX 1 g) +
      PhaseCalc.mulV 2 (pdX 2 g) := by
  funext X V
  rw [freeTransport_eq_sum, Fin.sum_univ_three]
  rfl

end PhaseCalc

end KineticTheory.Implosion
