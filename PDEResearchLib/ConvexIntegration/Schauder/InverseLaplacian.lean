import PDEResearchLib.ConvexIntegration.Schauder.Basic
import PDEResearchLib.ConvexIntegration.Schauder.InvLapAux3
import PDEResearchLib.ConvexIntegration.Transport.SpaceTime
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Schauder theory on the torus, VI: the inverse Laplacian

For smooth periodic `f` on `Fin (n + 1) → ℝ` with zero mean there is a unique smooth periodic
`u` with zero mean and `Δu = f` (`exists_unique_lap_eq`): uniqueness by `∫ |∇u|² = −∫ u Δu`,
existence by Fourier series on the torus (Mathlib's `UnitAddTorus`, `mFourierCoeff`, rapid decay
of the coefficients of smooth functions and termwise differentiation). `invLap f` is that `u`
(and `0` when the hypotheses fail); it is linear, commutes with `∂ᵢ`, and depends smoothly on a
time parameter (`isSmoothPeriodic_invLap`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal NNReal ContDiff

namespace Schauder

variable {n : ℕ}

/-- The hypotheses on the data: smooth, periodic, zero mean. -/
def Admissible (f : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ IsPeriodic f ∧ ∫ x, f x ∂(vol (Fin (n + 1))) = 0

namespace Admissible

variable {u v : (Fin (n + 1) → ℝ) → ℝ}

/-- The zero function is smooth, periodic, and has mean zero. -/
theorem zero : Admissible (0 : (Fin (n + 1) → ℝ) → ℝ) :=
  ⟨contDiff_const, fun _ _ => rfl, by simp⟩

/-- The sum of two smooth periodic functions of mean zero is again admissible. -/
theorem add (hu : Admissible u) (hv : Admissible v) : Admissible (u + v) :=
  ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, by
    rw [integral_add' (integrable_vol_of_continuous hu.1.continuous)
      (integrable_vol_of_continuous hv.1.continuous)]
    simp [hu.2.2, hv.2.2]⟩

/-- Constant scalar multiplication preserves smoothness, periodicity, and zero mean. -/
theorem const_smul (c : ℝ) (hu : Admissible u) : Admissible (c • u) :=
  ⟨hu.1.const_smul c, hu.2.1.smul c, by simp [integral_const_mul, hu.2.2]⟩

/-- The difference of two smooth periodic functions of mean zero is again admissible. -/
theorem sub (hu : Admissible u) (hv : Admissible v) : Admissible (u - v) := by
  have : u - v = u + (-1 : ℝ) • v := by funext x; simp [sub_eq_add_neg]
  rw [this]; exact hu.add (hv.const_smul _)

/-- Taking the Laplacian preserves smoothness, periodicity, and zero mean. -/
theorem lap (hu : Admissible u) : Admissible (lap u) :=
  ⟨contDiff_lap hu.1, hu.2.1.lap, integral_lap_eq_zero hu.1 hu.2.1⟩

/-- Taking a coordinate derivative preserves the class of smooth periodic functions of mean zero.
-/
theorem pd (hu : Admissible u) (i : Fin (n + 1)) : Admissible (pd i u) :=
  ⟨contDiff_pd_smooth hu.1 i, hu.2.1.pd i, integral_pd_eq_zero (hu.1.of_le (by simp)) hu.2.1 i⟩

end Admissible

/-- Uniqueness: admissible functions with the same Laplacian coincide. -/
theorem Admissible.eq_of_lap_eq {u v : (Fin (n + 1) → ℝ) → ℝ} (hu : Admissible u) (hv : Admissible v)
    (h : Schauder.lap u = Schauder.lap v) : u = v := by
  have hw := hu.sub hv
  have hl : Schauder.lap (u - v) = 0 := by
    have : u - v = u + (-1 : ℝ) • v := by funext x; simp [sub_eq_add_neg]
    have hv' : ContDiff ℝ ∞ ((-1 : ℝ) • v) := (hv.const_smul (-1)).1
    rw [this, lap_add hu.1 hv', lap_const_smul hv.1, h]
    funext x; simp
  have h0 := InvLapAux.eq_zero_of_lap_eq_zero hw.1 hw.2.1 hw.2.2 hl
  funext x
  have := congrFun h0 x
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith

/-- If `Admissible f`, then there exists a unique `u : (Fin (n + 1) → ℝ) → ℝ` such that
`Admissible u` and the Laplacian of `u` equals `f`. -/
theorem exists_unique_lap_eq {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Admissible f) :
    ∃! u : (Fin (n + 1) → ℝ) → ℝ, Admissible u ∧ lap u = f := by
  obtain ⟨U, -, hU⟩ := InvLapAux.exists_solution_family (G := fun _ => f)
    (ConvexIntegration.IsSmoothPeriodic.ofSpace hf.1 hf.2.1) (fun _ => hf.2.2)
  obtain ⟨h1, h2, h3, h4⟩ := hU 0
  refine ⟨U 0, ⟨⟨h1, h2, h3⟩, h4⟩, fun v hv => ?_⟩
  exact Admissible.eq_of_lap_eq hv.1 ⟨h1, h2, h3⟩ (hv.2.trans h4.symm)

open Classical in
/-- The inverse Laplacian on smooth periodic zero-mean functions (`0` otherwise). -/
noncomputable def invLap (f : (Fin (n + 1) → ℝ) → ℝ) : (Fin (n + 1) → ℝ) → ℝ :=
  if hf : Admissible f then (exists_unique_lap_eq hf).choose else 0

variable {f g : (Fin (n + 1) → ℝ) → ℝ}

/-- The inverse Laplacian of admissible torus data is again smooth, periodic, and of mean zero. -/
theorem admissible_invLap (f : (Fin (n + 1) → ℝ) → ℝ) : Admissible (invLap f) := by
  unfold invLap
  split_ifs with hf
  · exact (exists_unique_lap_eq hf).choose_spec.1.1
  · exact Admissible.zero

/-- If `Admissible f`, then the Laplacian of `invLap f` equals `f`. -/
theorem lap_invLap (hf : Admissible f) : lap (invLap f) = f := by
  rw [invLap, dif_pos hf]
  exact (exists_unique_lap_eq hf).choose_spec.1.2

/-- If `lap u = f` and `Admissible u`, then `invLap f` equals `u`. -/
theorem invLap_eq_of {u : (Fin (n + 1) → ℝ) → ℝ} (hu : Admissible u) (h : lap u = f) :
    invLap f = u := by
  subst h
  exact Admissible.eq_of_lap_eq (admissible_invLap _) hu (lap_invLap hu.lap)

/-- If `Admissible u`, then `invLap (lap u)` equals `u`. -/
theorem invLap_lap {u : (Fin (n + 1) → ℝ) → ℝ} (hu : Admissible u) : invLap (lap u) = u :=
  invLap_eq_of hu rfl

/-- If `Admissible f` and `Admissible g`, then `invLap` preserves addition. -/
theorem invLap_add (hf : Admissible f) (hg : Admissible g) : invLap (f + g) = invLap f + invLap g :=
  invLap_eq_of ((admissible_invLap f).add (admissible_invLap g)) (by
    rw [lap_add (admissible_invLap f).1 (admissible_invLap g).1, lap_invLap hf, lap_invLap hg])

/-- If `Admissible f`, then `invLap` preserves scalar multiplication. -/
theorem invLap_const_smul (c : ℝ) (hf : Admissible f) : invLap (c • f) = c • invLap f :=
  invLap_eq_of ((admissible_invLap f).const_smul c) (by
    rw [lap_const_smul (admissible_invLap f).1, lap_invLap hf])

/-- `∂ᵢ` commutes with the inverse Laplacian. -/
theorem pd_invLap (hf : Admissible f) (i : Fin (n + 1)) : pd i (invLap f) = invLap (pd i f) :=
  (invLap_eq_of ((admissible_invLap f).pd i) (by
    rw [← pd_lap (admissible_invLap f).1, lap_invLap hf])).symm

/-- Smooth dependence on a time parameter. -/
theorem isSmoothPeriodic_invLap {F : ℝ → (Fin (n + 1) → ℝ) → ℝ} (hF : ConvexIntegration.IsSmoothPeriodic F)
    (h0 : ∀ t, ∫ x, F t x ∂(vol (Fin (n + 1))) = 0) :
    ConvexIntegration.IsSmoothPeriodic fun t => invLap (F t) := by
  obtain ⟨U, hUs, hU⟩ := InvLapAux.exists_solution_family hF h0
  have : (fun t => invLap (F t)) = U := funext fun t =>
    invLap_eq_of ⟨(hU t).1, (hU t).2.1, (hU t).2.2.1⟩ (hU t).2.2.2
  rw [this]
  exact hUs

end Schauder
