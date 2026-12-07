import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.DirichletBoundaryRegularityApparatus
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.C1DomainGeometry
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.SmoothBoundaryInclusions
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FlatChartRegularity
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.GradientInterpolationLp.Library.GradientInterpolationLp
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TraceApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TraceOperator

/-! ## L463: Apparatus of Neumann boundary regularity on smooth domains: smooth chart pullbacks, the boundary volume form of the trace, natural weak solutions of the flattened Neumann problem, the integer-order `H^{N+2}` bootstrap -/

/-!
The proof cone of `Elliptic.HelmholtzNeumannND.IsWeakSolution.val_mem_WkpU_of_data`: a weak
solution `w ∈ H¹(Ω)` of `−Δw + Kw = F`, `∂_νw = Tr G` on a bounded open `Ω ⊆ ℝ^{m+1}` with smooth
boundary lies in `H^{N+2}(Ω)` when `F ∈ H^N(Ω)` and `G ∈ H^{N+1}(Ω)` (Evans §6.3.2 with the natural
boundary condition); it is the regularity input of the integer-order results of L461.

* `Elliptic.HelmholtzNeumannND.IsWeakSolution` — the weak Neumann identity with an `H¹` trace datum;
* `Sobolev.DomainEN.boundaryVolForm` — the boundary pairing `∫_{∂Ω} Tr u Tr v ⟪V, ν⟫ dS` in volume form
  (divergence theorem with a smooth transversal field), its continuity and its trace form;
* `Sobolev.ChartFlattening.smoothRange`, `smoothBar` — smooth classes and their `H¹` closure on a
  chart, pullbacks of smooth classes;
* `Elliptic.NeumannND.neumannF`, `neumannG`, `interiorRHS` — the flattened data, and the chart and
  interior bootstrap `mem_WkpU_of_interior_of_charts`.

Adapted from `PDE/Regularity/Elliptic/NeumannLaplaceHkSmoothDomain.lean` (the trace hypothesis is the
Library's `IsTraceOperator`; the outward normal is `IsOutwardNormal_ref`).
-/


noncomputable section

namespace Library
namespace Sobolev.DomainEN
open GeneralizedDivergenceStandalone
variable {m : ℕ} {Ω : Set (EN m)}
end Sobolev.DomainEN
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean` -/
namespace Library
open MeasureTheory
open ENNReal
open Filter Topology
/-- `(1 : ℝ≥0∞)` is bounded above by `2`. -/
instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean` -/
namespace Library
open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)
/-- If `u` is continuously differentiable, then `((c1ClassBar hΩ hb hu : H1Bar hΩ hb) : H1 Ω hΩ)`
equals `c1Class hΩ hb hu`. -/
@[simp] theorem c1ClassBar_coe {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) :
    ((c1ClassBar hΩ hb hu : H1Bar hΩ hb) : H1 Ω hΩ) = c1Class hΩ hb hu := rfl
/-- `((C1Range.toH1Bar hΩ hb f : H1Bar hΩ hb) : H1 Ω hΩ)` equals `f`. -/
@[simp] theorem C1Range.toH1Bar_apply (f : C1Range hΩ hb) :
    ((C1Range.toH1Bar hΩ hb f : H1Bar hΩ hb) : H1 Ω hΩ) = f := rfl
end Sobolev.DomainEN
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean` -/
namespace Library
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)
variable (hm : 0 < m) (hC1 : HasC1Boundary Ω)
variable {C : ℝ} (hC : TraceBound Ω C)
end Sobolev.DomainEN
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/TracePairingVolumeEN.lean` -/
namespace Library
open MeasureTheory Set Bornology Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
section Bounded
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
end Bounded
variable {hΩ : IsOpen Ω}
/-- `(⇑(f - g) : RN m → ℝ)` agrees with the map `fun y => f y - g y` almost everywhere with
respect to `μΩ Ω`. -/
theorem H1.coeFn_sub (f g : H1 Ω hΩ) :
    (⇑(f - g) : RN m → ℝ) =ᵐ[μΩ Ω] fun y => f y - g y :=
  AEEqFun.coeFn_sub f.val.val g.val.val
end Sobolev.DomainEN
open Sobolev Sobolev.DomainEN
end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothTransversalField.lean` -/
namespace Library
open MeasureTheory Set Bornology Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
end Sobolev.DomainEN
end Library

/-! ### From `PDE/Equations/Elliptic/HelmholtzNeumannWeakEN.lean` -/
namespace Library
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone Sobolev.DomainEN
namespace Elliptic.HelmholtzNeumannND
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
section WeakSolution
variable {hΩ : IsOpen Ω}
/-- **Weak solution** of `−Δu + Ku = F` in `Ω`, `∂_νu = G` on `∂Ω`, with the trace operator `T`:
`U ∈ H¹(Ω)` and `∫_Ω ∇U·∇v + K ∫_Ω U v = ∫_Ω F v + ∫_{∂Ω} G (Tv) dS` for every `v ∈ H¹(Ω)`. -/
def IsWeakSolution (T : H1 Ω hΩ →L[ℝ] L2Boundary m Ω) (K : ℝ) (F : Lp ℝ 2 (μΩ Ω))
    (G : L2Boundary m Ω) (U : H1 Ω hΩ) : Prop :=
  ∀ v : H1 Ω hΩ,
    dirichletForm U v + K * ⟪WkpU.toLp U, WkpU.toLp v⟫ = ⟪F, WkpU.toLp v⟫ + ⟪G, T v⟫
end WeakSolution
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)
end Elliptic.HelmholtzNeumannND
end Library

/-! ### From `PDE/Equations/Elliptic/NeumannHsDataTrace.lean` -/
namespace Library
open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
end Sobolev.DomainEN
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
namespace Sobolev
variable {d : ℕ+}
namespace VolDiffeo
variable (D : VolDiffeo d)
variable {U V : Set (Fin d → ℝ)}
section Pullback
variable {p : ENNReal} [Fact (1 ≤ p)] {hU : IsOpen U}
end Pullback
end VolDiffeo
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/ChartVolDiffeo.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
open GeneralizedDivergenceStandalone Flattening
namespace Sobolev.ChartFlattening
variable {m : ℕ}
section SmoothBar
variable {d : ℕ+} {V : Set (Fin d → ℝ)}
end SmoothBar
section PullbackBar
variable {d : ℕ+} {U V : Set (Fin d → ℝ)} (D : VolDiffeo d)
end PullbackBar
end Sobolev.ChartFlattening
end Library

/-! ### From `PDE/Equations/Elliptic/RobinFlattenedChart.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
namespace Elliptic.RobinND
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
section Natural
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)
end Natural
section Chart
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)
end Chart
end Elliptic.RobinND
end Library

/-! ### From `PDE/Equations/Elliptic/RobinFlatCoefficients.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff ENNReal
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
namespace Elliptic.RobinND
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
section Chart
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)
end Chart
end Elliptic.RobinND
end Library

/-! ### From `PDE/Equations/Elliptic/RobinFlatEllipticity.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
namespace Elliptic.RobinND
open GeneralizedDivergenceStandalone Sobolev Sobolev.ChartFlattening
variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)
end Elliptic.RobinND
end Library

/-! ### From `PDE/Equations/Elliptic/RobinFlatH2.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff ENNReal
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
namespace Elliptic.RobinND
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
end Elliptic.RobinND
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackFormsL2.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
namespace Sobolev.VolDiffeo
variable {d : ℕ+} {U V : Set (Fin d → ℝ)} {hU : IsOpen U} (D D' : VolDiffeo d)
  (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
  (hD' : D'.toFun = D.invFun) (hUeq : D'.toFun ⁻¹' V = U) (hVb : IsBounded V)
end Sobolev.VolDiffeo
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/H1MembershipCharacterization.lean` -/
namespace Library
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/LocalNaturalWeakSolution.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+} {V : Set (Fin d → ℝ)}
variable {hV : IsOpen V} {W : Set (Fin d → ℝ)} {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
  {b c : Fin d → (Fin d → ℝ) → ℝ} {e F : (Fin d → ℝ) → ℝ} {G : Fin d → (Fin d → ℝ) → ℝ}
  {u : WkpU d 1 2 V hV}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/NormalDerivativeTraceEN.lean` -/
namespace Library
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)
end Sobolev.DomainEN
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/SmoothMultiplierH2.lean` -/
namespace Library
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} (hUb : Bornology.IsBounded U)
/-- Multiplication of `u ∈ W^{k,2}(U)` by a smooth function `φ`, as an element of `W^{k,2}(U)`
(`U` bounded). -/
noncomputable def contMulElem {k : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (u : WkpU d k 2 U hU) : WkpU d k 2 U hU :=
  ⟨contMul (U := U) hφ.continuous u.val, contMul_mem_WkpU_of_mem hUb k hφ u.property⟩
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/TraceOperatorH1Full.lean` -/
namespace Library
open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)
/-- If `H1Bar hΩ hb = ⊤`, then `((toH1Bar hΩ hb htop v : H1Bar hΩ hb) : H1 Ω hΩ)` equals `v`. -/
@[simp] theorem toH1Bar_coe (htop : H1Bar hΩ hb = ⊤) (v : H1 Ω hΩ) :
    ((toH1Bar hΩ hb htop v : H1Bar hΩ hb) : H1 Ω hΩ) = v := rfl
end Sobolev.DomainEN
end Library

/-! ### From `PDE/Regularity/Elliptic/NeumannLaplaceFlatChartH2.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff ENNReal
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic.NeumannND
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)
variable (hm : 0 < m) (hC1 : HasC1Boundary Ω)
variable (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)
end Elliptic.NeumannND
end Library

/-! ### From `PDE/Regularity/Elliptic/NeumannLaplaceFlatChartHk.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff ENNReal
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic.NeumannND
variable {m : ℕ} {Ω : Set (EN m)}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)
variable (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)
variable (hC1 : HasC1Boundary Ω)
end Elliptic.NeumannND
end Library

/-! ### From `PDE/Regularity/Elliptic/NeumannLaplaceH2SmoothDomain.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff ENNReal InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic
variable {m : ℕ} {Ω : Set (EN m)}
section Transport
variable (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
end Transport
end Elliptic
namespace Elliptic.NeumannND
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m)
variable (hC1 : HasC1Boundary Ω)
variable (hsm : HasSmoothBoundary Ω)
end Elliptic.NeumannND
end Library

/-! ### From `PDE/Regularity/Elliptic/NeumannLaplaceHkSmoothDomain.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff ENNReal InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic.NeumannND
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m)
variable (hC1 : HasC1Boundary Ω)
variable (hsm : HasSmoothBoundary Ω)
end Elliptic.NeumannND
end Library


namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal RealInnerProductSpace InnerProductSpace Laplacian

namespace Sobolev.DomainEN

open GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)} {hΩ : IsOpen Ω}

end Sobolev.DomainEN

end Library

end
