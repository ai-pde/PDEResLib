import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SteinExtension
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.DifferenceQuotients.Library.DifferenceQuotients

/-!
# Localization of the Stein extension on bounded Lipschitz domains

* `exists_rightInverse_of_approx_preimage` — a bounded linear map from a Hilbert space onto a
  Banach space that admits approximate preimages with norm control has a bounded linear right
  inverse (Banach's iteration plus the orthogonal complement of the kernel).
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ENNReal NNReal Manifold Convolution

namespace Library

/-! ## L85: Internal apparatus of the Sobolev extension theorem (L86): classical `Cᵏ` energies, Lipschitz chart localization, shifted mollification, approximate lifts -/

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

end Abstract

section ClassicalEnergy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

end ClassicalEnergy

namespace Sobolev

variable {d : ℕ+}

end Sobolev

section SteinRN

open GeneralizedDivergenceStandalone SteinExtension

variable {m : ℕ}

end SteinRN

section ChartTools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end ChartTools

section ChartGeometry

open GeneralizedDivergenceStandalone Sobolev.ChartFlattening

variable {m : ℕ} {Ω : Set (EN m)}

end ChartGeometry

section ClassicalExtension

open GeneralizedDivergenceStandalone Sobolev.ChartFlattening SteinExtension Bornology

variable {m : ℕ} {Ω : Set (EN m)}

end ClassicalExtension

section ConeCoverClosure

open GeneralizedDivergenceStandalone Bornology

variable {m : ℕ}

namespace Sobolev

end Sobolev

end ConeCoverClosure

section ShiftedMollification

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end ShiftedMollification

section GlobalApproximation

open GeneralizedDivergenceStandalone Bornology

variable {m : ℕ}

namespace Sobolev

end Sobolev

end GlobalApproximation

section ExtensionOperator

open GeneralizedDivergenceStandalone Bornology

namespace Sobolev

variable {m : ℕ}

end Sobolev

end ExtensionOperator

end Library
