import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevExtensionApparatus
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings

/-!
# `Hᵏ(Ω)` on bounded Lipschitz domains: extension, density of smooth functions, embedding

* `Sobolev.exists_extension_Hk_of_hasLipschitzBoundary` — the **Sobolev extension theorem**: a
  bounded linear `E : Hˢ(Ω) → Hˢ(ℝᵈ)` with `Eu = u` a.e. on `Ω`;
* `Sobolev.dense_Cc_infty_restrict_of_hasLipschitzBoundary` — restrictions of `C_c^∞(ℝᵈ)` functions
  are dense in `Hᵏ(Ω)`;
* `Sobolev.exists_eLpNorm_le_enorm_Hk_of_hasLipschitzBoundary` — the **Sobolev embedding**
  `Hᵏ(Ω) ↪ L^q(Ω)` for `2 ≤ q ≤ ∞`, `1/2 − k/d < 1/q`.

Domains follow the Library's Lipschitz convention: `Ω ⊆ EN m` with
`GeneralizedDivergenceStandalone.HasLipschitzBoundary Ω`, Sobolev functions on `toPi m '' Ω`.
The extension theorem rests on the Stein extension across Lipschitz graphs
(`Library/FunctionSpaces/SteinExtension.lean`, L84) and its localization
(`Library/FunctionSpaces/SobolevExtensionApparatus.lean`, L85).
-/

namespace Library

/-! ## L86: `Hᵏ` of bounded Lipschitz domains: the Sobolev extension theorem, density of smooth functions, the embedding `Hᵏ ↪ L^q` -/

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

open GeneralizedDivergenceStandalone Bornology

end Sobolev
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace Sobolev

open GeneralizedDivergenceStandalone Bornology

end Sobolev
end

end Library

namespace Library

/-! ### Morrey: the Hölder bound `W^{1,p}(Ω) ↪ C^{0,α}(Ω)` on bounded Lipschitz domains -/

section
open MeasureTheory Set Bornology
open scoped ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev

variable {m : ℕ}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Bornology GeneralizedDivergenceStandalone

namespace Sobolev

end Sobolev

end

end Library
