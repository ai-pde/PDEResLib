import Mathlib

/-! ## L255: Open ellipsoids in `ℝⁿ`: openness, inscribed and circumscribed balls -/

/-!
# Open ellipsoids in `ℝⁿ`

The axis-aligned open ellipsoid `openEllipsoid a = {x ∈ ℝⁿ | Σᵢ xᵢ²/aᵢ² < 1}` with semi-axes
`a : Fin n → ℝ` on `ℝⁿ = EuclideanSpace ℝ (Fin n)`: it is open, and it is sandwiched between the
balls `B(0, r) ⊆ openEllipsoid a ⊆ B(0, R)` whenever `0 < r ≤ aᵢ ≤ R` — the inclusions used to
compare solutions of elliptic problems on ellipsoids with explicit radial solutions on balls.
-/

namespace Library

section
open Set Metric

variable {n : ℕ}

end

end Library

/-! ## L421: Distance to a centred sphere; the polar angle of a point of the unit circle -/

section

open Set

namespace Library

end Library

end
