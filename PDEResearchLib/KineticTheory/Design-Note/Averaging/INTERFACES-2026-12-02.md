# Averaging lemma (Bouchut Prop. 1.1): interface decisions (2026-12-02)

User decision: accept the recommendations (a)–(d). They change public statements in
`KineticTheory/AveragingLemma/`; every change is logged in `Averaging/statements/BOUCHUT-PROP-1.1.tsv`.
Mathematical content and strength stay the same (hypotheses never stronger, conclusions never
weaker). Runs after the statement-preserving cleanup (Toolkit extraction, heartbeat removal).

## (a) One nesting order for phase-space L²: space-time outside, velocity inside
- Whole space keeps `L²_{t,x}(L²_v) = Lp (Lp ℂ 2 (Vel d)) 2 (TimeSpace d)`.
- The periodic stationary version changes from `L²_v(L²_x)` to `L²_x(L²_v) = Lp (Lp ℂ 2 (Vel d)) 2
  (UnitAddTorus (Fin d))`. Its spatial Fourier mode becomes the `L²_v`-valued Fourier coefficient
  of `f`; Parseval becomes the vector-valued Parseval for `L²(𝕋^d; L²_v)` (a Toolkit result if it
  is new). `periodicSpatialEnergy_le_of_weakStationaryTransport` keeps its form with the new type.
- Bouchut's paper uses `L²(ℝ_t × ℝ^N_x × ℝ^N_v)`; both orders are isometric to it, so this is a
  choice of representation only.

## (b) Shared time-space type
- `TimeSpace d := EuclideanSpace ℝ (Option (Fin d))` (time = `none`) moves from
  `AveragingLemma/TensorTransport` to a new shared file `KineticTheory/Foundations/TimeSpace.lean` (not into
  `PhaseSpace.lean`: almost all of KineticTheory imports `PhaseSpace`, so editing it would rebuild
  everything), with `spatialWaveVector` kept in `AveragingLemma` (Fourier-side, Bouchut-specific).
- Add to `TimeSpace.lean` the identification with the library's `ℝ × Vel d`: a linear isometry
  equivalence `timeSpaceEquiv : ℝ × Vel d ≃ TimeSpace d` (with the L² product norm on `ℝ × Vel d`
  as needed), measure preserving for the volumes. This is the only bridge between the two
  representations of time-space.

## (c) Bridge from the Hahn–Banach weak solutions
Target statement (in `AveragingLemma/`, e.g. `WeakSolutionBridge.lean`):
- Input: `IsWeakSolution volume transportAdjoint' S f₀ f T` for pure free transport (the existing
  transport adjoint `transportAdjoint`, no collision term), with `f` and `S` in
  `L²((0, T) × ℝ^d_x × ℝ^d_v)`, and a smooth time cutoff `θ ∈ C_c^∞((0, T))`.
- Output: the complexified, zero-extended `θ f` and `θ S + θ' f`, packaged in
  `L²_{t,x}(L²_v)` via `lpUncurry` and `timeSpaceEquiv`, satisfy `IsWeakWholeSpaceTransport`.
- Corollary: Bouchut's estimate for `θ f` in terms of `‖D_v^s (θ f)‖` and `‖θ S + θ' f‖`.
- The cutoff is supported in `(0, T)`, so the initial datum does not enter.

## (d) `AveragingLemma/Basic`
- Delete `IsWeakStationaryTransport` (unused; superseded by the mode-wise and whole-space
  notions).
- Keep `velAverage` (classical averaging lemmas will use it); update the module docstring.

## Order
(d) → (b) → (a) → (c). Builds: the agent builds its own modules; the coordinator runs the full
build.
