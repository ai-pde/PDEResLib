# Survey: Bobylev formula + cancellation lemma (2026-11-28, agent report, condensed)

Scratch Lean: scratchpad/boltzmann-design/Draft.lean (250 lines, elaborates, sorry only).

## Inventory
Mathlib: 𝓕 on finite-dim inner product spaces (Fourier/FourierTransform.lean:429,435; fourier_comp_linearIsometry :455);
Measure.toSphere (HaarToSphere:51,65,142,296); LinearIsometryEquiv.measurePreserving; reflection_sub;
integral_image_eq_integral_abs_det_fderiv_smul (Jacobian:1213); det_one_add_replicateCol_mul_replicateRow;
polarCoord; measurePreserving_piFinSuccAbove; OrthonormalBasis.measurePreserving_repr.
Toolkit: MeasureTheory/Integrals/PolarCoordinates.lean:91 integral_eq_integral_toSphere_prod (+Fubini :114/:122);
RadialIntegrals:75+; Sobolev/Domains/Boundary/Sphere.lean:164 map_toSphere_volume;
HarmonicAnalysis/Fourier/RadialSymmetryFourierInverse.lean:57 sphereEquiv, :72 measurePreserving, :97, :104
(misplaced → MeasureTheory); Calculus/Integration/UnitBallVolumeSphereArea.lean:34 UnitSphereArea.unitSphereArea.
Duplicates: sphere area ×3 (above; KineticTheory/Equations/Vlasov/Basic.lean:52 sphereArea;
CalderonZygmund/HomogeneousKernelAnnulusBounds.lean:217 unitSphereArea); integral_eq_toSphere_mul ×2
(PrincipalValueHomogeneous:47, RadialSymmetryFourierInverse:165) likely subsumed by PolarCoordinates:91.
Missing: zonal formula, azimuthal symmetry, exchange identity, v⋆→v⋆' change of variables.

## Lemmas
T1 exchange ∫F(⟪k,σ⟫,⟪ℓ,σ⟫) = ∫F(⟪ℓ,σ⟫,⟪k,σ⟫) (ADVW App. p.352) ~50 lines; Bobylev.
T2 azimuthal ∫F(⟪e,σ⟫)σ = (∫F(⟪e,σ⟫)⟪e,σ⟫) e; weak form.
T3 zonal ∫_{S^{n−1}}F(⟪e,σ⟫) = |S^{n−2}|∫_0^π F(cos θ) sin^{n−2}θ dθ, n ≥ 2; cancellation, kernels.
K0a geometry: v'−v = (|u|σ−u)/2; |v'−v|² = (|u|²−|u|⟪u,σ⟫)/2; ξ⁺ = postVel ξ 0 σ, ξ⁻ = postVelStar ξ 0 σ; phase identity.
K0b v⋆ ↦ v⋆' at fixed v,σ: u ↦ (u+|u|σ)/2 on {⟪u,σ⟫>0}, image {k'·σ > 1/√2}, Jacobian (k'·σ)²/2^{d−1},
|u| = |w|/(k'·σ), cos θ = 2(k'·σ)²−1 (= ADVW p.337–338).
Not needed now: (v,v⋆,σ) ↦ (v',v⋆',k) involution (ADVW Thm 1 only).

## D2 (definition of Q, non-cutoff)
Sources: ADVW Lemma 1 proof p.336 ("RHS of (27) taken as definition", computations as if B integrable, then limit);
AMUXY 2010 ARMA after (2.1.3) ("justified as a limit process of cutoff cross-sections");
AMUXY 2008 JFA p.2031 (b_δ = χ(θ>δ) b; weak form for ϕ ∈ W^{2,∞}).
A (recommended): cancellation form ⟨Q(f,g),φ⟩ = ∫∫ f⋆ g [∫_σ B(φ'−φ−Dφ(v)(v'−v)1_{|v'−v|≤1}) + Dφ(v)·M(v−v⋆)],
M(z) = −½(∫B 1_{|v'−v|≤1}(1−⟪ẑ,σ⟫)dσ) z (componentwise: ∫B(v'−v)dσ not Bochner-integrable for s ≥ ½);
theorem: = lim of AMUXY truncations (tendsto_weakCollisionNaive_angularCutoff). E-valued test functions.
B limUnder (junk 0, rejected). C naive = current defect; keep as Cutoff.weakCollision, theorem = A under Grad cutoff.

## Draft statements (Draft.lean)
Toolkit/MeasureTheory/Integrals/SphereIntegrals.lean: integral_toSphere_inner_inner_swap, integral_toSphere_smul_coe_eq,
lintegral_toSphere_comp_inner, integral_toSphere_comp_inner.
Geometry: postVel_sub_self, norm_postVel_sub_self_sq, inner_postVel_zero_add_inner_postVelStar_zero,
lintegral_postVelStar_eq (K0b).
Kernels: CollisionKernel.angularCutoff K ε; HasFiniteMomentumTransfer (ADVW (10)); IsForwardSupported;
NonCutoff.IsNonCutoff' (s∈(0,1), measurable b, forward-supported, two-sided bounds on some (0,θ₀], integrable on [θ₀,π/2]).
Weak form: momentumTransfer, angularRemainder, weakCollision' (A), weakCollisionNaive,
tendsto_weakCollisionNaive_angularCutoff (φ C² with φ,Dφ,D²φ bounded; Integrable(f⋆ g Φ(|u|)(|u|+|u|²))).
Bobylev: weakCollisionNaive_fourierChar_eq (Φ≡1, Grad cutoff, f,g ∈ L¹; any d);
tendsto_integral_sphere_angularCutoff_fourier (Φ≡1, finite momentum transfer, f,g ∈ L¹₂). 2π normalisation harmless.
Cancellation: cancellationKernel d B ε r (S_ε; S = ADVW (28)), gainKernel, lossKernel;
integral_angularCutoff_postVelStar_sub_eq (exact for ε>0; d≥2, B measurable, forward-supported, integrability);
tendsto_integral_angularCutoff_postVelStar_sub (limit ∫ f(v⋆) S(|v−v⋆|));
cancellationKernel_rpow_mul (S = c r^γ, c = |S^{d−2}|∫_0^{π/2} sin^{d−2}θ (cos^{−(γ+d)}(θ/2)−1) b dθ);
cancellationConst_nonneg (γ > −d); optional |S| ≤ C(Λ+|z|Λ').

## Source checks
1 ADVW (8) glyph lost (asymptotic ~ vs two-sided): check p.328 visually; IsNonCutoff' no stronger than either.
2 ADVW Lemma 1: a.e. v, no hypothesis on f (RHS as definition); ours: each v, explicit integrability → rigorous;
  add a.e. corollary for f ∈ L¹₂ (ADVW Cor 2).
3 Forward support: assumed by ADVW/AMUXY; cancellation lemma assumes it; Bobylev drafts don't (weaker).
4 ADVW Remark 6 product form garbled — check.
5 Bobylev cutoff: ADVW (41) Q⁺, Maxwellian, used with g ∈ L¹, F ∈ L² (Prop 1) — our L¹×L¹ does NOT cover; extension needed.
6 Bobylev non-cutoff: our L¹₂ is STRONGER than AMUXY usage (2008 Lemma 6.1: f ∈ weighted H^ρ; s<½, L¹₁).
7 Weak-form moments Φ(|u|)(|u|+|u|²) STRONGER than AMUXY 2010 Thm 2.1 (L¹_{(γ+2s)+}); localized-drift refinement possible.
8 Φ ≥ 0 arbitrary: weaker than ADVW (Φ continuous > 0). ✓
9 Jacobian/S: re-derived and matched. ✓
Bobylev-1975 original not yet checked (agent finished before the note).

## Estimates
T1–T3 + move sphereEquiv 400–620; K0 360–550; kernels 150–250; weak form 580–920; Bobylev 340–550 (+120–200);
cancellation 570–880 (+150–250). Core 2.4–3.8k (opt. 2.7–4.2k); calibrated 3.6–7.2k.
Batches: 1 T1–T3 + dedup; 2 K0 + kernels; 3 weak form + PV; 4 Bobylev; 5 cancellation (parallel to 3–4).

## Decisions for the user
D2 cancellation form + PV theorem (rec.); localized vs full drift; naming (weakCollision := cancellation form,
naive → Cutoff); E-valued test functions; optional L¹×L² Bobylev and exact s<½ version; |S| bound;
canonical sphere area (rec. UnitSphereArea.unitSphereArea); general d (rec.).

## Addendum (after Bobylev 1975 + Gressman–Strain)
- Bobylev 1975 (Doklady 225(5) 1041–1044, Russian): Maxwell molecules, d=3, quadratic I[f,f], σ-rep, formal,
  φ(k)=∫e^{−ik·v}f (eq. 2, same as ADVW). Eq. (4) keeps gain+loss under one sphere integral and uses
  F(u,k)=F(k,u) = exchange identity T1 → supports option A / truncation limit. Eq. (5) quadratic formula;
  our bilinear, any-d, non-forward-supported version is more general. Eq. (13) §3: minimal restrictions
  ∫f₀|Φ| and ∫f₀|Φ|v² = L¹₂ → our L¹₂ hypothesis for non-cutoff Bobylev MATCHES Bobylev (still stronger than
  AMUXY 2008 Lemma 6.1's weighted H^ρ use). Formulas from garbled extraction — check PDF visually.
- Gressman–Strain (1.3): c θ^{−1−2s} ≤ sin^{n−2}θ b(cos θ) ≤ c^{−1}θ^{−1−2s} on ALL (0,π/2], s∈(0,1), general n,
  forward-supported; (1.4)/(1.5) Φ=C|z|^γ, hard γ ≥ −2s, soft −n<γ<−2s. ⇒ existing IsNonCutoff = GS (1.3)
  exactly (faithful), stronger than ADVW (8)/AMUXY (1.3) (near-zero only). Revised: keep BOTH classes
  (near-zero class for ADVW/AMUXY; global class for GS) + implication theorem; Bobylev/cancellation need
  neither (only finite momentum transfer, + forward support for cancellation). Docstring fix still applies.
- GS (3.2)–(3.3) Carleman dual formulation B̃=2^{n−1}B (later); Mouhot 2006 uses cancellation lemma;
  Baranger–Mouhot Lemma 2.2 related technique.
- New decisions: D-classes (two classes + names, e.g. IsNonCutoffNearZero / IsNonCutoff);
  D-scope (quadratic Bobylev (5) as ~20-line corollary for provenance).
