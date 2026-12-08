# Survey: AMUXY trilinear upper bounds (2026-11-28, agent report, condensed)

All papers d=3, B = Φ(|v−v⋆|) b(cos θ), θ ≤ π/2, b ≈ Kθ^{−2−2s}; (Q(f,g),h) with f at v⋆.
Draft Lean: scratchpad/amuxy-trilinear/AmuxyTrilinearDraft.lean (172 lines, elaborates, sorry only).

## Catalogue
A 2010 ARMA Thm 2.1 p.47 (form (2.1.9)); ⟨z⟩^γ, γ∈ℝ, 0<s<1, all m, α:
  ‖Q(f,g)‖_{H^m_α} ≤ C‖f‖_{L¹_{α⁺+(γ+2s)⁺}}‖g‖_{H^{m+2s}_{(α+γ+2s)⁺}}; 2011 ARMA (2.1) trilinear layout
  |(Q,h)| ≲ ‖f‖_{L¹_{ℓ⁺+(γ+2s)⁺}}‖g‖_{H^{m+s}_{(ℓ+γ+2s)⁺}}‖h‖_{H^{s−m}_{−ℓ}}.
B 2010 ARMA Cor 2.5 p.58: better f-weight, l∈ℕ, restricted m.
C 2011 ARMA Prop 2.9 p.613: |z|^γ, γ>max(−3,−2s−3/2), m∈[s−1,s]:
  |(Q,h)| ≲ (‖f‖_{L¹_{ℓ⁺+(γ+2s)⁺}}+‖f‖_{L²})‖g‖_{H^{max(s+m,(2s−1+ε)⁺)}_{(ℓ+γ+2s)⁺}}‖h‖_{H^{s−m}_{−ℓ}} (Remark 2.2 variants).
D Kyoto Prop 3.8 p.451 (hard, f ∈ L¹ only) — recalled, NOT proved anywhere.
E KRM Prop 2.4 p.924 (soft, x-dependent weight).
F 2011 CMP Prop 2.9 p.530 (Φ≡1, s<½, triple norm).
G1 2012 JFA Thm 1.2 p.921: |z|^γ, γ>max(−3,−3/2−2s), 0<s<1:
  |(Γ(f,g),h)| ≲ {‖f‖_{L²_{s+γ/2}}|||g||| + ‖g‖_{L²_{s+γ/2}}|||f||| + min(‖f‖_{L²}‖g‖_{L²_{s+γ/2}}, ‖f‖_{L²_{s+γ/2}}‖g‖_{L²})}|||h|||.
G2 2012 JFA Prop 3.4(ii) p.953: γ>−3/2, γ≥−3s: G1 without min term. G3 Prop 3.3/3.1 (γ>−3, extra terms). G4 Cor 3.5.
H Hard-potential paper Prop 2.3 (=G1), Prop 2.4.
Norms: H^m_ℓ = {⟨v⟩^ℓ f ∈ H^m}; |||g|||² = ∫∫∫B μ⋆(g'−g)² + ∫∫∫B g⋆²(√μ'−√μ)².

## Most general
Implications: G1(γ=0) ⇒ F (all s); G1 ⇒ H 2.3; G1 ⇒ G3 on overlap; G2 vs G1 incomparable; A ⇒ 2008 Lemma 6.1, CMP Thm 2.1;
A vs B incomparable; C = singular-Φ counterpart of A; D unproved; E specialised.
No single maximal statement: Q-family vs Γ-family incomparable (Γ = Q(√μf,√μg) tested by μ^{−1/2}h).
Generalisation actually proved: A for the symbol class "smooth kinetic factor of order γ" (|∂^αΦ| ≲ ⟨z⟩^{γ−|α|}).
Targets: T1 = A (symbol class); T2 = C (with proven g-weight); T3 = G1 + G2 (F, H 2.3 corollaries). Optional B, E, G3, H 2.4, commutators.

## Findings in the papers
1 2011 ARMA Prop 2.9 states g-weight (ℓ+γ+2s)⁺; proof gives max(ℓ,(ℓ+γ+2s)⁺) (differ iff γ+2s<0, ℓ>0).
2 2010 ARMA Thm 2.1 case α<0: "details omitted" — used downstream (CMP Lemma 2.4, JFA Lemma 2.13, HP Prop 2.4).
3 Kyoto Prop 3.8 not proved (cited Prop needs f ∈ L²).
4 Typo 2011 ARMA Lemma 2.3: ‖f‖_{H^{s+m}} → ‖g‖_{H^{s+m}}.
5 Bobylev-type derivations formal; justified as cutoff limits (foundation needs cutoff-approximation lemma).

## Dependencies
Foundation: kernel class; weak form (+ two-particle form for Γ); pre/post and v↔v⋆ changes; v↦v' change
(Jacobian ¼cos²(θ/2)); cancellation lemma; Bobylev + ADVW appendix formula; ADVW Prop 2 coercivity; zonal
integration; angular moments; cutoff approximation.
T1 available: BesselPotentialSpace/MemSobolev, fourierRepₗᵢ/hsMeasure, Bessel/Products/Multiplication, Peetre,
Young, Bessel/Bracket, Besov/Dyadic, PolarCoordinates. Missing M1 H^m_ℓ (350), M2 weight/⟨D⟩^m commutators (1,100),
M3 frozen-centre form + Fourier (300), M4 Ω_k angular bounds (300), M5 Fourier changes (250), M6 symmetry cancellation
(150), M7 symbol class (400), M8 assembly incl. α<0 (900).
T2: N1 split (150), N2 |D^kΦ̂_c| (600; γ<0 via RieszPotentialFourierTransform), N4 Prop 2.1 general m (1,150),
N5 Prop 2.5 (700; HLS exists), assembly 150.
T3: P1 triple norm (300), P2 JFA §2 incl. Carleman (3,200), P3 (750; fractional Hardy missing), P4 (500), P5 (450),
P6 (700), P7 (200).
Total 12.6k bottom-up → 18.9–23.9k calibrated. Optional ~2k.
Batches (after foundation): M1–M2; M3–M7; M8 (T1); N (T2); P1–P2; P3–P4 (G2); P5–P7 (G1).
Placement: KineticTheory/Equations/Boltzmann/NonCutoff/Trilinear/; M1/M2 in Toolkit/FunctionSpaces/Sobolev/Bessel/.

## Draft definitions
IsAngularUpperBound K s; IsSmoothKineticOfOrder K γ; IsPowerKinetic K γ; velWeight, weightedL1Norm,
weightedL2Norm; MemWeightedSobolev m ℓ u := MemSobolev m 2 (⟨·⟩^ℓ u); weightedSobolevNorm; tripleNormSq, tripleNorm.
Theorems: abs_collisionForm_le_of_isSmoothKineticOfOrder (T1), abs_collisionForm_le_of_isPowerKinetic (T2),
abs_gammaForm_le_tripleNorm (G1), abs_gammaForm_le_tripleNorm_of_le (G2), tripleNormSq_equiv_weightedSobolev (JFA Prop 2.2).

## Decisions
1 d=3 (papers) vs general d (new thresholds unproved) — rec. d=3 for theorems, general defs.
2 Symbol-class generalisation of A (rec.).
3 Function classes (measurable f, Schwartz g,h; Schwartz for T3) + density extension?
4 C with proven weight (rec.); D excluded or approved gap?
5 Kernel hypothesis: upper bound on (0,π/2] + lower near 0 = weakest faithful; current IsNonCutoff two-sided global.
6 H^m_ℓ vs existing MemWeightedWkp: bridge (~300) or H^m_ℓ only kinetic space?
7 Owner of Carleman representation + two-particle weak form (foundation rec.).
8 Optional estimates scope.
