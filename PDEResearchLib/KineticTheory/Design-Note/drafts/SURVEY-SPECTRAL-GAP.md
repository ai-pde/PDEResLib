# Survey: spectral gap / coercivity, linearized Boltzmann + Landau (2026-11-28, condensed)

Draft: scratchpad/spectral-gap/SpectralGapDraft.lean (255 lines, elaborates, sorry only).

## Catalogue
- Mouhot 2006 Thm 1.1 (p.8): N≥2, C r^γ ≤ Φ ≤ C' r^γ, γ∈(−N,1], C_b>0, cutoff or not; L²(M), M=e^{−|v|²};
  D_B(h) ≥ C‖(h−Πh)⟨v⟩^{γ/2}‖²; constructive.
- Mouhot 2006 Thm 1.2: + two-sided b ≍ θ^{−(N−1)−α} on (0,π]: D_B ≥ C‖h−Πh‖²_{H^{α/2}_loc}.
- Mouhot 2006 Thm 1.3 (p.10): Landau, γ∈[−N,1]: D_L ≥ C(‖h−Πh‖²_{H¹(⟨v⟩^γM)} + ‖(h−Πh)⟨v⟩^{1+γ/2}‖²).
- Baranger–Mouhot Thm 1.1/1.2 (file "2017" = 2005 Rev. Mat. Iberoam.): hard; D_B ≥ C·D_{B≡1}; gap via λ₀ (−4π/3, N=3);
  Landau |λ| ≥ 2π.
- Mouhot–Strain 2007 Thm 1.1: N≥2, |z|^γ b, γ>−N, b ≳ sin(θ/2)^{−(N−1)−α} near 0, α=2s∈[0,2); L²(dv);
  (i) ε>0 weight ⟨v⟩^{(γ+α−ε)/2} constructive; (ii) ε=0 non-constructive (Weyl).
- Mouhot–Strain Thm 1.2: Landau γ∈[−N,∞): D_L ≥ C|(I−P)g|²_σ (needs Guo 2002 "Lemma 5" upper bounds, Mouhot 2006 (5.2)).
- Gressman–Strain (2.13), Thm 8.1: n≥2, Φ=C|z|^γ, γ>−n, GS (1.3): (1/C)|(I−P)g|²_{N^{s,γ}} ≤ ⟨Lg,g⟩ ≤ C|(I−P)g|²_{N^{s,γ}}.
- AMUXY JFA 2012 Thm 1.1 = Prop 2.1: d=3, γ>−3: C₁|||(I−P)g|||² ≤ (Lg,g) ≤ C₂|||g|||²; Prop 2.2 norm equivalence.
- AMUXY CMP 2011 Thm 2.2 (γ=0). Others: related coercivity (ARMA 2011 Prop 2.10, ARMA 2010 Thm 2.6, JFA 2008 Thm 1.1,
  ADVW Thm 1); Bobylev 1975 (16) eigenvalues (no proof).
True gap: cutoff γ≥0; non-cutoff γ+2s≥0; Landau γ≥−2. Else degenerate: ⟨v⟩^γ / ⟨v⟩^{γ+2s} / ⟨v⟩^{γ+2}.

## Assembly (targets)
B0 base gap for B≡1 (not proved in any paper of the set; Wang Chang–Uhlenbeck/Bobylev).
B1 Mouhot Thm 1.1 (γ≤1; source gap above γ=1 although GS/MS/AMUXY cite it for their ranges).
B2 MS Thm 1.1 ε=0 (weakest hypotheses). B3 AMUXY JFA Thm 1.1 + Prop 2.2 (d=3, |||·|||). B4 GS (2.13) sharp N^{s,γ}.
Landau L1 = MS (5.3)/Mouhot Thm 1.3; L2 = MS Thm 1.2 (σ-norm; gap iff γ ≥ −2).

## Landau in the library (KEY)
landau_implosion (KineticTheory/Equations/Landau/Implosion/Statement.lean:60) assumes hguo : ∃ δ, Landau.GuoCoercive 3 γ δ for
γ∈(√3,2] (also Bridge/Package.lean:459). GuoCoercive (Equations/Landau/Coercivity.lean:233): δ·sigmaNormSq((I−P)g) ≤ −∫(linOp g)g
for g ∈ C²_c — EXACTLY coercivity; MS Thm 1.2 (Guo 2002 Lemma 5) discharges it; LandauCoercive (Instance.lean:335) and
CollisionOperator.coercive (CollisionInterface.lean:159) follow (landauCoercive_of_guo :1021).
Matches: kernel |z|^{γ+2}(I−ẑ⊗ẑ) = MS (1.7); µ=M_{1,0,1}; P = macroProj 0 1; sign via integral_linOp_mul (γ>−1).
Mismatches: (a) σ-norm via A[µ] vs explicit weights: equivalent by exists_sigmaNormSq_equiv (γ≥0, C²_c) — density
extension needed; (b) RANGE γ∈(√3,2] outside Mouhot 2006's γ≤1 used in MS proof (Bakry–Émery constant 2−γ);
IBP argument (MS p.24/Mouhot p.25) appears to work for every γ — to be confirmed; (c) Guo 2002 not in References.
Available: A[M] ⪰ cΣ (Trilinear/Kernel.lean:667, γ≥0), Dirichlet form, symmetry, LP=0.
Missing: converse null space, A[µ] ⪰ cΣ for γ<0, L² gap.

## Definitions/statements (draft)
linDirichlet K g : ℝ≥0∞ (lower integral; no PV, no junk); weightedL2Sq, microPart, tripleNormSq, parabDist, nsgNormSq,
besselSq (placeholder); KinPowerBounds, AngularMixing (C_b), AngularLowerBound, symmAng, CollisionKernel.one
(forward-supported b has C_b=0 → use b(t)+b(−t); linDirichlet_symmAng: D_symm = 2D).
exists_linDirichlet_one_ge (B0), exists_linDirichlet_ge_linDirichlet_one (BM), exists_weightedL2Sq_le_linDirichlet (B1),
exists_weightedL2Sq_add_le_linDirichlet (B2), exists_tripleNormSq_equiv, exists_tripleNormSq_sobolev_equiv (B3),
exists_nsgNormSq_equiv (B4); Landau exists_weighted_H1_le_dirichletForm, exists_sigma_le_dirichletForm,
exists_L2_le_dirichletForm (γ≥−2), exists_guoCoercive (γ≥0); Toolkit exists_coercive_of_compact_defect.

## Dependencies
B0: S-explicit (Sonine×spherical harmonics completeness, Funk–Hecke; 6–10k) vs S-compact (Grad: L₁ = ν₀ − K, K compact,
null space, abstract compact-defect lemma; non-constructive). Available: compact operators/Riesz–Schauder, compact
self-adjoint spectral theorem, Hilbert weak compactness, Rellich, Gagliardo (Fin d mismatch), LP/Besov, macroProj,
Landau calculus. Missing: Gaussian Poincaré, ω-rep/Carleman, Grad kernel, null spaces, Hilbert–Schmidt, spherical harmonics.

## Sizes (bottom-up k lines)
A defs 1.2–1.8; B abstract+Rellich 0.6–1.1; C null space 1.0–1.8; D Grad/ω/Carleman 1.2–2.0; E B0 S-compact 0.6–1.0;
F BM 1.0–1.6; G Mouhot 1.1 1.8–2.8; H MS ε=0 1.0–1.6; I AMUXY Thm 1.1 0.8–1.3; J AMUXY Prop 2.2 2.5–4.0;
K Landau 3.7–6.1. Core 15–25 (23–48 calibrated); GS 8–14 (12–27; shared with trilinear).
Order: SG1 Landau milestone (now; 2.8–4.7k → removes hguo); SG0 A,B; SG2 D,C,E; SG3 F,G; SG4 I,J; SG5 H; SG6 GS; SG7 Landau γ<0.

## Visual checks
MS (1.5) sin(θ/2) vs (sinθ)/2; MS p.4 "3 ≤ s < 0"; GS (1.3),(1.8); Mouhot (1.4), p.24 constants, Thm 1.2 norm;
BM (1.5) λ₀, (1.8); AMUXY JFA (1.2); MS Thm 1.2 range vs Mouhot.

## Decisions
1 S-compact (rec.) vs S-explicit; 2 add PDFs: Guo 2002 CMP, Grad 1963 / CIP Ch.7, Cercignani 1988 Ch.III, Degond–Lemou
1997, Bobylev 1988 — NO null-space proof in current set; 3 γ>1: faithful γ≤1 vs own extension (Landau IBP patch?);
4 lower-integral Dirichlet form vs operator domain; 5 AMUXY first, GS later, d=3 OK?; 6 canonical Hˢ (Bessel vs Gagliardo,
Fin d vs Vel d); 7 SG1 (discharge hguo) first?
