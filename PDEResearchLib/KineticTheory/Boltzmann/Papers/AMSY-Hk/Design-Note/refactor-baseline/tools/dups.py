"""Roadmap §9.3 duplicates (known items that exist in the current code)."""
import os, re
B = os.path.expanduser('~/pde_ai/PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk')

def rd(p): return open(f'{B}/{p}', encoding='utf8').read()
def wr(p, s): open(f'{B}/{p}', 'w', encoding='utf8').write(s)
def sub1(s, old, new):
    assert s.count(old) == 1, (old[:60], s.count(old)); return s.replace(old, new)

# 1. CutoffDissipation: delete the local copy of measurable_angularTruncation_ang
p = 'Spectral/GaussianSpectrum/CutoffDissipation.lean'; s = rd(p)
s = sub1(s, """theorem measurable_angularTruncation_ang {K : CollisionKernel 3} (hb : Measurable K.ang)
    (ε : ℝ) : Measurable (K.angularTruncation ε).ang := by
  change Measurable fun t => Boltzmann.angularTruncation (fun _ t => K.ang t) ε 0 t
  unfold Boltzmann.angularTruncation
  exact Measurable.ite (measurableSet_lt measurable_const Real.continuous_arccos.measurable) hb
    measurable_const

""", "")
s = sub1(s, "have hA₁ : Measurable A₁ := measurable_angularTruncation_ang hb ε",
         "have hA₁ : Measurable A₁ := K.measurable_angularTruncation_ang hb ε")
s = sub1(s, "have hA₁ := measurable_angularTruncation_ang hb ε",
         "have hA₁ := K.measurable_angularTruncation_ang hb ε")
s = sub1(s, "measurable_angularTruncation_ang (K := K') hb ε", "K'.measurable_angularTruncation_ang hb ε")
wr(p, s)

# 2. InviscidCompactness: delete the copy of the Toolkit weak compactness lemma
p = 'Existence/InviscidCompactness.lean'; s = rd(p)
a = s.index('theorem exists_weak_subseq_of_bounded_span')
b = s.index('/-- Uniform energy and dissipation bounds')
s = s[:a] + s[b:]
s = sub1(s, ":= exists_weak_subseq_of_bounded_span hD", ":= exists_weakTendsto_subseq_of_norm_le hD")
wr(p, s)
p = 'Existence/InviscidExistence.lean'; s = rd(p)
s = sub1(s, "exists_weak_subseq_of_bounded_span (H := H) hnorm", "exists_weakTendsto_subseq_of_norm_le (E := H) hnorm")
wr(p, s)

# 3. symbol_neg: one public lemma next to the definition of SpatialDerivative.symbol
p = 'Spaces/YSpace.lean'; s = rd(p)
anchor = """  | some (.inr ij) => coordinate ij.val.1 * coordinate ij.val.2
"""
s = sub1(s, anchor, anchor + """
theorem SpatialDerivative.symbol_neg (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    a.symbol (-n) = (starRingEnd ℂ) (a.symbol n) := by
  rcases a with _ | (i | ij) <;>
    simp only [SpatialDerivative.symbol, map_one, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_intCast, Pi.neg_apply, Int.cast_neg] <;> ring
""")
# 4. phaseFourierCoeff_mode: make the YSpace lemma public, delete the RealStructure copy
s = sub1(s, "private theorem phaseFourierCoeff_mode (s w : ℝ)", "theorem phaseFourierCoeff_mode (s w : ℝ)")
wr(p, s)

p = 'Spaces/RealStructure.lean'; s = rd(p)
a = s.index('private theorem symbol_neg'); b = s.index('/-- The derivative relation between two phase')
s = s[:a] + s[b:]
s = sub1(s, "temperedConjugation_smul, symbol_neg, RCLike.conj_conj]",
         "temperedConjugation_smul, SpatialDerivative.symbol_neg, RCLike.conj_conj]")
a = s.index('private theorem phaseFourierCoeff_mFourierModeLp')
# end of that proof: next blank line followed by a non-indented line
m = re.compile(r"\n\n(?=\S)").search(s, a)
s = s[:a] + s[m.end():]
s = s.replace('phaseFourierCoeff_mFourierModeLp', 'phaseFourierCoeff_mode')
wr(p, s)

p = 'Existence/RealAdjointModes.lean'; s = rd(p)
a = s.index('theorem spatialDerivative_symbol_neg')
m = re.compile(r"\n\n(?=\S)").search(s, a)
s = s[:a] + s[m.end():]
s = s.replace('spatialDerivative_symbol_neg', 'SpatialDerivative.symbol_neg')
wr(p, s)
for p in ['LinearInstance/SpatialWeakForm.lean', 'Existence/AdjointConjugation.lean']:
    s = rd(p); wr(p, s.replace('spatialDerivative_symbol_neg', 'SpatialDerivative.symbol_neg'))
print('ok')
