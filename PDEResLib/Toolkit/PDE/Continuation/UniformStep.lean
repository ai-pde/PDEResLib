import PDEResLib.Toolkit.PDE.Continuation.SegmentFamily

/-!
# Continuation by uniform steps

The induction behind every continuation argument: if every admissible state starts, from every
time `a ≥ 0`, a segment of length at least `τ > 0` that ends in an admissible state, then every
admissible state starts a single trajectory whose restrictions are segments from time `0`
reaching every horizon (`IsSegmentFamily.exists_forall_of_uniformStep`). Neither uniqueness nor
continuity in time nor restriction to subintervals is used: the segments are glued forward and
the earlier pieces are kept.

The construction is an instance of the extension principle
`exists_forall_exists_le_of_extend`: a property `S b u y` of trajectories from time `0`, local
on `[0, b]`, that can always be extended by at least `τ`, has one trajectory satisfying it on
arbitrarily long intervals.

Finally, almost-everywhere statements, lower integrals and almost-everywhere measurability on
arbitrarily long intervals `(0, b)` pass to the half-line `(0, ∞)`
(`ae_restrict_Ioi_of_forall_exists_le`, `setLIntegral_Ioi_le_of_forall_exists_le`,
`aemeasurable_restrict_Ioi_of_forall_exists_le`).

## Main results

* `PDEResLib.exists_forall_exists_le_of_extend`: the extension principle.
* `PDEResLib.IsSegmentFamily.exists_forall_of_uniformStep`: continuation by uniform steps.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Lemma 9.15 (the uniform time lemma
  for integral curves; Mathlib's `exists_isMIntegralCurve_of_isMIntegralCurveOn`), whose
  gluing uses uniqueness; here forward gluing makes uniqueness unnecessary.
-/

open MeasureTheory Set
open scoped ENNReal

namespace PDEResLib

variable {X Y : Type*}

/-- **Extension principle.** Let `S b u y` be a property of trajectories `u` from time `0` to
time `b ≥ 0` with end state `y`, depending only on `u` on `[0, b]`. If some trajectory has the
property and each one extends, by at least `τ > 0`, to one that agrees with it on `[0, b]`, then
a single trajectory has the property on arbitrarily long intervals. -/
theorem exists_forall_exists_le_of_extend {S : ℝ → (ℝ → Y) → X → Prop} {τ : ℝ} (hτ : 0 < τ)
    (hcongr : ∀ ⦃b : ℝ⦄ ⦃u v : ℝ → Y⦄ ⦃y : X⦄, S b u y → EqOn u v (Icc 0 b) → S b v y)
    (hstart : ∃ b, 0 ≤ b ∧ ∃ u y, S b u y)
    (hext : ∀ ⦃b : ℝ⦄ ⦃u : ℝ → Y⦄ ⦃y : X⦄, 0 ≤ b → S b u y →
      ∃ b', b + τ ≤ b' ∧ ∃ u' y', S b' u' y' ∧ EqOn u' u (Icc 0 b)) :
    ∃ u : ℝ → Y, ∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y, S b u y := by
  classical
  let State := {p : ℝ × (ℝ → Y) × X // 0 ≤ p.1 ∧ S p.1 p.2.1 p.2.2}
  have hfirst : Nonempty State := by
    obtain ⟨b, hb, u, y, h⟩ := hstart
    exact ⟨⟨(b, u, y), hb, h⟩⟩
  have hnext (p : State) : ∃ q : State, p.val.1 + τ ≤ q.val.1 ∧
      EqOn q.val.2.1 p.val.2.1 (Icc 0 p.val.1) := by
    obtain ⟨b', hb', u', y', h, heq⟩ := hext p.property.1 p.property.2
    exact ⟨⟨(b', u', y'), by linarith [p.property.1], h⟩, hb', heq⟩
  choose next hnext_le hnext_eq using hnext
  let seq : ℕ → State := fun n ↦ Nat.rec (Classical.choice hfirst) (fun _ p ↦ next p) n
  let b : ℕ → ℝ := fun n ↦ (seq n).val.1
  let v : ℕ → ℝ → Y := fun n ↦ (seq n).val.2.1
  have hb (n : ℕ) : b n + τ ≤ b (n + 1) := hnext_le (seq n)
  have hv (n : ℕ) : EqOn (v (n + 1)) (v n) (Icc 0 (b n)) := hnext_eq (seq n)
  have hmono : Monotone b := monotone_nat_of_le_succ fun n ↦ by linarith [hb n]
  have hlarge (n : ℕ) : n * τ ≤ b n := by
    induction n with
    | zero => simpa using (seq 0).property.1
    | succ n ih => push_cast; linarith [hb n]
  have hstable {n m : ℕ} (hnm : n ≤ m) : EqOn (v m) (v n) (Icc 0 (b n)) := by
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ ↦ rfl
    | succ m hnm ih =>
      exact fun t ht ↦ (hv m (Icc_subset_Icc_right (hmono hnm) ht)).trans (ih ht)
  have hbound (t : ℝ) : ∃ n : ℕ, t ≤ b n := by
    obtain ⟨n, hn⟩ := exists_nat_ge (t / τ)
    exact ⟨n, ((div_le_iff₀ hτ).1 hn).trans (hlarge n)⟩
  choose N hN using hbound
  refine ⟨fun t ↦ v (N t) t, fun T ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, T ≤ b n := ⟨N T, hN T⟩
  refine ⟨b n, hn, (seq n).val.2.2, hcongr (seq n).property.2 fun t ht ↦ ?_⟩
  rcases le_total n (N t) with h | h
  · exact (hstable h ht).symm
  · exact hstable h ⟨ht.1, hN t⟩

variable {P : ℝ → ℝ → X → (ℝ → Y) → X → Prop}

/-- **Continuation by uniform steps.** If every admissible state starts, at every time `a ≥ 0`,
a segment of length at least `τ > 0` ending in an admissible state, then every admissible state
starts one trajectory whose restrictions are segments from time `0` reaching every horizon. -/
theorem IsSegmentFamily.exists_forall_of_uniformStep (hP : IsSegmentFamily P) {I : Set X}
    {τ : ℝ} (hτ : 0 < τ)
    (hstep : ∀ a, 0 ≤ a → ∀ x ∈ I, ∃ b, a + τ ≤ b ∧ ∃ u y, P a b x u y ∧ y ∈ I)
    {x : X} (hx : x ∈ I) :
    ∃ u : ℝ → Y, ∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y := by
  obtain ⟨u, hu⟩ := exists_forall_exists_le_of_extend (S := fun b u y ↦ 0 < b ∧ P 0 b x u y ∧
    y ∈ I) hτ (fun _ _ _ _ h huv ↦ ⟨h.1, hP.congr h.2.1 huv, h.2.2⟩) (by
      obtain ⟨b, hb, u, y, h, hy⟩ := hstep 0 le_rfl x hx
      exact ⟨b, by linarith, u, y, by linarith, h, hy⟩) (by
      intro b u y _ h
      obtain ⟨b', hb', v, z, h', hz⟩ := hstep b h.1.le y h.2.2
      refine ⟨b', hb', _, z, ⟨by linarith [h.1], hP.glue h.1 (by linarith) h.2.1 h', hz⟩,
        fun t ht ↦ ?_⟩
      exact piecewise_eq_of_mem _ _ _ (mem_Iic.2 ht.2))
  exact ⟨u, fun T ↦ (hu T).imp fun b ⟨hT, y, _, h, hy⟩ ↦ ⟨hT, y, hy, h⟩⟩

/-! ### From arbitrarily long intervals to the half-line -/

section HalfLine

/-- The intervals `(0, n)` cover `(0, ∞)`. -/
private theorem iUnion_Ioo_natCast : (⋃ n : ℕ, Ioo (0 : ℝ) n) = Ioi 0 := by
  ext t
  simp only [mem_iUnion, mem_Ioo, mem_Ioi]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ (exists_nat_gt t).imp fun _ hn ↦ ⟨h, hn⟩⟩

/-- An almost-everywhere statement on arbitrarily long intervals `(0, b)` holds almost
everywhere on `(0, ∞)`. -/
theorem ae_restrict_Ioi_of_forall_exists_le {p : ℝ → Prop}
    (h : ∀ T : ℝ, ∃ b, T ≤ b ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 b), p t) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), p t := by
  rw [← iUnion_Ioo_natCast, ae_restrict_iUnion_iff]
  intro n
  obtain ⟨b, hb, hp⟩ := h n
  exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb) hp

/-- A bound on the lower integrals over arbitrarily long intervals `(0, b)` bounds the lower
integral over `(0, ∞)`, for any function. -/
theorem setLIntegral_Ioi_le_of_forall_exists_le {f : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ T : ℝ, ∃ b, T ≤ b ∧ ∫⁻ t in Ioo 0 b, f t ≤ C) :
    ∫⁻ t in Ioi 0, f t ≤ C := by
  have hmono : Monotone fun n : ℕ ↦ Ioo (0 : ℝ) n := fun m n hmn ↦
    Ioo_subset_Ioo_right (Nat.cast_le.2 hmn)
  rw [← iUnion_Ioo_natCast, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun n ↦ ?_
  obtain ⟨b, hb, hf⟩ := h n
  exact (lintegral_mono_set (Ioo_subset_Ioo_right hb)).trans hf

/-- Almost-everywhere measurability on arbitrarily long intervals `(0, b)` gives
almost-everywhere measurability on `(0, ∞)`. -/
theorem aemeasurable_restrict_Ioi_of_forall_exists_le {β : Type*} [MeasurableSpace β]
    {f : ℝ → β} (h : ∀ T : ℝ, ∃ b, T ≤ b ∧ AEMeasurable f (volume.restrict (Ioo 0 b))) :
    AEMeasurable f (volume.restrict (Ioi 0)) := by
  rw [← iUnion_Ioo_natCast, aemeasurable_iUnion_iff]
  intro n
  obtain ⟨b, hb, hf⟩ := h n
  exact hf.mono_set (Ioo_subset_Ioo_right hb)

end HalfLine

end PDEResLib
