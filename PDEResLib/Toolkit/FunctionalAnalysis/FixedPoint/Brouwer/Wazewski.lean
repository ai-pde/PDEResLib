import PDEResLib.Toolkit.FunctionalAnalysis.FixedPoint.Brouwer.Ball

/-!
# Topological selection of unstable directions (Ważewski–Brouwer)

In finite-codimension stability arguments (e.g. for implosion profiles) the solution with initial
datum depending on a parameter `a ∈ B̄ ⊂ ℝᴺ` has unstable coordinates `κ(a, t) ∈ ℝᴺ`, the bootstrap
holds while `‖κ(a, t)‖ < 1`, `κ(a, 0) = a`, and the unstable dynamics is **strictly outgoing**:
when `κ` first reaches the sphere it leaves the closed ball immediately. Then some parameter keeps
`κ` inside the ball forever (`exists_forall_norm_lt_of_outgoing`).

Proof: otherwise the first exit time `T(a)` is finite for every `a`, continuous (lower
semicontinuous by compactness of `[0, τ]`, upper semicontinuous by strict exit), and `T = 0` on
the sphere, so `a ↦ κ(a, T(a))` is a continuous retraction of `B̄` onto `S`
(`not_exists_retraction`).
-/

open Set Metric
open Filter Topology

namespace FixedPoint.Brouwer

/-- **Ważewski–Brouwer selection.** -/
theorem exists_forall_norm_lt_of_outgoing {N : ℕ}
    (κ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ κ p.1 p.2)
      (closedBall 0 1 ×ˢ Ici 0))
    (h0 : ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, κ a 0 = a)
    (hout : ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t : ℝ, 0 ≤ t →
      (∀ s ∈ Icc 0 t, ‖κ a s‖ ≤ 1) → ‖κ a t‖ = 1 →
        ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), 1 < ‖κ a s‖) :
    ∃ a ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t : ℝ, 0 ≤ t → ‖κ a t‖ < 1 := by
  by_contra! H
  set B := closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  -- the exit set and the first exit time
  let S : EuclideanSpace ℝ (Fin N) → Set ℝ := fun a ↦ {t | 0 ≤ t ∧ 1 ≤ ‖κ a t‖}
  let T : EuclideanSpace ℝ (Fin N) → ℝ := fun a ↦ sInf (S a)
  have hTle : ∀ a, ∀ t ∈ S a, T a ≤ t := fun a t ht ↦ csInf_le ⟨0, fun t ht ↦ ht.1⟩ ht
  have hcont1 : ∀ a ∈ B, ContinuousOn (fun t ↦ ‖κ a t‖) (Ici 0) := fun a ha ↦
    (hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨ha, ht⟩)).norm
  have hTmem : ∀ a ∈ B, T a ∈ S a := fun a ha ↦ by
    refine ((hcont1 a ha).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).csInf_mem
      ?_ ⟨0, fun t ht ↦ ht.1⟩
    by_cases has : ‖a‖ < 1
    · exact H a (mem_ball_zero_iff.mpr has)
    · exact ⟨0, self_mem_Ici, by simpa [h0 a ha] using has⟩
  have hnorm1 : ∀ a ∈ B, ‖κ a (T a)‖ = 1 := fun a ha ↦ by
    obtain ⟨t, ht, h1⟩ := intermediate_value_Icc (hTmem a ha).1
      ((hcont1 a ha).mono Icc_subset_Ici_self)
      ⟨by simpa [h0 a ha] using mem_closedBall_zero_iff.1 ha, (hTmem a ha).2⟩
    exact ht.2.antisymm (hTle a t ⟨ht.1, h1.ge⟩) ▸ h1
  -- the exit time is lower semicontinuous
  have hclosed : ∀ τ, IsClosed {x ∈ B | T x ≤ τ} := fun τ ↦ by
    convert (((isCompact_closedBall _ _).prod (isCompact_Icc (a := 0) (b := τ))).of_isClosed_subset
      ((hcont.mono (prod_mono_right Icc_subset_Ici_self)).norm.preimage_isClosed_of_isClosed
        (isClosed_closedBall.prod isClosed_Icc) (isClosed_Ici (a := (1 : ℝ))))
      inter_subset_left).image continuous_fst |>.isClosed using 1
    ext x
    constructor
    · exact fun hx ↦ ⟨(x, T x), ⟨⟨hx.1, (hTmem x hx.1).1, hx.2⟩, (hTmem x hx.1).2⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨⟨hx, ht⟩, h1⟩, rfl⟩
      exact ⟨hx, (hTle x t ⟨ht.1, h1⟩).trans ht.2⟩
  have hTcont : ContinuousOn T B := by
    refine fun a ha ↦ tendsto_order.2 ⟨fun τ hτ ↦ ?_, fun σ hσ ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hclosed τ).isOpen_compl.mem_nhds fun h ↦ hτ.not_ge h.2)] with x hx hxτ
      exact not_le.1 fun h ↦ hxτ ⟨hx, h⟩
    · -- strict exit gives `s` slightly larger than `T a` with `‖κ a s‖ > 1`
      obtain ⟨δ, hδ, hδout⟩ := hout a ha (T a) (hTmem a ha).1
        (fun s hs ↦ hs.2.eq_or_lt.elim (fun h ↦ h ▸ (hnorm1 a ha).le) fun h ↦
          (not_le.1 fun h1 ↦ h.not_ge (hTle a s ⟨hs.1, h1⟩)).le) (hnorm1 a ha)
      obtain ⟨s, hTs, hs⟩ := exists_between (lt_min (lt_add_of_pos_right (T a) hδ) hσ)
      have hs0 : 0 ≤ s := (hTmem a ha).1.trans hTs.le
      have hc : ContinuousWithinAt (fun x ↦ ‖κ x s‖) B a :=
        ((hcont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx ↦ ⟨hx, hs0⟩)) a ha).norm
      filter_upwards [hc.eventually_const_lt (hδout s ⟨hTs, hs.trans_le (min_le_left _ _)⟩)]
        with x hx
      exact (hTle x s ⟨hs0, hx.le⟩).trans_lt (hs.trans_le (min_le_right _ _))
  -- the retraction `a ↦ κ(a, T(a))`
  refine not_exists_retraction N ⟨fun a ↦ κ a (T a),
    hcont.comp (continuousOn_id.prodMk hTcont) (fun x hx ↦ ⟨hx, (hTmem x hx).1⟩),
    fun a ha ↦ mem_sphere_zero_iff_norm.mpr (hnorm1 a ha), fun a ha ↦ ?_⟩
  have haB : a ∈ B := sphere_subset_closedBall ha
  have hT0 : T a = 0 := (hTle a 0 ⟨le_rfl, by simp_all⟩).antisymm (hTmem a haB).1
  simp only [hT0, h0 a haB]

end FixedPoint.Brouwer
