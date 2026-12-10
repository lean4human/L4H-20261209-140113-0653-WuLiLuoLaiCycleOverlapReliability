-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Graph.Reliability.CycleOverlap

open D5.S3.Combinatorics.Graph.Reliability

theorem wishpool_solution : wishpool_target_prop := by
  intro V E I G _ _ _ _ _ C hBasis hG L hDistinct hDisjoint hCover
  have hUpstreamBasis : IsBinaryCycleBasis C := by
    obtain ⟨hSimple, hIndependent, hSpans⟩ := hBasis
    refine ⟨hSimple, hIndependent, ?_⟩
    have hGenerators :
        WuLiLuoLaiCycleOverlap.cycleIndicator ''
            {S : Finset (Edges G) | WuLiLuoLaiCycleOverlap.IsSimpleCycle G S} =
          {z : Edges G → ZMod 2 | ∃ S : Finset (Edges G),
            IsSimpleCycle G S ∧ z = cycleIndicator (G := G) S} := by
      apply Set.ext
      intro z
      constructor
      · rintro ⟨S, hS, hz⟩
        exact ⟨S, hS, hz.symm⟩
      · rintro ⟨S, hS, hz⟩
        exact ⟨S, hS, hz.symm⟩
    have hSpace : WuLiLuoLaiCycleOverlap.cycleSpace G = binaryCycleSpace G :=
      congrArg (Submodule.span (ZMod 2)) hGenerators
    exact hSpans.trans hSpace
  letI : Nonempty (Vertices G) := hG.nonempty
  have hDeletable (S : Finset (Edges G)) :
      WuLiLuoLaiCycleOverlap.deletable G S ↔ ¬ DisconnectedAfter G S := by
    exact (deletable_iff_connected (G := G) S).symm
  have hR : WuLiLuoLaiCycleOverlap.reliabilityR G = reliabilityR G := by
    classical
    have hFilter :
        (Finset.univ : Finset (Edges G)).powerset.filter
            (WuLiLuoLaiCycleOverlap.deletable G) =
          (Finset.univ : Finset (Edges G)).powerset.filter
            (fun S => ¬ DisconnectedAfter G S) := by
      ext S
      simp only [Finset.mem_filter, hDeletable]
    unfold WuLiLuoLaiCycleOverlap.reliabilityR reliabilityR
    rw [hFilter]
  obtain ⟨hFactor, hBound, hLength, hDefect, hStrict⟩ :=
    graph_reliability_overlap hUpstreamBasis hG L hDistinct hDisjoint hCover
  exact ⟨reliabilityH G, hR.trans hFactor, hBound, hLength, hDefect, hStrict⟩
