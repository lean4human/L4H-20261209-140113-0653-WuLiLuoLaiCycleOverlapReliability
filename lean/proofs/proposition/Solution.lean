-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Graph.Reliability.CycleOverlap

open D5.S3.Combinatorics.Graph.Reliability

theorem wishpool_solution : wishpool_target_prop := by
  intro V E I G _ _ _ _ _ C hBasis hG L hDistinct hDisjoint hCover
  have hIndicator (S : Finset (Edges G)) :
      WuLiLuoLaiCycleOverlap.cycleIndicator S = cycleIndicator (G := G) S := by
    classical
    funext e
    by_cases he : e ∈ S <;> simp [WuLiLuoLaiCycleOverlap.cycleIndicator, cycleIndicator, he]
  have hUpstreamBasis : IsBinaryCycleBasis C := by
    obtain ⟨hSimple, hIndependent, hSpans⟩ := hBasis
    refine ⟨hSimple, ?_, ?_⟩
    · simpa only [hIndicator] using hIndependent
    · have hGenerators :
          WuLiLuoLaiCycleOverlap.cycleIndicator ''
              {S : Finset (Edges G) | WuLiLuoLaiCycleOverlap.IsSimpleCycle G S} =
            {z : Edges G → ZMod 2 | ∃ S : Finset (Edges G),
              IsSimpleCycle G S ∧ z = cycleIndicator (G := G) S} := by
        apply Set.ext
        intro z
        constructor
        · rintro ⟨S, hS, hz⟩
          exact ⟨S, hS, by simpa only [hIndicator] using hz.symm⟩
        · rintro ⟨S, hS, hz⟩
          exact ⟨S, hS, by simpa only [hIndicator] using hz.symm⟩
      have hSpace : WuLiLuoLaiCycleOverlap.cycleSpace G = binaryCycleSpace G :=
        congrArg (Submodule.span (ZMod 2)) hGenerators
      simpa only [hIndicator] using hSpans.trans hSpace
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
  have hIndices (B : I ⊕ (I × I)) :
      WuLiLuoLaiCycleOverlap.blockIndices B = blockIndices B := by
    rcases B with j | ⟨j, k⟩ <;> rfl
  have hAllIndices (M : List (I ⊕ (I × I))) :
      WuLiLuoLaiCycleOverlap.allBlockIndices M = allBlockIndices M := by
    induction M with
    | nil => rfl
    | cons B M ih =>
        simp only [WuLiLuoLaiCycleOverlap.allBlockIndices, allBlockIndices, hIndices, ih]
  have hUpstreamDisjoint : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)) := by
    simpa only [hIndices] using hDisjoint
  have hUpstreamCover : allBlockIndices L = Finset.univ := by
    simpa only [hAllIndices] using hCover
  obtain ⟨hFactor, hBound, hLength, hDefect, hStrict⟩ :=
    graph_reliability_overlap hUpstreamBasis hG L hDistinct hUpstreamDisjoint hUpstreamCover
  have hSingleton (a : ℕ) :
      singletonPolynomial a = WuLiLuoLaiCycleOverlap.singletonPolynomial a := rfl
  have hBlockPolynomial :
      cycleBlockPolynomial (G := G) C = WuLiLuoLaiCycleOverlap.cycleBlockPolynomial C := by
    funext B
    rcases B with j | ⟨j, k⟩ <;> rfl
  refine ⟨reliabilityH G, hR.trans hFactor, ?_, ?_, ?_, ?_⟩
  · simpa only [hBlockPolynomial] using hBound
  · simpa only [hBlockPolynomial, hSingleton] using hLength
  · simpa only [hBlockPolynomial, hSingleton] using hDefect
  · simpa only [hBlockPolynomial, hSingleton] using hStrict
