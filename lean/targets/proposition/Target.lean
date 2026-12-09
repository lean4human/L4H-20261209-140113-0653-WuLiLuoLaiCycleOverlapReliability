import Mathlib

open Finset Polynomial

universe u v w

abbrev WuLiLuoLaiCycleOverlap.Edges {V : Type u} {E : Type v} (G : Graph V E) :=
  ↥G.edgeSet

abbrev WuLiLuoLaiCycleOverlap.Vertices {V : Type u} {E : Type v} (G : Graph V E) :=
  ↥G.vertexSet

open WuLiLuoLaiCycleOverlap

/-- The edge support of a simple cycle, including loops and digons. -/
def WuLiLuoLaiCycleOverlap.IsSimpleCycle {V : Type u} {E : Type v} (G : Graph V E)
    (S : Finset (Edges G)) : Prop :=
  ∃ (n : ℕ) (vertices : Fin (n + 1) ↪ Vertices G) (edges : Fin (n + 1) ↪ Edges G),
    (∀ i, G.IsLink (edges i).val (vertices i).val (vertices (finRotate (n + 1) i)).val) ∧
      S = univ.map edges

noncomputable def WuLiLuoLaiCycleOverlap.cycleIndicator {E : Type v}
    (S : Finset E) : E → ZMod 2 := by
  classical
  exact fun e => if e ∈ S then 1 else 0

noncomputable def WuLiLuoLaiCycleOverlap.cycleSpace {V : Type u} {E : Type v}
    (G : Graph V E) : Submodule (ZMod 2) (Edges G → ZMod 2) :=
  Submodule.span (ZMod 2) (cycleIndicator '' {S | IsSimpleCycle G S})

structure WuLiLuoLaiCycleOverlap.IsBinaryCycleBasis {V : Type u} {E : Type v} {I : Type w}
    (G : Graph V E) (C : I → Finset (Edges G)) : Prop where
  simple : ∀ j, IsSimpleCycle G (C j)
  independent : LinearIndependent (ZMod 2) (fun j => cycleIndicator (C j))
  spans : Submodule.span (ZMod 2) (Set.range fun j => cycleIndicator (C j)) = cycleSpace G

/-- Deleting the chosen edge labels retains every vertex of the graph. -/
def WuLiLuoLaiCycleOverlap.deletable {V : Type u} {E : Type v} (G : Graph V E)
    (S : Finset (Edges G)) : Prop :=
  (G.deleteEdges (Subtype.val '' (S : Set (Edges G)))).toSimpleGraph.Connected

/-- The all-terminal reliability polynomial in the common edge failure probability. -/
noncomputable def WuLiLuoLaiCycleOverlap.reliabilityR {V : Type u} {E : Type v}
    (G : Graph V E) [Fintype (Edges G)] : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (univ : Finset (Edges G)).powerset.filter (deletable G),
    X ^ S.card * (1 - X) ^ (Fintype.card (Edges G) - S.card)

noncomputable def WuLiLuoLaiCycleOverlap.singletonPolynomial (a : ℕ) : Polynomial ℕ :=
  1 + monomial 1 (a - 1)

noncomputable def WuLiLuoLaiCycleOverlap.pairPolynomial (a b t : ℕ) : Polynomial ℕ :=
  1 + monomial 1 (a + b - t - 2) + monomial 2 ((a - 1) * (b - 1) - t.choose 2)

noncomputable def WuLiLuoLaiCycleOverlap.cycleBlockPolynomial {E : Type v} {I : Type w}
    [DecidableEq E] (C : I → Finset E) : I ⊕ (I × I) → Polynomial ℕ
  | .inl j => singletonPolynomial (C j).card
  | .inr (j, k) => pairPolynomial (C j).card (C k).card (C j ∩ C k).card

def WuLiLuoLaiCycleOverlap.blockIndices {I : Type w} [DecidableEq I] :
    I ⊕ (I × I) → Finset I
  | .inl j => {j}
  | .inr (j, k) => {j, k}

def WuLiLuoLaiCycleOverlap.allBlockIndices {I : Type w} [DecidableEq I] :
    List (I ⊕ (I × I)) → Finset I
  | [] => ∅
  | B :: L => blockIndices B ∪ allBlockIndices L

/-- A pairwise refinement of the first question in §4 of Wu–Li–Luo–Lai. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type u) (E : Type v) (I : Type w) (G : Graph V E)
    [Fintype (Edges G)] [Fintype (Vertices G)] [Fintype I]
    [DecidableEq (Edges G)] [DecidableEq I]
    (C : I → Finset (Edges G)),
    IsBinaryCycleBasis G C → G.toSimpleGraph.Connected →
    ∀ (L : List (I ⊕ (I × I))),
      (∀ j k, Sum.inr (j, k) ∈ L → j ≠ k) →
      L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)) →
      allBlockIndices L = univ →
      let P := (L.map (cycleBlockPolynomial C)).prod
      let P_len := ∏ j, singletonPolynomial (C j).card
      ∃ H : Polynomial ℤ,
        reliabilityR G = (1 - X) ^ (Fintype.card (Vertices G) - 1) * H ∧
        (∀ i, H.coeff i ≤ (P.coeff i : ℤ)) ∧
        (∀ i, P.coeff i ≤ P_len.coeff i) ∧
        P.coeff 1 + (L.map (fun
          | .inl _ => 0
          | .inr (j, k) => (C j ∩ C k).card)).sum = P_len.coeff 1 ∧
        ((∃ j k, Sum.inr (j, k) ∈ L ∧ (C j ∩ C k).Nonempty) →
          P.coeff 1 < P_len.coeff 1)
