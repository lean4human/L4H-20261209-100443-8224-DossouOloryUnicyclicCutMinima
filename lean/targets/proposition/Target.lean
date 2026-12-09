import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Nat.Choose.Sum

open Finset SimpleGraph

/- The construction and scoring definitions are from the pinned TrureTuring
   UnicyclicMinimization modules. -/

/-- This counts vertex subsets inducing connected graphs. Mathlib's `Connected`
includes nonemptiness of the induced vertex type. -/
noncomputable def UnicyclicCutMinima.connectedSetCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {S : Set V // (G.induce S).Connected}

/-- The paper counts vertices whose induced vertex-deletion graph is disconnected. -/
noncomputable def UnicyclicCutMinima.cutCount (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // ¬ (G.induce ({v}ᶜ : Set V)).Connected}

/-- A unicyclic graph of order `n` with exactly `c` cut vertices. -/
def UnicyclicCutMinima.InClass {V : Type*} [Finite V] (G : SimpleGraph V) (n c : ℕ) : Prop :=
  (G.Connected ∧ Nat.card G.edgeSet = Nat.card V) ∧ Nat.card V = n ∧ UnicyclicCutMinima.cutCount G = c

/-- Cycle size is `m + 3`, with the distinguished vertex indexed by zero. -/
structure UnicyclicCutMinima.Score.Pattern (m : ℕ) where
  rootLeaves : ℕ
  endLeaves : ℕ
  leaves : Fin (m + 2) → ℕ

open UnicyclicCutMinima.Score

def UnicyclicCutMinima.Score.Pattern.leafCount {m : ℕ} (p : Pattern m) : ℕ :=
  p.rootLeaves + p.endLeaves + ∑ i, p.leaves i

def UnicyclicCutMinima.Score.Pattern.activeCount {m : ℕ} (p : Pattern m) : ℕ :=
  1 + ((univ : Finset (Fin (m + 2))).filter fun i => p.leaves i ≠ 0).card

def UnicyclicCutMinima.Score.Pattern.Fits {m : ℕ} (p : Pattern m) (d : ℕ) : Prop :=
  0 < p.endLeaves ∧ m + 3 + p.leafCount = d + p.activeCount

instance {m : ℕ} (p : Pattern m) (d : ℕ) : Decidable (p.Fits d) := inferInstanceAs (Decidable (_ ∧ _))

/-- The ordinary leaves at a cycle vertex. The tip bundle is counted separately. -/
def UnicyclicCutMinima.Score.Pattern.atRoot {m : ℕ} (p : Pattern m) (i : Fin (m + 3)) : ℕ :=
  Fin.cases p.rootLeaves p.leaves i

def UnicyclicCutMinima.Score.Pattern.factorB {m : ℕ} (p : Pattern m) : ℕ := 2 ^ p.endLeaves

/-- The proper cyclic interval starting at `a` with `b + 1` vertices. -/
def UnicyclicCutMinima.Score.cyclicInterval {m : ℕ} (a : Fin (m + 3)) (b : Fin (m + 2)) :
    Finset (Fin (m + 3)) :=
  univ.filter fun v => (v - a).val ≤ b.val

/-- The full cycle and the proper cyclic intervals, enumerated by their
starting vertex and length. -/
def UnicyclicCutMinima.Score.cyclicSupports (m : ℕ) : Finset (Finset (Fin (m + 3))) :=
  insert univ ((univ : Finset (Fin (m + 3) × Fin (m + 2))).image
    (fun ab => cyclicInterval ab.1 ab.2))

/-- Compute the construction score by ranging over cyclic intervals. -/
def UnicyclicCutMinima.Score.Pattern.intervalScore {m : ℕ} (p : Pattern m) (c : ℕ) : ℕ :=
  let x := c - p.activeCount
  let P := ∑ s ∈ (cyclicSupports m).filter (fun s => 0 ∉ s), ∏ i ∈ s, 2 ^ p.atRoot i
  let A := 2 ^ p.rootLeaves *
    ∑ s ∈ (cyclicSupports m).filter (fun s => 0 ∈ s), ∏ i ∈ s.erase 0, 2 ^ p.atRoot i
  let B := p.factorB
  p.leafCount + P + x.choose 2 + (A + B) * x + A * B

/-- The cycle size is at most the deficit. The excess over size `k` bounds
each leaf multiplicity by `d - k + 1`. -/
abbrev UnicyclicCutMinima.Score.PatternCode (d : ℕ) :=
  Σ m : Fin (d - 2), Fin (d - (m.val + 3) + 2) × Fin (d - (m.val + 3) + 2) ×
    (Fin (m.val + 2) → Fin (d - (m.val + 3) + 2))

def UnicyclicCutMinima.Score.PatternCode.pattern {d : ℕ}
    (a : PatternCode d) : Pattern a.1.val :=
  ⟨a.2.1.val, a.2.2.1.val, fun i => (a.2.2.2 i).val⟩

def UnicyclicCutMinima.Score.PatternCode.feasible {d : ℕ} (c : ℕ) (a : PatternCode d) : Prop :=
  a.pattern.Fits d ∧ a.pattern.activeCount ≤ c

instance {d : ℕ} (c : ℕ) (a : PatternCode d) : Decidable (a.feasible c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- All labelled feasible patterns with deficit `d` and `c` cut vertices. -/
def UnicyclicCutMinima.Score.feasiblePatterns (c d : ℕ) : Finset (PatternCode d) :=
  univ.filter (PatternCode.feasible c)

/-- Finite set of all attainable scores in the concentrated family. -/
def UnicyclicCutMinima.Score.candidateScores (c d : ℕ) : Finset ℕ :=
  (feasiblePatterns c d).image fun a => a.pattern.intervalScore c

/-- The minimum connected-set count for the positive-cut construction family.
The value is zero when the family is empty. -/
def UnicyclicCutMinima.Score.minimumScore (c d : ℕ) : ℕ :=
  if h : (candidateScores c d).Nonempty then (candidateScores c d).min' h else 0

/-- All labelled patterns attaining the computed minimum, including ties. -/
def UnicyclicCutMinima.Score.minimizingPatterns (c d : ℕ) : Finset (PatternCode d) :=
  (feasiblePatterns c d).filter fun a => a.pattern.intervalScore c = minimumScore c d

/-- Exact count for the two portions of the construction family.
At zero cuts the feasible graph family is the bare cycle of order `d`. -/
def UnicyclicCutMinima.Score.familyMinimumScore (c d : ℕ) : ℕ :=
  if c = 0 then d * (d - 1) + 1 else minimumScore c d

/-- Add a new vertex, `none`, joined only to `some r`. -/
def UnicyclicCutMinima.Score.addLeaf {V : Type*} (G : SimpleGraph V) (r : V) :
    SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some y => y = r
    | some x, none => x = r
    | some x, some y => G.Adj x y
  symm := ⟨by intro x y; cases x <;> cases y <;> simp [adj_comm]⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

/-- A vertex type with `n` successively adjoined fresh vertices. -/
abbrev UnicyclicCutMinima.Score.Layer (V : Type*) : ℕ → Type _
  | 0 => V
  | n + 1 => Option (Layer V n)

def UnicyclicCutMinima.Score.old {V : Type*} : (n : ℕ) → V → Layer V n
  | 0, v => v
  | n + 1, v => some (old n v)

def UnicyclicCutMinima.Score.tip {V : Type*} (r : V) : (x : ℕ) → Layer V x
  | 0 => r
  | _ + 1 => none

/-- A path with `x` new vertices whose first edge starts at `r`. -/
def UnicyclicCutMinima.Score.extendPath {V : Type*} (G : SimpleGraph V) (r : V) :
    (x : ℕ) → SimpleGraph (Layer V x)
  | 0 => G
  | x + 1 => addLeaf (extendPath G r x) (tip r x)

/-- Attach one fresh leaf at each successive entry of a list of original vertices. -/
def UnicyclicCutMinima.Score.attachLeaves {V : Type*} (G : SimpleGraph V) :
    (rs : List V) → SimpleGraph (Layer V rs.length)
  | [] => G
  | r :: rs => addLeaf (attachLeaves G rs) (old rs.length r)

/-- The list of attachment sites, with one occurrence for each leaf. -/
noncomputable def UnicyclicCutMinima.Score.leafSites {V : Type*} [Fintype V]
    (r : V) (x : ℕ) (a : V → ℕ) (q : ℕ) : List (Layer V x) :=
  ((∑ i : V, Multiset.replicate (a i) (old x i)) +
    Multiset.replicate q (tip r x)).toList

/-- Start with G, add an x-vertex path at r and attach the prescribed numbers
of leaves to the original vertices and to the path tip. At x = 0 the tip is r. -/
noncomputable def UnicyclicCutMinima.Score.pathAndLeaves {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : V) (x : ℕ) (a : V → ℕ) (q : ℕ) :
    SimpleGraph (Layer (Layer V x) (leafSites r x a q).length) :=
  attachLeaves (extendPath G r x) (leafSites r x a q)

/-- The vertices of the constructed cycle, path, and leaf bundles. -/
abbrev UnicyclicCutMinima.Score.Pattern.Vertex {m : ℕ} (p : Pattern m) (c : ℕ) : Type :=
  Layer (Layer (Fin (m + 3)) (c - p.activeCount))
    (leafSites 0 (c - p.activeCount) p.atRoot p.endLeaves).length

/-- The actual cycle with the prescribed path and bundles at cut-count parameter c. -/
noncomputable def UnicyclicCutMinima.Score.Pattern.graph {m : ℕ} (p : Pattern m) (c : ℕ) :
    SimpleGraph (p.Vertex c) :=
  pathAndLeaves (cycleGraph (m + 3)) 0 (c - p.activeCount) p.atRoot p.endLeaves

/-- The isomorphism classes represented by the bare cycle or the minimizing pattern codes. -/
def UnicyclicCutMinima.EqualityCase {V : Type*} (G : SimpleGraph V) (n c : ℕ) : Prop :=
  if c = 0 then Nonempty (G ≃g cycleGraph n)
  else ∃ a : PatternCode (n - c), a ∈ minimizingPatterns c (n - c) ∧
    Nonempty (G ≃g a.pattern.graph c)

/-- Alghafri–Dossou-Olory, arXiv:2612.00029v1, §8.4(4).
The computed value is attained, is a lower bound, and gives all equality cases. -/
def wishpool_target_prop : Prop :=
  ∀ n c : ℕ, ((5 ≤ c ∧ c + 5 ≤ n) ∨ c + 3 = n) →
    (∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      UnicyclicCutMinima.InClass G n c ∧
        UnicyclicCutMinima.connectedSetCount G = familyMinimumScore c (n - c)) ∧
    (∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      UnicyclicCutMinima.InClass G n c →
        familyMinimumScore c (n - c) ≤ UnicyclicCutMinima.connectedSetCount G ∧
        (UnicyclicCutMinima.connectedSetCount G = familyMinimumScore c (n - c) ↔
          UnicyclicCutMinima.EqualityCase G n c))
