module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The Gilbert–Pollak inequality for marked points

Ilia Bardamov, *The Steiner ratio of the Euclidean plane*, arXiv:2612.20640v1,
Theorems 2.1 and 1.1. The plane is represented by the complex numbers.
The declarations below specify the three targets for Comparator.
-/

/-
Network definitions as in Tejasvi Singh Tomar, The Steiner ratio is at least 0.8564, §7.
https://github.com/tejasvi/steiner-ratio-bound/blob/99f1d7369809171ee9d495ba15c58fa4e2d3cc59/lean/S43/Statements.lean#L25-L41
This version generalizes the graph and connectivity to arbitrary vertex types
and factors the endpoint condition into Internal. The source is licensed under Apache-2.0.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace GP
universe u
variable {α : Type u}

/-- The simple undirected graph on the ambient type obtained by forgetting edge orientation. -/
def graph (E : Finset (α × α)) : SimpleGraph α :=
  SimpleGraph.fromEdgeSet ((fun e : α × α => s(e.1, e.2)) '' (E : Set (α × α)))

/-- Every two terminals in P are joined by a finite path using edges of E. -/
def Connects (E : Finset (α × α)) (P : Finset α) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, (graph E).Reachable a b

/-- Both ends of every edge of E belong to P. -/
def Internal (P : Finset α) (E : Finset (α × α)) : Prop :=
  ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P

/-- Sum of the Euclidean lengths, charging both orientations if both are present. -/
noncomputable def segLength (E : Finset (ℂ × ℂ)) : ℝ := ∑ e ∈ E, ‖e.1 - e.2‖

/-- Ordinary Euclidean MST length. -/
def mstLength (P : Finset ℂ) : ℝ :=
  sInf {L | ∃ E : Finset (ℂ × ℂ), Internal P E ∧ Connects E P ∧ L = segLength E}

/-- Infimum over finite networks with arbitrary additional vertices. -/
def steinerLength (P : Finset ℂ) : ℝ :=
  sInf {L | ∃ E : Finset (ℂ × ℂ), Connects E P ∧ L = segLength E}

/-- The sharp planar constant, the altitude of a unit equilateral triangle. -/
def σ : ℝ := Real.sqrt 3 / 2

/-- The lower bound on the cost of connecting at least two distinct terminals. -/
def GilbertPollak : Prop :=
  ∀ P : Finset ℂ, 2 ≤ P.card → σ * mstLength P ≤ steinerLength P

/-- The edge from p to q is shortest across some cut separating its endpoints.
Ties are allowed. Equivalently it belongs to some minimum spanning tree of P. -/
def Carrier (P : Finset ℂ) (p q : ℂ) : Prop :=
  p ∈ P ∧ q ∈ P ∧ ∃ A : Finset ℂ, A ⊆ P ∧ p ∈ A ∧ q ∉ A ∧
    ∀ a ∈ A, ∀ b ∈ P, b ∉ A → ‖p-q‖ ≤ ‖a-b‖

/-- Membership in the closed Euclidean segment from p to q. -/
def Along (p q x : ℂ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = p + (t : ℂ) * (q-p)

/-- A mark attaches to its own vertex or to an endpoint of an eligible edge
on which it lies. The closed segment convention allows redundant endpoint links. -/
def Foot (P : Finset ℂ) (x p : ℂ) : Prop :=
  p ∈ P ∧ (x = p ∨ ∃ q, Carrier P p q ∧ Along p q x)

/-- Each point of X lies at a vertex of P or on some eligible edge of P. -/
def Marked (P X : Finset ℂ) : Prop :=
  ∀ x ∈ X, ∃ p, Foot P x p

/-- An original edge or an edge to a new hub, labelled by a mark and an attachment vertex. -/
inductive Link where
  | base (p q : ℂ)
  | wire (x p : ℂ)

/-- Endpoints in the enlarged vertex set. The new hub is represented by none. -/
def ends : Link → Option ℂ × Option ℂ
  | .base p q => (some p,some q)
  | .wire _ p => (none,some p)

/-- An original edge costs its length. A hub link costs the distance from its mark to its foot. -/
def bill : Link → ℝ
  | .base p q => ‖p-q‖
  | .wire x p => ‖p-x‖

/-- Original edges must stay in P. New links must come from a mark in X and one of its feet. -/
def allowed (P X : Finset ℂ) : Link → Prop
  | .base p q => p ∈ P ∧ q ∈ P
  | .wire x p => x ∈ X ∧ Foot P x p

/-- The vertices of P together with the new hub. -/
def hubSet (P : Finset ℂ) : Finset (Option ℂ) := insert none (P.image some)

/-- The chosen edges are allowed and connect all vertices of the enlarged graph. -/
def Augments (P X : Finset ℂ) (F : Finset Link) : Prop :=
  (∀ e ∈ F, allowed P X e) ∧ Connects (F.image ends) (hubSet P)

/-- Infimum of total cost over connected spanning edge sets of the enlarged graph. -/
def augLength (P X : Finset ℂ) : ℝ :=
  sInf {l | ∃ F, Augments P X F ∧ l = ∑ e ∈ F, bill e}

/-- Saving in spanning tree cost after the hub and the links supplied by X are added. -/
def G (P X : Finset ℂ) := mstLength P - augLength P X

/-- The marked inequality. A nonempty X with a foot for each mark forces P to be nonempty. -/
def MarkedGP : Prop :=
  ∀ P X : Finset ℂ, X.Nonempty → Marked P X → σ * G P X ≤ steinerLength X

/-- Theorem 2.1. The Steiner length of the marks is at least √3/2 times the saving. -/
theorem markedGP : MarkedGP := by sorry

/-- Theorem 1.1, obtained by marking every original vertex. -/
theorem gilbert_pollak : GilbertPollak := by sorry

/-- The ratio of Steiner length to spanning tree length attains its minimum √3/2. -/
theorem ratio_minimum : IsLeast {x : ℝ | ∃ Q : Finset ℂ, 2 ≤ Q.card ∧
    x = steinerLength Q / mstLength Q} (Real.sqrt 3 / 2) := by sorry

end GP
end
