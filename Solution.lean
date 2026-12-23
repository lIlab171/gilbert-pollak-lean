module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

/-
Network definitions as in Tejasvi Singh Tomar, The Steiner ratio is at least 0.8564, §7.
https://github.com/tejasvi/steiner-ratio-bound/blob/99f1d7369809171ee9d495ba15c58fa4e2d3cc59/lean/S43/Statements.lean#L25-L41
This version generalizes the graph and connectivity to arbitrary vertex types
and factors the endpoint condition into Internal. The source is licensed under Apache-2.0.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- GP.Network -/

/-!
A finite set of (possibly oriented) segments represents an undirected network.
All segments in the set are charged, including redundant copies in opposite
directions. No restriction to a preselected Steiner topology is imposed.
-/

noncomputable section
open scoped Classical
open Finset

namespace GP
universe u
variable {α : Type u}

def graph (E : Finset (α × α)) : SimpleGraph α :=
  SimpleGraph.fromEdgeSet ((fun e : α × α => s(e.1, e.2)) '' (E : Set (α × α)))

def Connects (E : Finset (α × α)) (P : Finset α) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, (graph E).Reachable a b

def Internal (P : Finset α) (E : Finset (α × α)) : Prop :=
  ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P

noncomputable def weight (w : α → α → ℝ) (E : Finset (α × α)) : ℝ :=
  ∑ e ∈ E, w e.1 e.2

noncomputable def segLength (E : Finset (ℂ × ℂ)) : ℝ := ∑ e ∈ E, ‖e.1 - e.2‖

/-- Ordinary Euclidean MST length. -/
def mstLength (P : Finset ℂ) : ℝ :=
  sInf {L | ∃ E : Finset (ℂ × ℂ), Internal P E ∧ Connects E P ∧ L = segLength E}

/-- Infimum over finite networks with arbitrary additional vertices. -/
def steinerLength (P : Finset ℂ) : ℝ :=
  sInf {L | ∃ E : Finset (ℂ × ℂ), Connects E P ∧ L = segLength E}

def σ : ℝ := Real.sqrt 3 / 2

def GilbertPollak : Prop :=
  ∀ P : Finset ℂ, 2 ≤ P.card → σ * mstLength P ≤ steinerLength P

theorem sigma_pos : 0 < σ := by unfold σ; positivity

theorem adj_iff {E : Finset (α × α)} {x y : α} :
    (graph E).Adj x y ↔ ((x,y) ∈ E ∨ (y,x) ∈ E) ∧ x ≠ y := by
  rw [graph, SimpleGraph.fromEdgeSet_adj]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨⟨a,b⟩, hab, h⟩
    change s(a,b) = s(x,y) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (h | h)
    · exact ⟨(x,y), h, rfl⟩
    · exact ⟨(y,x), h, Sym2.eq_swap⟩

theorem reach_edge {E : Finset (α × α)} {x y : α}
    (he : (x,y) ∈ E ∨ (y,x) ∈ E) : (graph E).Reachable x y := by
  by_cases h : x = y
  · subst y; exact .rfl
  exact (adj_iff.mpr ⟨he,h⟩).reachable

theorem complete_connects (P : Finset α) : Connects (P ×ˢ P) P := by
  intro x hx y hy
  exact reach_edge (Or.inl (mem_product.mpr ⟨hx,hy⟩))

theorem cut_edge {E : Finset (α × α)} {x y : α} {R : Finset α}
    (hxy : (graph E).Reachable x y) (hx : x ∈ R) (hy : y ∉ R) :
    ∃ a ∈ R, ∃ b ∉ R, (a,b) ∈ E ∨ (b,a) ∈ E := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c h _ ih =>
    by_cases hb : b ∈ R
    · exact ih hb hy
    exact ⟨a, hx, b, hb, (adj_iff.mp h).1⟩

/-- Grow a connected part of a network, paying for each used edge once.
The result does not require a simple input tree or a chosen edge orientation. -/
theorem grow [DecidableEq α] {E : Finset (α × α)} {P : Finset α}
    (hconn : Connects E P) {r : α} (hr : r ∈ P)
    (w : α → α → ℝ) (w0 : ∀ a b, 0 ≤ w a b) (ws : ∀ a b, w a b = w b a)
    (V : Finset α → ℝ)
    (step : ∀ R : Finset α, r ∈ R → ∀ a ∈ R, ∀ b ∉ R,
      V (insert b R) ≤ V R + w a b) :
    ∃ R : Finset α, P ⊆ R ∧ V R ≤ V {r} + weight w E := by
  suffices aux : ∀ F : Finset (α × α), ∀ S : Finset α, r ∈ S →
      (∀ e ∈ E, e ∉ F → e.1 ∈ S ∧ e.2 ∈ S) →
      ∃ R : Finset α, P ⊆ R ∧ V R ≤ V S + weight w F by
    exact aux E {r} (mem_singleton_self r) (by intro _ h hn; exact (hn h).elim)
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro S hrs paid
    by_cases done : P ⊆ S
    · exact ⟨S, done, le_add_of_nonneg_right
        (sum_nonneg fun e _ => w0 e.1 e.2)⟩
    obtain ⟨y,hy,hys⟩ := Finset.not_subset.mp done
    obtain ⟨a, ha, b, hb, h⟩ := cut_edge (hconn r hr y hy) hrs hys
    have one : ∃ e ∈ F, e.1 ∈ insert b S ∧ e.2 ∈ insert b S ∧ w e.1 e.2 = w a b := by
      rcases h with h | h
      · have he : (a,b) ∈ F := by
          by_contra hn
          exact hb (paid _ h hn).2
        exact ⟨_, he, mem_insert_of_mem ha, mem_insert_self _ _, rfl⟩
      · have he : (b,a) ∈ F := by
          by_contra hn
          exact hb (paid _ h hn).1
        exact ⟨_, he, mem_insert_self _ _, mem_insert_of_mem ha, ws _ _⟩
    obtain ⟨e, he, h₁, h₂, hw⟩ := one
    have next : ∀ d ∈ E, d ∉ F.erase e → d.1 ∈ insert b S ∧ d.2 ∈ insert b S := by
      intro d hd hn
      by_cases de : d = e
      · subst d; exact ⟨h₁,h₂⟩
      obtain ⟨h₃,h₄⟩ := paid d hd (fun hf => hn (mem_erase.mpr ⟨de,hf⟩))
      exact ⟨mem_insert_of_mem h₃, mem_insert_of_mem h₄⟩
    obtain ⟨R, hR, hcost⟩ := ih _ (erase_ssubset he) _ (mem_insert_of_mem hrs) next
    refine ⟨R,hR,?_⟩
    have ew : weight w (F.erase e) + w e.1 e.2 = weight w F :=
      sum_erase_add F (fun d : α × α => w d.1 d.2) he
    linarith only [step S hrs a ha b hb, hcost, ew, hw]

theorem lengths_nonempty (P : Finset ℂ) :
    {L | ∃ E : Finset (ℂ × ℂ), Connects E P ∧ L = segLength E}.Nonempty :=
  ⟨_, P ×ˢ P, complete_connects P, rfl⟩

theorem seg_nonneg (E : Finset (ℂ × ℂ)) : 0 ≤ segLength E :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem le_steiner {P : Finset ℂ} {c : ℝ}
    (h : ∀ E, Connects E P → c ≤ segLength E) : c ≤ steinerLength P := by
  apply le_csInf (lengths_nonempty P)
  rintro l ⟨E, hc, rfl⟩
  exact h E hc

theorem steiner_le {P : Finset ℂ} {E : Finset (ℂ × ℂ)}
    (h : Connects E P) : steinerLength P ≤ segLength E :=
  csInf_le (show BddBelow {L | ∃ F, Connects F P ∧ L = segLength F} from
    ⟨0, by rintro l ⟨F, _, rfl⟩; exact seg_nonneg F⟩) ⟨E,h,rfl⟩

theorem mst_le {P : Finset ℂ} {E : Finset (ℂ × ℂ)}
    (hI : Internal P E) (hc : Connects E P) : mstLength P ≤ segLength E :=
  csInf_le (show BddBelow {L | ∃ F, Internal P F ∧ Connects F P ∧ L = segLength F} from
    ⟨0, by rintro l ⟨F, _, _, rfl⟩; exact seg_nonneg F⟩) ⟨E,hI,hc,rfl⟩

theorem problem_iff_networks : GilbertPollak ↔
    ∀ P : Finset ℂ, 2 ≤ P.card → ∀ E, Connects E P → σ * mstLength P ≤ segLength E := by
  constructor
  · intro h P hn E hc; exact le_trans (h P hn) (steiner_le hc)
  · intro h P hn; exact le_steiner (h P hn)

end GP
end

/- GP.Motion -/

/-! Exact two-sided linear motions in the plane. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Motion

def move (z v : ℂ) (t : ℝ) := z + (t : ℂ)*v
def dot (z v : ℂ) : ℝ := z.re*v.re + z.im*v.im
def parallel (z v : ℂ) : Prop := ∃ r : ℝ, v = (r:ℂ)*z

@[simp] theorem move_zero (z v : ℂ) : move z v 0 = z := by simp [move]

theorem move_sub (z w v u : ℂ) (t : ℝ) :
    move z v t - move w u t = move (z-w) (v-u) t := by unfold move; ring

theorem continuous_move (z v : ℂ) : Continuous (move z v) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- Formula (6) before division by the old length. -/
theorem move_sq (z v : ℂ) (t : ℝ) :
    ‖move z v t‖^2 = ‖z‖^2 + 2*t*dot z v + t^2*‖v‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,move,dot,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem move_mid (z v : ℂ) (t : ℝ) :
    2*‖z‖ ≤ ‖move z v t‖ + ‖move z v (-t)‖ := by
  have h := norm_add_le (move z v t) (move z v (-t))
  rw [show move z v t + move z v (-t) = 2*z by simp [move]; ring,
    norm_mul,Complex.norm_ofNat] at h
  exact h

theorem perp_bound {z v : ℂ} (h : dot z v = 0) (t : ℝ) : ‖z‖ ≤ ‖move z v t‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [move_sq,h,mul_zero,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem linear_length (z : ℂ) (r : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖move z ((r:ℂ)*z) t‖ = (1+t*r)*‖z‖ := by
  have hc : Continuous (fun t : ℝ => 1+t*r) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+t*r :=
    (hc.tendsto 0).eventually (eventually_gt_nhds (by simp : (0:ℝ) < 1+0*r))
  filter_upwards [ev] with t ht
  rw [show move z ((r:ℂ)*z) t = (↑(1+t*r : ℝ) : ℂ)*z by unfold move; push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

theorem both_near {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), p t) :
    ∀ᶠ t in 𝓝 (0:ℝ), p t ∧ p (-t) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  exact h.and (hn.eventually h)

theorem parallel_mid {z v : ℂ} (h : parallel z v) :
    ∀ᶠ t in 𝓝 (0:ℝ), ‖move z v t‖ + ‖move z v (-t)‖ = 2*‖z‖ := by
  obtain ⟨r,rfl⟩ := h
  filter_upwards [both_near (linear_length z r)] with t ht
  rw [ht.1,ht.2]; ring

theorem strict_near {z w : ℂ} (h : ‖z‖ < ‖w‖) (v u : ℂ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ‖move z v t‖ < ‖move w u t‖ := by
  have hc : Continuous (fun t => ‖move w u t‖ - ‖move z v t‖) :=
    (continuous_move w u).norm.sub (continuous_move z v).norm
  have hp : 0 < ‖move w u 0‖ - ‖move z v 0‖ := by simpa using sub_pos.mpr h
  filter_upwards [(hc.tendsto 0).eventually (eventually_gt_nhds hp)] with t ht
  exact sub_pos.mp ht

theorem equal_near {z w v u : ℂ} (h : ‖z‖ = ‖w‖) (hd : dot z v = dot w u)
    (hv : ‖v‖ ≤ ‖u‖) (t : ℝ) : ‖move z v t‖ ≤ ‖move w u t‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [move_sq,move_sq,h,hd]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv) (sq_nonneg _)) _

/-- The old length and then velocity norm order all edges simultaneously
for both signs of the perturbation. -/
theorem common_order {ι : Type*} (E : Finset ι) (z v : ι → ℂ)
    (htie : ∀ i ∈ E, ∀ j ∈ E, ‖z i‖ = ‖z j‖ → dot (z i) (v i) = dot (z j) (v j)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ E, ∀ j ∈ E,
      (‖z i‖ < ‖z j‖ ∨ (‖z i‖ = ‖z j‖ ∧ ‖v i‖ ≤ ‖v j‖)) →
        ‖move (z i) (v i) t‖ ≤ ‖move (z j) (v j) t‖ := by
  apply (eventually_all_finite E.finite_toSet).mpr
  intro i hi
  apply (eventually_all_finite E.finite_toSet).mpr
  intro j hj
  by_cases h : ‖z i‖ < ‖z j‖
  · filter_upwards [strict_near h (v i) (v j)] with t ht _
    exact ht.le
  refine Eventually.of_forall fun t hij => ?_
  obtain ⟨he,hv⟩ := hij.resolve_left h
  exact equal_near he (htie i hi j hj he) hv t

theorem parallel_min {z w v u : ℂ} (h : ‖z‖ = ‖w‖) (hd : dot z v = dot w u)
    (hp : parallel z v) : ‖v‖ ≤ ‖u‖ := by
  obtain ⟨r,rfl⟩ := hp
  have dotself : dot z ((r:ℂ)*z) = r*‖z‖^2 := by
    simp only [dot,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]; ring
  have hsq : ‖u - (r:ℂ)*w‖^2 = ‖u‖^2 - 2*r*dot w u + r^2*‖w‖^2 := by
    simp only [dot,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,h]
  rw [← hd,dotself,h] at hsq
  nlinarith only [hsq,sq_nonneg ‖u - (r:ℂ)*w‖]

end GP.Motion
end

/- GP.Spanning -/

/-! Growth of a short-edge spanning tree. -/

noncomputable section
open scoped Classical
open Finset
namespace GP
universe u
variable {α : Type u}

theorem graph_mono {E F : Finset (α × α)} (h : E ⊆ F) : graph E ≤ graph F := by
  intro x y he
  rw [adj_iff] at he ⊢
  exact ⟨he.1.imp (fun hxy => h hxy) (fun hyx => h hyx),he.2⟩

theorem connects_mono {E F : Finset (α × α)} {P : Finset α}
    (h : E ⊆ F) (hc : Connects E P) : Connects F P :=
  fun x hx y hy => (hc x hx y hy).mono (graph_mono h)

theorem connects_of_root {E : Finset (α × α)} {P : Finset α} {r : α}
    (h : ∀ x ∈ P, (graph E).Reachable r x) : Connects E P :=
  fun x hx y hy => (h x hx).symm.trans (h y hy)

theorem connects_extend {E : Finset (α × α)} {P : Finset α}
    (h : Connects E P) {a : α} (ha : a ∈ P) (b : α) :
    Connects (insert (a,b) E) (insert b P) := by
  apply connects_of_root (r := a)
  intro x hx
  rcases mem_insert.mp hx with rfl | h'
  · exact reach_edge (Or.inl (mem_insert_self _ _))
  exact connects_mono (subset_insert _ _) h _ ha _ h'

theorem internal_extend {E : Finset (α × α)} {P : Finset α}
    (h : Internal P E) {a : α} (ha : a ∈ P) (b : α) :
    Internal (insert b P) (insert (a,b) E) := by
  intro e he
  rcases mem_insert.mp he with rfl | h'
  · exact ⟨mem_insert_of_mem ha, mem_insert_self _ _⟩
  exact ⟨mem_insert_of_mem (h e h').1,mem_insert_of_mem (h e h').2⟩

/-- Only a cut condition is needed. The selected edges have no repetitions,
    and the resulting set has exactly n−1 members. -/
theorem span_of_cuts {P : Finset α} (hp : P.Nonempty)
    (ok : α → α → Prop)
    (hcut : ∀ R : Finset α, R.Nonempty → R ⊂ P →
      ∃ a ∈ R, ∃ b ∈ P, b ∉ R ∧ ok a b) :
    ∃ F : Finset (α × α), Internal P F ∧ Connects F P ∧ F.card + 1 = P.card ∧
      ∀ e ∈ F, ok e.1 e.2 := by
  obtain ⟨r,hr⟩ := hp
  suffices aux : ∀ n : ℕ, ∀ R : Finset α, R.Nonempty → R ⊆ P → P.card ≤ R.card + n →
      ∀ E, Internal R E → Connects E R → E.card + 1 = R.card → (∀ e ∈ E, ok e.1 e.2) →
      ∃ F : Finset (α × α), Internal P F ∧ Connects F P ∧ F.card + 1 = P.card ∧
        ∀ e ∈ F, ok e.1 e.2 by
    refine aux P.card {r} (singleton_nonempty _) (singleton_subset_iff.mpr hr)
      (Nat.le_add_left _ _) ∅ (by simp [Internal]) ?_ (by simp) (by simp)
    intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
  intro n
  induction n with
  | zero =>
    intro R _ hR hn E hI hc hcard hOk
    have eq := eq_of_subset_of_card_le hR (by simpa using hn)
    subst R
    exact ⟨E,hI,hc,hcard,hOk⟩
  | succ n ih =>
    intro R hne hR hn E hI hc hcard hOk
    by_cases h : P ⊆ R
    · have eq := Subset.antisymm hR h
      subst R
      exact ⟨E,hI,hc,hcard,hOk⟩
    obtain ⟨a,ha,b,hb,hbr,ho⟩ := hcut R hne ⟨hR,h⟩
    have hnE : (a,b) ∉ E := fun he => hbr (hI _ he).2
    refine ih (insert b R) (insert_nonempty _ _) (insert_subset hb hR)
      (by rw [card_insert_of_notMem hbr]; omega)
      (insert (a,b) E) (internal_extend hI ha _) (connects_extend hc ha _)
      (by rw [card_insert_of_notMem hnE,card_insert_of_notMem hbr,hcard]) ?_
    intro e he
    rcases mem_insert.mp he with rfl | he'
    · exact ho
    exact hOk e he'

def ShortConnected (P : Finset ℂ) (d : ℝ) : Prop :=
  ∃ E : Finset (ℂ × ℂ), Internal P E ∧ Connects E P ∧ ∀ e ∈ E, ‖e.1-e.2‖ ≤ d

theorem mst_le_of_short {P : Finset ℂ} {d : ℝ} (hp : P.Nonempty)
    (h : ShortConnected P d) : mstLength P ≤ d * (P.card - (1 : ℝ)) := by
  obtain ⟨E,hI,hc,hd⟩ := h
  have hcut : ∀ R : Finset ℂ, R.Nonempty → R ⊂ P →
      ∃ a ∈ R, ∃ b ∈ P, b ∉ R ∧ ‖a-b‖ ≤ d := by
    rintro R ⟨x,hx⟩ ⟨hR,hP⟩
    obtain ⟨y, hy, hn⟩ := not_subset.mp hP
    obtain ⟨a,ha,b,hb,h⟩ := cut_edge (hc _ (hR hx) y hy) hx hn
    rcases h with h | h
    · exact ⟨a,ha,b,(hI (a,b) h).2,hb,hd (a,b) h⟩
    · refine ⟨a,ha,b,(hI (b,a) h).1,hb,?_⟩
      rw [norm_sub_rev]
      exact hd (b,a) h
  obtain ⟨F,hF,hcF,hcard,hshort⟩ := span_of_cuts hp (fun a b => ‖a-b‖ ≤ d) hcut
  apply (mst_le hF hcF).trans
  have hc' : (F.card : ℝ) + 1 = P.card := by exact_mod_cast hcard
  calc
    segLength F ≤ ∑ _e ∈ F, d := sum_le_sum hshort
    _ = d * (P.card - (1:ℝ)) := by rw [sum_const, nsmul_eq_mul, ← hc']; ring

end GP
end

/- GP.Certificate -/

/-! The last network argument in §5, for arbitrary finite families of functions. -/

noncomputable section
open scoped Classical
open Finset
namespace GP
universe u
variable {ι : Type u}

noncomputable def peak (f : ℂ → ℝ) (X : Finset ℂ) : ℝ :=
  if h : X.Nonempty then X.sup' h f else 0

noncomputable def potential (I : Finset ι) (f : ι → ℂ → ℝ) (X : Finset ℂ) : ℝ :=
  ∑ i ∈ I, peak (f i) X

noncomputable def rise (I : Finset ι) (f : ι → ℂ → ℝ) (a b : ℂ) : ℝ :=
  ∑ i ∈ I, max (f i b - f i a) 0

theorem le_peak (f : ℂ → ℝ) {X : Finset ℂ} {x : ℂ} (hx : x ∈ X) :
    f x ≤ peak f X := by
  rw [peak, dite_eq_left (show X.Nonempty from ⟨_, hx⟩)]
  exact Finset.le_sup' f hx

theorem peak_le {f : ℂ → ℝ} {X : Finset ℂ} {s : ℝ} (hne : X.Nonempty)
    (h : ∀ x ∈ X, f x ≤ s) : peak f X ≤ s := by
  rw [peak, dite_eq_left hne]
  exact sup'_le hne f h

theorem potential_mono (I : Finset ι) (f : ι → ℂ → ℝ)
    {X Y : Finset ℂ} (hx : X.Nonempty) (h : X ⊆ Y) :
    potential I f X ≤ potential I f Y :=
  sum_le_sum fun i _ => peak_le hx fun _ ha => le_peak (f i) (h ha)

@[simp] theorem potential_singleton (I : Finset ι) (f : ι → ℂ → ℝ) (z : ℂ) :
    potential I f {z} = ∑ i ∈ I, f i z := by
  simp [potential, peak]

theorem potential_step (I : Finset ι) (f : ι → ℂ → ℝ)
    {R : Finset ℂ} {a : ℂ} (ha : a ∈ R) (b : ℂ) :
    potential I f (insert b R) ≤ potential I f R + rise I f a b := by
  unfold potential rise
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => peak_le (insert_nonempty _ _) ?_
  intro x hx
  rcases mem_insert.mp hx with rfl | h
  · linarith only [le_peak (f i) ha, le_max_left (f i x - f i a) 0]
  · exact le_trans (le_peak (f i) h) (le_add_of_nonneg_right (le_max_right _ _))

/-- An all-networks lower bound. Only one-sided increases are charged. -/
theorem potential_le_steiner {I : Finset ι} {f : ι → ℂ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hlip : ∀ a b, c * rise I f a b ≤ ‖a - b‖)
    {X : Finset ℂ} {r : ℂ} (hr : r ∈ X) :
    c * (potential I f X - ∑ i ∈ I, f i r) ≤ steinerLength X := by
  apply le_steiner
  intro E hE
  let w : ℂ → ℂ → ℝ := fun a b => ‖a-b‖
  let V : Finset ℂ → ℝ := fun R => c * potential I f R
  have step : ∀ R, r ∈ R → ∀ a ∈ R, ∀ b ∉ R, V (insert b R) ≤ V R + w a b := by
    intro R _ a ha b _
    unfold V w
    have h := mul_le_mul_of_nonneg_left (potential_step I f ha b) hc
    rw [mul_add] at h
    exact h.trans (add_le_add_right (hlip a b) _)
  obtain ⟨R,hR,hcst⟩ := grow hE hr w (fun _ _ => norm_nonneg _)
    (fun a b => norm_sub_rev a b) V step
  change c * potential I f R ≤ c * potential I f {r} + segLength E at hcst
  rw [potential_singleton] at hcst
  rw [mul_sub]
  linarith only [hcst, mul_le_mul_of_nonneg_left (potential_mono I f ⟨_,hr⟩ hR) hc]

theorem steiner_nonneg (P : Finset ℂ) : 0 ≤ steinerLength P :=
  le_steiner fun E _ => seg_nonneg E

theorem steiner_mono {P Q : Finset ℂ} (h : P ⊆ Q) :
    steinerLength P ≤ steinerLength Q :=
  le_steiner fun _ hc => steiner_le fun a ha b hb => hc a (h ha) b (h hb)

theorem dist_le_steiner {P : Finset ℂ} {a b : ℂ} (ha : a ∈ P) (hb : b ∈ P) :
    ‖b - a‖ ≤ steinerLength P := by
  let f : Unit → ℂ → ℝ := fun _ z => ‖z-a‖
  have h : ∀ x y, (1:ℝ) * rise {()} f x y ≤ ‖x-y‖ := by
    intro x y
    simp only [rise, sum_singleton, one_mul, f]
    apply max_le _ (norm_nonneg _)
    rw [norm_sub_rev x y]
    apply sub_le_iff_le_add.mpr
    simpa only [dist_eq_norm] using dist_triangle y x a
  have k := potential_le_steiner (by norm_num) h ha
  simp [potential, f] at k
  exact (le_peak (fun z => ‖z-a‖) hb).trans k

end GP
end

/- GP.Marked -/

/-! Marked problem from §§1–2. An eligible carrier is defined by a light cut.
A wire stores its own mark, so that parallel wires are allowed. -/

noncomputable section
open scoped Classical
open Finset
namespace GP

/-- An oriented version of the edge condition on H. -/
def Carrier (P : Finset ℂ) (p q : ℂ) : Prop :=
  p ∈ P ∧ q ∈ P ∧ ∃ A : Finset ℂ, A ⊆ P ∧ p ∈ A ∧ q ∉ A ∧
    ∀ a ∈ A, ∀ b ∈ P, b ∉ A → ‖p-q‖ ≤ ‖a-b‖

def Along (p q x : ℂ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = p + (t : ℂ) * (q-p)

/-- A mark may attach to p itself or along an eligible incident edge. -/
def Foot (P : Finset ℂ) (x p : ℂ) : Prop :=
  p ∈ P ∧ (x = p ∨ ∃ q, Carrier P p q ∧ Along p q x)

def Marked (P X : Finset ℂ) : Prop :=
  ∀ x ∈ X, ∃ p, Foot P x p

inductive Link where
  | base (p q : ℂ)
  | wire (x p : ℂ)

def ends : Link → Option ℂ × Option ℂ
  | .base p q => (some p,some q)
  | .wire _ p => (none,some p)

def bill : Link → ℝ
  | .base p q => ‖p-q‖
  | .wire x p => ‖p-x‖

def allowed (P X : Finset ℂ) : Link → Prop
  | .base p q => p ∈ P ∧ q ∈ P
  | .wire x p => x ∈ X ∧ Foot P x p

def hubSet (P : Finset ℂ) : Finset (Option ℂ) := insert none (P.image some)

def Augments (P X : Finset ℂ) (F : Finset Link) : Prop :=
  (∀ e ∈ F, allowed P X e) ∧ Connects (F.image ends) (hubSet P)

def augLength (P X : Finset ℂ) : ℝ :=
  sInf {l | ∃ F, Augments P X F ∧ l = ∑ e ∈ F, bill e}

def G (P X : Finset ℂ) := mstLength P - augLength P X

def MarkedGP : Prop :=
  ∀ P X : Finset ℂ, X.Nonempty → Marked P X → σ * G P X ≤ steinerLength X

variable {P X : Finset ℂ} {p q : ℂ}

theorem Carrier.ne (h : Carrier P p q) : p ≠ q := by
  obtain ⟨_,_,A,_,hp,hq,_⟩ := h
  rintro rfl
  exact hq hp

theorem Carrier.symm (h : Carrier P p q) : Carrier P q p := by
  obtain ⟨hp,hq,A,hA,hpa,hqa,hcut⟩ := h
  refine ⟨hq,hp,P \ A,sdiff_subset,mem_sdiff.mpr ⟨hq,hqa⟩,
    fun h => (mem_sdiff.mp h).2 hpa,?_⟩
  intro a ha b hb hbn
  have hba : b ∈ A := by
    by_contra h
    exact hbn (mem_sdiff.mpr ⟨hb,h⟩)
  rw [norm_sub_rev q p,norm_sub_rev a b]
  exact hcut b hba a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2

theorem Carrier.le_short (h : Carrier P p q) {d : ℝ} (hc : ShortConnected P d) :
    ‖p-q‖ ≤ d := by
  obtain ⟨hp,hq,A,_,ha,hb,hcut⟩ := h
  obtain ⟨E,hi,he,hd⟩ := hc
  obtain ⟨a,h₁,b,h₂,h⟩ := cut_edge (he p hp q hq) ha hb
  rcases h with h | h
  · exact (hcut a h₁ b (hi (a,b) h).2 h₂).trans (hd (a,b) h)
  · apply (hcut a h₁ b (hi (b,a) h).1 h₂).trans
    rw [norm_sub_rev]
    exact hd (b,a) h

theorem Along.symm {x : ℂ} (h : Along p q x) : Along q p x := by
  obtain ⟨t,ht,ht',rfl⟩ := h
  refine ⟨1-t,by linarith,by linarith,?_⟩
  push_cast
  ring

theorem bill_nonneg (e : Link) : 0 ≤ bill e := by
  cases e <;> exact norm_nonneg _

theorem aug_nonempty (hne : X.Nonempty) (hm : Marked P X) : ∃ F, Augments P X F := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨p,hp⟩ := hm x hx
  let F := insert (Link.wire x p) (P.image (Link.base p))
  refine ⟨F,?_,connects_of_root (r := some p) ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he'
    · exact ⟨hx,hp⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he'
    exact ⟨hp.1,hq⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact reach_edge (Or.inr (mem_image.mpr ⟨.wire x p,mem_insert_self _ _,rfl⟩))
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz'
    exact reach_edge (Or.inl (mem_image.mpr
      ⟨.base p q,mem_insert_of_mem (mem_image_of_mem _ hq),rfl⟩))

theorem le_aug {c : ℝ} (hne : X.Nonempty) (hm : Marked P X)
    (h : ∀ F, Augments P X F → c ≤ ∑ e ∈ F, bill e) : c ≤ augLength P X := by
  obtain ⟨F,hF⟩ := aug_nonempty hne hm
  apply le_csInf (show {l | ∃ T, Augments P X T ∧ l = ∑ e ∈ T, bill e}.Nonempty from
    ⟨_,F,hF,rfl⟩)
  rintro l ⟨T,hT,rfl⟩
  exact h T hT

theorem aug_le {F : Finset Link} (h : Augments P X F) : augLength P X ≤ ∑ e ∈ F, bill e :=
  csInf_le (show BddBelow {l | ∃ T, Augments P X T ∧ l = ∑ e ∈ T, bill e} from
    ⟨0,by rintro l ⟨T,_,rfl⟩; exact sum_nonneg fun e _ => bill_nonneg e⟩) ⟨F,h,rfl⟩

theorem marked_self (P : Finset ℂ) : Marked P P :=
  fun x hx => ⟨x,hx,Or.inl rfl⟩

theorem G_self (hp : P.Nonempty) : G P P = mstLength P := by
  have h : augLength P P = 0 := by
    apply le_antisymm _ (le_aug hp (marked_self P) fun _ _ => sum_nonneg fun e _ => bill_nonneg e)
    let F := P.image (fun p => Link.wire p p)
    have hF : Augments P P F := by
      refine ⟨?_,connects_of_root (r := none) ?_⟩
      · intro e he
        obtain ⟨p, hp, rfl⟩ := mem_image.mp he
        exact ⟨hp,hp,Or.inl rfl⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact .rfl
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz'
        exact reach_edge (Or.inl (mem_image.mpr ⟨.wire p p,mem_image.mpr ⟨p,hp,rfl⟩,rfl⟩))
    apply (aug_le hF).trans
    apply sum_nonpos
    intro e he
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    simp [bill]
  rw [G,h,sub_zero]

theorem of_marked (h : MarkedGP) : GilbertPollak := by
  intro P hP
  have hn : P.Nonempty := card_pos.mp (by omega)
  rw [← G_self hn]
  exact h P P hn (marked_self P)

end GP
end

/- GP.CarrierMotion -/

/-! Persistence of carriers and exclusion of new eligible chords, §4. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Motion

def drift (v : ℂ → ℂ) (t : ℝ) (p : ℂ) := move p (v p) t

def Ties (P : Finset ℂ) (v : ℂ → ℂ) : Prop :=
  ∀ p q a b, Carrier P p q → Carrier P a b → ‖p-q‖ = ‖a-b‖ →
    dot (p-q) (v p-v q) = dot (a-b) (v a-v b)

variable {P : Finset ℂ} {p q : ℂ} {v : ℂ → ℂ}

@[simp] theorem drift_zero (v : ℂ → ℂ) (p : ℂ) : drift v 0 p = p := move_zero _ _

theorem drift_sub (v : ℂ → ℂ) (t : ℝ) (p q : ℂ) :
    drift v t p - drift v t q = move (p-q) (v p - v q) t := move_sub _ _ _ _ _

theorem near_strict (P : Finset ℂ) (v : ℂ → ℂ) (p q : ℂ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ a ∈ P, ∀ b ∈ P, ‖p-q‖ < ‖a-b‖ →
      ‖drift v t p - drift v t q‖ < ‖drift v t a - drift v t b‖ := by
  apply (eventually_all_finite P.finite_toSet).mpr
  intro a _
  apply (eventually_all_finite P.finite_toSet).mpr
  intro b _
  by_cases h : ‖p-q‖ < ‖a-b‖
  · filter_upwards [strict_near h (v p-v q) (v a-v b)] with t ht _
    rwa [drift_sub,drift_sub]
  exact Eventually.of_forall fun _ h' => (h h').elim

theorem near_order (P : Finset ℂ) (v : ℂ → ℂ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ P, ∀ q ∈ P, ∀ a ∈ P, ∀ b ∈ P, ‖p-q‖ < ‖a-b‖ →
      ‖drift v t p - drift v t q‖ < ‖drift v t a - drift v t b‖ := by
  apply (eventually_all_finite P.finite_toSet).mpr
  intro p _
  apply (eventually_all_finite P.finite_toSet).mpr
  exact fun q _ => near_strict P v p q

theorem near_inj (P : Finset ℂ) (v : ℂ → ℂ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Set.InjOn (drift v t) P := by
  filter_upwards [near_order P v] with t ht
  intro a ha b hb h
  by_contra hn
  have e := ht a ha a ha a ha b hb (by rw [sub_self,norm_zero]; exact norm_sub_pos_iff.mpr hn)
  rw [h] at e
  exact lt_irrefl _ e

/-- Pull back a light cut. Strict length gaps survive all sufficiently small
motions, regardless of the first derivatives. -/
theorem no_new_carrier (P : Finset ℂ) (v : ℂ → ℂ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ P, ∀ q ∈ P,
      Carrier (P.image (drift v t)) (drift v t p) (drift v t q) → Carrier P p q := by
  filter_upwards [near_order P v] with t ht
  rintro p hp q hq ⟨_,_,A,_,ha,hb,hcut⟩
  refine ⟨hp,hq,P.filter (fun a => drift v t a ∈ A),filter_subset _ _,
    mem_filter.mpr ⟨hp,ha⟩,fun h => hb (mem_filter.mp h).2,?_⟩
  intro a hA b hB hn
  have nb : drift v t b ∉ A := fun h => hn (mem_filter.mpr ⟨hB,h⟩)
  by_contra! h
  exact (not_lt_of_ge (hcut _ (mem_filter.mp hA).2 _ (mem_image_of_mem _ hB) nb))
    (ht a (mem_filter.mp hA).1 b hB p hp q hq h)

/-- A mark's old edge stays eligible even when equal lengths split. -/
theorem keep_carrier (h : Carrier P p q) (ht : Ties P v)
    (hpq : parallel (p-q) (v p-v q)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Carrier (P.image (drift v t)) (drift v t p) (drift v t q) := by
  obtain ⟨hp,hq,A,hA,ha,hb,hcut⟩ := h
  filter_upwards [near_inj P v,near_strict P v p q] with t hinj hlt
  have hi : A.image (drift v t) ⊆ P.image (drift v t) := image_subset_image hA
  refine ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hq,A.image (drift v t),hi,
    mem_image_of_mem _ ha,?_,?_⟩
  · intro hq'
    obtain ⟨a,haa,he⟩ := mem_image.mp hq'
    exact hb ((hinj (hA haa) hq he) ▸ haa)
  intro u hu w hw hn
  obtain ⟨a,h₁,rfl⟩ := mem_image.mp hu
  obtain ⟨b,h₂,rfl⟩ := mem_image.mp hw
  have h₃ : b ∉ A := fun hba => hn (mem_image_of_mem _ hba)
  rcases (hcut a h₁ b h₂ h₃).eq_or_lt with he | he
  · have hab : Carrier P a b :=
      ⟨hA h₁,h₂,A,hA,h₁,h₃,fun c hc d hd hn' => he.ge.trans (hcut c hc d hd hn')⟩
    have hd := ht p q a b ⟨hp,hq,A,hA,ha,hb,hcut⟩ hab he
    rw [drift_sub,drift_sub]
    exact equal_near he hd (parallel_min he hd hpq) t
  exact (hlt _ (hA h₁) _ h₂ he).le

end GP.Motion
end

/- GP.Join -/

/-! Finite labelled multigraphs. We use a cut description of connectivity,
proved equivalent to the segment graph's reachability. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.K

variable {α ι : Type*} {f : ι → α × α} {S T : Finset ι} {x y z : α}

def J (f : ι → α × α) (S : Finset ι) (x y : α) : Prop :=
  ∀ p : α → Prop, (∀ i ∈ S, p (f i).1 ↔ p (f i).2) → (p x ↔ p y)

@[refl] theorem J.refl (f : ι → α × α) (S : Finset ι) (x : α) : J f S x x :=
  fun _ _ => Iff.rfl

@[symm] theorem J.symm (h : J f S x y) : J f S y x := fun p hp => (h p hp).symm

theorem J.trans (h : J f S x y) (h' : J f S y z) : J f S x z :=
  fun p hp => (h p hp).trans (h' p hp)

theorem J.mono (h : J f S x y) (hs : S ⊆ T) : J f T x y :=
  fun p hp => h p fun i hi => hp i (hs hi)

theorem direct {i : ι} (h : i ∈ S) : J f S (f i).1 (f i).2 := fun _ hp => hp _ h

theorem J.lift (h : J f S x y) {β κ : Type*} {g : κ → β × β}
    {T : Finset κ} (u : α → β)
    (hu : ∀ i ∈ S, J g T (u (f i).1) (u (f i).2)) :
    J g T (u x) (u y) :=
  fun p hp => h (fun a => p (u a)) fun i hi => hu i hi p hp

theorem J.replace (h : J f S x y) {κ : Type*} {g : κ → α × α} {F : Finset κ}
    (hu : ∀ i ∈ S, J g F (f i).1 (f i).2) : J g F x y :=
  h.lift id hu

theorem class_eq : J f S x = J f S y ↔ J f S x y := by
  constructor
  · intro h
    rw [h]
  · intro h
    funext z
    exact propext ⟨h.symm.trans,h.trans⟩

theorem join_iff [DecidableEq α] :
    J f S x y ↔ (graph (S.image f)).Reachable x y := by
  constructor
  · intro h
    have he : ∀ i ∈ S, (graph (S.image f)).Reachable (f i).1 (f i).2 :=
      fun i hi => reach_edge (Or.inl (by simpa using mem_image_of_mem f hi))
    exact (h (fun a => (graph (S.image f)).Reachable x a)
      (fun i hi => ⟨fun h' => h'.trans (he i hi),fun h' => h'.trans (he i hi).symm⟩)).mp .rfl
  · rintro ⟨p⟩
    induction p with
    | nil => exact J.refl _ _ _
    | @cons a b c ha _ ih =>
      apply J.trans _ ih
      rcases (adj_iff.mp ha).1 with h | h
      · obtain ⟨i,hi,hf⟩ := mem_image.mp h
        have hi' := direct (f := f) hi
        rwa [hf] at hi'
      · obtain ⟨i,hi,hf⟩ := mem_image.mp h
        have hi' := (direct (f := f) hi).symm
        rwa [hf] at hi'

def Same (f : ι → α × α) (S T : Finset ι) : Prop :=
  ∀ x y, J f S x y ↔ J f T x y

theorem Same.refl (f : ι → α × α) (S : Finset ι) : Same f S S := fun _ _ => Iff.rfl

theorem Same.symm (h : Same f S T) : Same f T S := fun x y => (h x y).symm

theorem Same.trans {U : Finset ι} (h : Same f S T) (h' : Same f T U) : Same f S U :=
  fun x y => (h x y).trans (h' x y)

theorem same_of_replace (hst : S ⊆ T)
    (h : ∀ i ∈ T, J f S (f i).1 (f i).2) : Same f S T :=
  fun _ _ => ⟨fun j => j.mono hst, fun j => j.replace h⟩

theorem same_insert [DecidableEq ι] {i : ι} (h : J f S (f i).1 (f i).2) :
    Same f S (insert i S) := by
  apply same_of_replace (subset_insert _ _)
  intro j hj
  rcases mem_insert.mp hj with rfl | h'
  · exact h
  exact direct h'

theorem Same.push [DecidableEq ι] (h : Same f S T) (i : ι) :
    Same f (insert i S) (insert i T) := by
  have aux : ∀ {A B}, Same f A B → ∀ j ∈ insert i A, J f (insert i B) (f j).1 (f j).2 := by
    intro A B ha j hj
    rcases mem_insert.mp hj with rfl | h'
    · exact direct (mem_insert_self _ _)
    exact ((ha _ _).mp (direct h')).mono (subset_insert _ _)
  exact fun _ _ => ⟨fun j => j.replace (aux h),fun j => j.replace (aux h.symm)⟩

def Inside (f : ι → α × α) (V : Finset α) (S : Finset ι) : Prop :=
  ∀ i ∈ S, (f i).1 ∈ V ∧ (f i).2 ∈ V

def Spans (f : ι → α × α) (V : Finset α) (S : Finset ι) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, J f S x y

theorem spans_iff [DecidableEq α] {V : Finset α} :
    Spans f V S ↔ Connects (S.image f) V := by
  simp only [Spans,Connects,join_iff]

theorem pair_spans {V : Finset α} {E : Finset (α × α)} :
    Spans id V E ↔ Connects E V := by rw [spans_iff,image_id]

theorem Spans.mono {V : Finset α} (h : Spans f V S) (h' : S ⊆ T) : Spans f V T :=
  fun x hx y hy => (h x hx y hy).mono h'

theorem Inside.mono {V : Finset α} (h : Inside f V S) (h' : T ⊆ S) : Inside f V T :=
  fun i hi => h i (h' hi)

end GP.K
end

/- GP.Components -/

/-! Elementary component counting for labelled multigraphs. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.K

variable {α ι : Type*} {f : ι → α × α} {S T : Finset ι} {V : Finset α}

/-- Refining a partition can only increase the number of labels. -/
theorem card_labels_le {β γ : Type*} [DecidableEq β] [DecidableEq γ] {l : α → β} {r : α → γ}
    (V : Finset α) (h : ∀ x ∈ V, ∀ y ∈ V, l x = l y → r x = r y) :
    (V.image r).card ≤ (V.image l).card := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x V hx ih =>
    rw [image_insert,image_insert]
    have ih' := ih fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    by_cases hl : l x ∈ V.image l
    · have hr : r x ∈ V.image r := by
        obtain ⟨y,hy,hxy⟩ := mem_image.mp hl
        exact mem_image.mpr ⟨y,hy,h y (mem_insert_of_mem hy) x (mem_insert_self _ _) hxy⟩
      rw [insert_eq_of_mem hr,insert_eq_of_mem hl]
      exact ih'
    rw [card_insert_of_notMem hl]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ih' 1)

theorem card_labels_eq {β γ : Type*} [DecidableEq β] [DecidableEq γ] {l : α → β} {r : α → γ}
    (V : Finset α) (h : ∀ x ∈ V, ∀ y ∈ V, l x = l y ↔ r x = r y) :
    (V.image r).card = (V.image l).card :=
  le_antisymm (card_labels_le V (fun x hx y hy => (h x hx y hy).mp))
    (card_labels_le V (fun x hx y hy => (h x hx y hy).mpr))

def count (f : ι → α × α) (V : Finset α) (S : Finset ι) : ℕ :=
  (V.image (J f S)).card

theorem Same.count_eq (h : Same f S T) (V : Finset α) : count f V S = count f V T := by
  unfold count
  apply card_labels_eq
  intro x _ y _
  rw [class_eq,class_eq]
  exact (h x y).symm

theorem count_mono {V : Finset α} (h : S ⊆ T) : count f V T ≤ count f V S := by
  unfold count
  apply card_labels_le
  intro x _ y _
  rw [class_eq,class_eq]
  exact fun ha => ha.mono h

theorem count_empty (f : ι → α × α) (V : Finset α) : count f V ∅ = V.card := by
  apply card_image_of_injOn
  intro x _ y _ h
  have j := class_eq.mp h
  exact (j (fun a => x = a) (by simp)).mp rfl

theorem Spans.count_one (h : Spans f V S) (hne : V.Nonempty) : count f V S = 1 := by
  obtain ⟨x,hx⟩ := hne
  have eq : V.image (J f S) = {J f S x} := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (class_eq.mpr (h z hz x hx))
    · intro hy
      rw [mem_singleton.mp hy]
      exact mem_image_of_mem _ hx
  rw [count,eq,card_singleton]

def squashed (f : ι → α × α) (S : Finset ι) (i : ι) (x : α) : α → Prop :=
  if J f S x (f i).2 then J f S (f i).1 else J f S x

variable [DecidableEq ι]

theorem squash_iff (i : ι) (x y : α) :
    squashed f S i x = squashed f S i y ↔ J f (insert i S) x y := by
  have hi : J f (insert i S) (f i).1 (f i).2 := direct (mem_insert_self _ _)
  have lift : ∀ {a b}, J f S a b → J f (insert i S) a b := fun h => h.mono (subset_insert _ _)
  constructor
  · unfold squashed
    split_ifs with hx hy hy
    · intro _; exact (lift hx).trans (lift hy).symm
    · intro h; exact (lift hx).trans (hi.symm.trans (lift (class_eq.mp h)))
    · intro h; exact (lift (class_eq.mp h)).trans (hi.trans (lift hy).symm)
    · exact fun h => lift (class_eq.mp h)
  · intro h
    apply (h (fun a => squashed f S i x = squashed f S i a) ?_).mp rfl
    intro j hj
    suffices he : squashed f S i (f j).1 = squashed f S i (f j).2 by simp only [he]
    rcases mem_insert.mp hj with rfl | hj'
    · unfold squashed
      rw [ite_eq_left (J.refl _ _ _)]
      split
      · rfl
      · rfl
    have he := class_eq.mpr (direct (f := f) hj')
    simp only [squashed,he]

theorem count_insert_drop {i : ι} (ha : (f i).1 ∈ V) (hb : (f i).2 ∈ V)
    (hne : ¬ J f S (f i).1 (f i).2) :
    count f V (insert i S) + 1 = count f V S := by
  have eq : count f V (insert i S) = (V.image (squashed f S i)).card := by
    unfold count
    apply card_labels_eq
    intro x _ y _
    exact (squash_iff _ _ _).trans class_eq.symm
  have hv : V.image (squashed f S i) = (V.image (J f S)).erase (J f S (f i).2) := by
    ext p
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      unfold squashed
      split
      · exact mem_erase.mpr ⟨fun h => hne (class_eq.mp h),mem_image_of_mem _ ha⟩
      · rename_i hn
        exact mem_erase.mpr ⟨fun h => hn (class_eq.mp h),mem_image_of_mem _ hx⟩
    · intro h
      obtain ⟨hn,hm⟩ := mem_erase.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨x,hx,ite_eq_right (fun h' => hn (class_eq.mpr h'))⟩
  rw [eq,hv,count]
  exact card_erase_add_one (mem_image_of_mem _ hb)

theorem drop_at_most (f : ι → α × α) {S T : Finset ι} (hin : Inside f V T)
    (h : S ⊆ T) : count f V S ≤ count f V T + (T \ S).card := by
  suffices aux : ∀ F : Finset ι, Inside f V F →
      count f V S ≤ count f V (S ∪ F) + F.card by
    have h' := aux (T \ S) (hin.mono sdiff_subset)
    rwa [union_sdiff_of_subset h] at h'
  intro F
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hn ih =>
    intro hi
    have h' := ih (hi.mono (subset_insert _ _))
    obtain ⟨ha,hb⟩ := hi i (mem_insert_self _ _)
    rw [union_insert,card_insert_of_notMem hn]
    by_cases he : J f (S ∪ F) (f i).1 (f i).2
    · rw [← (same_insert he).count_eq V]
      omega
    have hd := count_insert_drop ha hb he
    omega

end GP.K
end

/- GP.Kruskal -/

/-! Greedy forests simultaneously minimize for all weights sorted by
a given key. Loops and parallel edges are allowed. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.K

variable {α ι β : Type*}

def level (S : Finset ι) (w : ι → ℝ) (t : ℝ) := S.filter (fun i => w i ≤ t)

def Full (f : ι → α × α) (V : Finset α) (E A : Finset ι) : Prop :=
  Same f A E ∧ count f V E + A.card = V.card

def Greedy (f : ι → α × α) (V : Finset α) (E A : Finset ι) (w : ι → ℝ) : Prop :=
  A ⊆ E ∧ Full f V E A ∧ ∀ t : ℝ, Full f V (level E w t) (level A w t)

def Sorted [LE β] (E : Finset ι) (k : ι → β) (w : ι → ℝ) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, k i ≤ k j → w i ≤ w j

variable {f : ι → α × α} {V : Finset α} {E A B : Finset ι} {w : ι → ℝ}

theorem level_mem {i : ι} {t : ℝ} : i ∈ level E w t ↔ i ∈ E ∧ w i ≤ t := mem_filter

theorem level_mono (h : A ⊆ E) (w : ι → ℝ) (t : ℝ) : level A w t ⊆ level E w t :=
  filter_subset_filter _ h

theorem level_subset (A : Finset ι) (w : ι → ℝ) (t : ℝ) : level A w t ⊆ A := filter_subset _ _

theorem level_all {t : ℝ} (h : ∀ i ∈ A, w i ≤ t) : level A w t = A := filter_eq_self.mpr h

theorem Full.spans (h : Full f V E A) (hs : Spans f V E) : Spans f V A :=
  fun _ hx _ hy => (h.1 _ _).mpr (hs _ hx _ hy)

theorem Greedy.spans (h : Greedy f V E A w) (hs : Spans f V E) : Spans f V A :=
  h.2.1.spans hs

theorem Greedy.card (h : Greedy f V E A w) (hs : Spans f V E) (hv : V.Nonempty) :
    A.card + 1 = V.card := by
  have he := h.2.1.2
  rw [hs.count_one hv] at he
  omega

variable [DecidableEq ι]

theorem extend_full {i : ι} (hne : i ∉ E)
    (hi : (f i).1 ∈ V ∧ (f i).2 ∈ V) (h : Full f V E A) (ha : A ⊆ E) :
    ∃ B, A ⊆ B ∧ B ⊆ insert i A ∧ Full f V (insert i E) B := by
  by_cases hj : J f E (f i).1 (f i).2
  · have h' := same_insert hj
    exact ⟨A,Subset.rfl,subset_insert _ _,h.1.trans h',by rw [← h'.count_eq V]; exact h.2⟩
  · have hd := count_insert_drop hi.1 hi.2 hj
    have hn : i ∉ A := fun h' => hne (ha h')
    refine ⟨insert i A,subset_insert _ _,Subset.rfl,h.1.push i,?_⟩
    rw [card_insert_of_notMem hn]
    have he := h.2
    omega

theorem greedy [LinearOrder β] (k : ι → β) (hi : Inside f V E) :
    ∃ A, A ⊆ E ∧ Full f V E A ∧ ∀ w, Sorted E k w → Greedy f V E A w := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · have h : Full f V ∅ ∅ := ⟨Same.refl _ _,by simp [count_empty]⟩
      exact ⟨∅,Subset.rfl,h,fun w _ => ⟨Subset.rfl,h,by simp [level,h]⟩⟩
    obtain ⟨i,hiE,hmax⟩ := exists_max_image E k hne
    obtain ⟨A,ha,hfull,hg⟩ := ih _ (erase_ssubset hiE) (hi.mono (erase_subset i E))
    obtain ⟨B,h₁,h₂,hb⟩ := extend_full (notMem_erase i E) (hi i hiE) hfull ha
    rw [insert_erase hiE] at hb
    have haE : A ⊆ E := ha.trans (erase_subset _ _)
    have hbE := h₂.trans (insert_subset hiE haE)
    refine ⟨B,hbE,hb,fun w hw => ⟨hbE,hb,?_⟩⟩
    intro t
    by_cases ht : w i ≤ t
    · have hall : ∀ j ∈ E, w j ≤ t :=
        fun j hj => (hw j hj i hiE (hmax j hj)).trans ht
      rw [level_all hall,level_all (fun j hj => hall j (hbE hj))]
      exact hb
    have heq : level E w t = level (E.erase i) w t := by
      ext j
      simp only [level_mem,mem_erase]
      exact ⟨fun h => ⟨⟨by rintro rfl; exact ht h.2,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    have beq : level B w t = level A w t := by
      apply Subset.antisymm _ (level_mono h₁ _ _)
      intro j hj
      obtain ⟨h₃,h₄⟩ := level_mem.mp hj
      rcases mem_insert.mp (h₂ h₃) with rfl | hj'
      · exact (ht h₄).elim
      exact level_mem.mpr ⟨hj',h₄⟩
    rw [heq,beq]
    exact (hg w (fun a ha b hb => hw a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))).2.2 t

theorem greedy_for (w : ι → ℝ) (hi : Inside f V E) : ∃ A, Greedy f V E A w := by
  obtain ⟨A,_,_,h⟩ := greedy w hi
  exact ⟨A,h w (fun _ _ _ _ hle => hle)⟩

def heavy (E : Finset ι) (w : ι → ℝ) (t : ℝ) := E \ level E w t

theorem Greedy.tail (h : Greedy f V E A w) (t : ℝ) :
    (heavy A w t).card + count f V E = count f V (level E w t) := by
  have hc := card_sdiff_add_card_eq_card (level_subset A w t)
  have h₁ := h.2.1.2
  have h₂ := (h.2.2 t).2
  unfold heavy
  omega

theorem tail_lower (hi : Inside f V E) (hb : B ⊆ E) (hs : Spans f V B)
    (hv : V.Nonempty) (w : ι → ℝ) (t : ℝ) :
    count f V (level E w t) ≤ (heavy B w t).card + 1 := by
  have h := drop_at_most f (hi.mono hb) (level_subset B w t)
  rw [hs.count_one hv,add_comm] at h
  exact (count_mono (level_mono hb w t)).trans h

theorem Greedy.tail_le (h : Greedy f V E A w) (hi : Inside f V E)
    (hb : B ⊆ E) (hs : Spans f V B) (hv : V.Nonempty) (t : ℝ) :
    (heavy A w t).card ≤ (heavy B w t).card := by
  have ha := h.tail t
  rw [(hs.mono hb).count_one hv] at ha
  have hl := tail_lower hi hb hs hv w t
  omega

end GP.K
end

/- GP.Layers -/

/-! Finite layer integration. For a finite set of breakpoints only a positive
linear functional exact on its step functions is needed. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.K

def pulse (r t : ℝ) : ℝ := if t < r then 1 else 0
abbrev Functional := (ℝ → ℝ) →ₗ[ℝ] ℝ

structure ExactOn (S : Finset ℝ) (L : Functional) : Prop where
  mono : ∀ {f g : ℝ → ℝ}, (∀ t : ℝ, 0 ≤ t → (∃ s ∈ S, t < s) → f t ≤ g t) → L f ≤ L g
  pulse_eq : ∀ r ∈ S, L (pulse r) = r

theorem ExactOn.congr {S : Finset ℝ} {L : Functional} (h : ExactOn S L)
    {f g : ℝ → ℝ} (he : ∀ t : ℝ, 0 ≤ t → (∃ s ∈ S, t < s) → f t = g t) :
    L f = L g :=
  le_antisymm (h.mono fun t ht hs => (he t ht hs).le)
    (h.mono fun t ht hs => (he t ht hs).ge)

theorem exact_exists (S : Finset ℝ) (hn : ∀ r ∈ S, 0 ≤ r) : ∃ L, ExactOn S L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0,fun _ => le_rfl,by simp⟩
    let r := S.max' hne
    have hr : r ∈ S := S.max'_mem hne
    have hmax : ∀ s ∈ S, s ≤ r := fun s hs => le_max' S s hs
    let T := S.erase r
    have ht : T ⊆ S := erase_subset _ _
    obtain ⟨L,hL⟩ := ih T (erase_ssubset hr) fun s hs => hn s (ht hs)
    let m := (insert 0 T).max' (insert_nonempty 0 T)
    have hm : m ∈ insert 0 T := max'_mem _ _
    have m0 : 0 ≤ m := le_max' _ _ (mem_insert_self 0 T)
    have top : ∀ s ∈ T, s ≤ m := fun s hs => le_max' _ s (mem_insert_of_mem hs)
    have mr : m ≤ r := by
      rcases mem_insert.mp hm with h | h
      · rw [h]; exact hn _ hr
      exact hmax _ (ht h)
    have em : L (pulse m) = m := by
      rcases mem_insert.mp hm with h | h
      · rw [h,← map_zero L]
        apply hL.congr
        intro t h0 _
        simp [pulse,not_lt.mpr h0]
      exact hL.pulse_eq _ h
    have er : L (pulse r) = m := by
      apply Eq.trans _ em
      apply hL.congr
      rintro t _ ⟨s,hs,hst⟩
      have htm := lt_of_lt_of_le hst (top _ hs)
      simp [pulse,htm,htm.trans_le mr]
    let M : Functional := L + (r-m) • (LinearMap.proj m : Functional)
    have formula : ∀ g, M g = L g + (r-m)*g m := fun _ => by
      simp [M,LinearMap.proj_apply]
    refine ⟨M,?_,?_⟩
    · intro f g hfg
      rw [formula,formula]
      refine add_le_add (hL.mono ?_) ?_
      · rintro t h0 ⟨s,hs,hts⟩
        exact hfg t h0 ⟨s,ht hs,hts⟩
      · rcases mr.eq_or_lt with he | he
        · simp [he]
        exact mul_le_mul_of_nonneg_left (hfg m m0 ⟨r,hr,he⟩) (sub_nonneg.mpr mr)
    · intro s hs
      rw [formula]
      by_cases he : s = r
      · rw [he,er]
        rcases mr.eq_or_lt with h | h
        · simp [h]
        simp [pulse,h]
      have hst : s ∈ T := mem_erase.mpr ⟨he,hs⟩
      rw [hL.pulse_eq s hst]
      simp [pulse,not_lt.mpr (top s hst)]

variable {α ι : Type*} [DecidableEq ι]
variable {f : ι → α × α} {V : Finset α} {E A B : Finset ι} {w : ι → ℝ}

def tailFn (A : Finset ι) (w : ι → ℝ) (t : ℝ) : ℝ := (heavy A w t).card

theorem tail_sum (A : Finset ι) (w : ι → ℝ) :
    tailFn A w = ∑ i ∈ A, pulse (w i) := by
  funext t
  rw [Finset.sum_apply t A (fun i => pulse (w i))]
  simp only [tailFn,heavy,level,← filter_not,not_le,pulse,sum_boole]

theorem ExactOn.integrate {S : Finset ℝ} {L : Functional} (h : ExactOn S L)
    (ha : ∀ i ∈ A, w i ∈ S) : L (tailFn A w) = ∑ i ∈ A, w i := by
  rw [tail_sum,map_sum]
  exact sum_congr rfl fun i hi => h.pulse_eq _ (ha i hi)

theorem Greedy.minimal (h : Greedy f V E A w) (hi : Inside f V E)
    (hn : ∀ i ∈ E, 0 ≤ w i) (hb : B ⊆ E) (hs : Spans f V B) (hv : V.Nonempty) :
    ∑ i ∈ A, w i ≤ ∑ i ∈ B, w i := by
  obtain ⟨L,hL⟩ := exact_exists (E.image w) (by
    intro r hr
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hr
    exact hn i hi')
  rw [← hL.integrate (A := A) (w := w) (fun i hi' => mem_image_of_mem _ (h.1 hi')),
    ← hL.integrate (A := B) (w := w) (fun i hi' => mem_image_of_mem _ (hb hi'))]
  exact hL.mono fun t _ _ => Nat.cast_le.mpr (h.tail_le hi hb hs hv t)

theorem Greedy.integral {S : Finset ℝ} {L : Functional} (h : Greedy f V E A w)
    (hL : ExactOn S L) (he : ∀ i ∈ E, w i ∈ S) (hc : Spans f V E) (hv : V.Nonempty) :
    ∑ i ∈ A, w i = L (fun t => (count f V (level E w t) : ℝ) - 1) := by
  rw [← hL.integrate (A := A) (w := w) (fun i hi => he i (h.1 hi))]
  congr 1
  funext t
  have heq := h.tail t
  rw [hc.count_one hv] at heq
  simp only [tailFn,← heq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

end GP.K
end

/- GP.Debit -/

/-! A lower certificate for the extra-vertex network. -/
noncomputable section
open scoped Classical
open Finset
namespace GP

theorem sum_image_charge {α β : Type*} [DecidableEq β] (F : Finset α)
    (f : α → β) (c : β → ℝ) (w : α → ℝ) (nw : ∀ e, 0 ≤ w e)
    (h : ∀ e ∈ F, c (f e) ≤ w e) :
    ∑ i ∈ F.image f, c i ≤ ∑ e ∈ F, w e := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert e F hn ih =>
    rw [image_insert,sum_insert hn]
    have hr := ih fun a ha => h a (mem_insert_of_mem ha)
    by_cases he : f e ∈ F.image f
    · rw [insert_eq_of_mem he]
      exact hr.trans (le_add_of_nonneg_left (nw e))
    rw [sum_insert he]
    exact add_le_add (h e (mem_insert_self _ _)) hr

/-- Each vertex can independently claim up to the cost of its cheapest
incident link. The hub is the root and has no claim. -/
theorem debit_le_aug {P X : Finset ℂ} (hne : X.Nonempty) (hm : Marked P X)
    (d : ℂ → ℝ)
    (base : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → d p ≤ ‖p-q‖)
    (wire : ∀ x ∈ X, ∀ p, Foot P x p → d p ≤ ‖p-x‖) :
    ∑ p ∈ P, d p ≤ augLength P X := by
  let c : Option ℂ → ℝ
    | none => 0
    | some p => max (d p) 0
  let w := fun a b : Option ℂ => if a = b then (0:ℝ) else max (c a) (c b)
  let V : Finset (Option ℂ) → ℝ := fun R => ∑ z ∈ R, c z
  have cn : ∀ z, 0 ≤ c z := by
    intro z
    cases z
    · exact le_rfl
    exact le_max_right _ _
  have wn : ∀ a b, 0 ≤ w a b := by
    intro a b
    unfold w
    split
    · exact le_rfl
    exact (cn a).trans (le_max_left _ _)
  have ws : ∀ a b, w a b = w b a := by
    intro a b
    unfold w
    by_cases h : a = b
    · subst a; rfl
    simp only [h,Ne.symm h,ite_false,max_comm]
  have step : ∀ R, none ∈ R → ∀ a ∈ R, ∀ b ∉ R, V (insert b R) ≤ V R + w a b := by
    intro R _ a ha b hb
    have hab : a ≠ b := by rintro rfl; exact hb ha
    unfold V w
    rw [sum_insert hb, ite_eq_right hab, add_comm]
    exact add_le_add_right (le_max_right _ _) _
  apply le_aug hne hm
  intro F hF
  obtain ⟨R,hR,hc⟩ := grow hF.2 (mem_insert_self none _) w wn ws V step
  have hz : V {none} = 0 := by simp [V,c]
  rw [hz,zero_add] at hc
  have hv : ∑ p ∈ P, d p ≤ V R := by
    calc
      _ ≤ ∑ z ∈ P.image some, c z := by
        rw [sum_image (fun _ _ _ _ h => Option.some.inj h)]
        exact sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ V R := sum_le_sum_of_subset_of_nonneg
        (fun _ hz' => hR (mem_insert_of_mem hz')) (fun z _ _ => cn z)
  apply hv.trans (hc.trans _)
  apply sum_image_charge F ends (fun e => w e.1 e.2) bill bill_nonneg
  intro e he
  have ha := hF.1 e he
  cases e with
  | base p q =>
    obtain ⟨hp,hq⟩ := ha
    by_cases h : p = q
    · subst q; simp [ends,w,bill]
    have hq' := base q hq p hp (Ne.symm h)
    rw [norm_sub_rev q p] at hq'
    simp only [ends,w,Option.some.injEq,h, ite_false,c,bill]
    exact max_le (max_le (base p hp q hq h) (norm_nonneg _)) (max_le hq' (norm_nonneg _))
  | wire x p =>
    obtain ⟨hx,hp⟩ := ha
    simp only [ends,w,reduceCtorEq,ite_false,c,bill]
    exact max_le (norm_nonneg _) (max_le (wire x hx p hp) (norm_nonneg _))

end GP
end

/- GP.Transport -/

/-! Transport of segment networks and the MST under a change of coordinates. -/
noncomputable section
open scoped Classical
open Finset
namespace GP

abbrev Edge := ℂ × ℂ
def pushPair {α β : Type*} (u : α → β) (e : α × α) : β × β := (u e.1,u e.2)
def distCost (u : ℂ → ℂ) (e : Edge) : ℝ := ‖u e.1 - u e.2‖
def len (e : Edge) : ℝ := ‖e.1-e.2‖

theorem connects_image {α β : Type*} [DecidableEq β] (u : α → β) {P : Finset α}
    {E : Finset (α × α)} (h : Connects E P) :
    Connects (E.image (pushPair u)) (P.image u) := by
  rw [← K.pair_spans] at h ⊢
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  apply (h a ha b hb).lift u
  intro e he
  exact K.direct (f := id) (mem_image_of_mem (pushPair u) he)

theorem internal_image {α β : Type*} [DecidableEq β] (u : α → β) {P : Finset α}
    {E : Finset (α × α)} (h : Internal P E) :
    Internal (P.image u) (E.image (pushPair u)) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  exact ⟨mem_image_of_mem _ (h a ha).1,mem_image_of_mem _ (h a ha).2⟩

theorem seg_image_le (u : ℂ → ℂ) (E : Finset Edge) :
    segLength (E.image (pushPair u)) ≤ ∑ e ∈ E, distCost u e :=
  sum_image_charge E (pushPair u) len (distCost u) (fun _ => norm_nonneg _) (fun _ _ => le_rfl)

theorem steiner_image_le {P : Finset ℂ} {E : Finset Edge} (u : ℂ → ℂ) (h : Connects E P) :
    steinerLength (P.image u) ≤ ∑ e ∈ E, distCost u e :=
  (steiner_le (connects_image u h)).trans (seg_image_le u E)

theorem le_mst {P : Finset ℂ} {c : ℝ}
    (h : ∀ E, Internal P E → Connects E P → c ≤ segLength E) : c ≤ mstLength P := by
  have hn : {l | ∃ E, Internal P E ∧ Connects E P ∧ l = segLength E}.Nonempty :=
    ⟨_,P ×ˢ P,(fun _ he => mem_product.mp he),complete_connects P,rfl⟩
  apply le_csInf hn
  rintro l ⟨E,hi,hc,rfl⟩
  exact h E hi hc

theorem mst_nonneg (P : Finset ℂ) : 0 ≤ mstLength P :=
  le_mst fun _ _ _ => seg_nonneg _

theorem steiner_le_mst (P : Finset ℂ) : steinerLength P ≤ mstLength P :=
  le_mst fun _ _ hc => steiner_le hc

namespace K

theorem all_inside (P : Finset ℂ) : Inside id P (P ×ˢ P) :=
  fun _ h => mem_product.mp h

theorem all_span (P : Finset ℂ) : Spans id P (P ×ˢ P) :=
  pair_spans.mpr (complete_connects P)

variable {P : Finset ℂ} {A : Finset Edge} {u : ℂ → ℂ}

theorem Greedy.mst_image (ha : Greedy id P (P ×ˢ P) A (distCost u))
    (hp : P.Nonempty) (hu : Set.InjOn u P) :
    mstLength (P.image u) = ∑ e ∈ A, distCost u e := by
  have hi : Internal P A := fun _ he => mem_product.mp (ha.1 he)
  have hc : Connects A P := pair_spans.mp (ha.spans (all_span P))
  refine le_antisymm ((mst_le (internal_image u hi) (connects_image u hc)).trans
    (seg_image_le u A)) ?_
  apply le_mst
  intro E hI hC
  let r := Function.invFunOn u (P : Set ℂ)
  have inv : ∀ z ∈ P, r (u z) = z := fun _ hz => hu.leftInvOn_invFunOn hz
  have eq : (P.image u).image r = P := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      rwa [inv x hx]
    · intro hz
      exact mem_image.mpr ⟨_,mem_image_of_mem _ hz,inv z hz⟩
  have a := internal_image r hI
  have b := connects_image r hC
  rw [eq] at a b
  have he : E.image (pushPair r) ⊆ P ×ˢ P := fun _ he => mem_product.mpr (a _ he)
  refine (ha.minimal (all_inside P) (fun _ _ => norm_nonneg _) he (pair_spans.mpr b) hp).trans ?_
  apply sum_image_charge E (pushPair r) (distCost u) len (fun _ => norm_nonneg _)
  intro e he'
  have re : ∀ z ∈ P.image u, u (r z) = z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [inv x hx]
  simp only [distCost,pushPair,re e.1 (hI _ he').1,re e.2 (hI _ he').2,len,le_refl]

theorem Greedy.mst (ha : Greedy id P (P ×ˢ P) A len) (hp : P.Nonempty) :
    mstLength P = ∑ e ∈ A, len e := by
  have he := Greedy.mst_image (u := id) ha hp (fun _ _ _ _ h => h)
  rwa [image_id] at he

theorem mst_attained (hp : P.Nonempty) :
    ∃ A, Internal P A ∧ Connects A P ∧ A.card + 1 = P.card ∧ segLength A = mstLength P := by
  obtain ⟨A,ha⟩ := greedy_for len (all_inside P)
  exact ⟨A,fun _ h => mem_product.mp (ha.1 h),pair_spans.mp (ha.spans (all_span P)),
    ha.card (all_span P) hp,(ha.mst hp).symm⟩

end K
end GP
end

/- GP.CommonTree -/

/-! §4: one actual minimum spanning tree (in old vertex labels) for
both signs of a small linear motion. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP

def H (P : Finset ℂ) : Finset Edge := (P ×ˢ P).filter (fun e => Carrier P e.1 e.2)
theorem mem_H {P : Finset ℂ} {a : Edge} : a ∈ H P ↔ Carrier P a.1 a.2 :=
  ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h⟩⟩

theorem H_subset (P : Finset ℂ) : H P ⊆ P ×ˢ P := filter_subset _ _

namespace K

variable {P : Finset ℂ} {E A : Finset Edge} {w : Edge → ℝ}

def Respects (P : Finset ℂ) (w : Edge → ℝ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
    ‖a-b‖ < ‖c-d‖ → w (a,b) < w (c,d)

theorem cut_min (h : Respects P w) (p : ℂ → Prop)
    {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) (h₁ : p x) (h₂ : ¬p y) :
    ∃ e ∈ H P, p e.1 ∧ ¬p e.2 ∧ w e ≤ w (x,y) := by
  let T := (P ×ˢ P).filter (fun e => p e.1 ∧ ¬p e.2)
  have hxy : (x,y) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h₁,h₂⟩
  obtain ⟨⟨a,b⟩,he,hmin⟩ := exists_min_image T w ⟨_,hxy⟩
  obtain ⟨hab,hpa,hpb⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  refine ⟨(a,b),mem_H.mpr ⟨ha,hb,P.filter p,filter_subset _ _,mem_filter.mpr ⟨ha,hpa⟩,
    fun h' => hpb (mem_filter.mp h').2,?_⟩,hpa,hpb,hmin _ hxy⟩
  intro c hc d hd hn
  obtain ⟨hc',pc⟩ := mem_filter.mp hc
  have pd : ¬p d := fun hp => hn (mem_filter.mpr ⟨hd,hp⟩)
  have hm := hmin (c,d) (mem_filter.mpr ⟨mem_product.mpr ⟨hc',hd⟩,pc,pd⟩)
  by_contra! hl
  exact (not_lt_of_ge hm) (h c hc' d hd _ ha _ hb hl)

theorem cover_level (h : Respects P w) (t : ℝ) :
    Same id (level (H P) w t) (level (P ×ˢ P) w t) := by
  apply same_of_replace (level_mono (H_subset P) w t)
  rintro ⟨x,y⟩ he
  obtain ⟨ha,hb⟩ := level_mem.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp ha
  intro p hp
  change p x ↔ p y
  constructor
  · intro px
    by_contra py
    obtain ⟨e,hE,pe,pne,hw⟩ := cut_min h p hx hy px py
    exact pne ((hp e (level_mem.mpr ⟨hE,hw.trans hb⟩)).mp pe)
  · intro py
    by_contra px
    obtain ⟨e,hE,pe,pne,hw⟩ := cut_min h (fun z => ¬p z) hx hy px (not_not.mpr py)
    exact pne (fun h' => pe ((hp e (level_mem.mpr ⟨hE,hw.trans hb⟩)).mpr h'))

theorem cover_all (P : Finset ℂ) : Same id (H P) (P ×ˢ P) := by
  have h : Respects P len := fun _ _ _ _ _ _ _ _ h' => h'
  rcases (P ×ˢ P).eq_empty_or_nonempty with he | hne
  · have ha := H_subset P
    rw [he] at ha
    rw [subset_empty.mp ha, he]
    exact Same.refl _ _
  obtain ⟨e,_,hmax⟩ := exists_max_image _ len hne
  have he := cover_level h (len e)
  rwa [level_all hmax,level_all (fun i hi => hmax i (H_subset P hi))] at he

theorem Full.enlarge {ι α : Type*} {f : ι → α × α} {V : Finset α} {E F A : Finset ι}
    (h : Full f V E A) (hc : Same f E F) : Full f V F A :=
  ⟨h.1.trans hc,by rw [← hc.count_eq V]; exact h.2⟩

theorem Greedy.from_H (ha : Greedy id P (H P) A w) (h : Respects P w) :
    Greedy id P (P ×ˢ P) A w :=
  ⟨ha.1.trans (H_subset _),ha.2.1.enlarge (cover_all _),
    fun t => (ha.2.2 t).enlarge (cover_level h t)⟩

end K

namespace Motion
open K
def displacement (v : ℂ → ℂ) (e : Edge) : ℂ := v e.1 - v e.2
def key (v : ℂ → ℂ) (e : Edge) : ℝ ×ₗ ℝ := toLex (len e, ‖displacement v e‖)

variable {P : Finset ℂ} {v : ℂ → ℂ}

theorem sorts_near (h : Ties P v) :
    ∀ᶠ t in 𝓝 (0:ℝ), Sorted (H P) (key v) (distCost (drift v t)) := by
  have he := common_order (H P) (fun e => e.1-e.2) (displacement v)
    (fun _ hi _ hj => h _ _ _ _ (mem_H.mp hi) (mem_H.mp hj))
  filter_upwards [he] with t ht
  intro i hi j hj hov
  rw [distCost,distCost,drift_sub,drift_sub]
  exact ht i hi j hj (Prod.Lex.le_iff.mp hov)

theorem common_tree (h : Ties P v) :
    ∃ A, A ⊆ H P ∧ Greedy id P (P ×ˢ P) A len ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Greedy id P (P ×ˢ P) A (distCost (drift v t)) := by
  obtain ⟨A,ha,_,hg⟩ := greedy (key v) ((all_inside P).mono (H_subset P))
  have hc : Sorted (H P) (key v) len := by
    intro i _ j _ hij
    rcases Prod.Lex.le_iff.mp hij with hij' | ⟨hij',_⟩
    · exact le_of_lt hij'
    · exact le_of_eq hij'
  refine ⟨A,ha,(hg len hc).from_H (fun _ _ _ _ _ _ _ _ h' => h'),?_⟩
  filter_upwards [near_order P v,sorts_near h] with t ht hs
  exact (hg _ hs).from_H ht

theorem common_mst (h : Ties P v) (hp : P.Nonempty) :
    ∃ A, A ⊆ H P ∧ Connects A P ∧ A.card + 1 = P.card ∧
      ∀ᶠ t in 𝓝 (0:ℝ), mstLength (P.image (drift v t)) =
        ∑ e ∈ A, ‖move (e.1-e.2) (displacement v e) t‖ := by
  obtain ⟨A,ha,hg,he⟩ := common_tree h
  refine ⟨A,ha,pair_spans.mp (hg.spans (all_span P)),hg.card (all_span P) hp,?_⟩
  filter_upwards [he,near_inj P v] with t ht hi
  rw [ht.mst_image hp hi]
  exact sum_congr rfl fun _ _ => congrArg norm (drift_sub _ _ _ _)

end Motion
end GP
end

/- GP.Bottleneck -/

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP

/-- Minimum radius for connectivity at a distance threshold. -/
def D (P : Finset ℂ) : ℝ := sInf {r : ℝ | 0 ≤ r ∧ ShortConnected P r}

theorem D_le {P : Finset ℂ} {d : ℝ} (hn : 0 ≤ d) (hc : ShortConnected P d) : D P ≤ d :=
  csInf_le (show BddBelow {r : ℝ | 0 ≤ r ∧ ShortConnected P r} from ⟨0,fun _ h => h.1⟩) ⟨hn,hc⟩

namespace K
variable {α ι : Type*} [DecidableEq ι] {f : ι → α × α} {V : Finset α}
  {E A : Finset ι} {w : ι → ℝ}

theorem Greedy.le_of_level (h : Greedy f V E A w) (hv : V.Nonempty) {t : ℝ}
    (hs : Spans f V (level E w t)) {e : ι} (he : e ∈ A) : w e ≤ t := by
  have ht := h.tail t
  rw [(hs.mono (level_subset _ _ _)).count_one hv,hs.count_one hv] at ht
  by_contra! hlt
  have hmem : e ∈ heavy A w t :=
    mem_sdiff.mpr ⟨he,fun h' => not_le.mpr hlt (level_mem.mp h').2⟩
  have hp := Finset.card_pos.mpr (show (heavy A w t).Nonempty from ⟨_,hmem⟩)
  omega

variable {P : Finset ℂ} {F : Finset Edge} {u : ℂ → ℂ}

theorem level_of_short (hu : Set.InjOn u P) {t : ℝ} (hc : ShortConnected (P.image u) t) :
    Spans id P (level (P ×ˢ P) (distCost u) t) := by
  obtain ⟨E,hi,hs,ht⟩ := hc
  let r := Function.invFunOn u (P : Set ℂ)
  have inv : ∀ z ∈ P, r (u z) = z := fun _ hz => hu.leftInvOn_invFunOn hz
  intro a ha b hb
  have h := pair_spans.mpr hs _ (mem_image_of_mem u ha) _ (mem_image_of_mem u hb)
  have hh : J id (level (P ×ˢ P) (distCost u) t) (r (u a)) (r (u b)) := by
    apply h.lift r
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy⟩ := hi _ he
    change x ∈ P.image u at hx
    change y ∈ P.image u at hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    change J id _ (r (u p)) (r (u q))
    rw [inv p hp,inv q hq]
    exact direct (i := (p,q)) (f := id) (level_mem.mpr ⟨mem_product.mpr ⟨hp,hq⟩,ht (u p,u q) he⟩)
  rwa [inv a ha,inv b hb] at hh

theorem Greedy.bottleneck (h : Greedy id P (P ×ˢ P) F (distCost u))
    (hp : P.Nonempty) (hu : Set.InjOn u P) {e} (he : e ∈ F)
    (hm : ∀ a ∈ F, distCost u a ≤ distCost u e) :
    D (P.image u) = distCost u e ∧ ShortConnected (P.image u) (distCost u e) := by
  have hc : ShortConnected (P.image u) (distCost u e) := by
    have hi : Internal P F := fun _ ha => mem_product.mp (h.1 ha)
    refine ⟨_,internal_image u hi,connects_image u (pair_spans.mp (h.spans (all_span P))),?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact hm b hb
  refine ⟨le_antisymm (D_le (norm_nonneg _) hc) ?_, hc⟩
  apply le_csInf (show {t : ℝ | 0 ≤ t ∧ ShortConnected (P.image u) t}.Nonempty from
    ⟨_,norm_nonneg _,hc⟩)
  exact fun _ ht => h.le_of_level hp (level_of_short hu ht.2) he

theorem Greedy.bottleneck_id (h : Greedy id P (P ×ˢ P) F len)
    (hp : P.Nonempty) {e} (he : e ∈ F) (hm : ∀ a ∈ F, len a ≤ len e) :
    D P = len e ∧ ShortConnected P (len e) := by
  have h' := Greedy.bottleneck (u := id) h hp (fun _ _ _ _ h => h) he hm
  rwa [image_id] at h'

theorem short_D (hn : 2 ≤ P.card) : ShortConnected P (D P) := by
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨A,h⟩ := greedy_for len (all_inside P)
  have hA := h.card (all_span P) hp
  obtain ⟨e,he,hmax⟩ := exists_max_image A len (card_pos.mp (by omega))
  obtain ⟨hd,hc⟩ := h.bottleneck_id hp he hmax
  rwa [hd]

end K

namespace Motion
open K
variable {P : Finset ℂ} {v : ℂ → ℂ}

theorem common_last (htie : Ties P v) (hn : 2 ≤ P.card) :
    ∃ A, ∃ e ∈ A, A ⊆ H P ∧ Greedy id P (P ×ˢ P) A len ∧ len e = D P ∧
      ∀ᶠ t in 𝓝 (0:ℝ), mstLength (P.image (drift v t)) =
        ∑ a ∈ A, distCost (drift v t) a ∧ D (P.image (drift v t)) = distCost (drift v t) e := by
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨A,ha,hg,hg'⟩ := common_tree htie
  have hcard := hg.card (all_span P) hp
  obtain ⟨e,he,hmax⟩ := exists_max_image A (key v) (card_pos.mp (by omega))
  have hm : ∀ a ∈ A, len a ≤ len e := by
    intro a h
    rcases Prod.Lex.le_iff.mp (hmax a h) with h' | ⟨h',_⟩
    · exact le_of_lt h'
    · exact le_of_eq h'
  refine ⟨A,e,he,ha,hg,(hg.bottleneck_id hp he hm).1.symm,?_⟩
  filter_upwards [hg',near_inj P v,sorts_near htie] with t ht hi hs
  exact ⟨ht.mst_image hp hi,(ht.bottleneck hp hi he fun a h =>
    hs a (ha h) e (ha he) (hmax a h)).1⟩

end Motion
end GP
end

/- GP.WireMotion -/

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Motion

variable {P X : Finset ℂ} {p q x : ℂ} {v : ℂ → ℂ}

def Interior (p q x : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x = p + (r:ℂ)*(q-p)

/-- For each wire we record a distinct moving endpoint or a specific
moving open carrier. Redundant wires at opposite endpoints are dealt with
by treating the moving mark as that endpoint. -/
def Aligned (P : Finset ℂ) (v : ℂ → ℂ) (x p : ℂ) : Prop :=
  p ∈ P ∧ (x = p ∨ (Carrier P p x ∧ parallel (p-x) (v p-v x)) ∨
    ∃ q, Carrier P p q ∧ Interior p q x ∧ parallel (p-q) (v p-v q) ∧ parallel (p-x) (v p-v x))

theorem interior_stays (h : Interior p q x)
    (hq : parallel (p-q) (v p-v q)) (hx : parallel (p-x) (v p-v x)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Along (drift v t p) (drift v t q) (drift v t x) := by
  obtain ⟨r,hr,hr',hz⟩ := h
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := hx
  have hA : Continuous (fun t : ℝ => 1+t*a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hB : Continuous (fun t : ℝ => (1+t*b)*r) :=
    (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const
  have hC := hA.sub hB
  have hpos := (hB.tendsto 0).eventually
    (eventually_gt_nhds (show 0 < (1+0*b)*r by simpa using hr))
  have hgap := (hC.tendsto 0).eventually
    (eventually_gt_nhds (show 0 < (1+0*a)-(1+0*b)*r by simpa using sub_pos.mpr hr'))
  filter_upwards [hpos,hgap] with t ht hh
  have hle : (1+t*b)*r < 1+t*a := sub_pos.mp hh
  have hp : 0 < 1+t*a := ht.trans hle
  refine ⟨(1+t*b)*r/(1+t*a), (div_pos ht hp).le,(div_le_one hp).mpr hle.le,?_⟩
  have h1 : drift v t p - drift v t x = (↑((1+t*b)*r : ℝ) : ℂ)*(p-q) := by
    rw [drift_sub,move,hb,hz]
    push_cast
    ring
  have h2 : drift v t p - drift v t q = (↑(1+t*a : ℝ) : ℂ)*(p-q) := by
    rw [drift_sub,move,ha]
    push_cast
    ring
  have h3 : drift v t p - drift v t x =
      (↑((1+t*b)*r/(1+t*a) : ℝ) : ℂ)*(drift v t p - drift v t q) := by
    rw [h1,h2,Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hp.ne')]
  linear_combination -h3

theorem aligned_stays (ht : Ties P v) (h : Aligned P v x p) :
    ∀ᶠ t in 𝓝 (0:ℝ), Foot (P.image (drift v t)) (drift v t x) (drift v t p) := by
  obtain ⟨hp,rfl | ⟨hc,ha⟩ | ⟨q,hq,hi,ha,hb⟩⟩ := h
  · exact Eventually.of_forall fun _ => ⟨mem_image_of_mem _ hp,Or.inl rfl⟩
  · filter_upwards [keep_carrier hc ht ha] with t h'
    exact ⟨mem_image_of_mem _ hp,Or.inr ⟨_,h',1,zero_le_one,le_rfl,by simp⟩⟩
  · filter_upwards [keep_carrier hq ht ha,interior_stays hi ha hb] with t h' h''
    exact ⟨mem_image_of_mem _ hp,Or.inr ⟨_,h',h''⟩⟩

theorem aligned_mid (h : Aligned P v x p) :
    ∀ᶠ t in 𝓝 (0:ℝ), ‖drift v t p - drift v t x‖ +
      ‖drift v (-t) p - drift v (-t) x‖ = 2*‖p-x‖ := by
  have hpar : parallel (p-x) (v p-v x) := by
    obtain ⟨_,rfl | ⟨_,ha⟩ | ⟨_,_,_,_,ha⟩⟩ := h
    · exact ⟨0,by simp⟩
    · exact ha
    · exact ha
  simp only [drift_sub]
  exact parallel_mid hpar

theorem marked_stays (ht : Ties P v) (h : ∀ x ∈ X, ∃ p, Aligned P v x p) :
    ∀ᶠ t in 𝓝 (0:ℝ), Marked (P.image (drift v t)) (X.image (drift v t)) := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ X, ∃ p, Foot (P.image (drift v t)) (drift v t x) p := by
    apply (eventually_all_finite X.finite_toSet).mpr
    intro x hx
    obtain ⟨p,hp⟩ := h x hx
    filter_upwards [aligned_stays ht hp] with t ht'
    exact ⟨_,ht'⟩
  filter_upwards [he] with t ht'
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ht' x hx

end GP.Motion
end

/- GP.AugTree -/

/-! Restriction to one base MST in the augmented problem. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

def menu (P X : Finset ℂ) : Finset Link :=
  ((P ×ˢ P).image fun e => Link.base e.1 e.2) ∪
    (((X ×ˢ P).filter fun e => Foot P e.1 e.2).image fun e => Link.wire e.1 e.2)

variable {P X : Finset ℂ} {p q x : ℂ} {A : Finset Edge} {F : Finset Link}

@[simp] theorem mem_menu {a : Link} : a ∈ menu P X ↔ allowed P X a := by
  cases a with
  | base p q => simp [menu,allowed]
  | wire x p =>
    simp [menu,allowed]
    exact fun h _ => h.1

theorem mem_hub_some : some p ∈ hubSet P ↔ p ∈ P := by simp [hubSet]
theorem hub_nonempty (P : Finset ℂ) : (hubSet P).Nonempty := ⟨none,mem_insert_self _ _⟩

theorem menu_inside (P X : Finset ℂ) : Inside ends (hubSet P) (menu P X) := by
  intro e he
  have h := mem_menu.mp he
  cases e with
  | base p q => exact ⟨mem_hub_some.mpr h.1,mem_hub_some.mpr h.2⟩
  | wire x p => exact ⟨mem_insert_self _ _,mem_hub_some.mpr h.2.1⟩

theorem aug_iff : Augments P X F ↔ F ⊆ menu P X ∧ Spans ends (hubSet P) F := by
  rw [spans_iff]
  exact and_congr ⟨fun h _ he => mem_menu.mpr (h _ he),fun h _ he => mem_menu.mp (h he)⟩ Iff.rfl

theorem menu_spans (hn : X.Nonempty) (hm : Marked P X) :
    Spans ends (hubSet P) (menu P X) := by
  obtain ⟨F,hF⟩ := aug_nonempty hn hm
  obtain ⟨ha,hb⟩ := aug_iff.mp hF
  exact hb.mono ha

theorem aug_eq_greedy (hn : X.Nonempty) (hm : Marked P X)
    (hg : Greedy ends (hubSet P) (menu P X) F bill) : augLength P X = ∑ e ∈ F, bill e := by
  refine le_antisymm (aug_le (aug_iff.mpr ⟨hg.1,hg.spans (menu_spans hn hm)⟩)) ?_
  apply le_aug hn hm
  intro B hb
  obtain ⟨ha,hc⟩ := aug_iff.mp hb
  exact hg.minimal (menu_inside P X) (fun _ _ => bill_nonneg _) ha hc (hub_nonempty P)

/-- Remove the redundant end-to-end wire from the foot relation. -/
def TrueFoot (P : Finset ℂ) (x p : ℂ) : Prop :=
  p ∈ P ∧ (x = p ∨ ∃ q, Carrier P p q ∧ Interior p q x)

theorem TrueFoot.foot (h : TrueFoot P x p) : Foot P x p := by
  obtain ⟨hp,h|⟨q,hq,t,ht,ht',h⟩⟩ := h
  · exact ⟨hp,Or.inl h⟩
  exact ⟨hp,Or.inr ⟨q,hq,t,ht.le,ht'.le,h⟩⟩

theorem Foot.split (h : Foot P x p) : TrueFoot P x p ∨ (p ∈ P ∧ x ∈ P) := by
  obtain ⟨hp,h|⟨q,hq,t,ht,ht',h⟩⟩ := h
  · exact Or.inl ⟨hp,Or.inl h⟩
  rcases ht.eq_or_lt with he | ht
  · subst t
    exact Or.inl ⟨hp,Or.inl (by simpa using h)⟩
  rcases ht'.eq_or_lt with he | ht'
  · subst t
    have eq : x = q := by simpa using h
    exact Or.inr ⟨hp,eq.symm ▸ hq.2.1⟩
  exact Or.inl ⟨hp,Or.inr ⟨q,hq,t,ht,ht',h⟩⟩

def kept (P : Finset ℂ) (A : Finset Edge) : Link → Prop
  | .base p q => (p,q) ∈ A
  | .wire x p => TrueFoot P x p

def restricted (P X : Finset ℂ) (A : Finset Edge) : Finset Link :=
  (menu P X).filter (kept P A)

theorem restricted_subset : restricted P X A ⊆ menu P X := filter_subset _ _

theorem same_level_aug (ha : Greedy id P (P ×ˢ P) A len) (X : Finset ℂ) (t : ℝ) :
    Same ends (level (restricted P X A) bill t) (level (menu P X) bill t) := by
  let F := level (restricted P X A) bill t
  have base : ∀ a ∈ P, ∀ b ∈ P, ‖a-b‖ ≤ t → J ends F (some a) (some b) := by
    intro a ha' b hb hle
    have j : J id (level (P ×ˢ P) len t) a b :=
      direct (f := id) (i := (a,b)) (level_mem.mpr ⟨mem_product.mpr ⟨ha',hb⟩,hle⟩)
    have j' := ((ha.2.2 t).1 a b).mpr j
    apply j'.lift some
    rintro ⟨u,v⟩ he
    obtain ⟨hm,hw⟩ := level_mem.mp he
    exact direct (f := ends) (i := .base u v) (level_mem.mpr
      ⟨mem_filter.mpr ⟨mem_menu.mpr (mem_product.mp (ha.1 hm)),hm⟩,hw⟩)
  apply same_of_replace (level_mono restricted_subset bill t)
  intro e he
  obtain ⟨hm,hw⟩ := level_mem.mp he
  have he' := mem_menu.mp hm
  cases e with
  | base p q => exact base p he'.1 q he'.2 hw
  | wire x p =>
    obtain ⟨hx,hf⟩ := he'
    rcases hf.split with h | ⟨hp,hxp⟩
    · exact direct (f := ends) (i := .wire x p) (level_mem.mpr ⟨mem_filter.mpr ⟨hm,h⟩,hw⟩)
    have h0 : bill (.wire x x) ≤ t := by
      simpa [bill] using (bill_nonneg (.wire x p)).trans hw
    have j : J ends F none (some x) := direct (f := ends) (i := .wire x x)
      (level_mem.mpr ⟨mem_filter.mpr ⟨mem_menu.mpr ⟨hx,hxp,Or.inl rfl⟩,
        hxp,Or.inl rfl⟩,h0⟩)
    exact j.trans (base x hxp p hp (by rw [norm_sub_rev]; exact hw))

theorem same_full_aug (ha : Greedy id P (P ×ˢ P) A len) (X : Finset ℂ) :
    Same ends (restricted P X A) (menu P X) := by
  obtain ⟨t,_,ht⟩ := exists_max_image (insert 0 ((menu P X).image bill)) id (insert_nonempty _ _)
  have h : ∀ i ∈ menu P X, bill i ≤ t := fun i hi => ht _ (mem_insert_of_mem (mem_image_of_mem _ hi))
  have he := same_level_aug ha X t
  rwa [level_all h, level_all (fun i hi => h i (restricted_subset hi))] at he

theorem restricted_greedy (ha : Greedy id P (P ×ˢ P) A len) (X : Finset ℂ) :
    ∃ F, F ⊆ restricted P X A ∧ Greedy ends (hubSet P) (menu P X) F bill := by
  obtain ⟨F,hg⟩ := greedy_for bill ((menu_inside P X).mono (restricted_subset (A := A)))
  exact ⟨F,hg.1,hg.1.trans restricted_subset,hg.2.1.enlarge (same_full_aug ha X),
    fun t => (hg.2.2 t).enlarge (same_level_aug ha X t)⟩

/-- Every vertex has a genuine spoke strictly below the bottleneck. -/
def Covered (P X : Finset ℂ) : Prop :=
  ∀ p ∈ P, ∃ x ∈ X, TrueFoot P x p ∧ ‖p-x‖ < D P

theorem covered_bound (hp : P.Nonempty) (hc : Covered P X)
    (hg : Greedy ends (hubSet P) (menu P X) F bill) :
    ∀ e ∈ F, bill e < D P := by
  let T := (menu P X).filter (fun e => bill e < D P)
  have mem : ∀ p ∈ P, ∃ x, Link.wire x p ∈ T := by
    intro p h
    obtain ⟨x,hx,hf,hlt⟩ := hc p h
    exact ⟨x,mem_filter.mpr ⟨mem_menu.mpr ⟨hx,hf.foot⟩,hlt⟩⟩
  obtain ⟨p,hp⟩ := hp
  obtain ⟨x,hx⟩ := mem p hp
  obtain ⟨a,ha,hmax⟩ := exists_max_image T bill ⟨_,hx⟩
  let E := level (menu P X) bill (bill a)
  have root : ∀ z ∈ hubSet P, J ends E none z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h'
    · exact J.refl _ _ _
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    obtain ⟨y,hy⟩ := mem q hq
    exact direct (f := ends) (i := .wire y q)
      (level_mem.mpr ⟨(mem_filter.mp hy).1,hmax _ hy⟩)
  have hs : Spans ends (hubSet P) E := fun u hu v hv => (root u hu).symm.trans (root v hv)
  intro e he
  exact lt_of_le_of_lt (hg.le_of_level (hub_nonempty P) hs he) (mem_filter.mp ha).2

end GP
end

/- GP.Rigidity -/

/-! The equality argument in (7) and the quadratic tie-break. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Motion

def MidAffine (L : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), L t + L (-t) = 2 * L 0

def MidConvex (L : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), 2 * L 0 ≤ L t + L (-t)

theorem MidAffine.smul {L : ℝ → ℝ} (h : MidAffine L) (c : ℝ) :
    MidAffine (fun t => c*L t) := by
  filter_upwards [h] with t ht
  linear_combination c*ht

theorem MidAffine.add {L B : ℝ → ℝ} (hl : MidAffine L) (hb : MidAffine B) :
    MidAffine (fun t => L t + B t) := by
  filter_upwards [hl,hb] with t ht ht'
  linarith only [ht,ht']

theorem MidAffine.const (c : ℝ) : MidAffine (fun _ => c) :=
  Eventually.of_forall fun _ => by ring

theorem mid_norm_sum {ι : Type*} (I : Finset ι) (z v : ι → ℂ) :
    MidConvex (fun t => ∑ i ∈ I, ‖move (z i) (v i) t‖) := by
  apply Eventually.of_forall
  intro t
  simp only [move_zero,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => move_mid _ _ t

theorem mid_parallel_sum {ι : Type*} (I : Finset ι) (z v : ι → ℂ)
    (h : ∀ i ∈ I, parallel (z i) (v i)) :
    MidAffine (fun t => ∑ i ∈ I, ‖move (z i) (v i) t‖) := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ I, ‖move (z i) (v i) t‖ +
      ‖move (z i) (v i) (-t)‖ = 2*‖z i‖ :=
    (eventually_all_finite I.finite_toSet).mpr fun i hi => parallel_mid (h i hi)
  filter_upwards [he] with t ht
  simp only [move_zero,mul_sum,← sum_add_distrib]
  exact sum_congr rfl ht

/-- A scalar form of the squeeze in (7). No differentiability is assumed. -/
theorem squeeze {ε : ℝ} (hε : ε < 1)
    {D R B G L : ℝ → ℝ}
    (hl : MidAffine L) (hb : MidAffine B) (hr : MidConvex R)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), D 0 ≤ D t)
    (h0 : L 0 = (1-ε)*D 0 + R 0 - B 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), (1-ε)*D t + R t - B t ≤ G t - ε*D t ∧
        G t - ε*D t ≤ L t) :
    ∀ᶠ t in 𝓝 (0:ℝ), D t = D 0 ∧ G t - ε*D t = L t := by
  filter_upwards [hl,hb,hr,both_near hd,both_near h] with t hL hB hR hD hG
  have c := sub_pos.mpr hε
  have hp := mul_le_mul_of_nonneg_left hD.1 c.le
  have hm := mul_le_mul_of_nonneg_left hD.2 c.le
  have hs : (1-ε)*D t + (1-ε)*D (-t) ≤ 2*((1-ε)*D 0) := by
    linarith only [hL,hB,hR,h0,hG.1.1,hG.1.2,hG.2.1,hG.2.2]
  refine ⟨?_,?_⟩
  · apply le_antisymm _ hD.1
    exact le_of_mul_le_mul_left (by linarith only [hm,hs]) c
  · linarith only [hL,hB,hR,h0,hG.1.1,hG.1.2,hG.2.1,hG.2.2,hp,hm]

def squareSum {ι : Type*} (I : Finset ι) (z v : ι → ℂ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, ‖move (z i) (v i) t‖^2

theorem square_diff {ι : Type*} (I : Finset ι) (z v : ι → ℂ) (t : ℝ) :
    squareSum I z v t + squareSum I z v (-t) =
    2 * squareSum I z v 0 + 2*t^2*(∑ i ∈ I, ‖v i‖^2) := by
  unfold squareSum
  rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [move_zero,move_sq,move_sq]
  ring

theorem pin {ι : Type*} {I : Finset ι} {z v : ι → ℂ}
    (hq : ∀ᶠ t in 𝓝 (0:ℝ), squareSum I z v t ≤ squareSum I z v 0) :
    ∀ i ∈ I, v i = 0 := by
  have he := (both_near hq).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  obtain ⟨t,⟨hp,hm⟩,ht⟩ := (he.and eventually_mem_nhdsWithin).exists
  change 0 < t at ht
  have hle : (∑ i ∈ I, ‖v i‖^2) ≤ 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*t^2 by positivity)
    rw [mul_zero]
    linarith only [hp,hm,square_diff I z v t]
  have nn : ∀ i ∈ I, 0 ≤ ‖v i‖^2 := fun _ _ => sq_nonneg _
  have h := (sum_eq_zero_iff_of_nonneg nn).mp (le_antisymm hle (sum_nonneg nn))
  intro i hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h i hi))

/-- A local maximum with the specified two competitor inequalities admits
no such nonzero two-sided motion. G, S and D need not be differentiable. -/
theorem rigidity {ι : Type*} {I : Finset ι} {z v : ι → ℂ}
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : ε < 1)
    {D R B G L S : ℝ → ℝ}
    (hl : MidAffine L) (hb : MidAffine B) (hr : MidConvex R)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), D 0 ≤ D t)
    (h0 : γ * L 0 = (1-ε)*D 0 + R 0 - B 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), D t + R t - B t ≤ G t ∧
        G t - ε*D t ≤ γ*S t ∧ S t ≤ L t)
    (hq : ∀ᶠ t in 𝓝 (0:ℝ), D t = D 0 → G t - ε*D t = γ*S t →
      squareSum I z v t ≤ squareSum I z v 0) :
    ∀ i ∈ I, v i = 0 := by
  have h' : ∀ᶠ t in 𝓝 (0:ℝ), (1-ε)*D t + R t - B t ≤ G t - ε*D t ∧
      G t - ε*D t ≤ γ*L t := by
    filter_upwards [h] with t ht
    exact ⟨by linarith only [ht.1],ht.2.1.trans (mul_le_mul_of_nonneg_left ht.2.2 hγ)⟩
  have eq := squeeze hε (hl.smul γ) hb hr hd h0 h'
  apply pin (z := z)
  filter_upwards [eq,h,hq] with t he ht hqt
  apply hqt he.1
  exact le_antisymm ht.2.1 ((mul_le_mul_of_nonneg_left ht.2.2 hγ).trans he.2.ge)

end GP.Motion
end

/- GP.AugMotion -/

/-! Moving a fixed augmented competitor and splitting its bill into
ordinary edges and affine wire costs. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP
open K Motion

def onLink (u : ℂ → ℂ) : Link → Link
  | .base p q => .base (u p) (u q)
  | .wire x p => .wire (u x) (u p)

def baseEdge (e : Edge) := Link.base e.1 e.2

def ordinary : Link → Prop
  | .base _ _ => True
  | .wire _ _ => False

def wires (F : Finset Link) : Finset Link := F.filter (fun e => ¬ ordinary e)

def dropped (A : Finset Edge) (F : Finset Link) : Finset Edge :=
  A.filter (fun e => baseEdge e ∉ F)

def total (u : ℂ → ℂ) (F : Finset Link) : ℝ := ∑ e ∈ F, bill (onLink u e)

variable {F : Finset Link} {P X : Finset ℂ} {A : Finset Edge}

@[simp] theorem total_id (F : Finset Link) : total id F = ∑ e ∈ F, bill e := by
  exact sum_congr rfl fun e _ => by cases e <;> rfl

theorem aug_image_le (u : ℂ → ℂ) (hc : Spans ends (hubSet P) F)
    (ha : ∀ e ∈ F, allowed (P.image u) (X.image u) (onLink u e)) :
    augLength (P.image u) (X.image u) ≤ total u F := by
  have he : ∀ z ∈ hubSet (P.image u), ∃ y ∈ hubSet P, Option.map u y = z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hs
    · exact ⟨none,mem_insert_self _ _,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨some p,mem_hub_some.mpr hp,rfl⟩
  have hf : Augments (P.image u) (X.image u) (F.image (onLink u)) := by
    rw [aug_iff]
    refine ⟨image_subset_iff.mpr (fun e he' => mem_menu.mpr (ha e he')),?_⟩
    intro x hx y hy
    obtain ⟨a,h₁,rfl⟩ := he x hx
    obtain ⟨b,h₂,rfl⟩ := he y hy
    apply (hc a h₁ b h₂).lift (Option.map u)
    intro e he'
    have h := direct (f := ends) (mem_image_of_mem (onLink u) he')
    cases e <;> exact h
  exact (aug_le hf).trans (sum_image_charge F (onLink u) bill (fun e => bill (onLink u e))
    (fun _ => bill_nonneg _) (fun _ _ => le_rfl))

theorem split_bill (u : ℂ → ℂ) (hf : F ⊆ restricted P X A) :
    (∑ e ∈ A, distCost u e) - total u F =
      (∑ e ∈ dropped A F, distCost u e) - total u (wires F) := by
  let B := A.filter (fun e => baseEdge e ∈ F)
  have hB : F.filter ordinary = B.image baseEdge := by
    ext e
    constructor
    · intro h
      obtain ⟨he,hord⟩ := mem_filter.mp h
      have hk := (mem_filter.mp (hf he)).2
      cases e with
      | wire _ _ => exact False.elim hord
      | base p q => exact mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨hk,he⟩,rfl⟩
    · intro h
      obtain ⟨⟨p,q⟩,he,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp he).2,True.intro⟩
  have hb : total u (F.filter ordinary) = ∑ e ∈ B, distCost u e := by
    rw [total,hB,sum_image]
    · rfl
    rintro ⟨p,q⟩ _ ⟨x,y⟩ _ h
    exact Prod.ext (Link.base.inj h).1 (Link.base.inj h).2
  have s₁ : total u (F.filter ordinary) + total u (wires F) = total u F :=
    sum_filter_add_sum_filter_not F ordinary _
  have s₂ : (∑ e ∈ B, distCost u e) + ∑ e ∈ dropped A F, distCost u e =
      ∑ e ∈ A, distCost u e := sum_filter_add_sum_filter_not A (fun e => baseEdge e ∈ F) _
  linarith only [hb,s₁,s₂]

namespace Motion

def Slides (P X : Finset ℂ) (v : ℂ → ℂ) : Prop :=
  ∀ x ∈ X, ∀ p q, Carrier P p q → Interior p q x →
    parallel (p-q) (v p-v q) ∧ parallel (p-x) (v p-v x)

variable {v : ℂ → ℂ}

theorem Slides.align (hs : Slides P X v) {x p : ℂ} (hx : x ∈ X)
    (hf : TrueFoot P x p) : Aligned P v x p := by
  obtain ⟨hp,h|⟨q,hq,hi⟩⟩ := hf
  · exact ⟨hp,Or.inl h⟩
  exact ⟨hp,Or.inr (Or.inr ⟨q,hq,hi,hs x hx p q hq hi⟩)⟩

theorem valid_near (hm : Marked P X) (ht : Ties P v) (hs : Slides P X v) :
    ∀ᶠ t in 𝓝 (0:ℝ), Marked (P.image (drift v t)) (X.image (drift v t)) := by
  apply marked_stays ht
  intro x hx
  obtain ⟨p,hp⟩ := hm _ hx
  rcases hp.split with h | h
  · exact ⟨p,hs.align hx h⟩
  exact ⟨x,h.2,Or.inl rfl⟩

theorem aug_near (hf : F ⊆ restricted P X A) (hc : Spans ends (hubSet P) F)
    (ht : Ties P v) (hs : Slides P X v) :
    ∀ᶠ t in 𝓝 (0:ℝ), augLength (P.image (drift v t)) (X.image (drift v t)) ≤
      total (drift v t) F := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ e ∈ F,
      allowed (P.image (drift v t)) (X.image (drift v t)) (onLink (drift v t) e) := by
    apply (eventually_all_finite F.finite_toSet).mpr
    intro e he
    obtain ⟨ha,hk⟩ := mem_filter.mp (hf he)
    have hu := mem_menu.mp ha
    cases e with
    | base p q => exact Eventually.of_forall fun t =>
        ⟨mem_image_of_mem _ hu.1,mem_image_of_mem _ hu.2⟩
    | wire x p =>
      have h := hs.align (x := x) (p := p) hu.1 hk
      filter_upwards [aligned_stays ht h] with t h'
      exact ⟨mem_image_of_mem _ hu.1,h'⟩
  filter_upwards [he] with t ht'
  exact aug_image_le _ hc ht'

theorem drift_id (v : ℂ → ℂ) : drift v 0 = id := by funext z; exact drift_zero _ _

theorem wire_affine (hf : F ⊆ restricted P X A) (hs : Slides P X v) :
    MidAffine (fun t => total (drift v t) (wires F)) := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ e ∈ wires F,
      bill (onLink (drift v t) e) + bill (onLink (drift v (-t)) e) = 2*bill e := by
    apply (eventually_all_finite (wires F).finite_toSet).mpr
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    obtain ⟨ha,hk⟩ := mem_filter.mp (hf h₁)
    have hu := mem_menu.mp ha
    cases e with
    | base _ _ => exact (h₂ True.intro).elim
    | wire x p => exact aligned_mid (hs.align (x := x) (p := p) hu.1 hk)
  filter_upwards [he] with t ht
  rw [drift_id,total_id,total,total,← sum_add_distrib,mul_sum]
  exact sum_congr rfl ht

end Motion
end GP
end

/- GP.Comparison -/

/-! The lower comparison in (7), now for the actual MST difference G. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Motion
open K

def fixedTop (P : Finset ℂ) (v : ℂ → ℂ) : Prop :=
  ∀ e ∈ H P, len e = D P → dot (e.1-e.2) (displacement v e) = 0

def moved (P : Finset ℂ) (v : ℂ → ℂ) (t : ℝ) := P.image (drift v t)

@[simp] theorem moved_zero (P : Finset ℂ) (v : ℂ → ℂ) : moved P v 0 = P := by
  rw [moved,drift_id,image_id]

def cost (E : Finset Edge) (v : ℂ → ℂ) (t : ℝ) := ∑ e ∈ E, distCost (drift v t) e

theorem cost_move (E : Finset Edge) (v : ℂ → ℂ) :
    cost E v = fun t => ∑ e ∈ E, ‖move (e.1-e.2) (displacement v e) t‖ := by
  funext t
  exact sum_congr rfl fun _ _ => congrArg norm (drift_sub _ _ _ _)

@[simp] theorem cost_zero (E : Finset Edge) (v : ℂ → ℂ) : cost E v 0 = segLength E := by
  rw [cost,drift_id]
  rfl

theorem cost_convex (E : Finset Edge) (v : ℂ → ℂ) : MidConvex (cost E v) := by
  rw [cost_move]
  exact mid_norm_sum _ _ _

theorem cost_affine {E : Finset Edge} {v : ℂ → ℂ}
    (h : ∀ e ∈ E, parallel (e.1-e.2) (displacement v e)) :
    MidAffine (cost E v) := by
  rw [cost_move]
  exact mid_parallel_sum _ _ _ h

variable {P X : Finset ℂ} {v : ℂ → ℂ}

theorem comparison (hn : 2 ≤ P.card) (hx : X.Nonempty) (hm : Marked P X)
    (hc : Covered P X) (ht : Ties P v) (hv : Slides P X v) (hd : fixedTop P v) :
    ∃ R B : ℝ → ℝ, MidConvex R ∧ MidAffine B ∧
      G P X = D P + R 0 - B 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), D P ≤ D (moved P v t) ∧
        D (moved P v t) + R t - B t ≤ G (moved P v t) (moved X v t) := by
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨A,e,he,ha,hg,heD,hnear⟩ := common_last ht hn
  obtain ⟨F,hf,hh⟩ := restricted_greedy hg X
  have hdrop : e ∈ dropped A F := by
    apply mem_filter.mpr
    refine ⟨he,?_⟩
    intro hmem
    have hlt : len e < D P := covered_bound hp hc hh (baseEdge e) hmem
    exact hlt.ne heD
  let U := (dropped A F).erase e
  have split : ∀ u : ℂ → ℂ, (∑ a ∈ A, distCost u a) - total u F =
      distCost u e + (∑ a ∈ U, distCost u a) - total u (wires F) := by
    intro u
    rw [split_bill u hf,add_comm (distCost u e),show U = (dropped A F).erase e from rfl,
      sum_erase_add _ (distCost u) hdrop]
  refine ⟨cost U v,fun t => total (drift v t) (wires F),cost_convex _ _,
    wire_affine hf hv,?_,?_⟩
  · rw [G,hg.mst hp,aug_eq_greedy hx hm hh,cost,drift_id,← heD]
    have h := split id
    rw [total_id] at h
    simp only [drift_id]
    exact h
  have hu := aug_near hf (hh.spans (menu_spans hx hm)) ht hv
  filter_upwards [hnear,hu] with t h' hU
  unfold moved
  constructor
  · rw [h'.2,distCost,drift_sub,← heD]
    exact perp_bound (hd e (ha he) heD) _
  rw [G,h'.1,h'.2,cost,← split (drift v t)]
  exact sub_le_sub_left hU _

end GP.Motion
end

/- GP.Extreme -/

/-! The extremal argument for the actual marked functional.
Existence of such a maximizer is a separate question. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Motion
open K

def Q (P X : Finset ℂ) : ℝ := (∑ p ∈ P, ‖p‖^2) + (∑ x ∈ X, ‖x‖^2)

/-- The output required of the selection step (3)-(4). -/
structure Extreme (γ ε : ℝ) (P X : Finset ℂ) : Prop where
  γpos : 0 < γ
  γσ : 1 < γ*σ
  epspos : 0 < ε
  epslt : ε < 1
  hn : 2 ≤ P.card
  hx : X.Nonempty
  hm : Marked P X
  cover : Covered P X
  origin : 0 ∈ P
  unitD : D P = 1
  center : G P X - ε*D P = γ*steinerLength X
  best : ∀ P' X' : Finset ℂ, P'.card=P.card → X'.card=X.card → 0∈P' → Marked P' X' →
    G P' X' - ε*D P' ≤ γ*steinerLength X'
  tie : ∀ P' X' : Finset ℂ, P'.card=P.card → X'.card=X.card → 0∈P' → Marked P' X' →
    D P'=D P → G P' X' - ε*D P' = γ*steinerLength X' → Q P' X' ≤ Q P X

variable {γ ε : ℝ} {P X : Finset ℂ} {v : ℂ → ℂ}

theorem Q_square {t : ℝ} (hp : Set.InjOn (drift v t) P)
    (hx : Set.InjOn (drift v t) X) :
    Q (moved P v t) (moved X v t) =
      squareSum (P.disjSum X) (Sum.elim id id) (Sum.elim v v) t := by
  unfold Q moved squareSum
  rw [sum_disjSum,sum_image hp,sum_image hx]
  rfl

theorem Q_zero (P X : Finset ℂ) (v : ℂ → ℂ) :
    Q P X = squareSum (P.disjSum X) (Sum.elim id id) (Sum.elim v v) 0 := by
  simp [Q,squareSum,sum_disjSum]

theorem extreme_rigid {E : Finset Edge} (ex : Extreme γ ε P X)
    (hc : Connects E X) (he : segLength E = steinerLength X)
    (hpar : ∀ e ∈ E, parallel (e.1-e.2) (displacement v e))
    (hv0 : v 0=0) (ht : Ties P v) (hs : Slides P X v) (hd : fixedTop P v) :
    ∀ z ∈ P ∪ X, v z = 0 := by
  obtain ⟨R,B,hr,hb,hG,hnear⟩ := comparison ex.hn ex.hx ex.hm ex.cover ht hs hd
  have hmove : ∀ᶠ t in 𝓝 (0:ℝ), Set.InjOn (drift v t) P ∧ Set.InjOn (drift v t) X ∧
      (moved P v t).card = P.card ∧ (moved X v t).card = X.card ∧ 0 ∈ moved P v t ∧
      Marked (moved P v t) (moved X v t) := by
    filter_upwards [near_inj P v,near_inj X v,valid_near ex.hm ht hs] with t hp hx hm
    exact ⟨hp,hx,card_image_of_injOn hp,card_image_of_injOn hx,
      mem_image.mpr ⟨0,ex.origin,by simp [drift,move,hv0]⟩,hm⟩
  have hy : ∀ i ∈ P.disjSum X, Sum.elim v v i = 0 := by
    apply rigidity (z:=Sum.elim id id) (D:=fun t => D (moved P v t))
      (G:=fun t => G (moved P v t) (moved X v t))
      (S:=fun t => steinerLength (moved X v t))
      ex.γpos.le ex.epslt (cost_affine hpar) hb hr
    · filter_upwards [hnear] with t h
      simpa only [moved_zero] using h.1
    · rw [moved_zero,cost_zero,he]
      linarith only [ex.center,hG]
    · filter_upwards [hnear,hmove] with t hn hm
      obtain ⟨_,_,hp,hx,ho,hmark⟩ := hm
      exact ⟨hn.2,ex.best _ _ hp hx ho hmark,steiner_image_le _ hc⟩
    · filter_upwards [hmove] with t hm
      obtain ⟨hi,hj,hp,hx,ho,hmark⟩ := hm
      rw [moved_zero,← Q_square hi hj,← Q_zero]
      exact ex.tie _ _ hp hx ho hmark
  intro z hz
  rcases mem_union.mp hz with hp | hx
  · exact hy (.inl z) (inl_mem_disjSum.mpr hp)
  · exact hy (.inr z) (inr_mem_disjSum.mpr hx)

end GP.Motion
end

/- GP.Planar -/

/-! The graph of light cuts is plane. Both endpoints of an open marked
edge can therefore be chosen once, independently of the motion. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open Motion

variable {P X : Finset ℂ} {p q a b x z : ℂ}

theorem Carrier.lune (h : Carrier P p q) (hz : z ∈ P) :
    ‖p-q‖ ≤ ‖p-z‖ ∨ ‖p-q‖ ≤ ‖q-z‖ := by
  obtain ⟨_,hq,A,_,hp,hqa,hm⟩ := h
  by_cases ht : z ∈ A
  · right
    rw [norm_sub_rev q z]
    exact hm z ht q hq hqa
  exact Or.inl (hm p hp z hz ht)

def power (p q z : ℂ) := dot (p-z) (q-z)

theorem power_cos (p q z : ℂ) :
    2 * power p q z = ‖p-z‖^2 + ‖q-z‖^2 - ‖p-q‖^2 := by
  simp only [power,dot,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  ring

theorem Carrier.outside (h : Carrier P p q) (hz : z ∈ P) :
    0 ≤ power p q z ∧ (power p q z = 0 → z = p ∨ z = q) := by
  have hc := power_cos p q z
  rcases h.lune hz with hl|hl
  · have hl' := pow_le_pow_left₀ (norm_nonneg _) hl 2
    refine ⟨by linarith only [hl',hc,sq_nonneg ‖q-z‖],fun ht => Or.inr ?_⟩
    have he : ‖q-z‖^2 = 0 := by linarith only [hl',hc,ht,sq_nonneg ‖q-z‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))).symm
  · have hl' := pow_le_pow_left₀ (norm_nonneg _) hl 2
    refine ⟨by linarith only [hl',hc,sq_nonneg ‖p-z‖],fun ht => Or.inl ?_⟩
    have he : ‖p-z‖^2 = 0 := by linarith only [hl',hc,ht,sq_nonneg ‖p-z‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))).symm

theorem Motion.Interior.symm (h : Interior p q x) : Interior q p x := by
  obtain ⟨r,hr,hl,rfl⟩ := h
  refine ⟨1-r,sub_pos.mpr hl,by linarith,?_⟩
  push_cast
  ring

theorem Motion.Interior.pow_neg (h : Interior p q x) (hne : p ≠ q) :
    power p q x < 0 := by
  obtain ⟨r,hr,hl,rfl⟩ := h
  have he : power p q (p+↑r*(q-p)) = - (r*(1-r)*‖p-q‖^2) := by
    simp only [power,dot,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [he]
  exact neg_neg_of_pos (mul_pos (mul_pos hr (sub_pos.mpr hl))
    (pow_pos (norm_sub_pos_iff.mpr hne) _))

theorem Carrier.interior_out (h : Carrier P p q) (hi : Interior p q x) : x ∉ P :=
  fun hx => not_le.mpr (hi.pow_neg h.ne) (h.outside hx).1

theorem power_difference (p q a b : ℂ) (r : ℝ) :
    power a b (p+↑r*(q-p)) - power p q (p+↑r*(q-p)) =
      (1-r)*power a b p + r*power a b q := by
  simp only [power,dot,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem Carrier.pow_le (h : Carrier P p q) (ha : Carrier P a b) (hi : Interior p q x) :
    power p q x ≤ power a b x := by
  obtain ⟨r,hr,hl,rfl⟩ := hi
  apply sub_nonneg.mp
  rw [power_difference]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (ha.outside h.1).1)
    (mul_nonneg hr.le (ha.outside h.2.1).1)

theorem Carrier.unique_interior (h : Carrier P p q) (ha : Carrier P a b)
    (hi : Interior p q x) (hj : Interior a b x) :
    (p=a ∧ q=b) ∨ (p=b ∧ q=a) := by
  have he := le_antisymm (ha.pow_le h hj) (h.pow_le ha hi)
  obtain ⟨r,hr,hl,rfl⟩ := hi
  have hp := ha.outside h.1
  have hq := ha.outside h.2.1
  have hh := power_difference p q a b r
  rw [he,sub_self] at hh
  have hn := sub_pos.mpr hl
  have hp' : power a b p = 0 := by
    apply le_antisymm _ hp.1
    exact nonpos_of_mul_nonpos_right (by linarith only [hh,mul_nonneg hr.le hq.1]) hn
  have hq' : power a b q = 0 := by
    apply le_antisymm _ hq.1
    exact nonpos_of_mul_nonpos_right (by rw [hp'] at hh; linarith only [hh]) hr
  rcases hp.2 hp' with h₁|h₁ <;> rcases hq.2 hq' with h₂|h₂
  · exact (h.ne (h₁.trans h₂.symm)).elim
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₁,h₂⟩
  · exact (h.ne (h₁.trans h₂.symm)).elim

theorem Marked.tracks (hm : Marked P X) :
    ∃ f : ℂ → Edge, ∀ x ∈ X \ P, Carrier P (f x).1 (f x).2 ∧
      Interior (f x).1 (f x).2 x := by
  have hall : ∀ x : ℂ, ∃ e : Edge, x ∈ X \ P → Carrier P e.1 e.2 ∧ Interior e.1 e.2 x := by
    intro x
    by_cases hx : x ∈ X \ P
    · obtain ⟨hX,hP⟩ := mem_sdiff.mp hx
      obtain ⟨p,hp⟩ := hm x hX
      rcases hp.split with ⟨hp',rfl|⟨q,hc,hi⟩⟩ | hh
      · exact (hP hp').elim
      · exact ⟨(p,q),fun _ => ⟨hc,hi⟩⟩
      · exact (hP hh.2).elim
    exact ⟨(0,0),fun hh => (hx hh).elim⟩
  exact Classical.axiomOfChoice hall

end GP
end

/- GP.Touch -/

/-! Counting the unmerged base components after attaching the hub. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

def comp (P : Finset ℂ) (t : ℝ) := J id (level (P ×ˢ P) len t)
def joinedHub (P X : Finset ℂ) (t : ℝ) := J ends (level (menu P X) bill t)
def feet (P X : Finset ℂ) (t : ℝ) :=
  P.filter fun p => ∃ x ∈ X, TrueFoot P x p ∧ ‖p-x‖ ≤ t
def touched (P X : Finset ℂ) (t : ℝ) := (feet P X t).image (comp P t)
def hubLabel (P X : Finset ℂ) (t : ℝ) : Option ℂ → Option (ℂ → Prop)
  | none => none
  | some p => if comp P t p ∈ touched P X t then none else some (comp P t p)

variable {P X Y : Finset ℂ} {p q x : ℂ} {t : ℝ} {c : ℂ → Prop}

theorem mem_touch : c ∈ touched P X t ↔
    ∃ p, comp P t p = c ∧ ∃ x ∈ X, TrueFoot P x p ∧ ‖p-x‖ ≤ t := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    exact ⟨p,he,(mem_filter.mp hp).2⟩
  rintro ⟨p,hp,x,hx,hf,hle⟩
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hf.1,x,hx,hf,hle⟩,hp⟩

theorem comp_pair (hp : p ∈ P) (hq : q ∈ P) (hl : ‖p-q‖ ≤ t) :
    comp P t p = comp P t q :=
  class_eq.mpr (direct (f:=id) (i:=(p,q)) (level_mem.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hl⟩))

theorem touch_wire (hx : x ∈ X) (hf : Foot P x p) (hl : ‖p-x‖ ≤ t) :
    comp P t p ∈ touched P X t := by
  rcases hf.split with h|⟨hp,h⟩
  · exact mem_touch.mpr ⟨p,rfl,x,hx,h,hl⟩
  exact mem_touch.mpr ⟨x,(comp_pair hp h hl).symm,x,hx,⟨h,Or.inl rfl⟩,
    by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans hl⟩

theorem join_some (X : Finset ℂ) (hh : comp P t p = comp P t q) :
    joinedHub P X t (some p) (some q) := by
  apply (class_eq.mp hh).lift some
  rintro ⟨a,b⟩ he
  obtain ⟨hp,hl⟩ := level_mem.mp he
  exact direct (f:=ends) (i:=.base a b)
    (level_mem.mpr ⟨mem_menu.mpr (mem_product.mp hp),hl⟩)

theorem join_none (hh : comp P t p ∈ touched P X t) : joinedHub P X t none (some p) := by
  obtain ⟨q,hq,x,hx,hf,hl⟩ := mem_touch.mp hh
  exact J.trans (direct (f:=ends) (i:=.wire x q)
    (level_mem.mpr ⟨mem_menu.mpr ⟨hx,hf.foot⟩,hl⟩)) (join_some _ hq)

theorem label_join (a b : Option ℂ) :
    hubLabel P X t a = hubLabel P X t b ↔ joinedHub P X t a b := by
  constructor
  · cases a with
    | none =>
      cases b with
      | none => exact fun _ => J.refl _ _ _
      | some q =>
        by_cases hq : comp P t q ∈ touched P X t
        · exact fun _ => join_none hq
        simp [hubLabel,hq]
    | some p =>
      cases b with
      | none =>
        by_cases hp : comp P t p ∈ touched P X t
        · exact fun _ => J.symm (join_none hp)
        simp [hubLabel,hp]
      | some q =>
        simp only [hubLabel]
        split_ifs with hp hq hq
        · exact fun _ => J.trans (J.symm (join_none hp)) (join_none hq)
        · simp
        · simp
        exact fun h => join_some _ (Option.some.inj h)
  intro h
  apply (h (fun y => hubLabel P X t a = hubLabel P X t y) ?_).mp rfl
  intro i hi
  suffices he : hubLabel P X t (ends i).1 = hubLabel P X t (ends i).2 by simp only [he]
  obtain ⟨hm,hl⟩ := level_mem.mp hi
  have hm' := mem_menu.mp hm
  cases i with
  | base p q =>
    simp only [ends,hubLabel,comp_pair hm'.1 hm'.2 (show ‖p-q‖ ≤ t from hl)]
  | wire x p =>
    have ht := touch_wire hm'.1 hm'.2 (show ‖p-x‖ ≤ t from hl)
    simp only [ends,hubLabel,ite_eq_left ht]

theorem count_aug (P X : Finset ℂ) (t : ℝ) :
    count ends (hubSet P) (level (menu P X) bill t) + (touched P X t).card =
      count id P (level (P ×ˢ P) len t)+1 := by
  let C := P.image (comp P t)
  let T := touched P X t
  have hs : T ⊆ C := image_mono _ (filter_subset _ _)
  have hl : count ends (hubSet P) (level (menu P X) bill t) =
      ((hubSet P).image (hubLabel P X t)).card := by
    apply card_labels_eq
    intro x _ y _
    exact (label_join x y).trans class_eq.symm
  have he : (hubSet P).image (hubLabel P X t) = insert none ((C \ T).image some) := by
    ext c
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      cases a with
      | none => exact mem_insert_self _ _
      | some p =>
        by_cases ht : comp P t p ∈ touched P X t
        · simp [hubLabel,ht]
        rw [hubLabel,ite_eq_right ht]
        exact mem_insert_of_mem (mem_image_of_mem _
          (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_hub_some.mp ha),ht⟩))
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_image.mpr ⟨none,mem_insert_self _ _,rfl⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨some p,mem_hub_some.mpr hp,ite_eq_right hn⟩
  rw [hl,he,card_insert_of_notMem (by simp),card_image_of_injective _ (show Function.Injective (@some (ℂ → Prop)) from fun _ _ h => Option.some.inj h)]
  change (C \ T).card + 1 + T.card = C.card+1
  rw [add_right_comm,card_sdiff_add_card_eq_card hs]

end GP
end

/- GP.Formula -/

/-! Formula (1), in a form exact on all distances in a finite ambient set. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

def breaks (U : Finset ℂ) := (U ×ˢ U).image len
def net (P X : Finset ℂ) (t : ℝ) : ℝ := (touched P X t).card - (1:ℝ)

variable {P X Y U : Finset ℂ} {p q x : ℂ} {L : Functional}

theorem mem_breaks (hp : p ∈ U) (hq : q ∈ U) : ‖p-q‖ ∈ breaks U :=
  mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩

theorem breaks_exact (U : Finset ℂ) : ∃ L, ExactOn (breaks U) L := by
  apply exact_exists
  intro r hr
  obtain ⟨e,_,rfl⟩ := mem_image.mp hr
  exact norm_nonneg _

theorem Marked.nonempty (hm : Marked P X) (hx : X.Nonempty) : P.Nonempty := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨p,hp⟩ := hm x hx
  exact ⟨p,hp.1⟩

theorem Marked.mono (hm : Marked P X) (h : Y ⊆ X) : Marked P Y :=
  fun x hx => hm x (h hx)

theorem Marked.union (hm : Marked P X) (hn : Marked P Y) : Marked P (X ∪ Y) := by
  intro x hx
  exact (mem_union.mp hx).elim (hm x) (hn x)

theorem Marked.single (hm : Marked P X) (hx : x ∈ X) : Marked P {x} :=
  hm.mono (singleton_subset_iff.mpr hx)

theorem Marked.trueFoot (hm : Marked P X) (hx : x ∈ X) : ∃ p, TrueFoot P x p := by
  obtain ⟨p,hp⟩ := hm x hx
  rcases hp.split with h|h
  · exact ⟨p,h⟩
  exact ⟨x,h.2,Or.inl rfl⟩

theorem G_integral (hx : X.Nonempty) (hm : Marked P X)
    (hL : ExactOn (breaks U) L) (hp : P ⊆ U) (hu : X ⊆ U) :
    G P X = L (net P X) := by
  obtain ⟨A,ha⟩ := greedy_for len (all_inside P)
  obtain ⟨F,hf⟩ := greedy_for bill (menu_inside P X)
  have hn := hm.nonempty hx
  have h₁ : ∀ e ∈ P ×ˢ P, len e ∈ breaks U :=
    fun _ he => mem_breaks (hp (mem_product.mp he).1) (hp (mem_product.mp he).2)
  have h₂ : ∀ e ∈ menu P X, bill e ∈ breaks U := by
    intro e he
    have h := mem_menu.mp he
    cases e with
    | base p q => exact mem_breaks (hp h.1) (hp h.2)
    | wire x p => exact mem_breaks (hp h.2.1) (hu h.1)
  rw [G,ha.mst hn,aug_eq_greedy hx hm hf,ha.integral hL h₁ (all_span P) hn,
    hf.integral hL h₂ (menu_spans hx hm) (hub_nonempty P),← map_sub]
  congr 1
  funext t
  have h := congrArg (fun n : ℕ => (n:ℝ)) (count_aug P X t)
  simp only [Nat.cast_add,Nat.cast_one] at h
  simp only [Pi.sub_apply,net]
  linarith only [h]

theorem touched_mono (P : Finset ℂ) (h : X ⊆ Y) (t : ℝ) :
    touched P X t ⊆ touched P Y t := by
  intro c hc
  obtain ⟨p,hp,x,hx,hf,hl⟩ := mem_touch.mp hc
  exact mem_touch.mpr ⟨p,hp,x,h hx,hf,hl⟩

theorem touched_union (P X Y : Finset ℂ) (t : ℝ) :
    touched P (X ∪ Y) t = touched P X t ∪ touched P Y t := by
  refine Subset.antisymm ?_ (union_subset (touched_mono P subset_union_left t)
    (touched_mono P subset_union_right t))
  intro c hc
  obtain ⟨p,hp,x,hx,hf,hl⟩ := mem_touch.mp hc
  rcases mem_union.mp hx with h|h
  · exact mem_union_left _ (mem_touch.mpr ⟨p,hp,x,h,hf,hl⟩)
  exact mem_union_right _ (mem_touch.mpr ⟨p,hp,x,h,hf,hl⟩)

theorem G_mono (hx : X.Nonempty) (hm : Marked P Y) (h : X ⊆ Y) :
    G P X ≤ G P Y := by
  obtain ⟨L,hL⟩ := breaks_exact (P ∪ Y)
  rw [G_integral hx (hm.mono h) hL subset_union_left (h.trans subset_union_right),
    G_integral (hx.mono h) hm hL subset_union_left subset_union_right]
  apply hL.mono
  exact fun t _ _ => sub_le_sub (Nat.cast_le.mpr (card_le_card (touched_mono P h t))) le_rfl

theorem G_submodular (hm : Marked P X) (hn : Marked P Y)
    (hi : (X ∩ Y).Nonempty) : G P (X ∪ Y) + G P (X ∩ Y) ≤ G P X + G P Y := by
  obtain ⟨L,hL⟩ := breaks_exact (P ∪ (X ∪ Y))
  have hx : X.Nonempty := hi.mono inter_subset_left
  have hy : Y.Nonempty := hi.mono inter_subset_right
  have hX : X ⊆ P ∪ (X ∪ Y) := subset_union_left.trans subset_union_right
  have hY : Y ⊆ P ∪ (X ∪ Y) := subset_union_right.trans subset_union_right
  rw [G_integral (hx.mono subset_union_left) (hm.union hn) hL subset_union_left subset_union_right,
    G_integral hi (hm.mono inter_subset_left) hL subset_union_left (inter_subset_left.trans hX),
    G_integral hx hm hL subset_union_left hX,G_integral hy hn hL subset_union_left hY,
    ← map_add,← map_add]
  apply hL.mono
  intro t _ _
  have hs : touched P (X ∩ Y) t ⊆ touched P X t ∩ touched P Y t :=
    subset_inter (touched_mono _ inter_subset_left _) (touched_mono _ inter_subset_right _)
  have h := Nat.add_le_add_left (card_le_card hs) (touched P X t ∪ touched P Y t).card
  rw [card_union_add_card_inter] at h
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_add] at h'
  simp only [Pi.add_apply,net,touched_union]
  linarith only [h']

end GP
end

/- GP.Single -/

/-! A single open mark produces two pulses and one merger. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

variable {P X Y : Finset ℂ} {p q x a : ℂ} {t : ℝ}

theorem Carrier.comp_ne (hc : Carrier P p q) (ht : t < ‖p-q‖) :
    comp P t p ≠ comp P t q := by
  obtain ⟨_,_,A,_,hp,hq,h⟩ := hc
  intro heq
  apply hq
  apply ((class_eq.mp heq) (fun z => z ∈ A) ?_).mp hp
  rintro ⟨u,v⟩ he
  obtain ⟨huv,hl⟩ := level_mem.mp he
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  have hl' : ‖u-v‖ < ‖p-q‖ := lt_of_le_of_lt hl ht
  constructor
  · intro h₁
    by_contra h₂
    exact (not_le.mpr hl') (h u h₁ v hv h₂)
  intro h₁
  by_contra h₂
  rw [norm_sub_rev] at hl'
  exact (not_le.mpr hl') (h v h₁ u hu h₂)

theorem Motion.Interior.distances (h : Interior p q x) (hne : p ≠ q) :
    ‖p-x‖ + ‖q-x‖ = ‖p-q‖ ∧ 0 < ‖p-x‖ ∧ 0 < ‖q-x‖ := by
  obtain ⟨r,hr,hr',rfl⟩ := h
  have hh : q-(p+↑r*(q-p)) = (↑(1-r:ℝ):ℂ)*(q-p) := by push_cast; ring
  rw [norm_sub_rev p (p+_),add_sub_cancel_left,hh,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,
    abs_of_pos (sub_pos.mpr hr'),norm_sub_rev q p]
  have hn := norm_sub_pos_iff.mpr hne
  exact ⟨by ring,mul_pos hr hn,mul_pos (sub_pos.mpr hr') hn⟩

theorem TrueFoot.at_mem (h : TrueFoot P x p) (hx : x ∈ P) : p=x := by
  rcases h.2 with e|⟨q,hc,hi⟩
  · exact e.symm
  exact (hc.interior_out hi hx).elim

theorem TrueFoot.at_open (h : TrueFoot P x a) (hc : Carrier P p q) (hi : Interior p q x) :
    a=p ∨ a=q := by
  rcases h.2 with e|⟨b,hb,hj⟩
  · exact (hc.interior_out hi (e.symm ▸ h.1)).elim
  exact (hb.unique_interior hc hj hi).imp And.left And.left

theorem net_vertex (hx : x ∈ P) (ht : 0 ≤ t) : net P {x} t = 0 := by
  have he : touched P {x} t = {comp P t x} := by
    ext c
    constructor
    · intro h
      obtain ⟨p,rfl,y,hy,hf,_⟩ := mem_touch.mp h
      rw [mem_singleton.mp hy] at hf
      rw [hf.at_mem hx,mem_singleton]
    intro h
    exact mem_touch.mpr ⟨x,(mem_singleton.mp h).symm,x,mem_singleton_self _,
      ⟨hx,Or.inl rfl⟩,by simpa using ht⟩
  simp [net,he]

def flag (p : ℂ → Prop) (r t : ℝ) : Finset (ℂ → Prop) :=
  if t < r then ∅ else {p}

theorem mem_flag {c l : ℂ → Prop} {r : ℝ} : c ∈ flag l r t ↔ l=c ∧ r ≤ t := by
  unfold flag
  split_ifs with h
  · simp [not_le.mpr h]
  simp [le_of_not_gt h,eq_comm]

theorem touch_interior (hc : Carrier P p q) (hi : Interior p q x) (t : ℝ) :
    touched P {x} t = flag (comp P t p) ‖p-x‖ t ∪ flag (comp P t q) ‖q-x‖ t := by
  ext c
  rw [mem_union,mem_flag,mem_flag,mem_touch]
  constructor
  · rintro ⟨a,ha,y,hy,hf,hl⟩
    rw [mem_singleton.mp hy] at hf hl
    rcases hf.at_open hc hi with rfl|rfl
    · exact Or.inl ⟨ha,hl⟩
    exact Or.inr ⟨ha,hl⟩
  rintro (⟨h,hl⟩|⟨h,hl⟩)
  · exact ⟨p,h,x,mem_singleton_self _,⟨hc.1,Or.inr ⟨q,hc,hi⟩⟩,hl⟩
  exact ⟨q,h,x,mem_singleton_self _,⟨hc.2.1,Or.inr ⟨p,hc.symm,hi.symm⟩⟩,hl⟩

theorem net_interior (hc : Carrier P p q) (hi : Interior p q x) :
    net P {x} = pulse ‖p-q‖ - pulse ‖p-x‖ - pulse ‖q-x‖ := by
  funext t
  rw [net,touch_interior hc hi]
  by_cases ht : t < ‖p-q‖
  · have hn := hc.comp_ne ht
    by_cases h₁ : t < ‖p-x‖ <;> by_cases h₂ : t < ‖q-x‖ <;>
      simp [pulse,flag,ht,h₁,h₂,hn]
    norm_num
  have he := comp_pair hc.1 hc.2.1 (le_of_not_gt ht)
  obtain ⟨h,hp,hq⟩ := hi.distances hc.ne
  have h₁ : ¬t < ‖p-x‖ := by linarith
  have h₂ : ¬t < ‖q-x‖ := by linarith
  simp [pulse,flag,he,ht,h₁,h₂]

theorem G_single (hm : Marked P {x}) : G P {x} = 0 := by
  obtain ⟨L,hL⟩ := breaks_exact (insert x P)
  have hP : P ⊆ insert x P := subset_insert _ _
  have hX : x ∈ insert x P := mem_insert_self _ _
  rw [G_integral (singleton_nonempty x) hm hL hP (singleton_subset_iff.mpr hX)]
  obtain ⟨p,hp,h|⟨q,hc,hi⟩⟩ := hm.trueFoot (mem_singleton_self _)
  · rw [← map_zero L]
    exact hL.congr fun t ht _ => net_vertex (h.symm ▸ hp) ht
  rw [net_interior hc hi,map_sub,map_sub,hL.pulse_eq _ (mem_breaks (hP hp) (hP hc.2.1)),
    hL.pulse_eq _ (mem_breaks (hP hp) hX),hL.pulse_eq _ (mem_breaks (hP hc.2.1) hX)]
  linarith only [(hi.distances hc.ne).1]

theorem G_nonneg (hx : X.Nonempty) (hm : Marked P X) : 0 ≤ G P X := by
  obtain ⟨x,hx⟩ := hx
  exact (G_single (hm.single hx)).symm.le.trans
    (G_mono (singleton_nonempty x) hm (singleton_subset_iff.mpr hx))

theorem G_union (hm : Marked P X) (hn : Marked P Y)
    (hi : (X ∩ Y).Nonempty) : G P (X ∪ Y) ≤ G P X + G P Y :=
  le_trans (le_add_of_nonneg_right (G_nonneg hi (hm.mono inter_subset_left)))
    (G_submodular hm hn hi)

end GP
end

/- GP.Locks -/

/-! Real linear equations for velocities. An open mark adds two real
variables and two equations. No reduction to one open mark is needed. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.Motion

def detL (z : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun v := z.re * v.im - z.im * v.re
  map_add' := by intro x y; simp only [Complex.add_im,Complex.add_re]; ring
  map_smul' := by intro r x; simp only [Complex.smul_im,Complex.smul_re,
    RingHom.id_apply,smul_eq_mul]; ring

def dotL (z : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun := dot z
  map_add' := by intro x y; simp only [dot,Complex.add_im,Complex.add_re]; ring
  map_smul' := by intro r x; simp only [dot,Complex.smul_im,Complex.smul_re,
    RingHom.id_apply,smul_eq_mul]; ring

theorem parallel_of_det {p q : ℂ} {v : ℂ → ℂ}
    (h : detL (p-q) (v p-v q) = 0) : parallel (p-q) (v p-v q) := by
  by_cases he : p=q
  · subst q
    exact ⟨0,by simp⟩
  generalize hz : p-q=z at *
  generalize hv : v p - v q=w at *
  have hn : z ≠ 0 := hz ▸ sub_ne_zero.mpr he
  change z.re*w.im-z.im*w.re=0 at h
  by_cases hr : z.re=0
  · have hi : z.im ≠ 0 := fun h' => hn (Complex.ext hr h')
    refine ⟨w.im/z.im,?_⟩
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero,hr,mul_zero]
    · apply (mul_eq_zero.mp (show z.im*w.re = 0 by rw [hr] at h; linarith)).resolve_left hi
    · exact (div_mul_cancel₀ w.im hi).symm
  refine ⟨w.re/z.re,?_⟩
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  · exact (div_mul_cancel₀ w.re hr).symm
  · field_simp
    linarith

theorem parallel_join {p q x : ℂ} {v : ℂ → ℂ} (hi : Interior p q x)
    (ha : parallel (p-x) (v p-v x)) (hb : parallel (q-x) (v q-v x)) :
    parallel (p-q) (v p-v q) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨r,_,_,he⟩ := hi
  refine ⟨r*a+(1-r)*b,?_⟩
  rw [show v p-v q = (v p-v x)-(v q-v x) by ring,ha,hb,he]
  push_cast
  ring

variable {P X U : Finset ℂ} {A E : Finset Edge} {f : ℂ → Edge} {v : ℂ → ℂ}

def Represents (P : Finset ℂ) (A : Finset Edge) : Prop :=
  A ⊆ H P ∧ ∀ p q, Carrier P p q → (p,q) ∈ A ∨ (q,p) ∈ A

def Tracks (P X : Finset ℂ) (f : ℂ → Edge) : Prop :=
  ∀ x ∈ X \ P, Carrier P (f x).1 (f x).2 ∧ Interior (f x).1 (f x).2 x

theorem slides_of_tracks (hf : Tracks P X f)
    (h : ∀ x ∈ X \ P, detL ((f x).1-x) (v (f x).1-v x)=0 ∧
      detL ((f x).2-x) (v (f x).2-v x)=0) : Slides P X v := by
  intro x hx p q hc hi
  have ht := mem_sdiff.mpr ⟨hx,hc.interior_out hi⟩
  obtain ⟨ha,hj⟩ := hf x ht
  obtain ⟨hl,hr⟩ := h x ht
  have hh : detL (p-x) (v p-v x)=0 ∧ detL (q-x) (v q-v x)=0 := by
    rcases hc.unique_interior ha hi hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hl,hr⟩
    exact ⟨hr,hl⟩
  exact ⟨parallel_join hi (parallel_of_det hh.1) (parallel_of_det hh.2),parallel_of_det hh.1⟩

theorem represents_dot (ha : Represents P A) {r : ℝ → ℝ}
    (h : ∀ e ∈ A, dot (e.1-e.2) (displacement v e) = r (len e))
    (p q : ℂ) (hp : Carrier P p q) :
    dot (p-q) (v p-v q) = r ‖p-q‖ := by
  rcases ha.2 p q hp with he | he
  · exact h (p,q) he
  rw [norm_sub_rev p q,← show dot (q-p) (v q-v p) = r ‖q-p‖ from h (q,p) he]
  simp only [dot,Complex.sub_re,Complex.sub_im]
  ring

theorem constraints (ha : Represents P A) {r : ℝ → ℝ}
    (h : ∀ e ∈ A, dot (e.1-e.2) (displacement v e) = r (len e))
    (hd : r (D P)=0) : Ties P v ∧ fixedTop P v := by
  have hh := represents_dot ha h
  constructor
  · intro p q a b h₁ h₂ he
    rw [hh _ _ h₁,hh _ _ h₂,he]
  intro e he hl
  unfold displacement
  rw [hh _ _ (mem_H.mp he),show ‖e.1-e.2‖ = D P from hl,hd]

end GP.Motion
end

/- GP.Rank -/

/-! Count dimensions by an injective real-linear map. Its extra scalar
variables specify a common half-derivative of squared length per class. -/
noncomputable section
open scoped Classical
open Finset Module
namespace GP.Motion

def readAt {α V : Type} [AddCommGroup V] [Module ℝ V] (U : Finset α) (x : α) :
    (↥U → V) →ₗ[ℝ] V :=
  if hx : x ∈ U then LinearMap.proj (φ:=fun _ : ↥U => V) ⟨x,hx⟩ else 0

@[simp] theorem read_subtype {α V : Type} [AddCommGroup V] [Module ℝ V] (U : Finset α)
    (x : ↥U) (h : ↥U → V) : readAt U x.1 h = h x := by
  simp [readAt,x.property]

abbrev Rates (A : Finset Edge) := ↥(A.image len) → ℝ
abbrev Vars (U : Finset ℂ) (A : Finset Edge) := (↥U → ℂ) × Rates A
abbrev Tests (I : Finset ℂ) (A E : Finset Edge) :=
  ℂ × (↥E → ℝ) × (↥I → ℝ × ℝ) × (↥A → ℝ) × ℝ

variable {P X U : Finset ℂ} {A E : Finset Edge} {γ ε : ℝ}

def vel (U : Finset ℂ) (A : Finset Edge) (z : ℂ) : Vars U A →ₗ[ℝ] ℂ :=
  (readAt U z).comp (LinearMap.fst _ _ _)

def rate (U : Finset ℂ) (A : Finset Edge) (d : ℝ) : Vars U A →ₗ[ℝ] ℝ :=
  (readAt (A.image len) d).comp (LinearMap.snd _ _ _)

def lock (U : Finset ℂ) (A : Finset Edge) (p q : ℂ) : Vars U A →ₗ[ℝ] ℝ :=
  (detL (p-q)).comp (vel U A p - vel U A q)

def systemL (P X U : Finset ℂ) (A E : Finset Edge) (f : ℂ → Edge) :
    Vars U A →ₗ[ℝ] Tests (X \ P) A E :=
  (vel U A 0).prod <|
    (LinearMap.pi (fun e : ↥E => lock U A e.val.1 e.val.2)).prod <|
      (LinearMap.pi (fun x : ↥(X \ P) =>
        (lock U A (f x).1 x).prod (lock U A (f x).2 x))).prod <|
        (LinearMap.pi (fun e : ↥A => (dotL (e.val.1-e.val.2)).comp
          (vel U A e.val.1 - vel U A e.val.2) - rate U A (len e.val))).prod (rate U A (D P))

/-- Fixing the marks and the directions fixes the remaining network points. -/
def NoFlex (P X U : Finset ℂ) (E : Finset Edge) : Prop :=
  ∀ v : ℂ → ℂ, (∀ z ∈ P ∪ X, v z=0) →
    (∀ e ∈ E, parallel (e.1-e.2) (displacement v e)) → ∀ z ∈ U, v z=0

theorem system_injective (ex : Extreme γ ε P X) (ha : Represents P A)
    {f : ℂ → Edge} (hf : Tracks P X f)
    (hc : Connects E X) (he : segLength E = steinerLength X) (hn : NoFlex P X U E) :
    Function.Injective (systemL P X U A E f) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  let v := fun z => vel U A z w
  let r := fun d => rate U A d w
  have hv0 : v 0 = 0 := congrArg Prod.fst hw
  have hp : ∀ e ∈ E, parallel (e.1-e.2) (displacement v e) := by
    intro e h
    apply parallel_of_det (v:=v)
    exact congrFun (congrArg (fun t => t.2.1) hw) ⟨e,h⟩
  have hs : Slides P X v := by
    apply slides_of_tracks hf
    intro x h
    have hl := congrFun (congrArg (fun t => t.2.2.1) hw) ⟨x,h⟩
    exact ⟨congrArg Prod.fst hl,congrArg Prod.snd hl⟩
  have hd : ∀ e ∈ A, dot (e.1-e.2) (displacement v e) = r (len e) :=
    fun e h => sub_eq_zero.mp (congrFun (congrArg (fun t => t.2.2.2.1) hw) ⟨e,h⟩)
  have htop : r (D P)=0 := congrArg (fun t => t.2.2.2.2) hw
  obtain ⟨ht,hD⟩ := constraints ha hd htop
  have hz := extreme_rigid ex hc he hp hv0 ht hs hD
  have hu := hn v hz hp
  apply Prod.ext
  · funext z
    have h := hu z z.property
    change readAt U z.val w.1 = 0 at h
    rw [read_subtype] at h
    exact h
  · funext d
    have hh : r d.val = 0 := by
      obtain ⟨e,he',hd'⟩ := mem_image.mp d.property
      have hl := mem_H.mp (ha.1 he')
      rw [← hd',← hd e he',displacement,hz _ (mem_union_left X hl.1),
        hz _ (mem_union_left X hl.2.1)]
      simp [dot]
    change readAt (A.image len) d.val w.2 = 0 at hh
    rw [read_subtype] at hh
    exact hh

theorem rank_bound (ex : Extreme γ ε P X) (ha : Represents P A)
    (hc : Connects E X) (he : segLength E = steinerLength X) (hn : NoFlex P X U E) :
    2*U.card + (A.image len).card ≤ 2+E.card+2*(X \ P).card+A.card+1 := by
  obtain ⟨f,hf⟩ := ex.hm.tracks
  have hj := system_injective ex ha (f:=f) hf hc he hn
  have h := LinearMap.finrank_le_finrank_of_injective hj
  simp only [Vars,Rates,Tests,finrank_prod,finrank_pi_fintype,Complex.finrank_real_complex,
    finrank_self,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at h
  omega

end GP.Motion
end

/- GP.Reduced -/

/-! A reduced minimizer has no nontrivial length-preserving deformation
fixing the marks and the edge directions. The argument works by collapsing
an edge, and uses no unproved description of Steiner points. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

def vertices (E : Finset Edge) : Finset ℂ := E.image Prod.fst ∪ E.image Prod.snd

structure Reduced (X : Finset ℂ) (E : Finset Edge) : Prop where
  conn : Connects E X
  best : segLength E = steinerLength X
  few : ∀ F : Finset Edge, Connects F X → segLength F ≤ segLength E → E.card ≤ F.card

variable {P X : Finset ℂ} {E : Finset Edge} {e : Edge} {x y : ℂ}

theorem Reduced.no_contract (hs : Reduced X E) (he : e ∈ E)
    {u : ℂ → ℂ} (hx : ∀ z ∈ X, u z = z) (hc : (∑ a ∈ E, distCost u a) ≤ segLength E) :
    u e.1 ≠ u e.2 := by
  intro h
  let F := (E.erase e).image (pushPair u)
  have hF : Connects F X := by
    rw [← pair_spans]
    intro a ha b hb
    have j := pair_spans.mpr hs.conn a ha b hb
    rw [← hx a ha,← hx b hb]
    apply j.lift u
    intro i hi
    by_cases hh : i=e
    · subst i
      change J id F (u e.1) (u e.2)
      rw [h]
    exact direct (f:=id) (mem_image_of_mem (pushPair u) (mem_erase.mpr ⟨hh,hi⟩))
  have hl : segLength F ≤ segLength E := by
    apply (seg_image_le u _).trans
    apply le_trans _ hc
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => norm_nonneg _)
  exact not_le.mpr (card_erase_lt_of_mem he) (le_trans (hs.few F hF hl) card_image_le)

theorem Reduced.distinct (hs : Reduced X E) (he : e ∈ E) : e.1 ≠ e.2 :=
  hs.no_contract he (u:=id) (fun _ _ => rfl) le_rfl

theorem Reduced.joined (hs : Reduced X E) (hx : x ∈ X) (hy : y ∈ vertices E) :
    J id E x y := by
  let u := fun z => if J id E x z then z else x
  have hu : ∀ z ∈ X, u z = z := fun z hz => ite_eq_left (pair_spans.mpr hs.conn x hx z hz)
  have hj : ∀ i ∈ E, J id E x i.1 ↔ J id E x i.2 := by
    intro i hi
    have h := direct (f:=id) hi
    exact ⟨fun j => j.trans h,fun j => j.trans h.symm⟩
  have hc : (∑ i ∈ E, distCost u i) ≤ segLength E := by
    apply sum_le_sum
    intro i hi
    by_cases h : J id E x i.1
    · simp [distCost,u,h,(hj i hi).mp h]
    simp [distCost,u,h,mt (hj i hi).mpr h]
  have hh : ∀ i ∈ E, J id E x i.1 ∧ J id E x i.2 := by
    intro i hi
    have h : J id E x i.1 := by
      by_contra hn
      exact hs.no_contract hi hu hc (by simp [u,hn,mt (hj i hi).mpr hn])
    exact ⟨h,(hj i hi).mp h⟩
  rcases mem_union.mp hy with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (hh i hi).1
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact (hh i hi).2

namespace Motion

theorem scale_cost {v : ℂ → ℂ} {r : ℝ} (h : displacement v e = (r:ℂ)*(e.1-e.2))
    (t : ℝ) : distCost (drift v t) e = |1+t*r| * len e := by
  rw [distCost,drift_sub,show v e.1-v e.2 = (r:ℂ)*(e.1-e.2) from h,move]
  rw [show e.1-e.2+↑t*(↑r*(e.1-e.2)) = (↑(1+t*r:ℝ):ℂ)*(e.1-e.2) by push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem opposite_cost {v : ℂ → ℂ} {r : Edge → ℝ} {t : ℝ}
    (hp : ∀ e ∈ E, displacement v e = (r e:ℂ)*(e.1-e.2))
    (hb : ∀ e ∈ E, |t*r e| ≤ 1) :
    cost E v t + cost E v (-t) = 2 * segLength E := by
  unfold cost segLength
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨ha,hc⟩ := abs_le.mp (hb i hi)
  rw [scale_cost (hp i hi),scale_cost (hp i hi),abs_of_nonneg (by linarith : 0 ≤ 1+t*r i),
    abs_of_nonneg (by linarith : 0 ≤ 1+ -t*r i)]
  unfold len
  ring

end Motion

theorem Reduced.pin_edges (hs : Reduced X E) {v : ℂ → ℂ}
    (hv : ∀ z ∈ X, v z=0)
    (hp : ∀ e ∈ E, parallel (e.1-e.2) (displacement v e)) :
    ∀ i ∈ E, v i.1 = v i.2 := by
  have aux : ∀ i : Edge, ∃ r : ℝ, i ∈ E → displacement v i = (r:ℂ)*(i.1-i.2) := by
    intro i
    by_cases hi : i ∈ E
    · obtain ⟨r,hr⟩ := hp i hi
      exact ⟨r,fun _ => hr⟩
    exact ⟨0,fun h => (hi h).elim⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice aux
  intro i hi
  by_contra hne
  have hri : r i ≠ 0 := by
    intro h
    apply hne
    apply sub_eq_zero.mp
    simpa [h,displacement] using hr i hi
  obtain ⟨e,he,hmax⟩ := exists_max_image E (fun a => |r a|) ⟨i,hi⟩
  have hpos : 0 < |r e| := (abs_pos.mpr hri).trans_le (hmax i hi)
  let t := -(r e)⁻¹
  have hb : ∀ a ∈ E, |t*r a| ≤ 1 := by
    intro a ha
    rw [abs_mul,show |t| = |r e|⁻¹ by simp [t,abs_inv]]
    exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_one]; exact hmax a ha)
  have hcost := opposite_cost hr hb
  have hfix : ∀ s : ℝ, ∀ z ∈ X, drift v s z = z := by
    intro s z hz
    simp [drift,move,hv z hz]
  have hlow : segLength E ≤ cost E v (-t) := by
    have heq : X.image (drift v (-t)) = X := by
      rw [image_congr (show ∀ z ∈ X, drift v (-t) z=id z from hfix _),image_id]
    have h := steiner_image_le (drift v (-t)) hs.conn
    rwa [heq,← hs.best] at h
  have hup : cost E v t ≤ segLength E := by linarith only [hcost,hlow]
  apply hs.no_contract he (hfix t) hup
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  change distCost (drift v t) e = 0
  rw [scale_cost (hr e he)]
  simp [t,inv_mul_cancel₀ (abs_pos.mp hpos)]

theorem Reduced.pin (hs : Reduced X E) (hx : X.Nonempty) (P : Finset ℂ) :
    NoFlex P X (P ∪ X ∪ vertices E) E := by
  intro v hv hp z hz
  rcases mem_union.mp hz with h|h
  · exact hv z h
  obtain ⟨x,hx⟩ := hx
  have h0 : ∀ y ∈ X, v y=0 := fun y hy => hv y (mem_union_right _ hy)
  have hh := hs.pin_edges h0 hp
  exact ((hs.joined hx h) (fun y => v y=0)
    (fun i hi => iff_of_eq (congrArg (· = (0:ℂ)) (hh i hi)))).mp (h0 x hx)

end GP
end

/- GP.Counting -/

/-! The dimension inequalities in §§3-4. -/
noncomputable section
open scoped Classical
open Finset Module
namespace GP.Motion

variable {γ ε : ℝ} {P X : Finset ℂ} {A E : Finset Edge}

def free (P X : Finset ℂ) (E : Finset Edge) := (X ∪ vertices E) \ P

/-- Required counting input from the minimal-tree step. The number of
unmarked branch points outside P is at least (|E|-1)/2. -/
def Enough (P X : Finset ℂ) (E : Finset Edge) : Prop :=
  E.card ≤ 2 * (vertices E \ (P ∪ X)).card + 1

theorem count_free (P X : Finset ℂ) (E : Finset Edge) :
    (free P X E).card = (X \ P).card + (vertices E \ (P ∪ X)).card := by
  have he : free P X E = (X \ P) ∪ (vertices E \ (P ∪ X)) := by
    ext z
    simp only [free,mem_sdiff,mem_union]
    tauto
  rw [he,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2
    (mem_union_right _ (mem_sdiff.mp h₁).1)

theorem count_total (P X : Finset ℂ) (E : Finset Edge) :
    (P ∪ X ∪ vertices E).card = P.card + (free P X E).card := by
  have h : P ∪ X ∪ vertices E = P ∪ free P X E := by
    ext z
    simp only [free,mem_sdiff,mem_union]
    tauto
  rw [h,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁

theorem extreme_lower (ex : Extreme γ ε P X) (ha : Represents P A)
    (hs : Reduced X E) (he : Enough P X E) :
    2*P.card + (A.image len).card ≤ A.card+4 := by
  have h := rank_bound ex ha hs.conn hs.best (hs.pin ex.hx P)
  rw [count_total,count_free] at h
  unfold Enough at he
  omega

theorem Represents.top (ha : Represents P A) (hn : 2 ≤ P.card) : D P ∈ A.image len := by
  have ht : Ties P (fun _ => 0) := by
    intro p q a b _ _ _
    simp [dot]
  obtain ⟨B,e,he,hB,_,heD,_⟩ := common_last ht hn
  rcases ha.2 _ _ (mem_H.mp (hB he)) with hh|hh
  · exact mem_image.mpr ⟨e,hh,heD⟩
  exact mem_image.mpr ⟨(e.2,e.1),hh,(norm_sub_rev e.2 e.1).trans heD⟩

theorem force_equal (ex : Extreme γ ε P X) (ha : Represents P A)
    (hs : Reduced X E) (he : Enough P X E) (hu : A.card+3 ≤ 2*P.card) :
    A.card+3 = 2*P.card ∧ ∀ p q, Carrier P p q → ‖p-q‖ = 1 := by
  have h := extreme_lower ex ha hs he
  have hd := ha.top ex.hn
  have hp : 0 < (A.image len).card := card_pos.mpr ⟨_,hd⟩
  have hc : (A.image len).card = 1 := by omega
  have hm : A.image len = {D P} := by
    obtain ⟨d,hd'⟩ := card_eq_one.mp hc
    rw [hd'] at hd ⊢
    rw [mem_singleton.mp hd]
  refine ⟨by omega,?_⟩
  intro p q hc'
  have hh : ‖p-q‖ ∈ A.image len := by
    rcases ha.2 _ _ hc' with hh|hh
    · exact mem_image.mpr ⟨(p,q),hh,rfl⟩
    exact mem_image.mpr ⟨(q,p),hh,norm_sub_rev _ _⟩
  rw [hm,mem_singleton] at hh
  exact hh.trans ex.unitD

end GP.Motion
end

/- GP.Marginal -/

/-! Deleting a mark costs at most one bottleneck, and deleting an
unused base vertex never decreases G. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

variable {P R X Y : Finset ℂ} {x p q : ℂ} {t : ℝ}

theorem top_carrier (hn : 2 ≤ P.card) : ∃ p q, Carrier P p q ∧ ‖p-q‖=D P := by
  have ht : Ties P (fun _ => 0) := by
    intro p q a b _ _ _
    simp [dot]
  obtain ⟨B,e,he,hB,_,heD,_⟩ := common_last ht hn
  exact ⟨e.1,e.2,mem_H.mp (hB he),heD⟩

theorem D_pos (hn : 2 ≤ P.card) : 0 < D P := by
  obtain ⟨p,q,hc,hd⟩ := top_carrier hn
  rw [← hd]
  exact norm_sub_pos_iff.mpr hc.ne

theorem TrueFoot.short (hn : 2 ≤ P.card) (h : TrueFoot P x p) : ‖p-x‖ < D P := by
  rcases h.2 with h|⟨q,hq,hi⟩
  · rw [h,sub_self,norm_zero]
    exact D_pos hn
  obtain ⟨he,_,hh⟩ := hi.distances hq.ne
  linarith only [he,hh,hq.le_short (short_D hn)]

theorem net_top (hn : 2 ≤ P.card) (hx : X.Nonempty) (hm : Marked P X)
    (ht : D P ≤ t) : net P X t = 0 := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨p,hp⟩ := hm.trueFoot hx
  obtain ⟨E,hi,hc,hl⟩ := short_D hn
  have hs : E ⊆ level (P ×ˢ P) len t :=
    fun i he => level_mem.mpr ⟨mem_product.mpr (hi i he),(hl i he).trans ht⟩
  have he : touched P X t = {comp P t p} := by
    ext c
    constructor
    · intro h
      obtain ⟨q,rfl,_,_,hq,_⟩ := mem_touch.mp h
      exact mem_singleton.mpr (class_eq.mpr ((pair_spans.mpr hc q hq.1 p hp.1).mono hs))
    intro h
    exact mem_touch.mpr ⟨p,(mem_singleton.mp h).symm,x,hx,hp,(hp.short hn).le.trans ht⟩
  simp [net,he]

theorem G_add_bound (hn : 2 ≤ P.card) (hx : X.Nonempty) (hm : Marked P X)
    (hy : Y.Nonempty) (hk : Marked P Y) :
    G P (X ∪ Y) ≤ G P X + G P Y + D P := by
  obtain ⟨L,hL⟩ := breaks_exact (P ∪ (X ∪ Y))
  have hX : X ⊆ P ∪ (X ∪ Y) := subset_union_left.trans subset_union_right
  have hY : Y ⊆ P ∪ (X ∪ Y) := subset_union_right.trans subset_union_right
  have hd : D P ∈ breaks (P ∪ (X ∪ Y)) := by
    obtain ⟨p,q,hc,he⟩ := top_carrier hn
    rw [← he]
    exact mem_breaks (mem_union_left _ hc.1) (mem_union_left _ hc.2.1)
  rw [G_integral (hx.mono subset_union_left) (hm.union hk) hL subset_union_left subset_union_right,
    G_integral hx hm hL subset_union_left hX,G_integral hy hk hL subset_union_left hY,
    ← hL.pulse_eq _ hd,← map_add,← map_add]
  apply hL.mono
  intro t _ _
  by_cases ht : t < D P
  · have h := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (touched P X t) (touched P Y t))
    rw [Nat.cast_add] at h
    simp only [Pi.add_apply,net,touched_union,pulse,ite_eq_left ht]
    linarith only [h]
  simp only [Pi.add_apply,net_top hn (hx.mono subset_union_left) (hm.union hk) (le_of_not_gt ht),
    net_top hn hx hm (le_of_not_gt ht),net_top hn hy hk (le_of_not_gt ht),pulse,ite_eq_right ht,
    add_zero,le_refl]

theorem G_erase_bound (hn : 2 ≤ P.card) (hx : x ∈ X) (hm : Marked P X)
    (hy : (X.erase x).Nonempty) : G P X ≤ G P (X.erase x) + D P := by
  have h := G_add_bound hn hy (hm.mono (erase_subset x X)) (singleton_nonempty x) (hm.single hx)
  rwa [G_single (hm.single hx),add_zero,union_comm,← insert_eq,insert_erase hx] at h

theorem Carrier.restrict (hc : Carrier P p q) (hr : R ⊆ P) (hp : p ∈ R) (hq : q ∈ R) :
    Carrier R p q := by
  obtain ⟨_,_,A,_,h₁,h₂,h⟩ := hc
  refine ⟨hp,hq,A ∩ R,inter_subset_right,mem_inter.mpr ⟨h₁,hp⟩,fun he => h₂ (mem_inter.mp he).1,?_⟩
  intro a ha b hb hh
  exact h a (mem_inter.mp ha).1 b (hr hb) (fun h' => hh (mem_inter.mpr ⟨h',hb⟩))

def Uses (P X R : Finset ℂ) : Prop := ∀ x ∈ X, ∀ p, TrueFoot P x p → p ∈ R

theorem Uses.restrict (h : Uses P X R) (hr : R ⊆ P) (hx : x ∈ X) (hf : TrueFoot P x p) :
    TrueFoot R x p := by
  have hp := h x hx p hf
  refine ⟨hp,?_⟩
  rcases hf.2 with he|⟨q,hc,hi⟩
  · exact Or.inl he
  have hq := h x hx q ⟨hc.2.1,Or.inr ⟨p,hc.symm,hi.symm⟩⟩
  exact Or.inr ⟨q,hc.restrict hr hp hq,hi⟩

theorem Uses.marked (h : Uses P X R) (hr : R ⊆ P) (hm : Marked P X) : Marked R X := by
  intro x hx
  obtain ⟨p,hp⟩ := hm.trueFoot hx
  exact ⟨p,(h.restrict hr hx hp).foot⟩

theorem G_restrict (hx : X.Nonempty) (hm : Marked P X) (hr : R ⊆ P)
    (h : Uses P X R) : G P X ≤ G R X := by
  obtain ⟨L,hL⟩ := breaks_exact (P ∪ X)
  rw [G_integral hx hm hL subset_union_left subset_union_right,
    G_integral hx (h.marked hr hm) hL (hr.trans subset_union_left) subset_union_right]
  apply hL.mono
  intro t _ _
  apply sub_le_sub _ le_rfl
  apply Nat.cast_le.mpr
  have hs : feet P X t ⊆ feet R X t := by
    intro a ha
    obtain ⟨_,x,hx',hf,hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h x hx' a hf,x,hx',h.restrict hr hx' hf,hl⟩
  apply le_trans _ (card_le_card (image_mono (comp R t) hs))
  apply card_labels_le
  intro a _ b _ hab
  apply class_eq.mpr
  apply (class_eq.mp hab).mono
  exact level_mono (fun _ he => mem_product.mpr ⟨hr (mem_product.mp he).1,hr (mem_product.mp he).2⟩) _ _

end GP
end

/- GP.Triangle -/

/-! Barycentric hats on the integral axial grid. The analytic construction also
gives a useful certificate for non-lattice terminal sets. -/

noncomputable section
open scoped Classical
open Finset
namespace GP.Grid

abbrev Index := ℤ × ℤ

def rad (p : Index) (x y : ℝ) : ℝ :=
  max |x-p.1| (max |y-p.2| |x+y-p.1-p.2|)

def hat (p : Index) (x y : ℝ) : ℝ := max (1 - rad p x y) 0

theorem hat_nonneg (p : Index) (x y : ℝ) : 0 ≤ hat p x y := le_max_right _ _

theorem rad_neg (p : Index) (x y : ℝ) : rad (-p) (-x) (-y) = rad p x y := by
  simp only [rad, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  rw [show -x - - (p.1:ℝ) = -(x-p.1) by ring,
      show -y - - (p.2:ℝ) = -(y-p.2) by ring,
      show -x + -y - - (p.1:ℝ) - - (p.2:ℝ) = -(x+y-p.1-p.2) by ring]
  simp only [abs_neg]

theorem hat_neg (p : Index) (x y : ℝ) : hat (-p) (-x) (-y) = hat p x y := by
  rw [hat, rad_neg, hat]

def Tri (i j : ℤ) (x y : ℝ) : Prop :=
  (i:ℝ) ≤ x ∧ (j:ℝ) ≤ y ∧ x+y ≤ i+(j:ℝ)+1

variable {i j : ℤ} {x y : ℝ}

theorem tri_base (h : Tri i j x y) :
    hat (i,j) x y = 1-(x-i)-(y-j) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have h₀ : 0 ≤ x+y-(i:ℝ)-j := by linarith
  simp only [hat, rad, abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg h₀]
  rw [max_eq_right (show y-(j:ℝ) ≤ x+y-i-j by linarith),
      max_eq_right (show x-(i:ℝ) ≤ x+y-i-j by linarith),
      max_eq_left (by linarith)]
  ring

theorem tri_east (h : Tri i j x y) : hat (i+1,j) x y = x-i := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have h₀ : x+y-((i:ℝ)+1)-j ≤ 0 := by linarith
  have h₄ : x-((i:ℝ)+1) ≤ 0 := by linarith
  simp only [hat, rad, Int.cast_add, Int.cast_one, abs_of_nonpos h₀,
    abs_of_nonpos h₄, abs_of_nonneg (sub_nonneg.mpr h₂)]
  rw [max_eq_left (max_le (by linarith) (by linarith)), max_eq_left (by linarith)]
  ring

theorem tri_north (h : Tri i j x y) : hat (i,j+1) x y = y-j := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have h₀ : x+y-i-((j:ℝ)+1) ≤ 0 := by linarith
  have h₄ : y-((j:ℝ)+1) ≤ 0 := by linarith
  simp only [hat, rad, Int.cast_add, Int.cast_one, abs_of_nonpos h₀,
    abs_of_nonpos h₄, abs_of_nonneg (sub_nonneg.mpr h₁)]
  rw [max_eq_left (show -(x+y-i-((j:ℝ)+1)) ≤ -(y-((j:ℝ)+1)) by linarith),
      max_eq_right (show x-(i:ℝ) ≤ -(y-((j:ℝ)+1)) by linarith), max_eq_left (by linarith)]
  ring

theorem tri_zero (h : Tri i j x y) (p : Index)
    (h₁ : p ≠ (i,j)) (h₂ : p ≠ (i+1,j)) (h₃ : p ≠ (i,j+1)) :
    hat p x y = 0 := by
  apply le_antisymm _ (hat_nonneg p x y)
  by_contra! hp
  rw [hat, lt_max_iff] at hp
  have hq : rad p x y < 1 := by linarith [hp.resolve_right (lt_irrefl _)]
  simp only [rad, max_lt_iff, abs_lt] at hq
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := hq
  obtain ⟨hx,hy,hs⟩ := h
  have bi : i-1 < p.1 := by
    exact_mod_cast (show (i:ℝ)-1 < p.1 by linarith)
  have bj : j-1 < p.2 := by
    exact_mod_cast (show (j:ℝ)-1 < p.2 by linarith)
  have bs : p.1+p.2 < i+j+2 := by
    exact_mod_cast (show (p.1:ℝ)+p.2 < i+(j:ℝ)+2 by linarith)
  simp only [Ne, Prod.ext_iff] at h₁ h₂ h₃
  omega

theorem hat_at_vertex (p q : Index) :
    hat p q.1 q.2 = if p = q then 1 else 0 := by
  rcases q with ⟨i,j⟩
  have h : Tri i j i j := ⟨le_rfl,le_rfl,by linarith⟩
  by_cases h₁ : p = (i,j)
  · subst p
    simp [tri_base h]
  rw [ite_eq_right h₁]
  by_cases h₂ : p = (i+1,j)
  · subst p; exact (tri_east h).trans (sub_self _)
  by_cases h₃ : p = (i,j+1)
  · subst p; exact (tri_north h).trans (sub_self _)
  exact tri_zero h p h₁ h₂ h₃

end GP.Grid
end

/- GP.LocalRise -/

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Grid

noncomputable def gain (I : Finset Index) (x y u v : ℝ) : ℝ :=
  ∑ p ∈ I, max (hat p u v - hat p x y) 0

variable {i j : ℤ} {x y u v D : ℝ}

theorem sum_three (I : Finset Index) (g : Index → ℝ)
    (hg : ∀ p, 0 ≤ g p)
    (h : ∀ p, p ≠ (i,j) → p ≠ (i+1,j) → p ≠ (i,j+1) → g p = 0) :
    ∑ p ∈ I, g p ≤ g (i,j) + g (i+1,j) + g (i,j+1) := by
  let T : Finset Index := {(i,j),(i+1,j),(i,j+1)}
  have hT : ∑ p ∈ I ∩ T, g p = ∑ p ∈ I, g p := by
    apply sum_subset inter_subset_left
    intro p hp hn
    simp only [mem_inter, hp, true_and, T, mem_insert, mem_singleton, not_or] at hn
    exact h p hn.1 hn.2.1 hn.2.2
  rw [← hT]
  have b : ∑ p ∈ I ∩ T, g p ≤ ∑ p ∈ T, g p :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => hg p)
  apply b.trans
  simp [T, add_assoc]

theorem tri_sum (I : Finset Index) (h : Tri i j x y) :
    ∑ p ∈ I, hat p x y ≤ 1 := by
  have b := sum_three I (fun p => hat p x y) (fun p => hat_nonneg p x y) (tri_zero h)
  simp only [tri_base h, tri_east h, tri_north h] at b
  linarith only [b]

theorem rise_three {a b c : ℝ} (h : a+b+c = 0)
    (ha : |a| ≤ D) (hb : |b| ≤ D) (hc : |c| ≤ D) :
    max a 0 + max b 0 + max c 0 ≤ D := by
  rw [abs_le] at ha hb hc
  simp only [max_def]
  split_ifs <;> linarith

theorem tri_gain (I : Finset Index) (h : Tri i j x y) (h' : Tri i j u v)
    (hx : |u-x| ≤ D) (hy : |v-y| ≤ D) (hs : |(u+v)-(x+y)| ≤ D) :
    gain I x y u v ≤ D := by
  unfold gain
  apply (sum_three (i := i) (j := j) I (fun p => max (hat p u v - hat p x y) 0)
    (fun _ => le_max_right _ _) ?_).trans
  · rw [tri_base h, tri_east h, tri_north h, tri_base h', tri_east h', tri_north h']
    apply rise_three (by ring)
    · rw [show 1-(u-i)-(v-j)-(1-(x-i)-(y-j)) = -((u+v)-(x+y)) by ring, abs_neg]
      exact hs
    · simpa only [sub_sub_sub_cancel_right] using hx
    · simpa only [sub_sub_sub_cancel_right] using hy
  · intro p h₁ h₂ h₃
    simp [tri_zero h p h₁ h₂ h₃,tri_zero h' p h₁ h₂ h₃]

theorem sum_neg (I : Finset Index) (x y : ℝ) :
    ∑ p ∈ I.image Neg.neg, hat p (-x) (-y) = ∑ p ∈ I, hat p x y := by
  rw [sum_image (fun _ _ _ _ h => neg_injective h)]
  simp only [hat_neg]

theorem gain_neg (I : Finset Index) (x y u v : ℝ) :
    gain (I.image Neg.neg) (-x) (-y) (-u) (-v) = gain I x y u v := by
  unfold gain
  rw [sum_image (fun _ _ _ _ h => neg_injective h)]
  simp only [hat_neg]

def Band (n : ℤ) (t : ℝ) : Prop := (n:ℝ) ≤ t ∧ t ≤ n+1
def Share (a b : ℝ) : Prop := ∃ n : ℤ, Band n a ∧ Band n b

theorem share_self (x : ℝ) : Share x x := by
  have h : Band ⌊x⌋ x := ⟨Int.floor_le x,(Int.lt_floor_add_one x).le⟩
  exact ⟨_, h,h⟩

/-- Coordinates x, y, x+y in common unit bands force a common closed triangle. -/
theorem share_tri (hx : Share x u) (hy : Share y v) (hs : Share (x+y) (u+v)) :
    (∃ i j, Tri i j x y ∧ Tri i j u v) ∨
    (∃ i j, Tri i j (-x) (-y) ∧ Tri i j (-u) (-v)) := by
  obtain ⟨i,⟨a,b⟩,c,d⟩ := hx
  obtain ⟨j,⟨e,f⟩,g,h⟩ := hy
  obtain ⟨k,⟨r,s⟩,t,w⟩ := hs
  by_cases hle : k ≤ i+j
  · have hk : (k:ℝ) ≤ (i:ℝ)+j := by exact_mod_cast hle
    exact Or.inl ⟨i,j,⟨a,e,by linarith⟩,⟨c,g,by linarith⟩⟩
  have hk : (i:ℝ)+j+1 ≤ k := by exact_mod_cast (show i+j+1 ≤ k by omega)
  right
  refine ⟨-i-1,-j-1,?_⟩
  simp only [Tri, Int.cast_sub, Int.cast_neg, Int.cast_one]
  constructor <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem total_le_one (I : Finset Index) (x y : ℝ) :
    ∑ p ∈ I, hat p x y ≤ 1 := by
  rcases share_tri (share_self x) (share_self y) (share_self (x+y)) with
    ⟨_,_,h,_⟩ | ⟨_,_,h,_⟩
  · exact tri_sum I h
  · rw [← sum_neg]; exact tri_sum _ h

theorem local_gain (I : Finset Index) (bx : Share x u) (by' : Share y v)
    (bs : Share (x+y) (u+v)) (hx : |u-x| ≤ D) (hy : |v-y| ≤ D)
    (hs : |(u+v)-(x+y)| ≤ D) : gain I x y u v ≤ D := by
  rcases share_tri bx by' bs with ⟨_,_,h,h'⟩ | ⟨_,_,h,h'⟩
  · exact tri_gain I h h' hx hy hs
  · rw [← gain_neg]
    apply tri_gain _ h h'
    · rw [show -u - -x = -(u-x) by ring, abs_neg]; exact hx
    · rw [show -v - -y = -(v-y) by ring, abs_neg]; exact hy
    · rw [show -u + -v - (-x + -y) = -((u+v)-(x+y)) by ring, abs_neg]; exact hs

end GP.Grid
end

/- GP.GlobalRise -/

/-! Continuous induction handles segments passing through vertices, segments
lying in an edge, and arbitrary numbers of changes of triangle uniformly. -/

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Grid

theorem share_near (x : ℝ) : ∀ᶠ u in 𝓝 x, Share x u := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  rcases a.eq_or_lt with h | h
  · filter_upwards [eventually_lt_nhds b,
      eventually_gt_nhds (show (⌊x⌋:ℝ) - 1 < x by linarith)] with u hu hl
    by_cases hux : x ≤ u
    · exact ⟨⌊x⌋,⟨a,b.le⟩,a.trans hux,hu.le⟩
    refine ⟨⌊x⌋-1,?_⟩
    simp only [Band, Int.cast_sub, Int.cast_one]
    exact ⟨⟨by linarith,by linarith⟩,hl.le,by linarith⟩
  · filter_upwards [eventually_gt_nhds h, eventually_lt_nhds b] with u hl hu
    exact ⟨⌊x⌋,⟨a,b.le⟩,hl.le,hu.le⟩

theorem gain_triangle (I : Finset Index) (x y u v a b : ℝ) :
    gain I x y a b ≤ gain I x y u v + gain I u v a b := by
  unfold gain
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => max_le ?_ ?_
  · linarith only [le_max_left (hat p u v - hat p x y) 0,
      le_max_left (hat p a b - hat p u v) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem continuous_hat (p : Index) {X Y : ℝ → ℝ} (hx : Continuous X) (hy : Continuous Y) :
    Continuous (fun t => hat p (X t) (Y t)) := by
  unfold hat rad
  exact (continuous_const.sub (((hx.sub continuous_const).abs).max
    ((hy.sub continuous_const).abs.max
    (((hx.add hy).sub continuous_const).sub continuous_const).abs))).max continuous_const

theorem continuous_gain (I : Finset Index) {X Y : ℝ → ℝ}
    (hx : Continuous X) (hy : Continuous Y) (x y : ℝ) :
    Continuous (fun t => gain I x y (X t) (Y t)) := by
  unfold gain
  exact continuous_finsetSum I fun p _ =>
    ((continuous_hat p hx hy).sub continuous_const).max continuous_const

theorem scale_diff {a D t s : ℝ} (ha : |a| ≤ D) (hst : t ≤ s) :
    |(s-t)*a| ≤ (s-t)*D := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
  exact mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hst)

/-- One-sided total variation for any finite subfamily, between arbitrary points. -/
theorem global_gain (I : Finset Index) {x y u v D : ℝ}
    (hx : |u-x| ≤ D) (hy : |v-y| ≤ D) (hs : |(u+v)-(x+y)| ≤ D) :
    gain I x y u v ≤ D := by
  let X := fun t : ℝ => x+t*(u-x)
  let Y := fun t : ℝ => y+t*(v-y)
  have cx : Continuous X := continuous_const.add (continuous_id.mul continuous_const)
  have cy : Continuous Y := continuous_const.add (continuous_id.mul continuous_const)
  let S := {t : ℝ | gain I x y (X t) (Y t) ≤ t*D}
  have cl : IsClosed S :=
    isClosed_le (continuous_gain I cx cy x y) (continuous_id.mul continuous_const)
  have h0 : (0:ℝ) ∈ S := by simp [S, X, Y, gain]
  have h1 : (1:ℝ) ∈ S := by
    apply (cl.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      (a := (0:ℝ)) (b := (1:ℝ)) h0 _ (Set.right_mem_Icc.mpr zero_le_one)
    rintro t ⟨ht,_⟩
    change gain I x y (X t) (Y t) ≤ t*D at ht
    have bx := (cx.tendsto t).eventually (share_near (X t))
    have by' := (cy.tendsto t).eventually (share_near (Y t))
    have bs := ((cx.add cy).tendsto t).eventually (share_near (X t + Y t))
    filter_upwards [bx.filter_mono nhdsWithin_le_nhds, by'.filter_mono nhdsWithin_le_nhds,
      bs.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with s hx' hy' hs' hst
    change t < s at hst
    change gain I x y (X s) (Y s) ≤ s*D
    have hloc : gain I (X t) (Y t) (X s) (Y s) ≤ (s-t)*D := by
      apply local_gain I hx' hy' hs'
      · rw [show X s - X t = (s-t)*(u-x) by unfold X; ring]
        exact scale_diff hx hst.le
      · rw [show Y s - Y t = (s-t)*(v-y) by unfold Y; ring]
        exact scale_diff hy hst.le
      · rw [show X s + Y s - (X t + Y t) = (s-t)*((u+v)-(x+y)) by unfold X Y; ring]
        exact scale_diff hs hst.le
    linarith only [gain_triangle I x y (X t) (Y t) (X s) (Y s), ht, hloc]
  simpa [S, X, Y, add_sub_cancel] using h1

end GP.Grid
end

/- GP.Euclidean -/

/-! From axial grid coordinates to Euclidean distances. -/

noncomputable section
open scoped Classical
open Finset
namespace GP

theorem sigma_sq : σ ^ 2 = 3 / 4 := by
  unfold σ
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem sigma_lt_one : σ < 1 := by nlinarith [sigma_sq]

namespace Grid

def axial (z : ℂ) : ℝ := (σ*z.re - z.im/2) / σ
def height (z : ℂ) : ℝ := z.im / σ
def site (p : Index) : ℂ := ⟨(p.1:ℝ) + (p.2:ℝ)/2, σ*(p.2:ℝ)⟩

@[simp] theorem axial_site (p : Index) : axial (site p) = p.1 := by
  rw [axial, div_eq_iff sigma_pos.ne']
  simp only [site]
  ring

@[simp] theorem height_site (p : Index) : height (site p) = p.2 := by
  rw [height,div_eq_iff sigma_pos.ne']
  exact mul_comm _ _

theorem axial_bound (z : ℂ) : |σ*z.re - z.im/2| ≤ ‖z‖ := by
  have e : (σ*z.re - z.im/2)^2 + (z.re/2 + σ*z.im)^2 = ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linear_combination (z.re^2+z.im^2)*sigma_sq
  exact abs_le_of_sq_le_sq (by rw [← e]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)

theorem diagonal_bound (z : ℂ) : |σ*z.re + z.im/2| ≤ ‖z‖ := by
  have e : (σ*z.re + z.im/2)^2 + (z.re/2 - σ*z.im)^2 = ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linear_combination (z.re^2+z.im^2)*sigma_sq
  exact abs_le_of_sq_le_sq (by rw [← e]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)

def coord (p : Index) (z : ℂ) : ℝ := hat p (axial z) (height z)

@[simp] theorem coord_site (p q : Index) :
    coord p (site q) = if p = q then 1 else 0 := by
  rw [coord,axial_site,height_site,hat_at_vertex]

theorem coord_total (I : Finset Index) (z : ℂ) : ∑ p ∈ I, coord p z ≤ 1 :=
  total_le_one I _ _

theorem coord_rise (I : Finset Index) (a b : ℂ) :
    σ * rise I coord a b ≤ ‖a-b‖ := by
  rw [norm_sub_rev, mul_comm, ← le_div_iff₀ sigma_pos]
  change gain I (axial a) (height a) (axial b) (height b) ≤ _
  apply global_gain
  · rw [show axial b - axial a = (σ*(b-a).re - (b-a).im/2)/σ by
          simp only [axial, Complex.sub_re, Complex.sub_im]; ring,
        abs_div,abs_of_pos sigma_pos]
    exact div_le_div_of_nonneg_right (axial_bound _) sigma_pos.le
  · rw [height,height,div_sub_div_same, ← Complex.sub_im, abs_div, abs_of_pos sigma_pos]
    exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) sigma_pos.le
  · rw [show axial b + height b - (axial a + height a) =
            (σ*(b-a).re + (b-a).im/2)/σ by
          simp only [axial,height,Complex.sub_re,Complex.sub_im]; ring,
        abs_div,abs_of_pos sigma_pos]
    exact div_le_div_of_nonneg_right (diagonal_bound _) sigma_pos.le

/-- A translated, rotated and scaled grid with nonzero complex step d. -/
def node (o d : ℂ) (p : Index) := o + d * site p

def bary (o d : ℂ) (p : Index) (z : ℂ) := coord p ((z-o)/d)

variable {o d : ℂ}

theorem bary_node (hd : d ≠ 0) (p q : Index) :
    bary o d p (node o d q) = if p = q then 1 else 0 := by
  simp [bary, node, hd]

theorem bary_rise (I : Finset Index) (o : ℂ) (hd : d ≠ 0) (a b : ℂ) :
    σ * ‖d‖ * rise I (bary o d) a b ≤ ‖a-b‖ := by
  have h := coord_rise I ((a-o)/d) ((b-o)/d)
  rw [div_sub_div_same,sub_sub_sub_cancel_right,Complex.norm_div] at h
  have h' := (le_div_iff₀ (norm_pos_iff.mpr hd)).mp h
  rw [mul_right_comm]
  exact h'

/-- Valid for arbitrary positions of all marks and arbitrary finite index sets. -/
theorem grid_potential (I : Finset Index) (o : ℂ) (hd : d ≠ 0)
    {X : Finset ℂ} (hne : X.Nonempty) :
    σ * ‖d‖ * (potential I (bary o d) X - 1) ≤ steinerLength X := by
  obtain ⟨r,hr⟩ := hne
  have hn := mul_nonneg sigma_pos.le (norm_nonneg d)
  apply le_trans _ (potential_le_steiner hn (bary_rise I o hd) hr)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (coord_total I ((r-o)/d)) _) hn

end Grid
end GP
end

/- GP.Lattice -/

/-! An unconditional class of Gilbert–Pollak instances, arbitrary cardinality. -/

noncomputable section
open scoped Classical
open Finset
namespace GP.Grid
variable {P : Finset ℂ} {o d : ℂ}

def OnGrid (P : Finset ℂ) (o d : ℂ) : Prop :=
  ∀ z ∈ P, ∃ p : Index, z = node o d p

def label (o d z : ℂ) : Index := (⌊axial ((z-o)/d)⌋, ⌊height ((z-o)/d)⌋)

theorem label_node (hd : d ≠ 0) (p : Index) : label o d (node o d p) = p := by
  simp [label,node,hd]

theorem node_label (hd : d ≠ 0) (hP : OnGrid P o d) {z : ℂ} (hz : z ∈ P) :
    node o d (label o d z) = z := by
  obtain ⟨p,rfl⟩ := hP _ hz
  rw [label_node hd]

theorem label_inj (hd : d ≠ 0) (hP : OnGrid P o d) :
    Set.InjOn (label o d) P := by
  intro z hz w hw h
  exact (node_label hd hP hz).symm.trans ((congrArg (node o d) h).trans (node_label hd hP hw))

theorem grid_lower (hp : P.Nonempty) (hd : d ≠ 0) (hP : OnGrid P o d) :
    σ * ‖d‖ * (P.card - (1:ℝ)) ≤ steinerLength P := by
  let I := P.image (label o d)
  apply le_trans _ (grid_potential I o hd hp)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg sigma_pos.le (norm_nonneg d))
  refine sub_le_sub ?_ le_rfl
  calc
    (P.card:ℝ) = ∑ _p ∈ I, (1:ℝ) := by
      simp [I,card_image_of_injOn (label_inj hd hP)]
    _ ≤ potential I (bary o d) P := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      have h1 : bary o d (label o d z) z = 1 := by
        conv_lhs => arg 4; rw [← node_label hd hP hz]
        simp [bary_node hd]
      exact h1.symm.le.trans (le_peak _ hz)

/-- All finite nonempty subsets of a triangular lattice connected at its mesh
size. Steiner vertices in the definition of S are completely unrestricted. -/
theorem lattice_GP (hp : P.Nonempty) (hd : d ≠ 0) (hP : OnGrid P o d)
    (hc : ShortConnected P ‖d‖) : σ * mstLength P ≤ steinerLength P := by
  apply le_trans _ (grid_lower hp hd hP)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mst_le_of_short hp hc) sigma_pos.le

end GP.Grid
end

/- GP.GridMetric -/

noncomputable section
open scoped Classical
open Finset
namespace GP.Grid

theorem site_sq (p q : Index) :
    ‖site p-site q‖^2 =
      (((p.1-q.1)^2 + (p.1-q.1)*(p.2-q.2) + (p.2-q.2)^2 : ℤ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,site]
  push_cast
  linear_combination ((p.2:ℝ)-q.2)^2 * sigma_sq

theorem mesh_le {p q : Index} (h : site p ≠ site q) : 1 ≤ ‖site p-site q‖ := by
  have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr h)
  rw [site_sq] at hp
  have hint : 0 < (p.1-q.1)^2 + (p.1-q.1)*(p.2-q.2) + (p.2-q.2)^2 := by
    exact_mod_cast hp
  apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [one_pow,site_sq]
  exact_mod_cast (show 1 ≤ (p.1-q.1)^2 + (p.1-q.1)*(p.2-q.2) + (p.2-q.2)^2 by omega)

theorem node_distance (o d : ℂ) (p q : Index) :
    ‖node o d p - node o d q‖ = ‖d‖ * ‖site p - site q‖ := by
  rw [node,node,add_sub_add_left_eq_sub,← mul_sub,Complex.norm_mul]

variable {o d u v x : ℂ} {P : Finset ℂ}

theorem separation (hg : OnGrid P o d) (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) :
    ‖d‖ ≤ ‖u-v‖ := by
  obtain ⟨p,rfl⟩ := hg u hu
  obtain ⟨q,rfl⟩ := hg v hv
  rw [node_distance]
  apply le_mul_of_one_le_right (norm_nonneg _)
  apply mesh_le
  intro h
  exact hne (by rw [node,node,h])

theorem integer_bound (k : ℤ) (h : |(k:ℝ)| ≤ 1/σ) : |(k:ℝ)| ≤ 1 := by
  have hσ : 1/2 < σ := by nlinarith [sigma_pos,sigma_sq]
  have ht : 1/σ < 2 := (div_lt_iff₀ sigma_pos).mpr (by linarith)
  have hi : |k| < 2 := by exact_mod_cast (lt_of_le_of_lt h ht)
  exact_mod_cast (show |k| ≤ 1 by omega)

theorem axial_diffs (a b : ℂ) :
    |axial a - axial b| ≤ ‖a-b‖/σ ∧ |height a - height b| ≤ ‖a-b‖/σ ∧
    |(axial a+height a) - (axial b+height b)| ≤ ‖a-b‖/σ := by
  refine ⟨?_,?_,?_⟩
  · rw [show axial a - axial b = (σ*(a-b).re - (a-b).im/2)/σ by
          simp only [axial,Complex.sub_re,Complex.sub_im]; ring,
        abs_div,abs_of_pos sigma_pos]
    exact div_le_div_of_nonneg_right (axial_bound _) sigma_pos.le
  · rw [height,height,div_sub_div_same, ← Complex.sub_im, abs_div, abs_of_pos sigma_pos]
    exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) sigma_pos.le
  · rw [show axial a + height a - (axial b + height b) =
            (σ*(a-b).re + (a-b).im/2)/σ by
          simp only [axial,height,Complex.sub_re,Complex.sub_im]; ring,
        abs_div,abs_of_pos sigma_pos]
    exact div_le_div_of_nonneg_right (diagonal_bound _) sigma_pos.le

theorem neighbor_rad (p q : Index) (h : ‖site q-site p‖ ≤ 1) :
    rad p q.1 q.2 ≤ 1 := by
  have a := axial_diffs (site q) (site p)
  simp only [axial_site,height_site] at a
  have h' := div_le_div_of_nonneg_right h sigma_pos.le
  have r₁ := a.1.trans h'
  have r₂ := a.2.1.trans h'
  have r₃ := a.2.2.trans h'
  rw [rad, max_le_iff,max_le_iff]
  refine ⟨?_,?_,?_⟩
  · rw [← Int.cast_sub] at r₁ ⊢
    exact integer_bound _ r₁
  · rw [← Int.cast_sub] at r₂ ⊢
    exact integer_bound _ r₂
  · rw [sub_sub,← Int.cast_add,← Int.cast_add,← Int.cast_sub]
    rw [← Int.cast_add,← Int.cast_add,← Int.cast_sub] at r₃
    exact integer_bound _ r₃

theorem segment_coord (p q : Index) (h : ‖site q - site p‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - t ≤ coord p (site p + (t:ℂ) * (site q - site p)) := by
  let z := site p + (t:ℂ) * (site q - site p)
  have hx : axial z - p.1 = t*((q.1:ℝ)-p.1) := by
    calc
      _ = axial (site p) - p.1 + t*(axial (site q)-axial (site p)) := by
        simp only [axial,z,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.add_im,Complex.mul_im,Complex.sub_re,Complex.sub_im]
        ring
      _ = _ := by simp
  have hy : height z - p.2 = t*((q.2:ℝ)-p.2) := by
    calc
      _ = height (site p) - p.2 + t*(height (site q)-height (site p)) := by
        simp only [height,z,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
          Complex.ofReal_im,Complex.sub_im]
        ring
      _ = _ := by simp
  have hs : axial z + height z - p.1 - p.2 = t*((q.1:ℝ)+q.2-p.1-p.2) := by
    linear_combination hx + hy
  apply le_trans _ (le_max_left (1 - rad p (axial z) (height z)) 0)
  apply sub_le_sub_left
  have radle := neighbor_rad p q h
  simp only [rad,max_le_iff] at radle
  simp only [rad,max_le_iff,hx,hy,hs,abs_mul,abs_of_nonneg ht]
  exact ⟨mul_le_of_le_one_right ht radle.1,mul_le_of_le_one_right ht radle.2.1,
    mul_le_of_le_one_right ht radle.2.2⟩

end GP.Grid
end

/- GP.MarkedGrid -/

/-! The marked endgame. Only a lower certificate for the augmented MST is
needed; this bypasses the integral at its endpoints. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.Grid

variable {P X : Finset ℂ} {o d u v x : ℂ}

theorem bary_foot (hd : d ≠ 0) (hg : OnGrid P o d) (hc : ShortConnected P ‖d‖)
    (h : Foot P x u) : ‖d‖ * (1 - bary o d (label o d u) x) ≤ ‖u-x‖ := by
  obtain ⟨hu,h|⟨v,hv,t,ht,_,rfl⟩⟩ := h
  · subst x
    obtain ⟨p,rfl⟩ := hg u hu
    simp [label_node hd,bary_node hd]
  have he := le_antisymm (hv.le_short hc) (separation hg hu hv.2.1 hv.ne)
  obtain ⟨p,rfl⟩ := hg u hu
  obtain ⟨q,rfl⟩ := hg v hv.2.1
  have he' : ‖site q-site p‖ ≤ 1 := by
    rw [norm_sub_rev,node_distance] at he
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hd)
    rw [he,mul_one]
  have hx : (node o d p + (t:ℂ) * (node o d q - node o d p) - o)/d =
      site p + (t:ℂ) * (site q - site p) := by
    rw [div_eq_iff hd]
    unfold node
    ring
  rw [label_node hd,bary,hx,norm_sub_rev,add_sub_cancel_left, Complex.norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,norm_sub_rev,he,mul_comm t]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg d)
  linarith only [segment_coord p q he' ht]

theorem marked_grid_bound (hd : d ≠ 0) (hg : OnGrid P o d) (hc : ShortConnected P ‖d‖)
    (hne : X.Nonempty) (hm : Marked P X) :
    G P X ≤ ‖d‖ * (potential (P.image (label o d)) (bary o d) X - 1) := by
  let c := fun p : ℂ => ‖d‖ * (1 - peak (bary o d (label o d p)) X)
  have base : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → c p ≤ ‖p-q‖ := by
    intro p hp q hq h
    apply le_trans _ (separation hg hp hq h)
    apply mul_le_of_le_one_right (norm_nonneg d)
    obtain ⟨r,hr⟩ := hne
    exact sub_le_self _ ((hat_nonneg _ _ _).trans (le_peak (bary o d (label o d p)) hr))
  have wire : ∀ x ∈ X, ∀ p, Foot P x p → c p ≤ ‖p-x‖ := by
    intro x hx p h
    apply le_trans _ (bary_foot hd hg hc h)
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (le_peak (bary o d (label o d p)) hx) _) (norm_nonneg d)
  have lower := debit_le_aug hne hm c base wire
  have cs : ∑ p ∈ P, c p =
      ‖d‖ * ((P.card:ℝ) - potential (P.image (label o d)) (bary o d) X) := by
    unfold c potential
    rw [sum_image (label_inj hd hg), ← mul_sum, sum_sub_distrib]
    simp
  have hp : P.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨p,hp⟩ := hm x hx
    exact ⟨p,hp.1⟩
  unfold G
  linarith only [mst_le_of_short hp hc,lower,cs]

/-- §5, with marks on vertices and in interiors of eligible edges. -/
theorem marked_lattice_GP (hd : d ≠ 0) (hg : OnGrid P o d)
    (hc : ShortConnected P ‖d‖) (hne : X.Nonempty) (hm : Marked P X) :
    σ * G P X ≤ steinerLength X := by
  apply le_trans _ (grid_potential (P.image (label o d)) o hd hne)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (marked_grid_bound hd hg hc hne hm) sigma_pos.le

end GP.Grid
end

/- GP.Equilateral -/

/-! Equilateral triangles propagate a common triangular lattice. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.Grid

def turn : ℂ := ⟨1/2,σ⟩

theorem unit_intersection {z : ℂ} (hz : ‖z‖=1) (hw : ‖z-1‖=1) :
    z=turn ∨ z=1-turn := by
  have h₁ := Complex.normSq_eq_norm_sq z
  have h₂ := Complex.normSq_eq_norm_sq (z-1)
  rw [hz,Complex.normSq_apply] at h₁
  rw [hw,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im] at h₂
  have hr : z.re = 1/2 := by linarith only [h₁,h₂]
  rw [hr] at h₁
  have hi : (z.im-σ)*(z.im+σ)=0 := by nlinarith only [h₁,sigma_sq]
  rcases mul_eq_zero.mp hi with h|h
  · exact Or.inl (Complex.ext hr (sub_eq_zero.mp h))
  right
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,turn] <;> linarith

theorem third_point {a b c : ℂ} (hab : ‖b-a‖=1) (hac : ‖c-a‖=1) (hbc : ‖c-b‖=1) :
    c = a+turn*(b-a) ∨ c = b-turn*(b-a) := by
  have hn : b-a ≠ 0 := norm_ne_zero_iff.mp (by rw [hab]; exact one_ne_zero)
  have h₁ : ‖(c-a)/(b-a)‖=1 := by rw [norm_div,hac,hab,div_one]
  have h₂ : ‖(c-a)/(b-a)-1‖=1 := by
    rw [div_sub_one hn,sub_sub_sub_cancel_right,norm_div,hbc,hab,div_one]
  rcases unit_intersection h₁ h₂ with h|h
  · left
    rw [← (div_eq_iff hn).mp h]
    ring
  right
  have hh := (div_eq_iff hn).mp h
  linear_combination hh

@[simp] theorem site_zero : site (0,0) = 0 := by
  apply Complex.ext <;> simp [site]

@[simp] theorem site_one : site (1,0) = 1 := by
  apply Complex.ext <;> simp [site]

theorem site_add (p q : Index) : site (p+q) = site p + site q := by
  apply Complex.ext <;> simp [site] <;> ring

theorem site_sub (p q : Index) : site (p-q) = site p - site q := by
  apply Complex.ext <;> simp [site] <;> ring

theorem site_turn (p : Index) : site (-p.2,p.1+p.2) = turn * site p := by
  apply Complex.ext <;> simp [site,turn]
  · linear_combination (p.2:ℝ)*sigma_sq
  ring

def belongs (o d z : ℂ) := ∃ p, z = node o d p

theorem third_grid {a b c o d : ℂ} (ha : belongs o d a) (hb : belongs o d b)
    (hab : ‖b-a‖=1) (hac : ‖c-a‖=1) (hbc : ‖c-b‖=1) : belongs o d c := by
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  let r := (-(q-p).2,(q-p).1+(q-p).2)
  have hh : site r = turn * (site q-site p) := (site_turn (q-p)).trans
    (congrArg (turn * ·) (site_sub q p))
  rcases third_point hab hac hbc with h|h
  · refine ⟨p+r,?_⟩
    rw [h]
    unfold node
    rw [site_add,hh]
    ring
  refine ⟨q-r,?_⟩
  rw [h]
  unfold node
  rw [site_sub,hh]
  ring

end GP.Grid

namespace GP
open Grid Motion

/-- Every vertex is obtained from the initial edge by adjoining third
vertices of triangles of the carrier graph. No metric data are assumed. -/
def Generates (P : Finset ℂ) (a b : ℂ) : Prop :=
  ∀ C : ℂ → Prop, C a → C b →
    (∀ x y z, C x → C y → Carrier P x y → Carrier P x z → Carrier P y z → C z) →
    ∀ p ∈ P, C p

def Triangulated (P : Finset ℂ) : Prop :=
  ∃ a b, Carrier P a b ∧ Generates P a b

theorem Triangulated.grid {P : Finset ℂ} (ht : Triangulated P)
    (hu : ∀ p q, Carrier P p q → ‖p-q‖=1) :
    ∃ o d, ‖d‖=1 ∧ OnGrid P o d := by
  obtain ⟨a,b,hc,hg⟩ := ht
  refine ⟨a,b-a,hu _ _ hc.symm,?_⟩
  apply hg (belongs a (b-a))
  · exact ⟨(0,0),by rw [node,site_zero,mul_zero,add_zero]⟩
  · exact ⟨(1,0),by simp [node]⟩
  intro x y z hx hy hxy hxz hyz
  exact third_grid hx hy (hu _ _ hxy.symm) (hu _ _ hxz.symm) (hu _ _ hyz.symm)

theorem Motion.Extreme.bad {γ ε : ℝ} {P X : Finset ℂ} (ex : Extreme γ ε P X) :
    steinerLength X < σ * G P X := by
  have hh := ex.center
  rw [ex.unitD,mul_one] at hh
  have h₁ := mul_pos sigma_pos ex.epspos
  have h₂ := mul_le_mul_of_nonneg_right ex.γσ.le (steiner_nonneg X)
  rw [show G P X = γ*steinerLength X + ε by linarith only [hh]]
  linarith only [h₁,h₂]

theorem Motion.Extreme.no_grid {γ ε : ℝ} {P X : Finset ℂ} (ex : Extreme γ ε P X)
    {o d : ℂ} (hd : ‖d‖=1) (hg : OnGrid P o d) : False := by
  have hn : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  have hc := K.short_D ex.hn
  rw [ex.unitD,← hd] at hc
  exact (not_le.mpr ex.bad) (marked_lattice_GP hn hg hc ex.hx ex.hm)

theorem no_extreme {γ ε : ℝ} {P X : Finset ℂ} {A E : Finset Edge}
    (ex : Extreme γ ε P X) (ha : Represents P A) (hs : Reduced X E) (he : Enough P X E)
    (hu : A.card+3 ≤ 2*P.card) (ht : A.card+3 = 2*P.card → Triangulated P) : False := by
  obtain ⟨hh,hunit⟩ := force_equal ex ha hs he hu
  obtain ⟨_,_,hd,hg⟩ := (ht hh).grid hunit
  exact ex.no_grid hd hg

end GP
end

/- GP.Minimal -/

/-! Lexicographic selection before compactness. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

structure Bad (P X : Finset ℂ) : Prop where
  ne : X.Nonempty
  mark : Marked P X
  lt : steinerLength X < σ * G P X

structure Minimal (P X : Finset ℂ) : Prop extends Bad P X where
  leastX : ∀ R Y, Bad R Y → X.card ≤ Y.card
  leastP : ∀ R Y, Bad R Y → Y.card = X.card → P.card ≤ R.card

variable {P X R Y : Finset ℂ} {γ ε : ℝ}

theorem minimal_exists (h : ¬MarkedGP) : ∃ P X, Minimal P X := by
  have he : ∃ m : ℕ, ∃ P X, Bad P X ∧ X.card = m := by
    unfold MarkedGP at h
    push Not at h
    obtain ⟨P,X,hx,hm,hl⟩ := h
    exact ⟨_,P,X,⟨hx,hm,hl⟩,rfl⟩
  have hn : ∃ n : ℕ, ∃ P X, Bad P X ∧ X.card = Nat.find he ∧ P.card = n := by
    obtain ⟨P,X,hb,hx⟩ := Nat.find_spec he
    exact ⟨_,P,X,hb,hx,rfl⟩
  obtain ⟨P,X,hb,hx,hp⟩ := Nat.find_spec hn
  refine ⟨P,X,hb,?_,?_⟩
  · intro R Y hy
    rw [hx]
    exact Nat.find_min' he ⟨R,Y,hy,rfl⟩
  intro R Y hy heq
  rw [hp]
  exact Nat.find_min' hn ⟨R,Y,hy,heq.trans hx,rfl⟩

theorem Bad.two (h : Bad P X) : 2 ≤ X.card := by
  have h₁ := card_pos.mpr h.ne
  by_contra! hh
  obtain ⟨x,hx⟩ := card_eq_one.mp (show X.card=1 by omega)
  subst X
  have hl := h.lt
  rw [G_single h.mark,mul_zero] at hl
  exact (not_le.mpr hl) (steiner_nonneg _)

theorem Bad.twoP (h : Bad P X) : 2 ≤ P.card := by
  have hp := h.mark.nonempty h.ne
  have hn := card_pos.mpr hp
  by_contra! hh
  obtain ⟨p,hp⟩ := card_eq_one.mp (show P.card=1 by omega)
  have hs : X ⊆ P := by
    intro x hx
    obtain ⟨a,ha,he|⟨b,hc,_⟩⟩ := h.mark.trueFoot hx
    · rwa [he]
    have hb := hc.2.1
    rw [hp,mem_singleton] at ha hb
    exact (hc.ne (ha.trans hb.symm)).elim
  have h₂ := h.two
  have h₃ := card_le_card hs
  omega

theorem Bad.positive (h : Bad P X) : 0 < steinerLength X := by
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp h.two
  exact (norm_sub_pos_iff.mpr hn).trans_le (dist_le_steiner hq hp)

theorem Bad.gap (h : Bad P X) :
    ∃ γ : ℝ, 0 < γ ∧ 1 < γ*σ ∧ γ*steinerLength X < G P X := by
  have hi : 1/σ < G P X / steinerLength X := by
    rw [div_lt_div_iff₀ sigma_pos h.positive,one_mul,mul_comm (G P X)]
    exact h.lt
  obtain ⟨γ,hg,hg'⟩ := exists_between hi
  exact ⟨γ,(div_pos zero_lt_one sigma_pos).trans hg,(div_lt_iff₀ sigma_pos).mp hg,
    (lt_div_iff₀ h.positive).mp hg'⟩

theorem Minimal.covered (h : Minimal P X) : Covered P X := by
  intro p hp
  suffices he : ∃ x ∈ X, TrueFoot P x p by
    obtain ⟨x,hx,hf⟩ := he
    exact ⟨x,hx,hf,hf.short h.twoP⟩
  by_contra! hh
  have hu : Uses P X (P.erase p) := by
    intro x hx a hf
    refine mem_erase.mpr ⟨?_,hf.1⟩
    rintro rfl
    exact hh x hx hf
  have hb : Bad (P.erase p) X :=
    ⟨h.ne,hu.marked (erase_subset _ _) h.mark,h.lt.trans_le
      (mul_le_mul_of_nonneg_left (G_restrict h.ne h.mark (erase_subset _ _) hu) sigma_pos.le)⟩
  exact (not_le.mpr (card_erase_lt_of_mem hp)) (h.leastP _ _ hb rfl)

theorem Minimal.smaller (h : Minimal P X) (hy : Y.Nonempty)
    (hm : Marked R Y) (hlt : Y.card < X.card) : σ * G R Y ≤ steinerLength Y :=
  le_of_not_gt (fun hl => (not_le.mpr hlt) (h.leastX _ _ ⟨hy,hm,hl⟩))

theorem Minimal.retain (h : Minimal P X) (hb : Bad R Y) (hp : R.card ≤ P.card)
    (hx : Y.card ≤ X.card) : Minimal R Y ∧ R.card=P.card ∧ Y.card=X.card := by
  have he := le_antisymm hx (h.leastX R Y hb)
  have he' := le_antisymm hp (h.leastP R Y hb he)
  exact ⟨⟨hb,fun _ _ hy => he.le.trans (h.leastX _ _ hy),
    fun _ _ hy h' => he'.le.trans (h.leastP _ _ hy (h'.trans he))⟩,he',he⟩

theorem Minimal.gap_lt_D (h : Minimal P X) (hg : 1 < γ*σ) :
    G P X - γ*steinerLength X < D P := by
  obtain ⟨x,hx⟩ := h.ne
  have hn := h.two
  have hy : (X.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  have hl := (h.smaller hy (h.mark.mono (erase_subset x X)) (card_erase_lt_of_mem hx)).trans
    (steiner_mono (erase_subset x X))
  have hh := G_erase_bound h.twoP hx h.mark hy
  have hr := mul_lt_mul_of_pos_right hg h.positive
  apply lt_of_mul_lt_mul_left _ sigma_pos.le
  linarith only [hl,mul_le_mul_of_nonneg_left hh sigma_pos.le,hr]

end GP
end

/- GP.Scaling -/

/-! Homogeneity, including the marked augmented graph. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

structure Sim (u : ℂ → ℂ) (c : ℝ) : Prop where
  pos : 0 < c
  length : ∀ a b, ‖u a-u b‖ = c*‖a-b‖
  affine : ∀ a b (t : ℝ), u (a+↑t*(b-a)) = u a + ↑t*(u b-u a)

namespace Sim
variable {u : ℂ → ℂ} {c : ℝ} {P X : Finset ℂ} {p q x : ℂ}

theorem inj (h : Sim u c) : Function.Injective u := by
  intro p q he
  by_contra hn
  have hh := (h.length p q).symm
  rw [he,sub_self,norm_zero] at hh
  exact (mul_pos h.pos (norm_sub_pos_iff.mpr hn)).ne hh.symm

theorem carrier (h : Sim u c) (hc : Carrier P p q) :
    Carrier (P.image u) (u p) (u q) := by
  obtain ⟨hp,hq,A,hA,h₁,h₂,hc⟩ := hc
  refine ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hq,A.image u,image_mono _ hA,
    mem_image_of_mem _ h₁,?_,?_⟩
  · intro he
    obtain ⟨a,ha,he⟩ := mem_image.mp he
    exact h₂ (h.inj he ▸ ha)
  intro a ha b hb hl
  obtain ⟨a,ha₀,rfl⟩ := mem_image.mp ha
  obtain ⟨b,hb₀,rfl⟩ := mem_image.mp hb
  rw [h.length,h.length]
  exact mul_le_mul_of_nonneg_left (hc a ha₀ b hb₀ (fun h' => hl (mem_image_of_mem _ h'))) h.pos.le

theorem foot (h : Sim u c) (hf : Foot P x p) : Foot (P.image u) (u x) (u p) := by
  refine ⟨mem_image_of_mem _ hf.1,?_⟩
  rcases hf.2 with hh|⟨q,hq,t,ht,ht',he⟩
  · exact Or.inl (congrArg u hh)
  exact Or.inr ⟨u q,h.carrier hq,t,ht,ht',by rw [he,h.affine]⟩

theorem marked (h : Sim u c) (hm : Marked P X) : Marked (P.image u) (X.image u) := by
  intro x hx
  obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
  obtain ⟨p,hp⟩ := hm _ hx₀
  exact ⟨_,h.foot hp⟩

theorem sum (h : Sim u c) (E : Finset Edge) : (∑ e ∈ E, distCost u e) = c*segLength E := by
  rw [segLength,mul_sum]
  exact sum_congr rfl fun e _ => h.length e.1 e.2

theorem S_le (h : Sim u c) (X : Finset ℂ) :
    steinerLength (X.image u) ≤ c*steinerLength X := by
  apply (div_le_iff₀' h.pos).mp
  apply le_steiner
  intro E he
  rw [div_le_iff₀' h.pos,← h.sum]
  exact steiner_image_le _ he

theorem M_le (h : Sim u c) (P : Finset ℂ) :
    mstLength (P.image u) ≤ c*mstLength P := by
  apply (div_le_iff₀' h.pos).mp
  apply le_mst
  intro E hi he
  rw [div_le_iff₀' h.pos,← h.sum]
  exact (mst_le (internal_image u hi) (connects_image u he)).trans (seg_image_le _ _)

theorem D_le_mul (h : Sim u c) (hn : 2 ≤ P.card) :
    D (P.image u) ≤ c*D P := by
  obtain ⟨E,hi,hc,hl⟩ := short_D hn
  apply D_le (mul_nonneg h.pos.le (D_pos hn).le)
  refine ⟨_,internal_image u hi,connects_image u hc,?_⟩
  intro i he
  obtain ⟨e,he₀,rfl⟩ := mem_image.mp he
  exact (h.length _ _).le.trans (mul_le_mul_of_nonneg_left (hl e he₀) h.pos.le)

theorem A_le (h : Sim u c) (hx : X.Nonempty) (hm : Marked P X) :
    augLength (P.image u) (X.image u) ≤ c*augLength P X := by
  obtain ⟨F,hf⟩ := greedy_for bill (menu_inside P X)
  have ha : ∀ i ∈ F, allowed (P.image u) (X.image u) (onLink u i) := by
    intro i hi
    have hk := mem_menu.mp (hf.1 hi)
    cases i with
    | base p q => exact ⟨mem_image_of_mem _ hk.1,mem_image_of_mem _ hk.2⟩
    | wire x p => exact ⟨mem_image_of_mem _ hk.1,h.foot hk.2⟩
  apply le_trans (aug_image_le u (hf.spans (menu_spans hx hm)) ha)
  rw [aug_eq_greedy hx hm hf,mul_sum,total]
  exact (sum_congr rfl fun e _ => by cases e <;> exact h.length _ _).le

end Sim

def Gap (γ : ℝ) (P X : Finset ℂ) := G P X - γ*steinerLength X

variable {P X : Finset ℂ} {p : ℂ}

theorem normalize (γ : ℝ) (hn : 2 ≤ P.card) (hx : X.Nonempty) (hm : Marked P X)
    (hp : p ∈ P) :
    ∃ R Y : Finset ℂ, R.card=P.card ∧ Y.card=X.card ∧ 0 ∈ R ∧ D R=1 ∧ Marked R Y ∧
      Gap γ P X = D P * Gap γ R Y := by
  let d := D P
  have hd : 0 < d := D_pos hn
  have hdz : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  let u := fun z : ℂ => (z-p)/(d:ℂ)
  let v := fun z : ℂ => z*(d:ℂ)+p
  have hu : Sim u (d⁻¹) := by
    refine ⟨inv_pos.mpr hd,?_,?_⟩
    · intro a b
      unfold u
      rw [← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hd,div_eq_mul_inv,mul_comm]
    intro a b t
    unfold u
    ring
  have hv : Sim v d := by
    refine ⟨hd,?_,?_⟩
    · intro a b
      simp only [v,add_sub_add_right_eq_sub,← sub_mul,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hd,mul_comm]
    intro a b t
    unfold v
    ring
  have back : ∀ S : Finset ℂ, (S.image u).image v = S := by
    intro S
    rw [image_image,show v ∘ u = id by funext z; simp [u,v,hdz],image_id]
  have hR := card_image_of_injective P hu.inj
  have hY := card_image_of_injective X hu.inj
  have hM := hu.marked hm
  have h₁ := hv.D_le_mul (P:=P.image u) (by rwa [hR])
  have h₂ := hv.S_le (X.image u)
  have h₃ := hv.M_le (P.image u)
  have h₄ := hv.A_le (hx.image u) hM
  rw [back] at h₁ h₂ h₃
  rw [back,back] at h₄
  have inv : ∀ a b : ℝ, a ≤ d*b → b ≤ d⁻¹*a → a=d*b :=
    fun a b ha hb => le_antisymm ha ((le_inv_mul_iff₀ hd).mp hb)
  have hd' : D P = d*D (P.image u) := inv _ _ h₁ (hu.D_le_mul hn)
  have hs := inv _ _ h₂ (hu.S_le X)
  have ht := inv _ _ h₃ (hu.M_le P)
  have ha := inv _ _ h₄ (hu.A_le hx hm)
  refine ⟨P.image u,X.image u,hR,hY,mem_image.mpr ⟨p,hp,by simp [u]⟩,?_,hM,?_⟩
  · exact mul_left_cancel₀ hd.ne' (hd'.symm.trans (mul_one d).symm)
  unfold Gap G
  rw [hs,ht,ha]
  change _ = d * _
  ring

end GP
end

/- GP.Selection -/

/-! Isolate the normalized compact maximum. Its candidate class includes
all normalized marked configurations of the prescribed cardinalities. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open Motion

structure Normal (N m : ℕ) (P X : Finset ℂ) : Prop where
  np : P.card=N
  nx : X.card=m
  origin : 0 ∈ P
  unitD : D P=1
  mark : Marked P X

structure Wins (N m : ℕ) (γ : ℝ) (P X : Finset ℂ) : Prop extends Normal N m P X where
  best : ∀ R Y, Normal N m R Y → Gap γ R Y ≤ Gap γ P X
  tie : ∀ R Y, Normal N m R Y → Gap γ R Y = Gap γ P X → Q R Y ≤ Q P X

variable {P X R Y : Finset ℂ} {γ ε : ℝ}

theorem minimal_normal (h : Minimal P X) (hg : 0 < Gap γ P X) :
    ∃ R Y, Normal P.card X.card R Y ∧ 0 < Gap γ R Y := by
  obtain ⟨p,hp⟩ := h.mark.nonempty h.ne
  obtain ⟨R,Y,h₁,h₂,ho,hd,hm,he⟩ := normalize γ h.twoP h.ne h.mark hp
  rw [he] at hg
  exact ⟨R,Y,⟨h₁,h₂,ho,hd,hm⟩,pos_of_mul_pos_right hg (D_pos h.twoP).le⟩

theorem bad_of_gap (hn : X.Nonempty) (hm : Marked P X) (hγ : 1 < γ*σ)
    (hh : 0 < Gap γ P X) : Bad P X := by
  have h₁ := mul_pos sigma_pos hh
  unfold Gap at h₁
  have h₂ := mul_le_mul_of_nonneg_right hγ.le (steiner_nonneg X)
  exact ⟨hn,hm,by linarith only [h₁,h₂]⟩

theorem Wins.extreme (h : Minimal P X) (hg : 0 < γ) (hγ : 1 < γ*σ)
    (hgap : 0 < Gap γ P X) (w : Wins P.card X.card γ R Y) :
    Minimal R Y ∧ Extreme γ (Gap γ R Y) R Y := by
  obtain ⟨B,Z,hB,hZ⟩ := minimal_normal h hgap
  have hε := hZ.trans_le (w.best B Z hB)
  have hy : Y.Nonempty := card_pos.mp (w.nx.symm ▸ card_pos.mpr h.ne)
  obtain ⟨hy',_,_⟩ := h.retain (bad_of_gap hy w.mark hγ hε) w.np.le w.nx.le
  have hl := hy'.gap_lt_D hγ
  rw [w.unitD] at hl
  refine ⟨hy',hg,hγ,hε,hl,hy'.twoP,hy,w.mark,hy'.covered,w.origin,w.unitD,
    by rw [w.unitD,Gap]; ring,?_,?_⟩
  · intro B Z hb hz ho hm
    have hn : 2 ≤ B.card := hb.symm ▸ hy'.twoP
    have hx : Z.Nonempty := card_pos.mp (hz.symm ▸ card_pos.mpr hy)
    obtain ⟨C,W,hc,hw,ho',hd,hm',he⟩ := normalize γ hn hx hm ho
    have hu := w.best C W ⟨hc.trans (hb.trans w.np),hw.trans (hz.trans w.nx),ho',hd,hm'⟩
    have hh := he.le.trans (mul_le_mul_of_nonneg_left hu (D_pos hn).le)
    unfold Gap at hh ⊢
    linarith only [hh]
  intro B Z hb hz ho hm hd he
  rw [w.unitD] at hd
  refine w.tie _ _ ⟨hb.trans w.np,hz.trans w.nx,ho,hd,hm⟩ ?_
  rw [hd,mul_one] at he
  unfold Gap at he ⊢
  linarith only [he]

end GP
end

/- GP.Perturb -/

/-! Quantitative estimates for coalescing configurations. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

theorem union_cost (A B : Finset Edge) : segLength (A ∪ B) ≤ segLength A + segLength B := by
  have he : segLength (A ∪ B) + segLength (A ∩ B) = segLength A + segLength B :=
    sum_union_inter (f:=fun e : Edge => ‖e.1-e.2‖)
  exact (le_add_of_nonneg_right (seg_nonneg _)).trans he.le

theorem charge_extra {ι : Type*} (F : Finset ι) (f g : ι → ℝ) (d : ℝ)
    (h : ∀ i ∈ F, f i ≤ g i+d) :
    ∑ i ∈ F, f i ≤ (∑ i ∈ F, g i)+F.card*d := by
  have h' := sum_le_sum h
  rwa [sum_add_distrib,sum_const,nsmul_eq_mul] at h'

theorem charge_links {X : Finset ℂ} {u : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ X, ‖x-u x‖ ≤ d) :
    segLength (X.image fun x => (x,u x)) ≤ X.card*d := by
  have he := sum_image_charge X (fun x => (x,u x)) len (fun _ => d) (fun _ => hd) h
  rwa [sum_const,nsmul_eq_mul] at he

theorem S_near {X : Finset ℂ} {u : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ X, ‖x-u x‖ ≤ d) :
    steinerLength (X.image u) ≤ steinerLength X + X.card*d := by
  apply sub_le_iff_le_add.mp
  apply le_steiner
  intro E he
  let F := X.image fun x => (x,u x)
  have hc : Connects (E ∪ F) (X.image u) := by
    have hl : ∀ x ∈ X, J id (E ∪ F) x (u x) := fun x hx =>
      direct (f:=id) (mem_union_right E (mem_image_of_mem (fun z => (z,u z)) hx))
    rw [← pair_spans]
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (hl _ hx).symm.trans (((pair_spans.mpr he x hx y hy).mono subset_union_left).trans (hl _ hy))
  rw [sub_le_iff_le_add]
  exact (steiner_le hc).trans ((union_cost E F).trans (add_le_add le_rfl (charge_links hd h)))

theorem M_near {P : Finset ℂ} {u : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d) (hp : P.Nonempty)
    (h : ∀ a ∈ P, ∀ b ∈ P, ‖a-b‖ ≤ ‖u a-u b‖+d) :
    mstLength P ≤ mstLength (P.image u) + 2*P.card*d := by
  have aux : ∀ z : ℂ, ∃ p, z ∈ P.image u → p ∈ P ∧ u p=z := by
    intro z
    by_cases hz : z ∈ P.image u
    · obtain ⟨p,ha,hp⟩ := mem_image.mp hz
      exact ⟨p,fun _ => ⟨ha,hp⟩⟩
    exact ⟨0,fun h' => (hz h').elim⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice aux
  let w := r ∘ u
  have hw : ∀ x ∈ P, w x ∈ P ∧ u (w x)=u x := fun _ hx => hr _ (mem_image_of_mem _ hx)
  obtain ⟨E,hi,hc,hn,he⟩ := mst_attained (hp.image u)
  let A := E.image (pushPair r)
  let B := P.image fun x => (x,w x)
  have hI : Internal P (A ∪ B) := by
    intro e hh
    rcases mem_union.mp hh with ha|hb
    · obtain ⟨a,h₁,rfl⟩ := mem_image.mp ha
      exact ⟨(hr _ (hi _ h₁).1).1,(hr _ (hi _ h₁).2).1⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact ⟨hx,(hw x hx).1⟩
  have hC : Connects (A ∪ B) P := by
    have hl : ∀ x ∈ P, J id (A ∪ B) x (w x) := fun x hx =>
      direct (f:=id) (mem_union_right A (mem_image_of_mem (fun z => (z,w z)) hx))
    have hh := pair_spans.mpr (connects_image r hc)
    rw [image_image] at hh
    rw [← pair_spans]
    intro a ha b hb
    have hu := hh _ (mem_image_of_mem w ha) _ (mem_image_of_mem w hb)
    exact (hl a ha).trans ((hu.mono subset_union_left).trans (hl b hb).symm)
  have ha : segLength A ≤ segLength E + E.card*d := by
    apply (seg_image_le r E).trans
    apply charge_extra E (distCost r) len d
    intro e he'
    have h₁ := hr _ (hi _ he').1
    have h₂ := hr _ (hi _ he').2
    have hh := h _ h₁.1 _ h₂.1
    rw [h₁.2,h₂.2] at hh
    exact hh
  have hb : segLength B ≤ P.card*d := by
    apply charge_links hd
    intro x hx
    have hh := h x hx _ (hw x hx).1
    rwa [(hw x hx).2,sub_self,norm_zero,zero_add] at hh
  have hn' : (E.card:ℝ) ≤ P.card := Nat.cast_le.mpr
    (le_trans (Nat.le_succ _ ) (hn.le.trans card_image_le))
  apply (mst_le hI hC).trans
  apply (union_cost A B).trans
  rw [← he]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hn' hd]

theorem A_near {P X : Finset ℂ} {u : ℂ → ℂ} {d : ℝ} (hx : X.Nonempty) (hm : Marked P X)
    (hf : ∀ x ∈ X, ∀ p, Foot P x p → Foot (P.image u) (u x) (u p))
    (h : ∀ a ∈ P, ∀ b ∈ P ∪ X, ‖u a-u b‖ ≤ ‖a-b‖+d) :
    augLength (P.image u) (X.image u) ≤ augLength P X + P.card*d := by
  obtain ⟨F,hh⟩ := greedy_for bill (menu_inside P X)
  have ha : ∀ i ∈ F, allowed (P.image u) (X.image u) (onLink u i) := by
    intro i hi
    have hk := mem_menu.mp (hh.1 hi)
    cases i with
    | base p q => exact ⟨mem_image_of_mem _ hk.1,mem_image_of_mem _ hk.2⟩
    | wire x p => exact ⟨mem_image_of_mem _ hk.1,hf x hk.1 p hk.2⟩
  have hc := hh.card (menu_spans hx hm) (hub_nonempty P)
  rw [hubSet,card_insert_of_notMem (by simp),card_image_of_injective _
    (show Function.Injective (@some ℂ) from fun _ _ h => Option.some.inj h)] at hc
  apply (aug_image_le u (hh.spans (menu_spans hx hm)) ha).trans
  rw [aug_eq_greedy hx hm hh,← Nat.add_right_cancel hc]
  apply charge_extra F (fun i => bill (onLink u i)) bill d
  intro i hi
  have hk := mem_menu.mp (hh.1 hi)
  cases i with
  | base p q => exact h p hk.1 q (mem_union_left _ hk.2)
  | wire x p => exact h p hk.2.1 x (mem_union_right _ hk.1)

end GP
end

/- GP.Collapse -/

/-! A single map from the moving points to their limits. Strict gaps
at the limit imply that all weak comparisons push forward. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

structure Fold (T : Finset ℂ) (u : ℂ → ℂ) (d : ℝ) : Prop where
  point : ∀ x ∈ T, ‖x-u x‖ ≤ d
  low : ∀ a ∈ T, ∀ b ∈ T, ‖a-b‖ ≤ ‖u a-u b‖+d
  high : ∀ a ∈ T, ∀ b ∈ T, ‖u a-u b‖ ≤ ‖a-b‖+d
  order : ∀ p ∈ T, ∀ q ∈ T, ∀ a ∈ T, ∀ b ∈ T,
    ‖p-q‖ ≤ ‖a-b‖ → ‖u p-u q‖ ≤ ‖u a-u b‖
  along : ∀ a ∈ T, ∀ b ∈ T, ∀ x ∈ T, Along a b x → Along (u a) (u b) (u x)
  short : ∀ p ∈ T, ∀ q ∈ T, ‖p-q‖ ≤ 1 → ‖u p-u q‖ ≤ 1
  unit : ∀ p ∈ T, ∀ q ∈ T, ‖p-q‖ = 1 → ‖u p-u q‖ = 1
  zero : 0 ∈ T → u 0=0

namespace Fold

variable {P X T : Finset ℂ} {p q x : ℂ} {u : ℂ → ℂ} {d γ : ℝ}

theorem carrier (h : Fold T u d) (hp : P ⊆ T) (hc : Carrier P p q)
    (hn : u p ≠ u q) : Carrier (P.image u) (u p) (u q) := by
  obtain ⟨ha,hb,A,hA,h₁,h₂,hh⟩ := hc
  refine ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb,A.image u,image_mono _ hA,
    mem_image_of_mem _ h₁,?_,?_⟩
  · intro he
    obtain ⟨a,h₃,h₄⟩ := mem_image.mp he
    have hl := h.order p (hp ha) q (hp hb) a (hp (hA h₃)) q (hp hb) (hh a h₃ q hb h₂)
    rw [h₄,sub_self,norm_zero] at hl
    exact not_le.mpr (norm_sub_pos_iff.mpr hn) hl
  intro a h₃ b h₄ hn'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h₃
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h₄
  exact h.order p (hp ha) q (hp hb) i (hp (hA hi)) j (hp hj)
    (hh i hi j hj (fun h' => hn' (mem_image_of_mem _ h')))

theorem foot (h : Fold (P ∪ X) u d) (hx : x ∈ X) (hf : Foot P x p) :
    Foot (P.image u) (u x) (u p) := by
  refine ⟨mem_image_of_mem _ hf.1,?_⟩
  rcases hf.2 with he|⟨q,hc,hi⟩
  · exact Or.inl (congrArg u he)
  have he := h.along p (mem_union_left _ hc.1) q (mem_union_left _ hc.2.1) x
    (mem_union_right _ hx) hi
  by_cases h₁ : u p=u q
  · obtain ⟨t,_,_,ht⟩ := he
    exact Or.inl (by simpa [h₁] using ht)
  exact Or.inr ⟨_,h.carrier subset_union_left hc h₁,he⟩

theorem marked (h : Fold (P ∪ X) u d) (hm : Marked P X) : Marked (P.image u) (X.image u) := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb⟩ := hm _ ha
  exact ⟨_,h.foot ha hb⟩

theorem unitD (h : Fold T u d) (hp : P ⊆ T) (hn : 2 ≤ P.card) (hd : D P=1) :
    D (P.image u) = 1 := by
  obtain ⟨p,q,hc,he⟩ := top_carrier hn
  have hu := h.unit p (hp hc.1) q (hp hc.2.1) (he.trans hd)
  have hne : u p ≠ u q := norm_sub_pos_iff.mp (by rw [hu]; exact one_pos)
  have h₂ : 2 ≤ (P.image u).card := one_lt_card.mpr
    ⟨_,mem_image_of_mem _ hc.1,_,mem_image_of_mem _ hc.2.1,hne⟩
  apply le_antisymm _ (hu.ge.trans ((h.carrier hp hc hne).le_short (short_D h₂)))
  obtain ⟨E,hi,hc',hl⟩ := short_D hn
  apply D_le zero_le_one
  refine ⟨_,internal_image u hi,connects_image u hc',?_⟩
  intro e he'
  obtain ⟨i,h₁,rfl⟩ := mem_image.mp he'
  exact h.short _ (hp (hi _ h₁).1) _ (hp (hi _ h₁).2) ((hl i h₁).trans hd.le)

theorem gap (h : Fold (P ∪ X) u d) (hd : 0 ≤ d) (hg : 0 ≤ γ)
    (hx : X.Nonempty) (hm : Marked P X) :
    Gap γ P X ≤ Gap γ (P.image u) (X.image u) + (3*P.card + γ*X.card)*d := by
  have hM := M_near hd (hm.nonempty hx) (u:=u)
    (fun _ ha _ hb => h.low _ (mem_union_left _ ha) _ (mem_union_left _ hb))
  have hA := A_near (u:=u) (d:=d) hx hm (fun _ hx' _ hf => h.foot hx' hf)
    (fun _ ha _ hb => h.high _ (mem_union_left _ ha) _ hb)
  have hS := S_near (X:=X) (u:=u) hd (fun _ ha => h.point _ (mem_union_right _ ha))
  unfold Gap G
  linarith only [hM,hA,mul_le_mul_of_nonneg_left hS hg]

end Fold
end GP
end

/- GP.NearFold -/

/-! Closed constraints at coalescing labels. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP

theorem along_iff (a b x : ℂ) : Along a b x ↔
    ‖x-a‖ ≤ ‖b-a‖ ∧ (↑‖b-a‖:ℂ)*(x-a) = (↑‖x-a‖:ℂ)*(b-a) := by
  constructor
  · rintro ⟨r,hr,hl,rfl⟩
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    refine ⟨mul_le_of_le_one_left (norm_nonneg _) hl,?_⟩
    push_cast
    ring
  rintro ⟨hl,he⟩
  by_cases h : b=a
  · rw [h,sub_self,norm_zero] at hl
    have hx := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hl (norm_nonneg _)))
    exact ⟨0,le_rfl,zero_le_one,by simp [hx]⟩
  have hp := norm_sub_pos_iff.mpr h
  refine ⟨‖x-a‖/‖b-a‖,div_nonneg (norm_nonneg _) hp.le,(div_le_one hp).mpr hl,?_⟩
  apply sub_eq_iff_eq_add'.mp
  rw [Complex.ofReal_div,div_mul_eq_mul_div,eq_div_iff (Complex.ofReal_ne_zero.mpr hp.ne')]
  exact (mul_comm _ _).trans he

theorem near_closed {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsClosed s) (a : α) :
    ∀ᶠ b in 𝓝 a, b ∈ s → a ∈ s := by
  by_cases h : a ∈ s
  · exact Eventually.of_forall fun _ _ => h
  exact (show ∀ᶠ b in 𝓝 a, b ∉ s from hs.isOpen_compl.mem_nhds h).mono
    (fun _ hb h' => (hb h').elim)

theorem near_eq {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
    {f g : α → β} (hf : Continuous f) (hg : Continuous g) (a : α) :
    ∀ᶠ b in 𝓝 a, f b = g b → f a = g a := near_closed (isClosed_eq hf hg) a

theorem near_le {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) (a : α) :
    ∀ᶠ b in 𝓝 a, f b ≤ g b → f a ≤ g a := near_closed (isClosed_le hf hg) a

variable {ι : Type} [Fintype ι]
def points (w : ι → ℂ) := univ.image w

omit [Fintype ι] in
theorem near_along (w : ι → ℂ) (i j k : ι) :
    ∀ᶠ s in 𝓝 w, Along (s i) (s j) (s k) → Along (w i) (w j) (w k) := by
  have a : Continuous (fun s : ι → ℂ => s k-s i) := (continuous_apply _).sub (continuous_apply _)
  have b : Continuous (fun s : ι → ℂ => s j-s i) := (continuous_apply _).sub (continuous_apply _)
  have h := near_eq ((Complex.continuous_ofReal.comp b.norm).mul a)
    ((Complex.continuous_ofReal.comp a.norm).mul b) w
  filter_upwards [h,near_le a.norm b.norm w] with s h₁ h₂
  rw [along_iff,along_iff]
  exact fun ha => ⟨h₂ ha.1,h₁ ha.2⟩

omit [Fintype ι] in
theorem fold_map {s w : ι → ℂ} (h : ∀ i j, s i=s j → w i=w j) :
    ∃ u : ℂ → ℂ, ∀ i, u (s i)=w i := by
  have hx : ∀ z : ℂ, ∃ y : ℂ, ∀ i, s i=z → y=w i := by
    intro z
    by_cases ha : ∃ i, s i=z
    · obtain ⟨j,rfl⟩ := ha
      exact ⟨w j,fun i hi => h j i hi.symm⟩
    exact ⟨0,fun i hi => (ha ⟨i,hi⟩).elim⟩
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice hx
  exact ⟨u,fun i => hu _ i rfl⟩

theorem fold_near (w : ι → ℂ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ s in 𝓝 w, ∃ u : ℂ → ℂ, (∀ i, u (s i)=w i) ∧ Fold (points s) u d := by
  have hc : ∀ i j : ι, Continuous (fun s : ι → ℂ => ‖s i-s j‖) :=
    fun i j => ((continuous_apply i).sub (continuous_apply j)).norm
  have h₀ : ∀ᶠ s in 𝓝 w, ∀ i, s i=0 → w i=0 :=
    eventually_all.mpr fun i => near_eq (continuous_apply i) continuous_const w
  have h₁ : ∀ᶠ s in 𝓝 w, ∀ i j, s i=s j → w i=w j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => near_eq (continuous_apply i) (continuous_apply j) w
  have h₂ : ∀ᶠ s in 𝓝 w, ∀ i j k, Along (s i) (s j) (s k) → Along (w i) (w j) (w k) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => near_along w i j k
  have h₃ : ∀ᶠ s in 𝓝 w, ∀ i j k l, ‖s i-s j‖ ≤ ‖s k-s l‖ → ‖w i-w j‖ ≤ ‖w k-w l‖ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => eventually_all.mpr fun l => near_le (hc i j) (hc k l) w
  have h₄ : ∀ᶠ s in 𝓝 w, ∀ i j, (‖s i-s j‖ ≤ 1 → ‖w i-w j‖ ≤ 1) ∧
      (‖s i-s j‖=1 → ‖w i-w j‖=1) ∧ ‖s i-s j‖ ≤ ‖w i-w j‖+d ∧ ‖w i-w j‖ ≤ ‖s i-s j‖+d := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hn : ‖w i-w j‖ < ‖w i-w j‖+d := lt_add_of_pos_right _ hd
    exact (near_le (hc i j) continuous_const w).and ((near_eq (hc i j) continuous_const w).and
      (((hc i j).tendsto w).eventually (eventually_le_nhds hn) |>.and
        (((hc i j).add continuous_const).tendsto w |>.eventually (eventually_ge_nhds hn))))
  have h₅ : ∀ᶠ s in 𝓝 w, ∀ i, ‖s i-w i‖ ≤ d := by
    apply eventually_all.mpr
    intro i
    have hh : Continuous (fun s : ι → ℂ => ‖s i-w i‖) :=
      ((continuous_apply _).sub continuous_const).norm
    exact (hh.tendsto w).eventually (eventually_le_nhds (by simpa using hd))
  filter_upwards [h₀,h₁,h₂,h₃,h₄,h₅] with s a b c e f g
  obtain ⟨u,hu⟩ := fold_map b
  refine ⟨u,hu,?_⟩
  have hs : ∀ F : ℂ → Prop, (∀ y ∈ points s, F y) ↔ ∀ i, F (s i) := by
    intro F
    constructor
    · exact fun h i => h _ (mem_image_of_mem _ (mem_univ i))
    intro h y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact h i
  constructor <;> try simp only [hs,hu]
  · exact g
  · exact fun i j => (f i j).2.2.1
  · exact fun i j => (f i j).2.2.2
  · exact e
  · exact c
  · exact fun i j => (f i j).1
  · exact fun i j => (f i j).2.1
  intro hzero
  obtain ⟨i,_,hi⟩ := mem_image.mp hzero
  exact (congrArg u hi.symm).trans ((hu i).trans (a i hi))

end GP
end

/- GP.Config -/

/-! A compact box of labelled points, including the excess as a coordinate. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP
open K Motion

theorem aug_nonneg {P X : Finset ℂ} (hx : X.Nonempty) (hm : Marked P X) :
    0 ≤ augLength P X := le_aug hx hm fun _ _ => sum_nonneg fun _ _ => bill_nonneg _

variable {N m : ℕ} {P X : Finset ℂ} {γ : ℝ}

theorem Normal.bound (h : Normal N m P X) (hn : 2 ≤ N) :
    mstLength P ≤ N- (1:ℝ) := by
  have h' := short_D (P:=P) (by rwa [h.np])
  rw [h.unitD] at h'
  simpa only [h.np,one_mul] using mst_le_of_short ⟨0,h.origin⟩ h'

theorem Normal.radius (h : Normal N m P X) (hn : 2 ≤ N) :
    ∀ z ∈ P ∪ X, ‖z‖ ≤ (N:ℝ) := by
  have hp : ∀ p ∈ P, ‖p‖ ≤ (N:ℝ)-1 := by
    intro p ha
    have hh := (dist_le_steiner h.origin ha).trans ((steiner_le_mst P).trans (h.bound hn))
    rwa [sub_zero] at hh
  intro z hz
  rcases mem_union.mp hz with h'|h'
  · linarith only [hp _ h']
  obtain ⟨p,hp'⟩ := h.mark.trueFoot h'
  have hl := hp'.short (by rwa [h.np])
  rw [h.unitD,norm_sub_rev] at hl
  have hh := norm_add_le (z-p) p
  rw [sub_add_cancel] at hh
  linarith only [hp p hp'.1,hl,hh]

theorem Normal.gap_le (h : Normal N m P X) (hn : 2 ≤ N) (hm : 2 ≤ m) (hg : 0 ≤ γ) :
    Gap γ P X ≤ (N:ℝ) := by
  have hx : X.Nonempty := card_pos.mp (by rw [h.nx]; omega)
  unfold Gap G
  linarith only [h.bound hn,aug_nonneg hx h.mark,mul_nonneg hg (steiner_nonneg X)]

namespace Config
abbrev Labels (N m : ℕ) := Fin N ⊕ Fin m
abbrev State (N m : ℕ) := (Labels N m → ℂ) × ℝ
def left (w : Labels N m → ℂ) := points (fun i : Fin N => w (.inl i))
def right (w : Labels N m → ℂ) := points (fun i : Fin m => w (.inr i))

def feasible (N m : ℕ) (γ : ℝ) : Set (State N m) :=
  {s | Normal N m (left s.1) (right s.1) ∧ s.2=Gap γ (left s.1) (right s.1) ∧ 0 ≤ s.2}

def moment (s : State N m) : ℝ :=
  (∑ i : Fin N, ‖s.1 (.inl i)‖^2) + (∑ i : Fin m, ‖s.1 (.inr i)‖^2)

theorem moment_cont : Continuous (moment (N:=N) (m:=m)) := by
  have hc (i : Labels N m) : Continuous (fun s : State N m => ‖s.1 i‖^2) :=
    ((continuous_apply i).comp continuous_fst).norm.pow 2
  exact (continuous_finsetSum univ fun i _ => hc (.inl i)).add
    (continuous_finsetSum univ fun i _ => hc (.inr i))

theorem points_small {n : ℕ} (u : Fin n → ℂ) : (points u).card ≤ n := by
  simpa [points] using (card_image_le (s:=univ) (f:=u))

theorem points_sum {n : ℕ} {u : Fin n → ℂ} (h : (points u).card = n) :
    (∑ z ∈ points u, ‖z‖^2) = ∑ i, ‖u i‖^2 := by
  have he : (points u).card = (univ : Finset (Fin n)).card := by simpa using h
  exact sum_image (card_image_iff.mp he)

theorem moment_eq {s : State N m} (h : Normal N m (left s.1) (right s.1)) :
    Q (left s.1) (right s.1) = moment s := by
  unfold Q left right
  rw [points_sum h.np,points_sum h.nx]
  rfl

theorem points_both (w : Labels N m → ℂ) : points w = left w ∪ right w := by
  ext z
  simp only [points,left,right,mem_union,mem_image,mem_univ,true_and]
  exact ⟨by rintro ⟨i,h⟩; cases i with
           | inl i => exact Or.inl ⟨i,h⟩
           | inr i => exact Or.inr ⟨i,h⟩,
    by rintro (⟨i,h⟩|⟨j,h⟩); exact ⟨.inl i,h⟩; exact ⟨.inr j,h⟩⟩

theorem represent {n : ℕ} (h : P.card = n) : ∃ u : Fin n → ℂ, points u = P := by
  let e := P.equivFinOfCardEq h
  refine ⟨fun i => (e.symm i).val,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (e.symm i).property
  intro hz
  exact mem_image.mpr ⟨e ⟨z,hz⟩,mem_univ _,by simp⟩

theorem lift_normal (h : Normal N m P X) (hh : 0 ≤ Gap γ P X) :
    ∃ s ∈ feasible N m γ, left s.1=P ∧ right s.1=X ∧ s.2=Gap γ P X := by
  obtain ⟨u,hu⟩ := represent h.np
  obtain ⟨v,hv⟩ := represent h.nx
  refine ⟨(Sum.elim u v,Gap γ P X),?_,hu,hv,rfl⟩
  change Normal N m (points u) (points v) ∧ Gap γ P X=Gap γ (points u) (points v) ∧ _
  rw [hu,hv]
  exact ⟨h,rfl,hh⟩

theorem compact (hn : 2 ≤ N) (hm : 2 ≤ m) (hg : 0 ≤ γ) :
    IsCompact (closure (feasible N m γ)) := by
  let B : Labels N m → Set ℂ := fun _ => Metric.closedBall 0 (N:ℝ)
  have hb : IsCompact (Set.univ.pi B) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply (hb.prod (isCompact_Icc (a:=(0:ℝ)) (b:=(N:ℝ)))).closure_of_subset
  intro s hs
  obtain ⟨h,he,hl⟩ := hs
  refine ⟨?_,hl,he.le.trans (h.gap_le hn hm hg)⟩
  intro i _
  have hi := mem_image_of_mem s.1 (mem_univ i)
  change s.1 i ∈ points s.1 at hi
  rw [points_both] at hi
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h.radius hn _ hi)

end Config
end GP
end

/- GP.Maximum -/

/-! Upper semicontinuity suffices. A positive maximizing limit cannot
identify two base labels or two marks by the two minimality choices. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP
open K Motion
namespace Config
variable {N m : ℕ} {P X : Finset ℂ} {γ : ℝ} {s : State N m}

theorem closure_estimate (hn : 2 ≤ N) (hm : 2 ≤ m) (hg : 0 ≤ γ)
    (hs : s ∈ closure (feasible N m γ)) {d : ℝ} (hd : 0 < d) :
    0 ∈ left s.1 ∧ D (left s.1)=1 ∧ (right s.1).Nonempty ∧ Marked (left s.1) (right s.1) ∧
    s.2 ≤ Gap γ (left s.1) (right s.1) + (3*N+γ*m+1)*d := by
  have hfold := (continuous_fst.tendsto s).eventually (fold_near s.1 hd)
  have hnum := (continuous_snd.tendsto s).eventually
    (eventually_ge_nhds (show s.2-d < s.2 from sub_lt_self _ hd))
  obtain ⟨a,ha,⟨u,hu,hf⟩,hh⟩ := ((mem_closure_iff_frequently.mp hs).and_eventually
    (hfold.and hnum)).exists
  obtain ⟨h,he,_⟩ := ha
  rw [points_both] at hf
  have hl : (left a.1).image u = left s.1 := by
    unfold left points
    rw [image_image]
    exact image_congr fun i _ => hu (.inl i)
  have hr : (right a.1).image u = right s.1 := by
    unfold right points
    rw [image_image]
    exact image_congr fun i _ => hu (.inr i)
  have hx : (right a.1).Nonempty := card_pos.mp (by rw [h.nx]; omega)
  have hg' := hf.gap hd.le hg hx h.mark
  rw [h.np,h.nx,← he] at hg'
  rw [← hl,← hr]
  refine ⟨mem_image.mpr ⟨0,h.origin,hf.zero (mem_union_left _ h.origin)⟩,
    hf.unitD subset_union_left (by rwa [h.np]) h.unitD,hx.image u,hf.marked h.mark,?_⟩
  change s.2-d ≤ a.2 at hh
  linarith only [hh,hg']

theorem closure_upper (hn : 2 ≤ N) (hm : 2 ≤ m) (hg : 0 ≤ γ)
    (hs : s ∈ closure (feasible N m γ)) :
    s.2 ≤ Gap γ (left s.1) (right s.1) := by
  by_contra! h
  let C : ℝ := 3*N+γ*m+1
  let g := Gap γ (left s.1) (right s.1)
  have hp : 0 < C := by unfold C; positivity
  let d := (s.2-g)/(2*C)
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
  have hl : s.2 ≤ g+C*d := (closure_estimate hn hm hg hs hd).2.2.2.2
  have he : d*(2*C)=s.2-g := div_mul_cancel₀ _ (by positivity)
  change g < s.2 at h
  linarith only [he,h,hl]

theorem normal_limit (h : Minimal P X) (hg : 0 < γ) (hγ : 1 < γ*σ)
    {w : State P.card X.card} (hw : w ∈ closure (feasible P.card X.card γ)) (hp : 0 < w.2) :
    Normal P.card X.card (left w.1) (right w.1) ∧ w.2 ≤ Gap γ (left w.1) (right w.1) := by
  obtain ⟨ho,hd,hx,hm,_⟩ := closure_estimate h.twoP h.two hg.le hw zero_lt_one
  have hu := closure_upper h.twoP h.two hg.le hw
  have hb := bad_of_gap hx hm hγ (hp.trans_le hu)
  have he := h.retain hb (points_small _) (points_small _)
  exact ⟨⟨he.2.1,he.2.2,ho,hd,hm⟩,hu⟩

theorem wins (h : Minimal P X) (hg : 0 < γ) (hγ : 1 < γ*σ) (hh : 0 < Gap γ P X) :
    ∃ R Y, Wins P.card X.card γ R Y := by
  obtain ⟨B,Z,hb,hz⟩ := minimal_normal h hh
  obtain ⟨z,hz',_,_,he⟩ := lift_normal hb hz.le
  let F := closure (feasible P.card X.card γ)
  have hc : IsCompact F := compact h.twoP h.two hg.le
  have hzF : z ∈ F := subset_closure hz'
  obtain ⟨a,ha,hmax⟩ := hc.exists_isMaxOn ⟨z,hzF⟩ continuous_snd.continuousOn
  have hpos : 0 < a.2 := (hz.trans_le he.ge).trans_le (hmax hzF)
  have hcf : IsCompact (F ∩ {s | s.2=a.2}) :=
    hc.inter_right (isClosed_eq continuous_snd continuous_const)
  obtain ⟨s,⟨hs,hsa⟩,hQ⟩ := hcf.exists_isMaxOn ⟨a,ha,rfl⟩ moment_cont.continuousOn
  change s.2=a.2 at hsa
  obtain ⟨hsn,hsu⟩ := normal_limit h hg hγ hs (hpos.trans_le hsa.ge)
  have hspos : 0 < Gap γ (left s.1) (right s.1) := hpos.trans_le (hsa.ge.trans hsu)
  refine ⟨left s.1,right s.1,hsn,?_,?_⟩
  · intro R Y hr
    by_cases hl : 0 ≤ Gap γ R Y
    · obtain ⟨w,hw,_,_,hew⟩ := lift_normal hr hl
      exact hew.ge.trans ((hmax (subset_closure hw)).trans (hsa.ge.trans hsu))
    exact (le_of_not_ge hl).trans hspos.le
  intro R Y hr heq
  obtain ⟨w,hw,h₁,h₂,hew⟩ := lift_normal hr (hspos.le.trans heq.ge)
  have hwe : w.2 = a.2 := le_antisymm (hmax (subset_closure hw))
    (hsa.ge.trans (hsu.trans (heq.ge.trans hew.ge)))
  have hm : moment w ≤ moment s := hQ ⟨subset_closure hw,hwe⟩
  rw [← moment_eq (s:=w) hw.1,← moment_eq (s:=s) hsn,h₁,h₂] at hm
  exact hm

end Config

theorem extreme_exists (h : ¬MarkedGP) :
    ∃ P X γ ε, Minimal P X ∧ Extreme γ ε P X := by
  obtain ⟨P,X,hb⟩ := minimal_exists h
  obtain ⟨γ,hg,hγ,hl⟩ := hb.gap
  have hgap : 0 < Gap γ P X := sub_pos.mpr hl
  obtain ⟨R,Y,hw⟩ := Config.wins hb hg hγ hgap
  exact ⟨R,Y,γ,_,hw.extreme hb hg hγ hgap⟩

end GP
end

/- GP.OpenMarks -/

/-! The other restriction of the velocity system, with P frozen. -/
noncomputable section
open scoped Classical
open Finset Module
namespace GP.Motion

def brace (U : Finset ℂ) (p q : ℂ) : (↥U → ℂ) →ₗ[ℝ] ℝ :=
  (detL (p-q)).comp (readAt U p - readAt U q)

def frozenL (P X : Finset ℂ) (E : Finset Edge) (f : ℂ → Edge) :
    (↥(free P X E) → ℂ) →ₗ[ℝ] (↥E → ℝ) × (↥(X \ P) → ℝ × ℝ) :=
  let U := free P X E
  (LinearMap.pi (fun e : ↥E => brace U e.val.1 e.val.2)).prod <|
    LinearMap.pi (fun x : ↥(X \ P) =>
      (brace U (f x).1 x).prod (brace U (f x).2 x))

variable {γ ε : ℝ} {P X : Finset ℂ} {E : Finset Edge}

theorem frozen_injective (ex : Extreme γ ε P X) (hs : Reduced X E)
    {f : ℂ → Edge} (hf : Tracks P X f) : Function.Injective (frozenL P X E f) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  let U := free P X E
  let v := fun z => readAt U z w
  have hfix : ∀ z ∈ P, v z = 0 := by
    intro z hz
    have hnu : z ∉ U := fun h => (mem_sdiff.mp h).2 hz
    simp [v,readAt,hnu]
  have ht : Ties P v := by
    intro p q a b hp ha _
    simp [hfix p hp.1,hfix q hp.2.1,hfix a ha.1,hfix b ha.2.1,dot]
  have hd : fixedTop P v := by
    intro e he _
    have h := mem_H.mp he
    simp [displacement,hfix e.1 h.1,hfix e.2 h.2.1,dot]
  have hp : ∀ e ∈ E, parallel (e.1-e.2) (displacement v e) := by
    intro e h
    apply parallel_of_det (v:=v)
    exact congrFun (congrArg Prod.fst hw) ⟨e,h⟩
  have hsl : Slides P X v := by
    apply slides_of_tracks hf
    intro x h
    have hl := congrFun (congrArg Prod.snd hw) ⟨x,h⟩
    exact ⟨congrArg Prod.fst hl,congrArg Prod.snd hl⟩
  have hz := extreme_rigid ex hs.conn hs.best hp (hfix 0 ex.origin) ht hsl hd
  have hu := hs.pin ex.hx P v hz hp
  funext z
  have he : z.val ∈ P ∪ X ∪ vertices E := by
    rw [union_assoc]
    exact mem_union_right _ (mem_sdiff.mp z.property).1
  have h := hu _ he
  change readAt (free P X E) z.val w = 0 at h
  rw [read_subtype] at h
  exact h

/-- The two-line count alone would only show zero excess. Use one
scalar direction constraint per open mark, whose carrier endpoints
are both fixed, instead of the two redundant constraints. -/
def slimL (P X : Finset ℂ) (E : Finset Edge) (f : ℂ → Edge) :
    (↥(free P X E) → ℂ) →ₗ[ℝ] (↥E → ℝ) × (↥(X \ P) → ℝ) :=
  let U := free P X E
  (LinearMap.pi (fun e : ↥E => brace U e.val.1 e.val.2)).prod <|
    LinearMap.pi (fun x : ↥(X \ P) => brace U (f x).1 x)

theorem det_other {p q x : ℂ} {v : ℂ → ℂ} (hi : Interior p q x)
    (hp : v p = 0) (hq : v q = 0) (hd : detL (p-x) (v p-v x)=0) :
    detL (q-x) (v q-v x)=0 := by
  obtain ⟨r,hr,_,he⟩ := hi
  rw [hp] at hd
  rw [hq]
  have hh : r * detL (q-x) (0-v x) = (r-1) * detL (p-x) (0-v x) := by
    rw [he]
    simp only [detL,LinearMap.coe_mk,AddHom.coe_mk,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hd,mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hr.ne'

theorem one_open (ex : Extreme γ ε P X) (hs : Reduced X E) (he : Enough P X E) :
    (X \ P).card ≤ 1 := by
  obtain ⟨f,hf⟩ := ex.hm.tracks
  have hj : Function.Injective (slimL P X E f) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    apply frozen_injective ex hs hf
    rw [map_zero]
    apply Prod.ext
    · have h := congrArg Prod.fst hw
      exact h
    funext x
    apply Prod.ext
    · exact congrFun (congrArg Prod.snd hw) x
    let v := fun z => readAt (free P X E) z w
    have hfix : ∀ z ∈ P, v z = 0 := by
      intro z hz
      have hnu : z ∉ free P X E := fun h => (mem_sdiff.mp h).2 hz
      simp [v,readAt,hnu]
    obtain ⟨ha,hi⟩ := hf _ x.property
    have hd := congrFun (congrArg Prod.snd hw) x
    have hq := det_other (v := v) hi (hfix _ ha.1) (hfix _ ha.2.1) hd
    exact hq
  have h := LinearMap.finrank_le_finrank_of_injective hj
  simp only [finrank_prod,finrank_pi_fintype,Complex.finrank_real_complex,
    finrank_self,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,count_free] at h
  unfold Enough at he
  omega

end GP.Motion
end

/- GP.Cuts -/

/-! Splitting at an old mark or at a new point of the carrier graph. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

variable {P X Y Z : Finset ℂ} {γ ε : ℝ}

theorem Minimal.split_small (h : Minimal P X)
    (hy : Marked P Y) (hz : Marked P Z) (hi : (Y ∩ Z).Nonempty)
    (hs : X ⊆ Y ∪ Z) (ny : Y.card < X.card) (nz : Z.card < X.card)
    (hl : steinerLength Y + steinerLength Z ≤ steinerLength X) : False := by
  have hG := (G_mono h.ne (hy.union hz) hs).trans (G_union hy hz hi)
  have h₁ := h.smaller (hi.mono inter_subset_left) hy ny
  have h₂ := h.smaller (hi.mono inter_subset_right) hz nz
  linarith only [h.lt,h₁,h₂,hl,mul_le_mul_of_nonneg_left hG sigma_pos.le]

theorem Minimal.split_forbidden (h : Minimal P X) (ex : Extreme γ ε P X)
    (hy : Marked P Y) (hz : Marked P Z) (hi : (Y ∩ Z).Nonempty)
    (hs : X ⊆ Y ∪ Z) (ny : Y.card < X.card) (nz : Z.card ≤ X.card)
    (hp : 0 < steinerLength Y)
    (hl : steinerLength Y + steinerLength Z ≤ steinerLength X) : False := by
  rcases nz.eq_or_lt with he|hn
  · have hG := (G_mono h.ne (hy.union hz) hs).trans (G_union hy hz hi)
    have h₁ := h.smaller (hi.mono inter_subset_left) hy ny
    have h₂ := ex.best _ _ rfl he ex.origin hz
    have h₃ : G P Y < γ * steinerLength Y := by
      apply lt_of_mul_lt_mul_left _ sigma_pos.le
      linarith only [h₁,mul_lt_mul_of_pos_right ex.γσ hp]
    linarith only [hG,h₂,h₃,ex.center,mul_le_mul_of_nonneg_left hl ex.γpos.le]
  exact h.split_small hy hz hi hs ny hn hl

theorem Marked.add_point {z : ℂ} (hm : Marked P X) (hz : Marked P {z})
    (hs : Y ⊆ X) : Marked P (insert z Y) := by
  intro y hy
  rcases mem_insert.mp hy with rfl|h
  · exact hz _ (mem_singleton_self _)
  exact hm _ (hs h)

theorem Minimal.split_at (h : Minimal P X) (ex : Extreme γ ε P X)
    {z : ℂ} (hz : Marked P {z}) (hm : z ∈ X ∨ 3 ≤ X.card)
    (hy : ∃ x ∈ Y, x ≠ z) (hw : ∃ x ∈ Z, x ≠ z)
    (hu : Y ∪ Z = X) (hd : Disjoint Y Z)
    (hl : steinerLength (insert z Y) + steinerLength (insert z Z) ≤ steinerLength X) :
    False := by
  have hY : Y ⊆ X := hu ▸ subset_union_left
  have hZ : Z ⊆ X := hu ▸ subset_union_right
  have my := h.mark.add_point hz hY
  have mz := h.mark.add_point hz hZ
  have hi : (insert z Y ∩ insert z Z).Nonempty :=
    ⟨z,mem_inter.mpr ⟨mem_insert_self _ _,mem_insert_self _ _⟩⟩
  have hs : X ⊆ insert z Y ∪ insert z Z := by
    rw [← hu]
    exact union_subset_union (subset_insert _ _) (subset_insert _ _)
  obtain ⟨y,hy,dy⟩ := hy
  obtain ⟨w,hw,dw⟩ := hw
  rcases hm with hx|hn
  · apply h.split_small my mz hi hs _ _ hl
    · apply card_lt_card
      refine ⟨insert_subset hx hY,fun he => ?_⟩
      exact (mem_insert.mp (he (hZ hw))).elim dw (fun h' => disjoint_left.mp hd h' hw)
    apply card_lt_card
    refine ⟨insert_subset hx hZ,fun he => ?_⟩
    exact (mem_insert.mp (he (hY hy))).elim dy (disjoint_left.mp hd hy)
  have hc : X.card = Y.card + Z.card := by rw [← hu,card_union_of_disjoint hd]
  have h₁ := card_pos.mpr (show Y.Nonempty from ⟨_,hy⟩)
  have h₂ := card_pos.mpr (show Z.Nonempty from ⟨_,hw⟩)
  have n₁ := card_insert_le z Y
  have n₂ := card_insert_le z Z
  by_cases hny : (insert z Y).card < X.card
  · exact h.split_forbidden ex my mz hi hs hny (by omega)
      ((norm_sub_pos_iff.mpr dy).trans_le (dist_le_steiner (mem_insert_self _ _)
        (mem_insert_of_mem hy))) hl
  rw [inter_comm] at hi
  rw [union_comm] at hs
  rw [add_comm] at hl
  exact h.split_forbidden ex mz my hi hs (by omega) (by omega)
    ((norm_sub_pos_iff.mpr dw).trans_le (dist_le_steiner (mem_insert_self _ _)
      (mem_insert_of_mem hw))) hl

end GP
end

/- GP.Core -/

/-! Finite reduction at a prescribed cost, prior to attainment. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

structure Core (X : Finset ℂ) (E : Finset Edge) : Prop where
  conn : Connects E X
  few : ∀ F : Finset Edge, Connects F X → segLength F ≤ segLength E → E.card ≤ F.card

variable {P X : Finset ℂ} {E F : Finset Edge} {e : Edge} {x y : ℂ}

theorem Reduced.core (h : Reduced X E) : Core X E := ⟨h.conn,h.few⟩

theorem reduce_cost (h : Connects E X) : ∃ F, Core X F ∧ segLength F ≤ segLength E := by
  have ha : ∃ n : ℕ, ∃ F, Connects F X ∧ segLength F ≤ segLength E ∧ F.card = n :=
    ⟨_,E,h,le_rfl,rfl⟩
  obtain ⟨F,hf,hl,hn⟩ := Nat.find_spec ha
  exact ⟨F,⟨hf,fun A hc h' => hn.le.trans (Nat.find_min' ha ⟨A,hc,h'.trans hl,rfl⟩)⟩,hl⟩

theorem seg_sub (h : F ⊆ E) : segLength F ≤ segLength E :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => norm_nonneg _)

theorem Core.essential (h : Core X E) (he : e ∈ E) : ¬Connects (E.erase e) X :=
  fun hc => (not_le.mpr (card_erase_lt_of_mem he)) (h.few _ hc (seg_sub (erase_subset _ _)))

theorem Core.no_cycle (h : Core X E) (he : e ∈ E) : ¬J id (E.erase e) e.1 e.2 := by
  intro hj
  apply h.essential he
  rw [← pair_spans]
  intro a ha b hb
  apply (pair_spans.mpr h.conn a ha b hb).replace
  intro i hi
  by_cases hi' : i=e
  · subst i; exact hj
  exact direct (mem_erase.mpr ⟨hi',hi⟩)

theorem Core.distinct (h : Core X E) (he : e ∈ E) : e.1 ≠ e.2 := by
  intro hh
  exact h.no_cycle he (by rw [hh])

theorem vert_left (he : e ∈ E) : e.1 ∈ vertices E :=
  mem_union_left _ (mem_image_of_mem Prod.fst he)
theorem vert_right (he : e ∈ E) : e.2 ∈ vertices E :=
  mem_union_right _ (mem_image_of_mem Prod.snd he)

theorem Core.attached (h : Core X E) (hx : x ∈ X) (he : e ∈ E) :
    J id E x e.1 ∧ J id E x e.2 := by
  suffices hh : J id E x e.1 from ⟨hh,hh.trans (direct he)⟩
  by_contra hn
  apply h.essential he
  rw [← pair_spans]
  have hr : ∀ a ∈ X, J id (E.erase e) x a := by
    intro a ha
    apply (pair_spans.mpr h.conn _ hx _ ha (fun z => J id (E.erase e) x z) _).mp (J.refl _ _ _)
    intro i hi
    by_cases hc : i=e
    · subst i
      exact ⟨fun j => (hn (j.mono (erase_subset _ _))).elim,
        fun j => (hn ((j.mono (erase_subset _ _)).trans (direct (f:=id) he).symm)).elim⟩
    have hj := direct (f:=id) (mem_erase.mpr ⟨hc,hi⟩)
    exact ⟨fun j => j.trans hj,fun j => j.trans hj.symm⟩
  exact fun _ ha _ hb => (hr _ ha).symm.trans (hr _ hb)

theorem Core.spans (h : Core X E) (hx : X.Nonempty) : Spans id (X ∪ vertices E) E := by
  obtain ⟨x,hx⟩ := hx
  have hr : ∀ a ∈ X ∪ vertices E, J id E x a := by
    intro a ha
    rcases mem_union.mp ha with h'|h'
    · exact pair_spans.mpr h.conn x hx a h'
    rcases mem_union.mp h' with h'|h'
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
      exact (h.attached hx hi).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact (h.attached hx hi).2
  exact fun _ ha _ hb => (hr _ ha).symm.trans (hr _ hb)

theorem Core.card (h : Core X E) (hx : X.Nonempty) :
    E.card+1 = X.card + (vertices E \ X).card := by
  have hi : Inside id (X ∪ vertices E) E :=
    fun _ he => ⟨mem_union_right _ (vert_left he),mem_union_right _ (vert_right he)⟩
  obtain ⟨A,ha⟩ := greedy_for len hi
  have hc := ha.card (h.spans hx) (hx.mono subset_union_left)
  have hs : Connects A X := pair_spans.mp fun _ h₁ _ h₂ =>
    ha.spans (h.spans hx) _ (mem_union_left _ h₁) _ (mem_union_left _ h₂)
  have he := le_antisymm (h.few _ hs (seg_sub ha.1)) (card_le_card ha.1)
  have huv : X ∪ vertices E = X ∪ (vertices E \ X) := by ext a; simp
  rw [huv,card_union_of_disjoint (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)] at hc
  exact (congrArg (·+1) he).trans hc

def starAt (E : Finset Edge) (z : ℂ) := E.filter fun i => i.1=z ∨ i.2=z

theorem mem_star {z : ℂ} : e ∈ starAt E z ↔ e ∈ E ∧ (e.1=z ∨ e.2=z) := mem_filter

theorem star_nonempty (hy : y ∈ vertices E) : (starAt E y).Nonempty := by
  rcases mem_union.mp hy with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨_,mem_star.mpr ⟨hi,.inl rfl⟩⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨_,mem_star.mpr ⟨hi,.inr rfl⟩⟩

theorem star_sum (h : Core X E) :
    (∑ z ∈ X, (starAt E z).card) + (∑ z ∈ vertices E \ X, (starAt E z).card) = 2 * E.card := by
  let V := X ∪ (vertices E \ X)
  have hv : vertices E ⊆ V := by
    intro z hz
    by_cases ha : z ∈ X
    · exact mem_union_left _ ha
    exact mem_union_right _ (mem_sdiff.mpr ⟨hz,ha⟩)
  rw [← sum_union (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)]
  change ∑ z ∈ V, (E.filter fun i => i.1=z ∨ i.2=z).card = _
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ E, (2:ℕ) := by
      refine sum_congr rfl fun e he => ?_
      rw [← card_filter]
      have ht : V.filter (fun z => e.1=z ∨ e.2=z) = {e.1,e.2} := by
        ext z
        simp only [mem_filter,mem_insert,mem_singleton]
        exact ⟨fun h' => h'.2.imp Eq.symm Eq.symm,fun h' => ⟨h'.elim
          (fun eq => eq.symm ▸ hv (vert_left he)) (fun eq => eq.symm ▸ hv (vert_right he)),
          h'.imp Eq.symm Eq.symm⟩⟩
      rw [ht,card_pair (h.distinct he)]
    _ = _ := by simp [mul_comm]
end GP
end

/- GP.Prune -/

/-! Suppression of unmarked leaves and two-valent unmarked vertices. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion
variable {P X : Finset ℂ} {E A F : Finset Edge} {e i : Edge} {x z : ℂ}

def tip (z : ℂ) (e : Edge) := if e.1=z then e.2 else e.1

theorem star_cases (h : e ∈ starAt E z) :
    (e.1=z ∧ e.2=tip z e) ∨ (e.2=z ∧ e.1=tip z e) := by
  by_cases he : e.1=z
  · exact Or.inl ⟨he,by simp [tip,he]⟩
  exact Or.inr ⟨(mem_star.mp h).2.resolve_left he,by simp [tip,he]⟩

theorem star_len (h : e ∈ starAt E z) : len e = ‖tip z e-z‖ := by
  unfold len
  rcases star_cases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂,norm_sub_rev]
  rw [h₁,h₂]

theorem Core.tip_ne (h : Core X E) (he : e ∈ starAt E z) : tip z e ≠ z := by
  intro heq
  apply h.distinct (mem_star.mp he).1
  rcases star_cases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂,heq]

theorem cost_remove (ha : A ⊆ E) : segLength (E \ A) + segLength A = segLength E :=
  sum_sdiff ha

theorem cost_pair (hne : e ≠ i) : segLength {e,i} = len e + len i := by
  simp [segLength,len,hne]

theorem Core.rewire (h : Core X E) (hz : z ∉ X) (a : ℂ)
    (hj : ∀ i ∈ starAt E z, J id F a (tip z i))
    (hl : segLength F ≤ segLength (starAt E z)) :
    (starAt E z).card ≤ F.card := by
  let A := starAt E z
  let B := E \ A
  let u := fun y : ℂ => if y=z then a else y
  have fix : ∀ y ∈ X, u y=y := fun y hy => ite_eq_right (fun (eq : y=z) => hz (eq ▸ hy))
  have hc : Connects (B ∪ F) X := by
    rw [← pair_spans]
    intro x hx y hy
    rw [← fix _ hx,← fix _ hy]
    apply (pair_spans.mpr h.conn x hx y hy).lift u
    intro i hi
    change J id (B ∪ F) (u i.1) (u i.2)
    by_cases ha : i ∈ starAt E z
    · have j := (hj i ha).mono (show F ⊆ B ∪ F from subset_union_right)
      have hn := h.tip_ne ha
      rcases star_cases ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · simpa only [h₁,h₂,u,ite_eq_left rfl,ite_eq_right hn] using j
      simpa only [h₁,h₂,u,ite_eq_left rfl,ite_eq_right hn] using j.symm
    have h₁ : i.1 ≠ z := fun h' => ha (mem_star.mpr ⟨hi,.inl h'⟩)
    have h₂ : i.2 ≠ z := fun h' => ha (mem_star.mpr ⟨hi,.inr h'⟩)
    rw [show u i.1=i.1 from ite_eq_right h₁,show u i.2=i.2 from ite_eq_right h₂]
    exact direct (f:=id) (mem_union_left F (mem_sdiff.mpr ⟨hi,ha⟩))
  have hs : A ⊆ E := filter_subset _ _
  have hc' : segLength (B ∪ F) ≤ segLength E :=
    (union_cost B F).trans ((add_le_add le_rfl hl).trans (cost_remove hs).le)
  have hh := (h.few _ hc hc').trans (card_union_le B F)
  have hk : B.card + A.card = E.card := card_sdiff_add_card_eq_card hs
  change A.card ≤ _
  omega

theorem Core.three (h : Core X E) (hz : z ∈ vertices E \ X) : 3 ≤ (starAt E z).card := by
  obtain ⟨hv,hx⟩ := mem_sdiff.mp hz
  have hp := card_pos.mpr (star_nonempty hv)
  by_contra! hn
  have nh : (starAt E z).card=1 ∨ (starAt E z).card=2 := by omega
  rcases nh with nh|nh
  · obtain ⟨e,he⟩ := card_eq_one.mp nh
    have hl := h.rewire (F:=∅) hx (tip z e) (by
      intro i hi
      rw [he,mem_singleton] at hi
      rw [hi]) (by simpa [segLength] using seg_nonneg (starAt E z))
    simp [nh] at hl
  obtain ⟨e,i,hne,he⟩ := card_eq_two.mp nh
  have h₁ : e ∈ starAt E z := by simp [he]
  have h₂ : i ∈ starAt E z := by simp [he]
  have hl := h.rewire (F:={(tip z e,tip z i)}) hx (tip z e) (by
    intro j hj
    rw [he,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact J.refl _ _ _
    exact direct (f:=id) (mem_singleton_self _)) (by
      rw [he,cost_pair hne,star_len h₁,star_len h₂]
      simp only [segLength,sum_singleton]
      rw [norm_sub_rev (tip z i) z]
      simpa only [dist_eq_norm] using dist_triangle (tip z e) z (tip z i))
  simp [nh] at hl

theorem Core.size (h : Core X E) (hx : X.Nonempty) :
    (X ∪ vertices E).card ≤ 3*X.card := by
  have hc := h.card hx
  have ht := star_sum h
  have h₁ : ∑ _ ∈ vertices E \ X, (3:ℕ) ≤ ∑ z ∈ vertices E \ X, (starAt E z).card :=
    sum_le_sum fun _ hz => h.three hz
  simp only [sum_const,smul_eq_mul] at h₁
  have huv : X ∪ vertices E = X ∪ (vertices E \ X) := by ext a; simp
  rw [huv,card_union_of_disjoint (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)]
  omega

end GP
end

/- GP.Attain -/

/-! Attainment by compactness of bounded lists of vertices. Minimizing
the MST of the list avoids a separate enumeration of Steiner topologies. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP
open K Motion

namespace Net
variable {V X : Finset ℂ} {E : Finset Edge} {k : ℕ} {x : ℂ}

theorem pad (hx : x ∈ V) (hn : V.card ≤ k) :
    ∃ u : Fin k → ℂ, points u = V := by
  obtain ⟨w,hw⟩ := Config.represent (P:=V) rfl
  let u := fun i : Fin k => if h : i.val < V.card then w ⟨i.val,h⟩ else x
  refine ⟨u,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    unfold u
    split
    · apply (show points w ⊆ V by rw [hw])
      exact mem_image_of_mem _ (mem_univ _)
    exact hx
  intro hz
  rw [← hw] at hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨⟨i.val,i.isLt.trans_le hn⟩,mem_univ _,dite_eq_left i.isLt⟩

theorem push_mst {d : ℝ} (hd : 0 ≤ d) {u : ℂ → ℂ} (hf : Fold V u d)
    (hv : V.Nonempty) (hn : V.card ≤ k) :
    mstLength (V.image u) ≤ mstLength V + k*d := by
  obtain ⟨E,hi,hc,he,hm⟩ := mst_attained hv
  have hh := charge_extra E (distCost u) len d
    (fun e h => hf.high _ (hi _ h).1 _ (hi _ h).2)
  apply (mst_le (internal_image u hi) (connects_image u hc)).trans
  apply (seg_image_le u E).trans
  apply hh.trans
  rw [← hm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show E.card ≤ k by omega)) hd)

abbrev State (X : Finset ℂ) := (Fin (3*X.card) → ℂ) × ℝ
def domain (X : Finset ℂ) : Set (State X) :=
  {s | X ⊆ points s.1 ∧ mstLength (points s.1) = s.2 ∧ s.2 ≤ mstLength X}

theorem lift (hx : X.Nonempty) (hc : Connects E X) (hl : segLength E ≤ mstLength X) :
    ∃ s ∈ domain X, s.2 ≤ segLength E := by
  obtain ⟨F,hf,hℓ⟩ := reduce_cost hc
  let V := X ∪ vertices F
  have hi : Internal V F := fun _ he =>
    ⟨mem_union_right _ (vert_left he),mem_union_right _ (vert_right he)⟩
  have hm := mst_le hi (pair_spans.mp (hf.spans hx))
  obtain ⟨x,ha⟩ := hx
  obtain ⟨w,hw⟩ := pad (mem_union_left (vertices F) ha) (hf.size ⟨x,ha⟩)
  refine ⟨(w,mstLength V),⟨?_,?_,hm.trans (hℓ.trans hl)⟩,hm.trans hℓ⟩
  · change X ⊆ points w
    rw [hw]
    exact subset_union_left
  exact congrArg mstLength hw

theorem compact (ha : x ∈ X) : IsCompact (closure (domain X)) := by
  let B : Fin (3*X.card) → Set ℂ := fun _ => Metric.closedBall x (mstLength X)
  have hb : IsCompact (Set.univ.pi B) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply (hb.prod (isCompact_Icc (a:=(0:ℝ)) (b:=mstLength X))).closure_of_subset
  rintro s ⟨hs,he,hl⟩
  refine ⟨?_,(mst_nonneg _).trans he.le,hl⟩
  intro i _
  have hh : s.1 i ∈ points s.1 := mem_image_of_mem _ (mem_univ _)
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (dist_le_steiner (hs ha) hh).trans ((steiner_le_mst _).trans (he.le.trans hl))

theorem limit_estimate (hx : X.Nonempty) {s : State X} (hs : s ∈ closure (domain X))
    {d : ℝ} (hd : 0 < d) :
    X ⊆ points s.1 ∧ mstLength (points s.1) ≤ s.2 + (3*X.card+1)*d := by
  have hfold := (continuous_fst.tendsto s).eventually (fold_near s.1 hd)
  have hnum := (continuous_snd.tendsto s).eventually
    (eventually_le_nhds (show s.2 < s.2+d from lt_add_of_pos_right _ hd))
  have hfix : ∀ᶠ w in 𝓝 s.1, ∀ x : X, ∀ i, w i = (x:ℂ) → s.1 i = x :=
    eventually_all.mpr fun _ => eventually_all.mpr fun i =>
      near_eq (continuous_apply i) continuous_const s.1
  obtain ⟨a,⟨ha,he,_⟩,⟨u,hu,hf⟩,hh,hx'⟩ := ((mem_closure_iff_frequently.mp hs).and_eventually
    (hfold.and (hnum.and ((continuous_fst.tendsto s).eventually hfix)))).exists
  constructor
  · intro x hx₀
    obtain ⟨i,hi,hi'⟩ := mem_image.mp (ha hx₀)
    exact mem_image.mpr ⟨i,hi,hx' ⟨x,hx₀⟩ i hi'⟩
  have hp : (points a.1).image u = points s.1 := by
    unfold points
    rw [image_image]
    exact image_congr fun i _ => hu i
  have h := push_mst hd.le hf (hx.mono ha) (Config.points_small _)
  rw [hp,he] at h
  push_cast at h
  change a.2 ≤ s.2+d at hh
  linarith only [hh,h]

theorem limit_mst (hx : X.Nonempty) {s : State X} (hs : s ∈ closure (domain X)) :
    X ⊆ points s.1 ∧ mstLength (points s.1) ≤ s.2 := by
  refine ⟨(limit_estimate hx hs zero_lt_one).1,?_⟩
  by_contra! h
  let C : ℝ := 3*X.card+1
  have hp : 0 < C := by unfold C; positivity
  let d := (mstLength (points s.1)-s.2)/(2*C)
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
  have hl : mstLength (points s.1) ≤ s.2 + C*d := (limit_estimate hx hs hd).2
  have he : d*(2*C)=mstLength (points s.1)-s.2 := div_mul_cancel₀ _ (by positivity)
  linarith only [he,h,hl]

end Net

theorem reduced_exists {X : Finset ℂ} (hx : X.Nonempty) : ∃ E, Reduced X E := by
  obtain ⟨x,ha⟩ := hx
  obtain ⟨T,_,hc,_,ht⟩ := mst_attained (show X.Nonempty from ⟨x,ha⟩)
  have hx' : X.Nonempty := ⟨x,ha⟩
  obtain ⟨s,hs,hs'⟩ := Net.lift hx' hc ht.le
  have hcl := subset_closure hs
  obtain ⟨w,hw,hmin⟩ := (Net.compact ha).exists_isMinOn ⟨s,hcl⟩ continuous_snd.continuousOn
  have hl : w.2 ≤ steinerLength X := by
    apply le_steiner
    intro F hf
    by_cases hh : segLength F ≤ mstLength X
    · obtain ⟨a,ha',hh'⟩ := Net.lift hx' hf hh
      exact (hmin (subset_closure ha')).trans hh'
    exact (hmin hcl).trans (hs'.trans (ht.le.trans (le_of_not_ge hh)))
  obtain ⟨hv,hm⟩ := Net.limit_mst hx' hw
  obtain ⟨E,_,hc',_,he⟩ := mst_attained (hx'.mono hv)
  obtain ⟨F,hf,hf'⟩ := reduce_cost (E:=E) (X:=X) (fun _ h₁ _ h₂ => hc' _ (hv h₁) _ (hv h₂))
  exact ⟨F,hf.conn,le_antisymm (hf'.trans (he.le.trans (hm.trans hl))) (steiner_le hf.conn),hf.few⟩

end GP
end

/- GP.Branch -/

/-! An edge cut, with the two pieces of the network kept explicitly. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion
variable {P X : Finset ℂ} {E A : Finset Edge} {e i : Edge} {a b x z : ℂ}

def Side (X : Finset ℂ) (A : Finset Edge) (a : ℂ) := X.filter (J id A a)
def Wing (A : Finset Edge) (a : ℂ) := A.filter fun i => J id A a i.1

theorem on_wing (h : J id A a x) : J id (Wing A a) a x := by
  intro p hp
  have hj := h (fun y => J id A a y ∧ p y) (by
    intro i hi
    have hd := direct (f:=id) hi
    constructor
    · rintro ⟨hj',hh⟩
      exact ⟨hj'.trans hd,(hp i (mem_filter.mpr ⟨hi,hj'⟩)).mp hh⟩
    rintro ⟨hj',hh⟩
    exact ⟨hj'.trans hd.symm,(hp i (mem_filter.mpr ⟨hi,hj'.trans hd.symm⟩)).mpr hh⟩)
  exact ⟨fun ha => (hj.mp ⟨J.refl _ _ _,ha⟩).2,fun hx => (hj.mpr ⟨h,hx⟩).2⟩

theorem side_spans (X : Finset ℂ) (A : Finset Edge) (a : ℂ) :
    Connects (Wing A a) (insert a (Side X A a)) := by
  have hh : ∀ x ∈ insert a (Side X A a), J id (Wing A a) a x := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact J.refl _ _ _
    exact on_wing (mem_filter.mp h).2
  exact pair_spans.mp fun _ hx _ hy => (hh _ hx).symm.trans (hh _ hy)

theorem side_disjoint (hj : ¬J id A a b) : Disjoint (Side X A a) (Side X A b) :=
  disjoint_left.mpr fun _ ha hb =>
    hj (((mem_filter.mp ha).2 : J id A a _).trans ((mem_filter.mp hb).2 : J id A b _).symm)

theorem wing_disjoint (hj : ¬J id A a b) : Disjoint (Wing A a) (Wing A b) :=
  disjoint_left.mpr fun _ ha hb =>
    hj (((mem_filter.mp ha).2 : J id A a _).trans ((mem_filter.mp hb).2 : J id A b _).symm)

def Ends (e : Edge) (a b : ℂ) := (e.1=a ∧ e.2=b) ∨ (e.1=b ∧ e.2=a)

theorem Ends.swap (h : Ends e a b) : Ends e b a := Or.symm h

theorem Ends.dist (h : Ends e a b) : len e = ‖a-b‖ := by
  unfold len
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  rw [h₁,h₂,norm_sub_rev]

theorem Ends.directed (h : Ends e a b) (he : e ∈ E) : J id E a b := by
  have j : J id E e.1 e.2 := direct he
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact j
  exact j.symm

theorem Core.separate (h : Core X E) (he : e ∈ E) (hab : Ends e a b) :
    ¬J id (E.erase e) a b := by
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.no_cycle he
  exact fun j => h.no_cycle he j.symm

theorem Core.split (h : Core X E) (he : e ∈ E) (hab : Ends e a b) (hx : x ∈ X) :
    J id (E.erase e) a x ∨ J id (E.erase e) b x := by
  let f := fun z => J id (E.erase e) a z ∨ J id (E.erase e) b z
  have ha : f a := Or.inl (J.refl _ _ _)
  have hb : f b := Or.inr (J.refl _ _ _)
  have hh := h.attached hx he
  apply (hh.1 f _).mpr
  · rcases hab with ⟨h',_⟩|⟨h',_⟩ <;> rw [h'] <;> assumption
  intro i hi
  change f i.1 ↔ f i.2
  by_cases hn : i=e
  · subst i
    rcases hab with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> simp [ha,hb]
  have j : J id (E.erase e) i.1 i.2 := direct (f:=id) (mem_erase.mpr ⟨hn,hi⟩)
  exact ⟨fun t => t.imp (·.trans j) (·.trans j),fun t => t.imp (·.trans j.symm) (·.trans j.symm)⟩

theorem Core.sides (h : Core X E) (he : e ∈ E) (hab : Ends e a b) :
    Side X (E.erase e) a ∪ Side X (E.erase e) b = X := by
  ext x
  simp only [Side,mem_union,mem_filter]
  exact ⟨fun hh => hh.elim And.left And.left,fun hx => (h.split he hab hx).imp
    (fun j => ⟨hx,j⟩) (fun j => ⟨hx,j⟩)⟩

theorem Core.both (h : Core X E) (he : e ∈ E) (hab : Ends e a b) :
    (Side X (E.erase e) a).Nonempty := by
  by_contra hn
  have hj : ∀ x ∈ X, J id (E.erase e) b x := fun x hx =>
    (h.split he hab hx).resolve_left fun ha => hn ⟨x,mem_filter.mpr ⟨hx,ha⟩⟩
  exact h.essential he (pair_spans.mp fun _ hx _ hy => (hj _ hx).symm.trans (hj _ hy))

theorem Core.beyond (h : Core X E) (he : e ∈ E) (hab : Ends e a b)
    (hi : i ∈ starAt E a) (hne : i ≠ e) : ∃ x ∈ Side X (E.erase e) a, x ≠ a := by
  by_contra! hn
  apply h.essential (mem_star.mp hi).1
  let A := E.erase e
  have ha : ¬J id A a b := h.separate he hab
  have hw : i ∈ Wing A a := by
    have hm : i ∈ A := mem_erase.mpr ⟨hne,(mem_star.mp hi).1⟩
    refine mem_filter.mpr ⟨hm,?_⟩
    rcases (mem_star.mp hi).2 with hh|hh
    · rw [hh]
    rw [← hh]
    exact (direct (f:=id) hm).symm
  have hs : Wing A b ⊆ E.erase i := by
    intro k hk
    refine mem_erase.mpr ⟨?_,mem_of_mem_erase (mem_filter.mp hk).1⟩
    rintro rfl
    exact disjoint_left.mp (wing_disjoint ha) hw hk
  have hj : ∀ x ∈ X, J id (E.erase i) a x := by
    intro x hx
    rcases h.split he hab hx with j|j
    · rw [hn _ (mem_filter.mpr ⟨hx,j⟩)]
    exact (hab.directed (mem_erase.mpr ⟨hne.symm,he⟩)).trans ((on_wing j).mono hs)
  exact pair_spans.mp fun _ hx _ hy => (hj _ hx).symm.trans (hj _ hy)

theorem add_edge_cost (A : Finset Edge) (a z : ℂ) :
    segLength (insert (a,z) A) ≤ segLength A + ‖a-z‖ := by
  have hu : A ∪ {(a,z)} = insert (a,z) A := by ext; simp [or_comm]
  simpa [segLength,hu] using union_cost A {(a,z)}

theorem side_cost (A : Finset Edge) (X : Finset ℂ) (a z : ℂ) :
    steinerLength (insert z (Side X A a)) ≤ segLength (Wing A a) + ‖a-z‖ := by
  have hc := connects_extend (side_spans X A a) (mem_insert_self _ _) z
  have hi : insert z (Side X A a) ⊆ insert z (insert a (Side X A a)) :=
    insert_subset_insert z (subset_insert _ _)
  exact (steiner_mono hi).trans ((steiner_le hc).trans (add_edge_cost _ _ _))

theorem Reduced.split_cost (h : Reduced X E) (he : e ∈ E) (hab : Ends e a b)
    (hl : ‖a-z‖ + ‖b-z‖ = ‖a-b‖) :
    steinerLength (insert z (Side X (E.erase e) a)) +
    steinerLength (insert z (Side X (E.erase e) b)) ≤ steinerLength X := by
  let A := E.erase e
  have hd := wing_disjoint (h.core.separate he hab)
  have hs : Wing A a ∪ Wing A b ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have hh := seg_sub hs
  unfold segLength at hh
  rw [sum_union hd] at hh
  change segLength (Wing A a) + segLength (Wing A b) ≤ segLength A at hh
  have hk : segLength A + len e = steinerLength X := by
    rw [← h.best]
    exact sum_erase_add E len he
  linarith only [hh,hl,hk,hab.dist,side_cost A X a z,side_cost A X b z]

end GP
end

/- GP.Clear -/

/-! Marks are leaves and, from three marks on, the complement of
the leaves in the minimizing tree misses the entire carrier graph. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion
variable {P X : Finset ℂ} {E : Finset Edge} {e i : Edge} {a b x z : ℂ} {γ ε : ℝ}

theorem Reduced.exchange (hs : Reduced X E) (he : e ∈ E) (hab : Ends e a b)
    (hj : J id (E.erase e) a z) : ‖a-b‖ ≤ ‖b-z‖ := by
  let F := insert (b,z) (E.erase e)
  have hj' : J id F a b :=
    (hj.mono (subset_insert _ _)).trans (direct (f:=id) (mem_insert_self (b,z) _)).symm
  have hc : Connects F X := by
    rw [← pair_spans]
    intro x hx y hy
    apply (pair_spans.mpr hs.conn _ hx _ hy).replace
    intro k hk
    by_cases h : k=e
    · subst k
      rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hj'
      exact hj'.symm
    exact direct (mem_insert_of_mem (mem_erase.mpr ⟨h,hk⟩))
  have hl := (steiner_le hc).trans (add_edge_cost _ _ _)
  have hh : segLength (E.erase e) + len e = segLength E := sum_erase_add E len he
  linarith only [hl,hh,hs.best,hab.dist]

theorem Reduced.open_unmarked (hs : Reduced X E) (he : e ∈ E)
    (hi : Interior e.1 e.2 z) : z ∉ X := by
  intro hz
  obtain ⟨hl,ha,hb⟩ := hi.distances (hs.distinct he)
  have hab : Ends e e.1 e.2 := Or.inl ⟨rfl,rfl⟩
  rcases hs.core.split he hab hz with hj|hj
  · linarith only [hl,ha,hs.exchange he hab hj]
  linarith only [hl,hb,hs.exchange he hab.swap hj,norm_sub_rev e.1 e.2]

theorem Minimal.leaf (h : Minimal P X) (ex : Extreme γ ε P X) (hs : Reduced X E)
    (hz : z ∈ X) : (starAt E z).card ≤ 1 := by
  by_contra! hh
  obtain ⟨e,he,i,hi,hne⟩ := one_lt_card.mp hh
  have hab : Ends e z (tip z e) := (star_cases he).imp id And.symm
  have he' := (mem_star.mp he).1
  have hd := hs.core.separate he' hab
  obtain ⟨x,hx⟩ := hs.core.both he' hab.swap
  have hx' : x ≠ z := by
    rintro rfl
    exact hd ((mem_filter.mp hx).2 : J id (E.erase e) _ _).symm
  exact h.split_at ex (h.mark.single hz) (.inl hz) (hs.core.beyond he' hab hi hne.symm)
    ⟨x,hx,hx'⟩ (hs.core.sides he' hab) (side_disjoint hd)
    (hs.split_cost he' hab (by rw [sub_self,norm_zero,zero_add,norm_sub_rev]))

theorem Minimal.miss (h : Minimal P X) (ex : Extreme γ ε P X) (hs : Reduced X E)
    (hm : 3 ≤ X.card) (hz : z ∉ X) (he : e ∈ E)
    (hl : ‖e.1-z‖ + ‖e.2-z‖ = len e) : ¬Marked P {z} := by
  intro hz'
  have hab : Ends e e.1 e.2 := .inl ⟨rfl,rfl⟩
  obtain ⟨x,hx⟩ := hs.core.both he hab
  obtain ⟨y,hy⟩ := hs.core.both he hab.swap
  have hn : ∀ w ∈ X, w ≠ z := fun w hw (e : w=z) => hz (e ▸ hw)
  exact h.split_at ex hz' (.inr hm)
    ⟨x,hx,hn x (mem_filter.mp hx).1⟩ ⟨y,hy,hn y (mem_filter.mp hy).1⟩
    (hs.core.sides he hab) (side_disjoint (hs.core.separate he hab)) (hs.split_cost he hab hl)

structure Clear (P X : Finset ℂ) (E : Finset Edge) : Prop where
  leaves : ∀ z ∈ X, (starAt E z).card ≤ 1
  inner : ∀ z ∈ vertices E \ X, ¬Marked P {z}
  openEdge : ∀ e ∈ E, ∀ z, Interior e.1 e.2 z → ¬Marked P {z}

theorem Minimal.clear (h : Minimal P X) (ex : Extreme γ ε P X) (hs : Reduced X E)
    (hm : 3 ≤ X.card) : Clear P X E := by
  refine ⟨fun _ hz => h.leaf ex hs hz,?_,?_⟩
  · intro z hz
    obtain ⟨e,he⟩ := star_nonempty (mem_sdiff.mp hz).1
    apply h.miss ex hs hm (mem_sdiff.mp hz).2 (mem_star.mp he).1
    rcases (mem_star.mp he).2 with rfl|rfl
    · rw [sub_self,norm_zero,zero_add,norm_sub_rev]; rfl
    rw [sub_self,norm_zero,add_zero]; rfl
  intro e he z hi
  exact h.miss ex hs hm (hs.open_unmarked he hi) he (hi.distances (hs.distinct he)).1

theorem Clear.out (h : Clear P X E) : vertices E \ (P ∪ X) = vertices E \ X := by
  ext z
  simp only [mem_sdiff,mem_union]
  refine ⟨fun hh => ⟨hh.1,fun hx => hh.2 (.inr hx)⟩,fun hh => ⟨hh.1,?_⟩⟩
  rintro (hp|hx)
  · apply h.inner z (mem_sdiff.mpr hh)
    intro a ha
    rw [mem_singleton.mp ha]
    exact ⟨z,hp,.inl rfl⟩
  exact hh.2 hx

theorem Reduced.pair (hs : Reduced X E) (hn : X.card=2) : E.card ≤ 1 := by
  obtain ⟨a,b,_,he⟩ := card_eq_two.mp hn
  subst X
  have hc : Connects {(a,b)} {a,b} := by
    apply connects_of_root (r:=a)
    intro x hx
    rcases mem_insert.mp hx with rfl|h'
    · exact .rfl
    rw [mem_singleton.mp h']
    exact reach_edge (.inl (mem_singleton_self _))
  have hl : segLength {(a,b)} ≤ segLength E := by
    rw [hs.best]
    simpa only [segLength,sum_singleton] using
      dist_le_steiner (P:={a,b}) (mem_insert_of_mem (mem_singleton_self b))
        (mem_insert_self a {b})
  simpa using hs.few _ hc hl

end GP
end

/- GP.Angle -/

/-! A two-edge shortcut and an exact quadratic remainder bound. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion
variable {X : Finset ℂ} {E : Finset Edge} {e i : Edge} {a b z : ℂ}

theorem Reduced.detour (h : Reduced X E) (he : e ∈ starAt E z)
    (hi : i ∈ starAt E z) (hne : e ≠ i) (y : ℂ) :
    ‖tip z e-z‖ + ‖tip z i-z‖ ≤ ‖tip z e-y‖ + ‖tip z i-y‖ + ‖z-y‖ := by
  let A := E \ {e,i}
  let B := insert (tip z e,y) A
  let C := insert (tip z i,y) B
  let F := insert (z,y) C
  have ha : A ⊆ B := subset_insert _ _
  have hb : B ⊆ C := subset_insert _ _
  have hc : C ⊆ F := subset_insert _ _
  have hj : J id F z y := direct (f:=id) (mem_insert_self (z,y) C)
  have hjoin : ∀ j ∈ starAt E z, J id F (tip z j) y → J id F j.1 j.2 := by
    intro j hh ht
    rcases star_cases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]; exact hj.trans ht.symm
    rw [h₁,h₂]; exact ht.trans hj.symm
  have hF : Connects F X := by
    rw [← pair_spans]
    intro x hx w hw
    apply (pair_spans.mpr h.conn _ hx _ hw).replace
    intro j hj'
    by_cases h' : j ∈ ({e,i} : Finset Edge)
    · rcases mem_insert.mp h' with hh|hh
      · subst j; exact hjoin _ he (direct (f:=id) (hc (hb (mem_insert_self _ _))))
      rw [mem_singleton.mp hh]
      exact hjoin _ hi (direct (f:=id) (hc (mem_insert_self _ _)))
    exact direct (hc (hb (ha (mem_sdiff.mpr ⟨hj',h'⟩))))
  have hf : segLength E ≤ segLength F := h.best.le.trans (steiner_le hF)
  have ha' : ({e,i} : Finset Edge) ⊆ E :=
    insert_subset (mem_star.mp he).1 (singleton_subset_iff.mpr (mem_star.mp hi).1)
  have hh := cost_remove ha'
  rw [cost_pair hne,star_len he,star_len hi] at hh
  change segLength A + _ = _ at hh
  have h₁ : segLength B ≤ segLength A + ‖tip z e-y‖ := add_edge_cost _ _ _
  have h₂ : segLength C ≤ segLength B + ‖tip z i-y‖ := add_edge_cost _ _ _
  have h₃ : segLength F ≤ segLength C + ‖z-y‖ := add_edge_cost _ _ _
  linarith only [hh,hf,h₁,h₂,h₃]

namespace Angle

def unit (a : ℂ) : ℂ := (↑‖a‖:ℂ)⁻¹ * a

theorem unit_norm (ha : a ≠ 0) : ‖unit a‖ = 1 := by
  rw [unit,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg a),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

theorem dot_scale (ha : a ≠ 0) (w : ℂ) : ‖a‖ * dot (unit a) w = dot a w := by
  have hn := norm_ne_zero_iff.mpr ha
  simp only [unit,← Complex.ofReal_inv,dot,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im]
  field_simp
  simp

theorem self (w : ℂ) : dot w w = ‖w‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; rfl

theorem left_add (u v w : ℂ) : dot (u+v) w = dot u w + dot v w := by
  simp only [dot,Complex.add_re,Complex.add_im]; ring

theorem right_add (u v w : ℂ) : dot u (v+w) = dot u v + dot u w := by
  simp only [dot,Complex.add_re,Complex.add_im]; ring

theorem symmetric (u v : ℂ) : dot u v = dot v u := by unfold dot; ring

def err (a w : ℂ) : ℝ := ‖w‖^2 / (2*‖a‖)

theorem upper (ha : a ≠ 0) (w : ℂ) (t : ℝ) :
    ‖a - (t:ℂ)*w‖ ≤ ‖a‖ - t*dot (unit a) w + t^2*err a w := by
  have hn := norm_pos_iff.mpr ha
  have he : 2*‖a‖*err a w = ‖w‖^2 := mul_div_cancel₀ _ (by positivity)
  have h := move_sq a w (-t)
  rw [move,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖a‖ by positivity)
  linarith only [h,sq_nonneg (‖a-(t:ℂ)*w‖-‖a‖),
    congrArg (fun s => t*s) (dot_scale ha w),congrArg (fun s => t^2*s) he]

theorem first_order {r c : ℝ} (h : ∀ t : ℝ, 0 < t → t*r ≤ t^2*c) : r ≤ 0 := by
  by_contra! hr
  let t := r / (|c|+1)
  have ht : 0 < t := div_pos hr (by positivity)
  have he : t * (|c|+1) = r := div_mul_cancel₀ _ (by positivity)
  have hlt : c < |c|+1 := by linarith [le_abs_self c]
  have hl : t*c < r := by linarith only [mul_lt_mul_of_pos_left hlt ht,he]
  linarith only [h t ht,mul_lt_mul_of_pos_left hl ht]

theorem support (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ y : ℂ, ‖a‖+‖b‖ ≤ ‖a-y‖+‖b-y‖+‖y‖) (w : ℂ) :
    dot (unit a + unit b) w ≤ ‖w‖ := by
  apply sub_nonpos.mp
  apply first_order (c:=err a w + err b w)
  intro t ht
  have hh := h ((t:ℂ)*w)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hh
  rw [left_add]
  linarith only [hh,upper ha w t,upper hb w t]

theorem angle (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ y : ℂ, ‖a‖+‖b‖ ≤ ‖a-y‖+‖b-y‖+‖y‖) :
    2 * dot (unit a) (unit b) ≤ -1 := by
  let w := unit a + unit b
  have hs := support ha hb h w
  change dot w w ≤ ‖w‖ at hs
  have hn : ‖w‖^2 ≤ 1 := by
    rw [self] at hs
    nlinarith [sq_nonneg (‖w‖-1)]
  rw [← self] at hn
  unfold w at hn
  rw [left_add,right_add,right_add,self,self,unit_norm ha,unit_norm hb,
    symmetric (unit b) (unit a)] at hn
  linarith only [hn]

end Angle

theorem Reduced.angle (h : Reduced X E) (he : e ∈ starAt E z)
    (hi : i ∈ starAt E z) (hne : e ≠ i) :
    2 * dot (Angle.unit (tip z e-z)) (Angle.unit (tip z i-z)) ≤ -1 := by
  apply Angle.angle (sub_ne_zero.mpr (h.core.tip_ne he)) (sub_ne_zero.mpr (h.core.tip_ne hi))
  intro y
  have hh := h.detour he hi hne (z+y)
  rwa [← sub_sub,← sub_sub,← sub_sub,sub_self,zero_sub,norm_neg] at hh

end GP
end

/- GP.Valence -/

/-! Summing the pairwise angle inequalities bounds the valence. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion
namespace Angle

variable {ι : Type*} {S : Finset ι} {v : ι → ℂ}

theorem dot_sum_left (S : Finset ι) (v : ι → ℂ) (w : ℂ) :
    dot (∑ i ∈ S, v i) w = ∑ i ∈ S, dot (v i) w := by
  induction S using Finset.induction_on with
  | empty => simp [dot]
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,left_add,ih]

theorem dot_sum_right (S : Finset ι) (v : ι → ℂ) (w : ℂ) :
    dot w (∑ i ∈ S, v i) = ∑ i ∈ S, dot w (v i) := by
  rw [symmetric,dot_sum_left]
  exact sum_congr rfl fun _ _ => symmetric _ _

theorem three (hunit : ∀ i ∈ S, ‖v i‖ = 1)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * dot (v i) (v j) ≤ -1) : S.card ≤ 3 := by
  let T := ∑ i ∈ S, v i
  have hrow : ∀ i ∈ S, 2 * dot (v i) T ≤ 3 - (S.card:ℝ) := by
    intro i hi
    have haux : ∀ j ∈ S, 2 * dot (v i) (v j) ≤ (if j=i then 3 else 0) - 1 := by
      intro j hj
      by_cases he : j=i
      · subst j; rw [ite_eq_left rfl,self,hunit _ hi]; norm_num
      rw [ite_eq_right he,zero_sub]
      exact hpair _ hi _ hj (Ne.symm he)
    unfold T
    rw [dot_sum_right,mul_sum]
    apply (sum_le_sum haux).trans
    rw [sum_sub_distrib]
    simp [hi]
  have ht : 2 * ‖T‖^2 ≤ (S.card:ℝ) * (3 - S.card) := by
    have hh := sum_le_sum hrow
    rw [← mul_sum,← dot_sum_left,sum_const,nsmul_eq_mul] at hh
    rw [← self]
    exact hh
  by_contra! h
  have hh : (3:ℝ) < S.card := by exact_mod_cast h
  have hp : 0 < (S.card:ℝ) := by linarith
  exact (not_lt.mpr (show 0 ≤ 2 * ‖T‖^2 by positivity))
    (ht.trans_lt (mul_neg_of_pos_of_neg hp (sub_neg.mpr hh)))

end Angle

variable {P X : Finset ℂ} {E : Finset Edge} {γ ε : ℝ}

theorem Reduced.degree (h : Reduced X E) (z : ℂ) : (starAt E z).card ≤ 3 :=
  Angle.three (v:=fun i => Angle.unit (tip z i-z))
    (fun _ he => Angle.unit_norm (sub_ne_zero.mpr (h.core.tip_ne he)))
    (fun _ he _ hi => h.angle he hi)

theorem Reduced.triple (h : Reduced X E) {z : ℂ} (hz : z ∈ vertices E \ X) :
    (starAt E z).card = 3 :=
  le_antisymm (h.degree z) (h.core.three hz)

theorem Core.realized (h : Core X E) (hn : 2 ≤ X.card) : X ⊆ vertices E := by
  intro x hx
  have hne : ∃ y ∈ X, y ≠ x := by
    by_contra! hh
    have hs : X ⊆ {x} := fun y hy => mem_singleton.mpr (hh _ hy)
    have hl := card_le_card hs
    rw [card_singleton] at hl
    omega
  obtain ⟨y,hy,hne⟩ := hne
  by_contra hh
  have hj := pair_spans.mpr h.conn _ hx _ hy
  have he := hj (fun u => u=x) (by
    intro i hi
    exact ⟨fun h' => (hh (h' ▸ vert_left hi)).elim,fun h' => (hh (h' ▸ vert_right hi)).elim⟩)
  exact hne (he.mp rfl)

theorem Minimal.binary (h : Minimal P X) (ex : Extreme γ ε P X) (hs : Reduced X E) :
    (vertices E \ X).card + 2 = X.card ∧ E.card + 3 = 2 * X.card := by
  have hm : ∀ z ∈ X, (starAt E z).card = 1 := fun z hz =>
    le_antisymm (h.leaf ex hs hz)
      (card_pos.mpr (star_nonempty (hs.core.realized h.two hz)))
  have hc := hs.core.card h.ne
  have hsum := star_sum hs.core
  have he : (∑ z ∈ X, (starAt E z).card) = ∑ _ ∈ X, (1:ℕ) := sum_congr rfl hm
  have he' : (∑ z ∈ vertices E \ X, (starAt E z).card) = ∑ _ ∈ vertices E \ X, (3:ℕ) :=
    sum_congr rfl fun _ hz => hs.triple hz
  rw [he,he',sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hsum
  omega

theorem Minimal.enough (h : Minimal P X) (ex : Extreme γ ε P X) (hs : Reduced X E) :
    Enough P X E := by
  unfold Enough
  have hn := h.two
  by_cases hm : X.card = 2
  · have h₂ := hs.pair hm
    omega
  rw [(h.clear ex hs (by omega)).out]
  obtain ⟨h₁,h₂⟩ := h.binary ex hs
  omega

end GP
end

/- GP.Atlas -/

/-! Interface between the planar geometry and the abstract incidence count.
An oriented dart carries the label of the region on its left. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open K Motion

def rays (P : Finset ℂ) (p : ℂ) := (H P).filter (fun e => e.1=p)

structure FaceAtlas {D : Type} (P : Finset ℂ) (A : Finset Edge)
    (tag : Edge → D) (s : D) : Prop where
  two : 2 ≤ P.card
  reps : Represents P A
  span : Spans id P (H P)
  double : (H P).card = 2*A.card
  dim : A.card + 1 ≤ P.card + (((H P).image tag).erase s).card
  balance : ∀ p ∈ P, ∀ g : D → ℤ,
    (∑ i ∈ rays P p, g (tag i)) = ∑ i ∈ rays P p, g (tag i.swap)
  fan : ∀ p ∈ P, ∀ Q : D → Prop, (∀ i ∈ rays P p, Q (tag i) ↔ Q (tag i.swap)) →
    ∀ i ∈ rays P p, ∀ j ∈ rays P p, Q (tag i) ↔ Q (tag j)
  touch : ∀ p ∈ P, ∃ e ∈ rays P p, tag e = s ∨ tag e.swap = s

end GP
end

/- GP.Direction -/

/-! Choose a horizontal coordinate separating the vertices. The ordinary
imaginary part is the vertical coordinate. No metric assumption on the
change of coordinates is used. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Sweep
open K Motion

def coord (c : ℝ) (z : ℂ) : ℝ := z.re + c * z.im
def Good (P : Finset ℂ) (c : ℝ) := Set.InjOn (coord c) P

def east (P : Finset ℂ) (c : ℝ) := (H P).filter fun e => coord c e.1 < coord c e.2
def outs (A : Finset Edge) (p : ℂ) := A.filter fun e => e.1=p
def ins (A : Finset Edge) (p : ℂ) := A.filter fun e => e.2=p

variable {P : Finset ℂ} {A : Finset Edge} {e : Edge} {c : ℝ} {p q : ℂ}

theorem coord_cont (c : ℝ) : Continuous (coord c) :=
  Complex.continuous_re.add (continuous_const.mul Complex.continuous_im)

theorem coord_eq (h : coord c p = coord c q) (h' : p.im=q.im) : p=q := by
  unfold coord at h
  rw [h'] at h
  exact Complex.ext (add_right_cancel h) h'

theorem choose_coord (P : Finset ℂ) : ∃ c, Good P c := by
  let f := fun i : Edge => (i.2.re-i.1.re) / (i.1.im-i.2.im)
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ((P ×ˢ P).image f)
  refine ⟨c,?_⟩
  intro p hp q hq he
  by_cases h : p.im=q.im
  · exact coord_eq he h
  apply False.elim
  apply hc
  refine mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,?_⟩
  unfold coord at he
  change (q.re-p.re)/(p.im-q.im) = c
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  linarith only [he]

theorem mem_east : e ∈ east P c ↔ Carrier P e.1 e.2 ∧ coord c e.1 < coord c e.2 := by
  rw [east,mem_filter,mem_H]

theorem mem_outs : e ∈ outs A p ↔ e ∈ A ∧ e.1=p := mem_filter

theorem mem_ins : e ∈ ins A p ↔ e ∈ A ∧ e.2=p := mem_filter

theorem swap_H (h : e ∈ H P) : e.swap ∈ H P := mem_H.mpr (mem_H.mp h).symm

theorem swap_not_east (h : e ∈ east P c) : e.swap ∉ east P c :=
  fun h' => not_lt.mpr (mem_east.mp h).2.le (mem_east.mp h').2

theorem Good.orient (hc : Good P c) (h : e ∈ H P) :
    e ∈ east P c ∨ e.swap ∈ east P c := by
  have he := mem_H.mp h
  rcases lt_or_ge (coord c e.1) (coord c e.2) with hl|hl
  · exact .inl (mem_east.mpr ⟨he,hl⟩)
  exact .inr (mem_east.mpr ⟨he.symm,hl.lt_of_ne (fun hh =>
    he.ne (hc he.1 he.2.1 hh.symm))⟩)

theorem Good.rep (hc : Good P c) : Represents P (east P c) :=
  ⟨filter_subset _ _,fun p q hp => hc.orient (e:=(p,q)) (mem_H.mpr hp)⟩

theorem Good.split (hc : Good P c) : H P = east P c ∪ (east P c).image Prod.swap := by
  ext i
  constructor
  · intro hi
    rcases hc.orient hi with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ⟨_,h,Prod.swap_swap i⟩)
  intro hi
  rcases mem_union.mp hi with h|h
  · exact hc.rep.1 h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact swap_H (hc.rep.1 hj)

theorem swap_injective : Function.Injective (Prod.swap : Edge → Edge) :=
  Function.LeftInverse.injective (g:=Prod.swap) Prod.swap_swap

theorem opposite_disjoint {B C : Finset Edge} (hb : B ⊆ east P c) (hd : C ⊆ east P c) :
    Disjoint B (C.image Prod.swap) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,hk,rfl⟩ := mem_image.mp hj
  exact swap_not_east (hd hk) (hb hi)

theorem Good.double (hc : Good P c) : (H P).card = 2 * (east P c).card := by
  rw [hc.split,card_union_of_disjoint (opposite_disjoint Subset.rfl Subset.rfl),
    card_image_of_injective _ swap_injective,two_mul]

theorem Good.rays_eq (hc : Good P c) (p : ℂ) :
    rays P p = outs (east P c) p ∪ (ins (east P c) p).image Prod.swap := by
  ext i
  constructor
  · intro hi
    obtain ⟨h,hp⟩ := mem_filter.mp hi
    rcases hc.orient h with h'|h'
    · exact mem_union_left _ (mem_outs.mpr ⟨h',hp⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i.swap,mem_ins.mpr ⟨h',hp⟩,Prod.swap_swap i⟩)
  intro hi
  rcases mem_union.mp hi with h|h
  · exact mem_filter.mpr ⟨hc.rep.1 (mem_outs.mp h).1,(mem_outs.mp h).2⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact mem_filter.mpr ⟨swap_H (hc.rep.1 (mem_ins.mp hj).1),(mem_ins.mp hj).2⟩

theorem H_spans (P : Finset ℂ) : Spans id P (H P) := by
  have ht : Ties P (fun _ => 0) := by intro _ _ _ _ _ _ _; simp [dot]
  obtain ⟨A,ha,hg,_⟩ := common_tree ht
  exact (hg.spans (all_span P)).mono ha

theorem rays_nonempty (hn : 2 ≤ P.card) (hp : p ∈ P) : (rays P p).Nonempty := by
  have h : ∃ q ∈ P, q ≠ p := by
    by_contra! hh
    have hu := card_le_card (show P ⊆ {p} from fun _ hq => mem_singleton.mpr (hh _ hq))
    rw [card_singleton] at hu
    omega
  obtain ⟨q,hq,hne⟩ := h
  by_contra hem
  have hh := H_spans P _ hp _ hq (fun z => z=p) (by
    intro i hi
    exact ⟨fun he => (hem ⟨i,mem_filter.mpr ⟨hi,he⟩⟩).elim,
      fun he => (hem ⟨i.swap,mem_filter.mpr ⟨swap_H hi,he⟩⟩).elim⟩)
  exact hne (hh.mp rfl)

end GP.Sweep
end

/- GP.Flux -/

/-! Circulations and the dual lower bound on the number of face labels. -/
noncomputable section
open scoped Classical
open Finset Module
namespace GP.Sweep
open K Motion

abbrev Values (A : Finset Edge) := ↥A → ℝ

def divAt (A : Finset Edge) (p : ℂ) : Values A →ₗ[ℝ] ℝ :=
  (∑ i ∈ outs A p, readAt A i) - ∑ i ∈ ins A p, readAt A i

def divL (P : Finset ℂ) (A : Finset Edge) : Values A →ₗ[ℝ] (↥P → ℝ) :=
  LinearMap.pi (fun p : ↥P => divAt A p)

abbrev Flow (P : Finset ℂ) (A : Finset Edge) :=
  LinearMap.ker (divL P A)

abbrev Label (P : Finset ℂ) (A : Finset Edge) :=
  ↥(Flow P A) →ₗ[ℝ] ℝ

def flux (P : Finset ℂ) (A : Finset Edge) (e : Edge) : Label P A :=
  (readAt A e).comp (Flow P A).subtype

variable {P : Finset ℂ} {A : Finset Edge} {p : ℂ}

theorem flux_eval (e : Edge) (u : ↥(Flow P A)) :
    flux P A e u = readAt A e u.val := rfl

theorem flux_balance (A : Finset Edge) (hp : p ∈ P) :
    ∑ i ∈ outs A p, flux P A i = ∑ i ∈ ins A p, flux P A i := by
  apply LinearMap.ext
  intro u
  have h0 : divL P A u.val = 0 := LinearMap.mem_ker.mp u.property
  have he : divAt A p u.val = 0 := congrFun h0 ⟨p,hp⟩
  simp only [divAt,LinearMap.sub_apply,LinearMap.sum_apply,sub_eq_zero] at he
  simpa only [LinearMap.sum_apply,flux_eval] using he

theorem div_sum (h : A ⊆ H P) (u : Values A) :
    ∑ p : ↥P, divL P A u p = 0 := by
  have h₁ : ∀ i ∈ A, i.1 ∈ P := fun _ hi => (mem_H.mp (h hi)).1
  have h₂ : ∀ i ∈ A, i.2 ∈ P := fun _ hi => (mem_H.mp (h hi)).2.1
  change ∑ p : ↥P, divAt A p u = 0
  rw [sum_coe_sort P (fun p => divAt A p u)]
  simp only [divAt,LinearMap.sub_apply,LinearMap.sum_apply,sum_sub_distrib]
  let v := fun i => readAt A i u
  exact sub_eq_zero.mpr ((sum_fiberwise_of_maps_to (g:=Prod.fst) h₁ v).trans
    (sum_fiberwise_of_maps_to (g:=Prod.snd) h₂ v).symm)

theorem div_proper (h : A ⊆ H P) (hp : P.Nonempty) :
    LinearMap.range (divL P A) ≠ ⊤ := by
  intro ht
  obtain ⟨u,hu⟩ := (LinearMap.range_eq_top.mp ht) (fun _ => (1:ℝ))
  have hh := div_sum h u
  rw [hu,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at hh
  exact (Nat.cast_ne_zero.mpr (card_pos.mpr hp).ne') hh

theorem flow_count (h : A ⊆ H P) (hp : P.Nonempty) :
    A.card+1 ≤ P.card+finrank ℝ (Flow P A) := by
  have h₁ := Submodule.finrank_lt (div_proper h hp)
  have h₂ := (divL P A).finrank_range_add_finrank_ker
  simp only [Values,finrank_pi_fintype,finrank_self,sum_const,card_univ,Fintype.card_coe,
    smul_eq_mul,mul_one] at h₁ h₂
  unfold Flow
  rw [← h₂,add_right_comm]
  exact Nat.add_le_add_right h₁ _

def probes (U : Finset (Label P A)) (s : Label P A) :
    ↥(Flow P A) →ₗ[ℝ] (↥(U.erase s) → ℝ) :=
  LinearMap.pi (fun t : ↥(U.erase s) => t.val - s)

theorem probes_injective (h : A ⊆ H P) (tag : Edge → Label P A)
    (jump : ∀ i ∈ A, tag i - tag i.swap = flux P A i) (s : Label P A) :
    Function.Injective (probes ((H P).image tag) s) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have ha : ∀ i ∈ H P, tag i u = s u := by
    intro i hi
    by_cases he : tag i=s
    · rw [he]
    exact sub_eq_zero.mp (congrFun hu ⟨tag i,mem_erase.mpr ⟨he,mem_image_of_mem tag hi⟩⟩)
  apply Subtype.ext
  funext i
  change u.val i = 0
  have he : flux P A i.val u = 0 := by
    rw [← jump _ i.property,LinearMap.sub_apply,ha _ (h i.property),ha _ (swap_H (h i.property)),
      sub_self]
  rwa [flux_eval,read_subtype] at he

theorem label_count (h : A ⊆ H P) (hp : P.Nonempty) (tag : Edge → Label P A)
    (jump : ∀ i ∈ A, tag i - tag i.swap = flux P A i) (s : Label P A) :
    A.card+1 ≤ P.card+(((H P).image tag).erase s).card := by
  have h₁ := LinearMap.finrank_le_finrank_of_injective (probes_injective h tag jump s)
  simp only [finrank_pi_fintype,finrank_self,sum_const,card_univ,Fintype.card_coe,
    smul_eq_mul,mul_one] at h₁
  exact (flow_count h hp).trans (Nat.add_le_add_left h₁ _)

end GP.Sweep
end

/- GP.Slope -/

/-! Affine coordinates on a segment. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Sweep
open K Motion

def pt (e : Edge) (t : ℝ) : ℂ := e.1 + (t:ℂ)*(e.2-e.1)
def mid (e : Edge) : ℂ := pt e (1/2)
def slope (c : ℝ) (e : Edge) : ℝ :=
  (e.2.im - e.1.im) / (coord c e.2 - coord c e.1)
def line (c : ℝ) (e : Edge) (z : ℂ) : ℝ :=
  e.1.im + slope c e * (coord c z - coord c e.1)

variable {P : Finset ℂ} {e i j : Edge} {c t : ℝ} {p q x : ℂ}

@[simp] theorem pt_zero (e : Edge) : pt e 0 = e.1 := by simp [pt]
@[simp] theorem pt_one (e : Edge) : pt e 1 = e.2 := by simp [pt]

theorem pt_cont (e : Edge) : Continuous (pt e) := continuous_move e.1 (e.2-e.1)

theorem pt_open (e : Edge) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Interior e.1 e.2 (pt e t) := ⟨t,ht.1,ht.2,rfl⟩

theorem mid_open (e : Edge) : Interior e.1 e.2 (mid e) :=
  pt_open e (by constructor <;> norm_num)

theorem pt_coord (c : ℝ) (e : Edge) (t : ℝ) :
    coord c (pt e t) = coord c e.1 + t*(coord c e.2-coord c e.1) := by
  simp only [coord,pt,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem pt_im (e : Edge) (t : ℝ) :
    (pt e t).im = e.1.im + t*(e.2.im-e.1.im) := by simp [pt]

theorem line_cont (c : ℝ) (e : Edge) : Continuous (line c e) :=
  continuous_const.add (continuous_const.mul ((coord_cont c).sub continuous_const))

@[simp] theorem line_left (c : ℝ) (e : Edge) : line c e e.1 = e.1.im := by simp [line]

theorem line_pt (he : e ∈ east P c) (t : ℝ) : line c e (pt e t) = (pt e t).im := by
  rw [line,pt_coord,pt_im,add_sub_cancel_left,slope]
  have hn := sub_ne_zero.mpr (mem_east.mp he).2.ne'
  field_simp

theorem line_right (he : e ∈ east P c) : line c e e.2 = e.2.im := by
  simpa only [pt_one] using line_pt he 1

theorem line_alt (he : e ∈ east P c) (z : ℂ) :
    line c e z = e.2.im + slope c e * (coord c z - coord c e.2) := by
  have h := line_right he
  unfold line at h ⊢
  linarith only [h]

theorem segment_test (he : e ∈ east P c) (hl : coord c e.1 ≤ coord c x)
    (hr : coord c x ≤ coord c e.2) (hy : line c e x = x.im) : Along e.1 e.2 x := by
  let r := (coord c x-coord c e.1)/(coord c e.2-coord c e.1)
  have hd := sub_pos.mpr (mem_east.mp he).2
  have hp : coord c (pt e r) = coord c x := by
    rw [pt_coord,show r*(coord c e.2-coord c e.1) = coord c x-coord c e.1 from
      div_mul_cancel₀ _ hd.ne']
    ring
  have hy' : line c e (pt e r) = line c e x := by unfold line; rw [hp]
  exact ⟨r,div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right hr _),
    (coord_eq hp ((line_pt he r).symm.trans (hy'.trans hy))).symm⟩

theorem interior_test (he : e ∈ east P c) (hl : coord c e.1 < coord c x)
    (hr : coord c x < coord c e.2) (hy : line c e x = x.im) : Interior e.1 e.2 x := by
  obtain ⟨r,h₁,h₂,hh⟩ := segment_test he hl.le hr.le hy
  change x = pt e r at hh
  rcases h₁.eq_or_lt with h|h₁
  · subst r; rw [pt_zero] at hh
    exact (hl.ne (congrArg _ hh.symm)).elim
  rcases h₂.eq_or_lt with h|h₂
  · subst r; rw [pt_one] at hh
    exact (hr.ne (congrArg _ hh)).elim
  exact ⟨r,h₁,h₂,hh⟩

theorem interior_line (he : e ∈ east P c) (hi : Interior e.1 e.2 x) :
    coord c e.1 < coord c x ∧ coord c x < coord c e.2 ∧ line c e x = x.im := by
  obtain ⟨r,hr,hr',hh⟩ := hi
  change x = pt e r at hh
  rw [hh,pt_coord]
  have hp := sub_pos.mpr (mem_east.mp he).2
  refine ⟨lt_add_of_pos_right _ (mul_pos hr hp),?_,line_pt he _⟩
  linarith only [mul_pos (sub_pos.mpr hr') hp]

theorem along_cases (h : Along p q x) : x=p ∨ x=q ∨ Interior p q x := by
  obtain ⟨r,h₁,h₂,hx⟩ := h
  rcases h₁.eq_or_lt with h|h₁
  · subst r; left; simpa using hx
  rcases h₂.eq_or_lt with h|h₂
  · subst r; right; left; simpa using hx
  exact .inr (.inr ⟨r,h₁,h₂,hx⟩)

theorem east_unique (he : e ∈ east P c) (hi : Interior e.1 e.2 x)
    (hj : j ∈ east P c) (ha : Along j.1 j.2 x) : j=e := by
  have hc := (mem_east.mp he).1
  have hc' := (mem_east.mp hj).1
  rcases along_cases ha with eq|eq|hi'
  · exact (hc.interior_out hi (eq.symm ▸ hc'.1)).elim
  · exact (hc.interior_out hi (eq.symm ▸ hc'.2.1)).elim
  rcases hc'.unique_interior hc hi' hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Prod.ext h₁ h₂
  have hh : j=e.swap := Prod.ext h₁ h₂
  exact (swap_not_east he (hh ▸ hj)).elim

end GP.Sweep
end

/- GP.Wind -/

/-! Vertical ray counting with the half-open convention [left,right).
The jump across an edge evaluates a circulation on that edge. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Sweep
open K Motion

abbrev Ink (P : Finset ℂ) (c : ℝ) := Label P (east P c)
abbrev wt (P : Finset ℂ) (c : ℝ) (e : Edge) : Ink P c := flux P (east P c) e

def hit (c : ℝ) (e : Edge) (z : ℂ) :=
  coord c e.1 ≤ coord c z ∧ coord c z < coord c e.2 ∧ line c e z < z.im

def piece (P : Finset ℂ) (c : ℝ) (e : Edge) (z : ℂ) : Ink P c :=
  if hit c e z then wt P c e else 0

def W (P : Finset ℂ) (c : ℝ) (z : ℂ) : Ink P c :=
  ∑ i ∈ east P c, piece P c i z

def below (P : Finset ℂ) (c : ℝ) (e : Edge) : Ink P c := W P c (mid e)
def above (P : Finset ℂ) (c : ℝ) (e : Edge) : Ink P c := below P c e + wt P c e
def tag (P : Finset ℂ) (c : ℝ) (e : Edge) : Ink P c :=
  if e ∈ east P c then above P c e else below P c e.swap

def turn (c : ℝ) (x z p : ℂ) : Prop :=
  coord c p = coord c x ∧ p.im < x.im ∧ coord c z < coord c x

def corr (P : Finset ℂ) (c : ℝ) (e : Edge) (x z p : ℂ) : Ink P c :=
  if turn c x z p then wt P c e else 0

variable {P : Finset ℂ} {e i j : Edge} {c t : ℝ} {p q x z : ℂ}

theorem tag_east (he : e ∈ east P c) : tag P c e = above P c e := ite_eq_left he

theorem tag_west (he : e ∈ east P c) : tag P c e.swap = below P c e := by
  rw [tag,ite_eq_right (swap_not_east he), Prod.swap_swap]

theorem tag_jump (he : e ∈ east P c) : tag P c e - tag P c e.swap = wt P c e := by
  rw [tag_east he,tag_west he,above,add_sub_cancel_left]

theorem corr_sum (P : Finset ℂ) (c : ℝ) (x z : ℂ) :
    ∑ i ∈ east P c, corr P c i x z i.1 = ∑ i ∈ east P c, corr P c i x z i.2 := by
  have h₁ : ∀ i ∈ east P c, i.1 ∈ P := fun _ hi => (mem_east.mp hi).1.1
  have h₂ : ∀ i ∈ east P c, i.2 ∈ P := fun _ hi => (mem_east.mp hi).1.2.1
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) h₁ (fun i => corr P c i x z i.1),
      ← sum_fiberwise_of_maps_to (g:=Prod.snd) h₂ (fun i => corr P c i x z i.2)]
  apply sum_congr rfl
  intro p hp
  calc
    _ = ∑ i ∈ outs (east P c) p, corr P c i x z p := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_outs.mp hi).2]
    _ = ∑ i ∈ ins (east P c) p, corr P c i x z p := by
      by_cases h : turn c x z p
      · simpa only [corr,ite_eq_left h,wt] using flux_balance (east P c) hp
      simp only [corr,ite_eq_right h,sum_const_zero]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_ins.mp hi).2]

theorem near_gt (h : t < coord c x) : ∀ᶠ z in 𝓝 x, t < coord c z :=
  (continuousAt_const (y:=t)).eventually_lt (coord_cont c).continuousAt h

theorem near_lt (h : coord c x < t) : ∀ᶠ z in 𝓝 x, coord c z < t :=
  (coord_cont c).continuousAt.eventually_lt continuousAt_const h

theorem stable_line (h : line c e x ≠ x.im) :
    ∀ᶠ z in 𝓝 x, line c e z < z.im ↔ line c e x < x.im := by
  rcases lt_or_gt_of_ne h with hl|hl
  · filter_upwards [(line_cont c e).continuousAt.eventually_lt
      Complex.continuous_im.continuousAt hl] with z hz
    exact iff_of_true hz hl
  filter_upwards [Complex.continuous_im.continuousAt.eventually_lt
    (line_cont c e).continuousAt hl] with z hz
  exact iff_of_false (not_lt.mpr hz.le) (not_lt.mpr hl.le)

theorem near_piece (he : e ∈ east P c) (hx : ¬ Along e.1 e.2 x) :
    ∀ᶠ z in 𝓝 x, piece P c e z + corr P c e x z e.1 =
      piece P c e x + corr P c e x z e.2 := by
  have h := (mem_east.mp he).2
  rcases lt_or_ge (coord c x) (coord c e.1) with hl|hl
  · filter_upwards [near_lt hl] with z hz
    simp [piece,hit,corr,turn,not_le.mpr hz,not_le.mpr hl,hl.ne',(hl.trans h).ne']
  rcases lt_or_ge (coord c e.2) (coord c x) with hr|hr
  · filter_upwards [near_gt hr] with z hz
    simp [piece,hit,corr,turn,(not_lt.mpr hz.le),(not_lt.mpr hr.le),hr.ne,(h.trans hr).ne]
  have hs := stable_line (show line c e x ≠ x.im from fun hh => hx (segment_test he hl hr hh))
  rcases hl.eq_or_lt with hl|hl
  · have ha := hl.symm.trans_lt h
    have hy : line c e x = e.1.im := by simp [line,← hl]
    filter_upwards [near_lt ha,hs] with z hz hs'
    by_cases hz' : coord c z < coord c x
    · simp [piece,hit,corr,turn,hl,ha.ne',ha,not_le.mpr hz',hz',hy]
    simp [piece,hit,corr,turn,hl,ha.ne',ha,hz',le_of_not_gt hz',hz,hs']
  rcases hr.eq_or_lt with hr|hr
  · have hy : line c e x = e.2.im := by simp [line_alt he,hr]
    filter_upwards [near_gt hl,hs] with z hz hs'
    simp [piece,hit,corr,turn,← hr,hl.ne,hz.le,hs',hy,and_comm]
  filter_upwards [near_gt hl,near_lt hr,hs] with z ha hb hs'
  simp [piece,hit,corr,turn,hl.ne,hr.ne',ha.le,hb,hl.le,hr,hs']

end GP.Sweep
end

/- GP.LocalWind -/

/-! Local constancy off the graph, and the two possible labels at a cut.
The endpoint corrections sum to zero by the circulation law. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Sweep
open K Motion

variable {P : Finset ℂ} {e : Edge} {c : ℝ} {x p : ℂ}

theorem near_count (x : ℂ) (f : Edge → ℂ → Ink P c)
    (h : ∀ i ∈ east P c, ∀ᶠ z in 𝓝 x,
      piece P c i z + corr P c i x z i.1 =
        piece P c i x + f i z + corr P c i x z i.2) :
    ∀ᶠ z in 𝓝 x, W P c z = W P c x + ∑ i ∈ east P c, f i z := by
  filter_upwards [(east P c).eventually_all.mpr h] with z hz
  have he := sum_congr (s₁:=east P c) rfl hz
  simp only [sum_add_distrib,corr_sum] at he
  exact add_right_cancel he

theorem near_free (c : ℝ) (hx : ¬ Marked P {x}) :
    ∀ᶠ z in 𝓝 x, W P c z = W P c x := by
  have h : ∀ i ∈ east P c, ¬ Along i.1 i.2 x := by
    intro i hi ha
    apply hx
    intro y hy
    obtain rfl := mem_singleton.mp hy
    have hc := (mem_east.mp hi).1
    exact ⟨_,hc.1,.inr ⟨_,hc,ha⟩⟩
  simpa only [sum_const_zero,add_zero] using near_count x
    (fun _ _ => (0 : Ink P c)) (by
      intro i hi
      simp only [add_zero]
      exact near_piece hi (h i hi))

theorem piece_interior (he : e ∈ east P c) (hi : Interior e.1 e.2 x) :
    piece P c e x = 0 := by
  simp [piece,hit,(interior_line he hi).2.2]

theorem near_cut (he : e ∈ east P c) (hi : Interior e.1 e.2 x) :
    ∀ᶠ z in 𝓝 x, W P c z = W P c x + piece P c e z := by
  let f := fun i z => if i = e then piece P c i z else 0
  have h : ∀ i ∈ east P c, ∀ᶠ z in 𝓝 x,
      piece P c i z + corr P c i x z i.1 =
        piece P c i x + f i z + corr P c i x z i.2 := by
    intro i hj
    by_cases h : i = e
    · subst i
      obtain ⟨ha,hb,_⟩ := interior_line he hi
      exact Eventually.of_forall fun z => by
        simp [corr,turn,ha.ne,hb.ne',piece_interior he hi,f]
    simp only [f,ite_eq_right h,add_zero]
    exact near_piece hj fun ha => h (east_unique he hi hj ha)
  simpa only [f,sum_ite_eq',ite_eq_left he] using near_count x f h

theorem Good.nonincident (hc : Good P c) (hp : p ∈ P) (he : e ∈ east P c)
    (ha : e.1 ≠ p) (hb : e.2 ≠ p) :
    ∀ᶠ z in 𝓝 p, piece P c e z = piece P c e p := by
  have h := (mem_east.mp he).1
  have hx : ¬ Along e.1 e.2 p := by
    intro hh
    rcases along_cases hh with eq|eq|hi
    · exact ha eq.symm
    · exact hb eq.symm
    exact h.interior_out hi hp
  have h₁ : coord c e.1 ≠ coord c p := fun heq => ha (hc h.1 hp heq)
  have h₂ : coord c e.2 ≠ coord c p := fun heq => hb (hc h.2.1 hp heq)
  simpa [corr,turn,h₁,h₂] using near_piece he hx

end GP.Sweep
end

/- GP.Segment -/

/-! Propagation along an open edge and approximation at its endpoints. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Sweep
open K Motion

variable {P : Finset ℂ} {e : Edge} {c : ℝ} {x : ℂ}

theorem segment_const {D : Type*} {f : ℂ → D}
    (h : ∀ y, Interior e.1 e.2 y → ∀ᶠ z in 𝓝 y, Interior e.1 e.2 z → f z = f y)
    (hi : Interior e.1 e.2 x) : f x = f (mid e) := by
  obtain ⟨t,ht,ht',rfl⟩ := hi
  refine (isPreconnected_Ioo (a:=(0:ℝ)) (b:=1)).induction₂'
    (fun r s => f (pt e r) = f (pt e s)) ?_
    (fun _ _ _ _ _ _ ab bc => ab.trans bc) ⟨ht,ht'⟩ (y:=1/2) (by constructor <;> norm_num)
  intro r hr
  have hn := (pt_cont e).tendsto r |>.eventually (h _ (pt_open e hr))
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hm
  exact ⟨(hs (pt_open e hm)).symm,hs (pt_open e hm)⟩

theorem approach (e : Edge) (hx : e.1=x ∨ e.2=x) {Q : ℂ → Prop}
    (hq : ∀ᶠ z in 𝓝 x, Q z) : ∃ z, Interior e.1 e.2 z ∧ Q z := by
  have he : ∃ t ∈ Set.Icc (0:ℝ) 1, pt e t = x := by
    rcases hx with ha|ha
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,(pt_zero e).trans ha⟩
    exact ⟨1,⟨zero_le_one,le_rfl⟩,(pt_one e).trans ha⟩
  obtain ⟨t,ht,rfl⟩ := he
  rw [← closure_Ioo zero_ne_one,mem_closure_iff_frequently] at ht
  obtain ⟨r,hr,h⟩ := (ht.and_eventually (((pt_cont e).tendsto t).eventually hq)).exists
  exact ⟨_,pt_open e hr,h⟩

theorem below_eq (he : e ∈ east P c) (hi : Interior e.1 e.2 x) :
    W P c x = below P c e := by
  apply segment_const (e:=e) _ hi
  intro y hy
  filter_upwards [near_cut he hy] with z hz
  intro h
  rwa [piece_interior he h,add_zero] at hz

theorem near_sides (he : e ∈ east P c) (hi : Interior e.1 e.2 x) :
    ∀ᶠ z in 𝓝 x, W P c z = below P c e ∨ W P c z = above P c e := by
  filter_upwards [near_cut he hi] with z hz
  rw [hz,below_eq he hi,above,piece]
  split
  · exact .inr rfl
  · exact .inl (add_zero _)

theorem free_segment (c : ℝ) (h : ∀ y, Interior e.1 e.2 y → ¬ Marked P {y})
    (hi : Interior e.1 e.2 x) : W P c x = W P c (mid e) := by
  apply segment_const (e:=e) _ hi
  intro y hy
  filter_upwards [near_free c (h _ hy)] with z hz
  exact fun _ => hz

end GP.Sweep
end

/- GP.Prefix -/

/-! Finite ordered fans. The same telescoping identity supplies balance
and propagation across successive sectors. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.Sweep

def earlier (S : Finset Edge) (m : Edge → ℝ) (i : Edge) :=
  S.filter fun j => m j < m i

def Initial (S : Finset Edge) (m : Edge → ℝ) (T : Finset Edge) : Prop :=
  T ⊆ S ∧ ∀ i ∈ T, ∀ j ∈ S, m j < m i → j ∈ T

variable {D : Type*} [AddCommGroup D]
  {S T : Finset Edge} {m : Edge → ℝ} {e : Edge}

def pre (S : Finset Edge) (m : Edge → ℝ) (w : Edge → D) (B : D) (i : Edge) :=
  B + ∑ j ∈ earlier S m i, w j

def post (S : Finset Edge) (m : Edge → ℝ) (w : Edge → D) (B : D) (i : Edge) :=
  pre S m w B i + w i

theorem initial_self (S : Finset Edge) (m : Edge → ℝ) : Initial S m S :=
  ⟨Subset.rfl, fun _ _ _ h _ => h⟩

theorem initial_earlier (S : Finset Edge) (m : Edge → ℝ) (i : Edge) :
    Initial S m (earlier S m i) :=
  ⟨filter_subset _ _,fun _ hk _ hj hl => mem_filter.mpr ⟨hj,hl.trans (mem_filter.mp hk).2⟩⟩

theorem Initial.erase_top (ht : Initial S m T) (hm : Set.InjOn m S)
    (he : e ∈ T) (hmax : ∀ i ∈ T, m i ≤ m e) :
    T.erase e = earlier S m e := by
  ext i
  rw [mem_erase,earlier,mem_filter]
  refine ⟨fun h => ⟨ht.1 h.2,(hmax i h.2).lt_of_ne ?_⟩,
    fun h => ⟨fun eq => h.2.ne (congrArg m eq),ht.2 e he i h.1 h.2⟩⟩
  exact fun eq => h.1 (hm (ht.1 h.2) (ht.1 he) eq)

theorem Initial.top_sum (ht : Initial S m T) (hm : Set.InjOn m S)
    (he : e ∈ T) (hmax : ∀ i ∈ T, m i ≤ m e) (w : Edge → D) (B : D) :
    B + ∑ i ∈ T, w i = post S m w B e := by
  rw [post,pre,← ht.erase_top hm he hmax,add_assoc,sum_erase_add _ _ he]

theorem Initial.telescopes (ht : Initial S m T) (hm : Set.InjOn m S)
    (w : Edge → D) (B : D) (g : D → ℤ) :
    ∑ i ∈ T, (g (post S m w B i) - g (pre S m w B i)) =
      g (B + ∑ i ∈ T, w i) - g B := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · subst T; simp
    obtain ⟨i,hi,hmax⟩ := T.exists_max_image m h
    have hi' := ht.erase_top hm hi hmax
    have hh := ih _ (erase_ssubset hi) (by rw [hi']; exact initial_earlier ..)
    rw [← sum_erase_add _ (fun j => g (post S m w B j) - g (pre S m w B j)) hi,
      hh,ht.top_sum hm hi hmax,hi']
    change g (pre S m w B i) - g B + (g (post S m w B i) - g (pre S m w B i)) = _
    abel

theorem pre_iff (hm : Set.InjOn m S) (w : Edge → D) (B : D) (Q : D → Prop)
    (hQ : ∀ i ∈ S, Q (post S m w B i) ↔ Q (pre S m w B i)) (e : Edge) :
    Q (pre S m w B e) ↔ Q B := by
  let g := fun d => if Q d then (1:ℤ) else 0
  have he := (initial_earlier S m e).telescopes hm w B g
  have hz : ∑ i ∈ earlier S m e, (g (post S m w B i) - g (pre S m w B i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [g,hQ i (mem_filter.mp hi).1,sub_self]
  have hh : g (pre S m w B e) = g B := sub_eq_zero.mp (he.symm.trans hz)
  by_cases h : Q B <;> simp [g,h] at hh ⊢ <;> exact hh

theorem pre_min (h : S.Nonempty) (m : Edge → ℝ) (w : Edge → D) (B : D) :
    ∃ i ∈ S, pre S m w B i = B := by
  obtain ⟨i,hi,hm⟩ := S.exists_min_image m h
  have h₀ : earlier S m i = ∅ := by
    ext j
    simp [earlier]
    exact fun hj => hm _ hj
  exact ⟨i,hi,by simp [pre,h₀]⟩

end GP.Sweep
end

/- GP.Vertex -/

/-! At a vertex, all nonincident contributions stabilize. The remaining
summands are exactly the edges on one side below the moving point. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Sweep
open K Motion

def passed (c : ℝ) (z : ℂ) (S : Finset Edge) :=
  S.filter fun e => line c e z < z.im

variable {P : Finset ℂ} {e : Edge} {c : ℝ} {p : ℂ}

theorem Good.near_term (hc : Good P c) (hp : p ∈ P) (he : e ∈ east P c) :
    ∀ᶠ z in 𝓝 p, piece P c e z = piece P c e p +
      if coord c z < coord c p then
        if e.2=p ∧ line c e z < z.im then wt P c e else 0
      else
        if e.1=p ∧ line c e z < z.im then wt P c e else 0 := by
  have h := (mem_east.mp he).2
  have hn := (mem_east.mp he).1.ne
  by_cases ha : e.1=p
  · subst p
    filter_upwards [near_lt h] with z hz
    by_cases h' : coord c z < coord c e.1
    · simp [piece,hit,h',hn.symm,not_le.mpr h']
    simp [piece,hit,h',le_of_not_gt h',hz]
  by_cases hb : e.2=p
  · subst p
    filter_upwards [near_gt h] with z hz
    by_cases h' : coord c z < coord c e.2 <;> simp [piece,hit,h',hz.le,hn]
  filter_upwards [hc.nonincident hp he ha hb] with z hz
  simp [ha,hb,hz]

theorem sum_side (A : Finset Edge) (b : Edge → Prop) [DecidablePred b] (z : ℂ)
    (P : Finset ℂ) (c : ℝ) :
    ∑ i ∈ A, (if b i ∧ line c i z < z.im then wt P c i else 0) =
      ∑ i ∈ passed c z (A.filter b), wt P c i := by
  rw [passed,filter_filter,sum_filter]

theorem Good.near_vertex (hc : Good P c) (hp : p ∈ P) :
    ∀ᶠ z in 𝓝 p, W P c z = W P c p +
      if coord c z < coord c p then ∑ i ∈ passed c z (ins (east P c) p), wt P c i
      else ∑ i ∈ passed c z (outs (east P c) p), wt P c i := by
  have h := (east P c).eventually_all.mpr (fun i hi => hc.near_term hp hi)
  filter_upwards [h] with z hz
  have hs := sum_congr (s₁:=east P c) rfl hz
  unfold W
  rw [hs,sum_add_distrib,sum_ite_irrel,sum_side,sum_side]
  rfl

theorem out_line (he : e ∈ outs (east P c) p) (z : ℂ) :
    line c e z = p.im + slope c e * (coord c z - coord c p) := by
  rw [line,(mem_outs.mp he).2]

def revSlope (c : ℝ) (e : Edge) : ℝ := -slope c e

theorem in_line (he : e ∈ ins (east P c) p) (z : ℂ) :
    line c e z = p.im + revSlope c e * (coord c p - coord c z) := by
  obtain ⟨hi,ha⟩ := mem_ins.mp he
  rw [line_alt hi,ha,revSlope,neg_mul,← mul_neg,neg_sub]

theorem out_end {i j : Edge} (hi : i ∈ outs (east P c) p) (hj : j ∈ outs (east P c) p)
    (hs : slope c i = slope c j) : coord c j.2 ≤ coord c i.2 := by
  by_contra! h
  have hi' := (mem_outs.mp hi).1
  have hj' := (mem_outs.mp hj).1
  have hl : coord c j.1 < coord c i.2 := by
    rw [(mem_outs.mp hj).2,← (mem_outs.mp hi).2]
    exact (mem_east.mp hi').2
  have hy : line c j i.2 = i.2.im := by
    rw [out_line hj,← hs,← out_line hi,line_right hi']
  exact (mem_east.mp hj').1.interior_out (interior_test hj' hl h hy) (mem_east.mp hi').1.2.1

theorem in_end {i j : Edge} (hi : i ∈ ins (east P c) p) (hj : j ∈ ins (east P c) p)
    (hs : revSlope c i = revSlope c j) : coord c i.1 ≤ coord c j.1 := by
  by_contra! h
  have hi' := (mem_ins.mp hi).1
  have hj' := (mem_ins.mp hj).1
  have hr : coord c i.1 < coord c j.2 := by
    rw [(mem_ins.mp hj).2,← (mem_ins.mp hi).2]
    exact (mem_east.mp hi').2
  have hy : line c j i.1 = i.1.im := by
    rw [in_line hj,← hs,← in_line hi,line_left]
  exact (mem_east.mp hj').1.interior_out (interior_test hj' h hr hy) (mem_east.mp hi').1.1

theorem Good.out_inj (hc : Good P c) (p : ℂ) :
    Set.InjOn (slope c) (outs (east P c) p) := by
  intro i hi j hj he
  exact Prod.ext ((mem_outs.mp hi).2.trans (mem_outs.mp hj).2.symm)
    (hc (mem_east.mp (mem_outs.mp hi).1).1.2.1 (mem_east.mp (mem_outs.mp hj).1).1.2.1
      (le_antisymm (out_end hj hi he.symm) (out_end hi hj he)))

theorem Good.in_inj (hc : Good P c) (p : ℂ) :
    Set.InjOn (revSlope c) (ins (east P c) p) := by
  intro i hi j hj he
  exact Prod.ext (hc (mem_east.mp (mem_ins.mp hi).1).1.1
      (mem_east.mp (mem_ins.mp hj).1).1.1
      (le_antisymm (in_end hi hj he) (in_end hj hi he.symm)))
    ((mem_ins.mp hi).2.trans (mem_ins.mp hj).2.symm)

end GP.Sweep
end

/- GP.Sectors -/

/-! Strict slope prefixes at the two endpoints of a carrier. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Sweep
open K Motion

variable {P : Finset ℂ} {e : Edge} {c b d : ℝ} {p z : ℂ}
  {S : Finset Edge} {m : Edge → ℝ}

theorem passed_initial (h : ∀ i ∈ S, line c i z = b + m i * d) (hd : 0 ≤ d) :
    Initial S m (passed c z S) := by
  refine ⟨filter_subset _ _,?_⟩
  intro i hi j hj hji
  obtain ⟨hi',hiz⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hj,lt_of_le_of_lt ?_ hiz⟩
  rw [h j hj,h i hi']
  exact add_le_add_right (mul_le_mul_of_nonneg_right hji.le hd) _

theorem passed_on (h : ∀ i ∈ S, line c i z = b + m i * d) (hd : 0 < d)
    (he : e ∈ S) (hy : line c e z = z.im) :
    passed c z S = earlier S m e := by
  ext j
  simp only [passed,earlier,mem_filter]
  refine and_congr_right fun hj => ?_
  rw [← hy,h j hj,h e he,add_lt_add_iff_left,mul_lt_mul_iff_of_pos_right hd]

theorem Good.out_pre (hc : Good P c) (hp : p ∈ P) (he : e ∈ outs (east P c) p) :
    below P c e = pre (outs (east P c) p) (slope c) (wt P c) (W P c p) e := by
  obtain ⟨he',ha⟩ := mem_outs.mp he
  obtain ⟨z,hi,hz⟩ := approach e (.inl ha) (hc.near_vertex hp)
  obtain ⟨hd,_,hy⟩ := interior_line he' hi
  rw [ha] at hd
  have h := passed_on (fun _ hj => out_line hj z) (sub_pos.mpr hd) he hy
  rw [ite_eq_right (not_lt.mpr hd.le),h,below_eq he' hi] at hz
  exact hz

theorem Good.in_pre (hc : Good P c) (hp : p ∈ P) (he : e ∈ ins (east P c) p) :
    below P c e = pre (ins (east P c) p) (revSlope c) (wt P c) (W P c p) e := by
  obtain ⟨he',ha⟩ := mem_ins.mp he
  obtain ⟨z,hi,hz⟩ := approach e (.inr ha) (hc.near_vertex hp)
  obtain ⟨_,hd,hy⟩ := interior_line he' hi
  rw [ha] at hd
  have h := passed_on (fun _ hj => in_line hj z) (sub_pos.mpr hd) he hy
  rw [ite_eq_left hd,h,below_eq he' hi] at hz
  exact hz

theorem Good.out_post (hc : Good P c) (hp : p ∈ P) (he : e ∈ outs (east P c) p) :
    above P c e = post (outs (east P c) p) (slope c) (wt P c) (W P c p) e := by
  rw [above,post,hc.out_pre hp he]

theorem Good.in_post (hc : Good P c) (hp : p ∈ P) (he : e ∈ ins (east P c) p) :
    above P c e = post (ins (east P c) p) (revSlope c) (wt P c) (W P c p) e := by
  rw [above,post,hc.in_pre hp he]

def Seen (P : Finset ℂ) (c : ℝ) (p : ℂ) (s : Ink P c) :=
  ∃ i ∈ rays P p, tag P c i = s ∨ tag P c i.swap = s

theorem seen_out (he : e ∈ outs (east P c) p) :
    Seen P c p (below P c e) ∧ Seen P c p (above P c e) := by
  obtain ⟨ha,hb⟩ := mem_outs.mp he
  have hr : e ∈ rays P p := mem_filter.mpr ⟨(mem_filter.mp ha).1,hb⟩
  exact ⟨⟨e,hr,.inr (tag_west ha)⟩,⟨e,hr,.inl (tag_east ha)⟩⟩

theorem seen_in (he : e ∈ ins (east P c) p) :
    Seen P c p (below P c e) ∧ Seen P c p (above P c e) := by
  obtain ⟨ha,hb⟩ := mem_ins.mp he
  have hr : e.swap ∈ rays P p := mem_filter.mpr ⟨swap_H (mem_filter.mp ha).1,hb⟩
  exact ⟨⟨_,hr,.inl (tag_west ha)⟩,⟨_,hr,.inr (by rw [Prod.swap_swap,tag_east ha])⟩⟩

theorem Good.seen_base (hc : Good P c) (hn : 2 ≤ P.card) (hp : p ∈ P) :
    Seen P c p (W P c p) := by
  obtain ⟨i,hi⟩ := rays_nonempty hn hp
  rw [hc.rays_eq] at hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨j,hj,he⟩ := pre_min ⟨_,h⟩ (slope c) (wt P c) (W P c p)
    rw [← hc.out_pre hp hj] at he
    exact he ▸ (seen_out hj).1
  obtain ⟨k,hk,_⟩ := mem_image.mp h
  obtain ⟨j,hj,he⟩ := pre_min ⟨_,hk⟩ (revSlope c) (wt P c) (W P c p)
  rw [← hc.in_pre hp hj] at he
  exact he ▸ (seen_in hj).1

theorem Good.near_seen (hc : Good P c) (hn : 2 ≤ P.card) (hp : p ∈ P) :
    ∀ᶠ z in 𝓝 p, Seen P c p (W P c z) := by
  filter_upwards [hc.near_vertex hp] with z hz
  rw [hz]
  split
  next hd =>
    have h := passed_initial (fun _ hi => in_line (P:=P) (p:=p) hi z)
      (sub_nonneg.mpr hd.le)
    rcases (passed c z (ins (east P c) p)).eq_empty_or_nonempty with h₀|h₀
    · rw [h₀,sum_empty,add_zero]
      exact hc.seen_base hn hp
    obtain ⟨j,hj,hmax⟩ := exists_max_image _ (revSlope c) h₀
    rw [h.top_sum (hc.in_inj p) hj hmax,← hc.in_post hp (h.1 hj)]
    exact (seen_in (h.1 hj)).2
  next hd =>
    have h := passed_initial (fun _ hi => out_line (P:=P) (p:=p) hi z)
      (sub_nonneg.mpr (le_of_not_gt hd))
    rcases (passed c z (outs (east P c) p)).eq_empty_or_nonempty with h₀|h₀
    · rw [h₀,sum_empty,add_zero]
      exact hc.seen_base hn hp
    obtain ⟨j,hj,hmax⟩ := exists_max_image _ (slope c) h₀
    rw [h.top_sum (hc.out_inj p) hj hmax,← hc.out_post hp (h.1 hj)]
    exact (seen_out (h.1 hj)).2

end GP.Sweep
end

/- GP.Fan -/

/-! Cancelling endpoint variations, and constancy of predicates under
passage from one sector to the next. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.Sweep

variable {P : Finset ℂ} {e : Edge} {c : ℝ} {p : ℂ}

theorem fan_sum {S : Finset Edge} {m : Edge → ℝ} (hs : S ⊆ east P c)
    (hm : Set.InjOn m S) (B : Ink P c)
    (hl : ∀ i ∈ S, below P c i = pre S m (wt P c) B i) (g : Ink P c → ℤ) :
    (∑ i ∈ S, (g (tag P c i) - g (tag P c i.swap))) =
      g (B + ∑ i ∈ S, wt P c i) - g B := by
  rw [← (initial_self S m).telescopes hm (wt P c) B g]
  apply sum_congr rfl
  intro i hi
  rw [tag_east (hs hi),tag_west (hs hi),above,hl i hi,post]

theorem Good.balance (hc : Good P c) (hp : p ∈ P) (g : Ink P c → ℤ) :
    (∑ i ∈ rays P p, g (tag P c i)) = ∑ i ∈ rays P p, g (tag P c i.swap) := by
  have h₁ : outs (east P c) p ⊆ east P c := filter_subset _ _
  have h₂ : ins (east P c) p ⊆ east P c := filter_subset _ _
  let d := fun i : Edge => g (tag P c i) - g (tag P c i.swap)
  have he : ∑ i ∈ outs (east P c) p, d i = ∑ i ∈ ins (east P c) p, d i := by
    unfold d
    rw [fan_sum h₁ (hc.out_inj p) (W P c p) (fun _ h => hc.out_pre hp h) g,
      fan_sum h₂ (hc.in_inj p) (W P c p) (fun _ h => hc.in_pre hp h) g,
      show ∑ i ∈ outs (east P c) p, wt P c i =
        ∑ i ∈ ins (east P c) p, wt P c i from flux_balance _ hp]
  have hd : ∀ i, d i.swap = - d i := by intro i; simp [d]
  rw [← sub_eq_zero,← sum_sub_distrib]
  change ∑ i ∈ rays P p, d i = 0
  rw [hc.rays_eq,sum_union (opposite_disjoint h₁ h₂),sum_image swap_injective.injOn,he]
  simp only [hd,sum_neg_distrib,add_neg_cancel]

theorem fan_iff {S : Finset Edge} {m : Edge → ℝ} (hs : S ⊆ east P c)
    (hm : Set.InjOn m S) (B : Ink P c)
    (hl : ∀ i ∈ S, below P c i = pre S m (wt P c) B i)
    (Q : Ink P c → Prop) (hq : ∀ i ∈ S, Q (tag P c i) ↔ Q (tag P c i.swap)) (he : e ∈ S) :
    Q (tag P c e.swap) ↔ Q B := by
  rw [tag_west (hs he),hl e he]
  refine pre_iff hm _ _ _ ?_ _
  intro i hi
  have h := hq i hi
  rw [tag_east (hs hi),tag_west (hs hi),above,hl i hi] at h
  exact h

theorem Good.fan (hc : Good P c) (hp : p ∈ P) (Q : Ink P c → Prop)
    (hq : ∀ i ∈ rays P p, Q (tag P c i) ↔ Q (tag P c i.swap)) :
    ∀ i ∈ rays P p, ∀ j ∈ rays P p, Q (tag P c i) ↔ Q (tag P c j) := by
  rw [hc.rays_eq] at hq ⊢
  have h : ∀ i ∈ outs (east P c) p, Q (tag P c i) ↔ Q (tag P c i.swap) :=
    fun _ hi => hq _ (mem_union_left _ hi)
  have h' : ∀ i ∈ ins (east P c) p, Q (tag P c i) ↔ Q (tag P c i.swap) := by
    intro i hi
    have hi' := hq i.swap (mem_union_right _ (mem_image_of_mem _ hi))
    rwa [Prod.swap_swap,iff_comm] at hi'
  have hu : ∀ i ∈ outs (east P c) p ∪ (ins (east P c) p).image Prod.swap,
      Q (tag P c i) ↔ Q (W P c p) := by
    intro i hi
    rcases mem_union.mp hi with h₁|h₂
    · exact (h i h₁).trans (fan_iff (filter_subset _ _) (hc.out_inj p) _
        (fun _ ha => hc.out_pre hp ha) Q h h₁)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h₂
    exact fan_iff (filter_subset _ _) (hc.in_inj p) _ (fun _ ha => hc.in_pre hp ha) Q h' hj
  exact fun _ hi _ hj => (hu _ hi).trans (hu _ hj).symm

end GP.Sweep
end

/- GP.CommonFace -/

/-! A clear spanning tree approaches all its leaves with one and the same
label. A true foot of a leaf sees that label at the corresponding vertex. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace GP.Sweep
open K Motion

variable {P X : Finset ℂ} {E : Finset Edge} {e i : Edge} {c : ℝ} {p x : ℂ}

theorem inner_label (h : Clear P X E) (c : ℝ) (hx : x ∉ X) (he : e ∈ starAt E x) :
    W P c (mid e) = W P c x := by
  obtain ⟨he',hs⟩ := mem_star.mp he
  have hv : x ∈ vertices E := by
    rcases hs with rfl|rfl
    · exact vert_left he'
    exact vert_right he'
  obtain ⟨z,hi,hz⟩ := approach e hs (near_free c (h.inner x (mem_sdiff.mpr ⟨hv,hx⟩)))
  exact (free_segment c (h.openEdge e he') hi).symm.trans hz

theorem star_label (h : Clear P X E) (c : ℝ) (he : e ∈ starAt E x)
    (hi : i ∈ starAt E x) : W P c (mid e) = W P c (mid i) := by
  by_cases hx : x ∈ X
  · rw [card_le_one.mp (h.leaves x hx) _ he _ hi]
  exact (inner_label h c hx he).trans (inner_label h c hx hi).symm

theorem common_label (h : Clear P X E) (hs : Reduced X E) (hn : 2 ≤ X.card) (c : ℝ) :
    ∃ s : Ink P c, ∀ x ∈ X, ∃ᶠ z in 𝓝 x, W P c z = s := by
  have hx : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hx
  obtain ⟨e,he⟩ := star_nonempty (hs.core.realized hn ha)
  let s := W P c (mid e)
  let B := fun y => ∃ j ∈ starAt E y, W P c (mid j) = s
  have hb : ∀ y, ∀ i ∈ starAt E y, B y ↔ W P c (mid i) = s := by
    intro y i hi
    refine ⟨?_,fun hh => ⟨i,hi,hh⟩⟩
    rintro ⟨j,hj,hj'⟩
    exact (star_label h c hi hj).trans hj'
  have hi : ∀ i ∈ E, B i.1 ↔ B i.2 := fun i hi =>
    (hb i.1 i (mem_star.mpr ⟨hi,.inl rfl⟩)).trans
      (hb i.2 i (mem_star.mpr ⟨hi,.inr rfl⟩)).symm
  refine ⟨s,?_⟩
  intro y hy
  have hj := hs.core.spans ⟨a,ha⟩ a (mem_union_left _ ha) y (mem_union_left _ hy)
  obtain ⟨i,hi',hl⟩ := (hj B hi).mp ⟨_,he,rfl⟩
  obtain ⟨hi'',hs'⟩ := mem_star.mp hi'
  intro hw
  obtain ⟨z,hz,hz'⟩ := approach i hs' hw
  exact hz' ((free_segment c (h.openEdge i hi'') hz).trans hl)

theorem Good.near_foot (hc : Good P c) (hn : 2 ≤ P.card) (hf : TrueFoot P x p) :
    ∀ᶠ z in 𝓝 x, Seen P c p (W P c z) := by
  rcases hf.2 with rfl|⟨q,hq,hi⟩
  · exact hc.near_seen hn hf.1
  rcases hc.rep.2 p q hq with he|he
  · have hb := seen_out (e:=(p,q)) (p:=p) (mem_outs.mpr ⟨he,rfl⟩)
    filter_upwards [near_sides he hi] with z hz
    rcases hz with h|h <;> rw [h]
    · exact hb.1
    exact hb.2
  have hb := seen_in (e:=(q,p)) (p:=p) (mem_ins.mpr ⟨he,rfl⟩)
  filter_upwards [near_sides he hi.symm] with z hz
  rcases hz with h|h <;> rw [h]
  · exact hb.1
  exact hb.2

theorem Good.atlas (hc : Good P c) (hn : 2 ≤ P.card) (hm : 2 ≤ X.card)
    (h : Clear P X E) (hs : Reduced X E) (hf : Covered P X) :
    ∃ s, FaceAtlas P (east P c) (tag P c) s := by
  obtain ⟨s,hu⟩ := common_label h hs hm c
  refine ⟨s,hn,hc.rep,H_spans P,hc.double,
    label_count hc.rep.1 (card_pos.mp (by omega)) _ (fun _ hi => tag_jump hi) _,
    fun _ hp => hc.balance hp,fun _ hp => hc.fan hp,?_⟩
  intro p hp
  obtain ⟨x,hx,hf',_⟩ := hf p hp
  obtain ⟨z,hz,hw⟩ := ((hu x hx).and_eventually (hc.near_foot hn hf')).exists
  exact hz ▸ hw

end GP.Sweep
end

/- GP.SmallPlane -/

/-! If there are just two marks, there is at most one open mark. Its
two endpoints and the other mark account for all covered vertices. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.Sweep
open Motion

variable {P X : Finset ℂ} {c : ℝ}

theorem small_cover (hm : X.card = 2) (hk : (X \ P).card ≤ 1)
    (h : Marked P X) (hf : Covered P X) : P.card ≤ 3 := by
  rcases (X \ P).eq_empty_or_nonempty with he|he
  · have hs : P ⊆ X := by
      intro p hp
      obtain ⟨x,hx,ht,_⟩ := hf _ hp
      have hp' : x ∈ P := by
        by_contra hh
        have hh' := mem_sdiff.mpr ⟨hx,hh⟩
        rw [he] at hh'
        simp at hh'
      rw [ht.at_mem hp']
      exact hx
    exact (card_le_card hs).trans (by omega)
  obtain ⟨y,hy⟩ := he
  obtain ⟨f,hf'⟩ := h.tracks
  obtain ⟨hc,hi⟩ := hf' y hy
  have hs : P ⊆ insert (f y).1 (insert (f y).2 (X.erase y)) := by
    intro p hp
    obtain ⟨x,hx,ht,_⟩ := hf _ hp
    by_cases he : x = y
    · subst x
      rcases ht.at_open hc hi with ha|ha
      · exact mem_insert.mpr (.inl ha)
      exact mem_insert_of_mem (mem_insert.mpr (.inl ha))
    have hp' : x ∈ P := by
      by_contra hh
      exact he (card_le_one.mp hk _ (mem_sdiff.mpr ⟨hx,hh⟩) _ hy)
    rw [ht.at_mem hp']
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨he,hx⟩))
  have h₁ := card_le_card hs
  have h₂ := card_insert_le (f y).1 (insert (f y).2 (X.erase y))
  have h₃ := card_insert_le (f y).2 (X.erase y)
  have h₄ := card_erase_of_mem (mem_sdiff.mp hy).1
  omega

theorem full_triangles (hn : 2 ≤ P.card) (h : H P = P.offDiag) : Triangulated P := by
  obtain ⟨a,b,hc,_⟩ := top_carrier hn
  refine ⟨a,b,hc,?_⟩
  intro C ha hb step p hp
  by_cases h₁ : a=p
  · exact h₁ ▸ ha
  by_cases h₂ : b=p
  · exact h₂ ▸ hb
  refine step _ _ _ ha hb hc ?_ ?_
  · apply (mem_H (a:=(a,p))).mp
    rw [h]
    exact mem_offDiag.mpr ⟨hc.1,hp,h₁⟩
  apply (mem_H (a:=(b,p))).mp
  rw [h]
  exact mem_offDiag.mpr ⟨hc.2.1,hp,h₂⟩

theorem Good.small (hc : Good P c) (hn : 2 ≤ P.card) (hu : P.card ≤ 3) :
    (east P c).card + 3 ≤ 2*P.card ∧
    ((east P c).card + 3 = 2*P.card → Triangulated P) := by
  have hs : H P ⊆ P.offDiag := by
    intro i hi
    have hh := mem_H.mp hi
    exact mem_offDiag.mpr ⟨hh.1,hh.2.1,hh.ne⟩
  have he : P.offDiag.card + 6 = 4*P.card := by
    rw [offDiag_card]
    have hh : P.card = 2 ∨ P.card = 3 := by omega
    rcases hh with h|h <;> rw [h]
  have hd := hc.double
  have h := card_le_card hs
  refine ⟨by omega,fun hh => full_triangles hn (eq_of_subset_of_card_le hs (by omega))⟩

end GP.Sweep
end

/- GP.FaceBalance -/

/-! Balance of labels and propagation through the fan at a vertex. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.FaceAtlas
open K Motion

variable {D : Type} {P : Finset ℂ} {A : Finset Edge} {tag : Edge → D} {s d : D}
  {p q : ℂ} {i j : Edge}

/-- The oriented edges carrying one given label on their left. -/
def darts (P : Finset ℂ) (tag : Edge → D) (d : D) :=
  (H P).filter (fun i => tag i = d)

/-- The rays starting at p with label d on their left. -/
def outgoing (P : Finset ℂ) (tag : Edge → D) (d : D) (p : ℂ) :=
  (rays P p).filter (fun i => tag i = d)

/-- Incoming edges are indexed by their reversed rays, still starting at p. -/
def incoming (P : Finset ℂ) (tag : Edge → D) (d : D) (p : ℂ) :=
  (rays P p).filter (fun i => tag i.swap = d)

theorem dart_iff : i ∈ darts P tag d ↔ i ∈ H P ∧ tag i = d := mem_filter

theorem ray_iff : i ∈ rays P p ↔ i ∈ H P ∧ i.1=p := mem_filter

theorem out_iff : i ∈ outgoing P tag d p ↔ i ∈ rays P p ∧ tag i=d := mem_filter

theorem in_iff : i ∈ incoming P tag d p ↔ i ∈ rays P p ∧ tag i.swap=d := mem_filter

theorem rev_mem (hi : i ∈ H P) : i.swap ∈ H P := mem_H.mpr (mem_H.mp hi).symm

theorem out_own (hi : i ∈ darts P tag d) : i ∈ outgoing P tag d i.1 :=
  out_iff.mpr ⟨ray_iff.mpr ⟨(dart_iff.mp hi).1,rfl⟩,(dart_iff.mp hi).2⟩

theorem in_own (hi : i ∈ darts P tag d) : i.swap ∈ incoming P tag d i.2 :=
  in_iff.mpr ⟨ray_iff.mpr ⟨rev_mem (dart_iff.mp hi).1,rfl⟩,
    by rw [Prod.swap_swap]; exact (dart_iff.mp hi).2⟩

theorem equal_counts (h : FaceAtlas P A tag s) (hp : p ∈ P) (d : D) :
    (outgoing P tag d p).card = (incoming P tag d p).card := by
  have hh := h.balance p hp (fun t => if t=d then 1 else 0)
  rw [sum_boole,sum_boole] at hh
  exact_mod_cast hh

theorem exists_out_iff (h : FaceAtlas P A tag s) (hp : p ∈ P) (d : D) :
    (outgoing P tag d p).Nonempty ↔ (incoming P tag d p).Nonempty := by
  rw [← card_pos,← card_pos,h.equal_counts hp d]

theorem next_dart (h : FaceAtlas P A tag s) (hi : (p,q) ∈ darts P tag d) :
    ∃ r, (q,r) ∈ darts P tag d := by
  have hq : q ∈ P := (mem_H.mp (dart_iff.mp hi).1).2.1
  obtain ⟨e,he⟩ := (h.exists_out_iff hq d).mpr ⟨_,in_own hi⟩
  obtain ⟨he',ht⟩ := out_iff.mp he
  obtain ⟨he'',hq'⟩ := ray_iff.mp he'
  refine ⟨e.2,?_⟩
  rw [← hq']
  exact dart_iff.mpr ⟨he'',ht⟩

theorem prev_dart (h : FaceAtlas P A tag s) (hi : (p,q) ∈ darts P tag d) :
    ∃ r, (r,p) ∈ darts P tag d := by
  have hp : p ∈ P := (mem_H.mp (dart_iff.mp hi).1).1
  obtain ⟨e,he⟩ := (h.exists_out_iff hp d).mp ⟨_,out_own hi⟩
  obtain ⟨he',ht⟩ := in_iff.mp he
  obtain ⟨he'',hp'⟩ := ray_iff.mp he'
  refine ⟨e.2,?_⟩
  rw [← hp']
  exact dart_iff.mpr ⟨rev_mem he'',ht⟩

theorem special_out (h : FaceAtlas P A tag s) (hp : p ∈ P) :
    (outgoing P tag s p).Nonempty := by
  obtain ⟨e,he,ht|ht⟩ := h.touch p hp
  · exact ⟨e,out_iff.mpr ⟨he,ht⟩⟩
  exact (h.exists_out_iff hp s).mpr ⟨e,in_iff.mpr ⟨he,ht⟩⟩

theorem vertex_exists (h : FaceAtlas P A tag s) : P.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.two)

theorem special_label (h : FaceAtlas P A tag s) : s ∈ (H P).image tag := by
  obtain ⟨p,hp⟩ := h.vertex_exists
  obtain ⟨e,he⟩ := h.special_out hp
  obtain ⟨he',ht⟩ := out_iff.mp he
  exact mem_image.mpr ⟨e,(ray_iff.mp he').1,ht⟩

/-- A reversal-invariant predicate constant on each fan propagates
through the entire connected graph. -/
theorem propagate (h : FaceAtlas P A tag s) (B : Edge → Prop)
    (hr : ∀ e ∈ H P, B e ↔ B e.swap)
    (hl : ∀ x ∈ P, ∀ e ∈ rays P x, ∀ f ∈ rays P x, B e ↔ B f)
    (hi : i ∈ H P) (hj : j ∈ H P) : B i ↔ B j := by
  let Q := fun x => ∃ e ∈ rays P x, B e
  have hq : ∀ e ∈ H P, B e ↔ Q e.1 := by
    intro e he
    have hm : e ∈ rays P e.1 := ray_iff.mpr ⟨he,rfl⟩
    refine ⟨fun hb => ⟨e,hm,hb⟩,?_⟩
    rintro ⟨f,hf,hb⟩
    exact (hl _ (mem_H.mp he).1 f hf e hm).mp hb
  have hs : ∀ e ∈ H P, Q e.1 ↔ Q e.2 :=
    fun e he => (hq e he).symm.trans ((hr e he).trans (hq _ (rev_mem he)))
  have hc := h.span _ (mem_H.mp hi).1 _ (mem_H.mp hj).1
  exact (hq i hi).trans ((hc Q hs).trans (hq j hj).symm)

/-- A label different from the common one occurs on a dart whose reverse
carries a different label. Otherwise that label would fill every fan. -/
theorem separating (h : FaceAtlas P A tag s) (hd : d ∈ ((H P).image tag).erase s) :
    ∃ p q, (p,q) ∈ darts P tag d ∧ (q,p) ∉ darts P tag d := by
  obtain ⟨hne,hd'⟩ := mem_erase.mp hd
  obtain ⟨e,he,hte⟩ := mem_image.mp hd'
  obtain ⟨f,hf,htf⟩ := mem_image.mp h.special_label
  by_contra! hn
  have hrev : ∀ i ∈ H P, tag i = d → tag i.swap = d := by
    rintro ⟨a,b⟩ hi ht
    exact (dart_iff.mp (hn a b (dart_iff.mpr ⟨hi,ht⟩))).2
  have hr : ∀ i ∈ H P, tag i = d ↔ tag i.swap = d := by
    intro i hi
    refine ⟨hrev i hi,fun hh => ?_⟩
    simpa only [Prod.swap_swap] using hrev _ (rev_mem hi) hh
  have hl : ∀ x ∈ P, ∀ i ∈ rays P x, ∀ j ∈ rays P x, tag i = d ↔ tag j = d :=
    fun x hx => h.fan x hx (· = d) (fun i hi => hr i (ray_iff.mp hi).1)
  have ht := (h.propagate (fun i => tag i = d) hr hl he hf).mp hte
  exact hne (ht.symm.trans htf)

end GP.FaceAtlas
end

/- GP.FaceRows -/

/-! At least three oriented edges per ordinary label. At equality
each ordinary label gives a directed triangle. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.FaceAtlas

variable {D : Type} {P : Finset ℂ} {A : Finset Edge} {tag : Edge → D} {s d : D}
  {p q r u : ℂ}

theorem dart_carrier (hi : (p,q) ∈ darts P tag d) : Carrier P p q :=
  mem_H.mp (dart_iff.mp hi).1

theorem three_rows (h : FaceAtlas P A tag s) (hd : d ∈ ((H P).image tag).erase s) :
    ∃ p q r u : ℂ, r ≠ p ∧ r ≠ q ∧
      ({(p,q),(q,r),(u,p)} : Finset Edge).card = 3 ∧
      ({(p,q),(q,r),(u,p)} : Finset Edge) ⊆ darts P tag d := by
  obtain ⟨p,q,h₁,hne⟩ := h.separating hd
  obtain ⟨r,h₂⟩ := h.next_dart h₁
  obtain ⟨u,h₃⟩ := h.prev_dart h₁
  have hrp : r ≠ p := by rintro rfl; exact hne h₂
  have hrq : r ≠ q := (dart_carrier h₂).ne.symm
  have hpq := (dart_carrier h₁).ne
  have hpu := (dart_carrier h₃).ne.symm
  have hqu : q ≠ u := by rintro rfl; exact hne h₃
  refine ⟨p,q,r,u,hrp,hrq,?_,insert_subset h₁
    (insert_subset h₂ (singleton_subset_iff.mpr h₃))⟩
  have hne₁ : (p,q) ∉ ({(q,r),(u,p)} : Finset Edge) := by simp [hpq,hpu]
  have hne₂ : (q,r) ≠ (u,p) := fun he => hqu (congrArg Prod.fst he)
  rw [card_insert_of_notMem hne₁,card_pair hne₂]

theorem ordinary_lower (h : FaceAtlas P A tag s) (hd : d ∈ ((H P).image tag).erase s) :
    3 ≤ (darts P tag d).card := by
  obtain ⟨_,_,_,_,_,_,hh,hs⟩ := h.three_rows hd
  exact hh.ge.trans (card_le_card hs)

theorem triangle (h : FaceAtlas P A tag s) (hd : d ∈ ((H P).image tag).erase s)
    (hc : (darts P tag d).card = 3) :
    ∃ p q r, Carrier P p q ∧ Carrier P q r ∧ Carrier P r p ∧
      darts P tag d = {(p,q),(q,r),(r,p)} := by
  obtain ⟨p,q,r,u,hrp,hrq,hh,hs⟩ := h.three_rows hd
  have he := (eq_of_subset_of_card_le hs (hc.le.trans hh.ge)).symm
  have h₁ : (p,q) ∈ darts P tag d := by simp [he]
  have h₂ : (q,r) ∈ darts P tag d := by simp [he]
  have h₃ : (u,p) ∈ darts P tag d := by simp [he]
  obtain ⟨z,hz⟩ := h.next_dart h₂
  rw [he] at hz
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hz
  have hu : r=u := by
    rcases hz with hh'|hh'|hh'
    · exact (hrp hh'.1).elim
    · exact (hrq hh'.1).elim
    exact hh'.1
  subst u
  exact ⟨p,q,r,dart_carrier h₁,dart_carrier h₂,dart_carrier h₃,he⟩

theorem total_labels (h : FaceAtlas P A tag s) :
    (∑ d ∈ ((H P).image tag).erase s, (darts P tag d).card) +
      (darts P tag s).card = 2*A.card := by
  rw [sum_erase_add _ (fun d => (darts P tag d).card) h.special_label,← h.double]
  symm
  exact card_eq_sum_card_fiberwise (f:=tag) (fun _ hi => mem_image_of_mem _ hi)

theorem total_vertices (P : Finset ℂ) (tag : Edge → D) (d : D) :
    ∑ p ∈ P, (outgoing P tag d p).card = (darts P tag d).card := by
  have hm : Set.MapsTo Prod.fst (darts P tag d : Set Edge) (P : Set ℂ) := by
    intro i hi
    change i ∈ darts P tag d at hi
    change i.1 ∈ P
    exact (mem_H.mp (dart_iff.mp hi).1).1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro x _
  have he : outgoing P tag d x = (darts P tag d).filter (fun i => i.1=x) := by
    ext i
    simp only [out_iff,ray_iff,mem_filter,dart_iff]
    tauto
  rw [he]

theorem special_lower (h : FaceAtlas P A tag s) :
    P.card ≤ (darts P tag s).card := by
  rw [← total_vertices]
  calc
    _ = ∑ _ ∈ P, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun _ hp => card_pos.mpr (h.special_out hp)

theorem others_lower (h : FaceAtlas P A tag s) :
    3 * (((H P).image tag).erase s).card ≤
      ∑ d ∈ ((H P).image tag).erase s, (darts P tag d).card := by
  calc
    _ = ∑ _ ∈ ((H P).image tag).erase s, (3:ℕ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun _ hd => h.ordinary_lower hd

theorem edge_bound (h : FaceAtlas P A tag s) : A.card + 3 ≤ 2*P.card := by
  have h₁ := h.total_labels
  have h₂ := h.special_lower
  have h₃ := h.others_lower
  have h₄ := h.dim
  omega

theorem tight_counts (h : FaceAtlas P A tag s) (he : A.card + 3 = 2 * P.card) :
    (∀ p ∈ P, (outgoing P tag s p).card = 1 ∧ (incoming P tag s p).card = 1) ∧
    (∀ d ∈ ((H P).image tag).erase s, (darts P tag d).card = 3) := by
  have h₁ := h.total_labels
  have h₂ := h.special_lower
  have h₃ := h.others_lower
  have h₄ := h.dim
  constructor
  · have hs : (∑ _ ∈ P, (1:ℕ)) = ∑ p ∈ P, (outgoing P tag s p).card := by
      rw [total_vertices,sum_const,smul_eq_mul,mul_one]
      omega
    have ht : ∀ p ∈ P, (1:ℕ) ≤ (outgoing P tag s p).card :=
      fun _ hp => card_pos.mpr (h.special_out hp)
    intro p hp
    have hh := ((sum_eq_sum_iff_of_le ht).mp hs p hp).symm
    exact ⟨hh,(h.equal_counts hp s).symm.trans hh⟩
  have hs : (∑ _ ∈ ((H P).image tag).erase s, (3:ℕ)) =
      ∑ d ∈ ((H P).image tag).erase s, (darts P tag d).card := by
    rw [sum_const,smul_eq_mul]
    omega
  have ht : ∀ d ∈ ((H P).image tag).erase s, (3:ℕ) ≤ (darts P tag d).card :=
    fun _ hd => h.ordinary_lower hd
  exact fun _ hd => ((sum_eq_sum_iff_of_le ht).mp hs _ hd).symm

end GP.FaceAtlas
end

/- GP.FacePropagation -/

/-! In the equality case the common label occurs just once in each
direction at a vertex. The balance identity therefore forces agreement
also across the common label. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.FaceAtlas

variable {D : Type} {P : Finset ℂ} {A : Finset Edge} {tag : Edge → D} {s d : D}
  {p q r : ℂ} {i j : Edge}

/-- If a predicate agrees across all but at most one ray, the signed sum
of its jumps forces agreement on the last ray as well. -/
theorem last_ray (h : FaceAtlas P A tag s) (hp : p ∈ P)
    (hn : (incoming P tag s p).card ≤ 1) (Q : D → Prop)
    (hf : ∀ i ∈ rays P p, tag i.swap ≠ s → (Q (tag i) ↔ Q (tag i.swap))) :
    ∀ i ∈ rays P p, Q (tag i) ↔ Q (tag i.swap) := by
  intro i hi
  by_cases hh : tag i.swap = s
  · let g : D → ℤ := fun t => if Q t then 1 else 0
    let jump := fun e : Edge => g (tag e) - g (tag e.swap)
    have hzero : (∑ e ∈ rays P p, jump e) = 0 := by
      unfold jump
      rw [sum_sub_distrib,h.balance p hp g,sub_self]
    have hrest : ∀ j ∈ rays P p, j ≠ i → jump j = 0 := by
      intro j hj hne
      have hn' : tag j.swap ≠ s := fun hs =>
        hne (card_le_one.mp hn _ (in_iff.mpr ⟨hj,hs⟩) _ (in_iff.mpr ⟨hi,hh⟩))
      simp only [jump,g,hf j hj hn',sub_self]
    rw [sum_eq_single_of_mem i hi hrest] at hzero
    have he : g (tag i) = g (tag i.swap) := sub_eq_zero.mp hzero
    by_cases ht : Q (tag i) <;> by_cases hu : Q (tag i.swap) <;> simp [g,ht,hu] at he ⊢
  exact hf _ hi hh

/-- A symmetric predicate on darts determined by every ordinary label
is constant on every fan when the count is tight. -/
theorem fan_uniform (h : FaceAtlas P A tag s) (he : A.card + 3 = 2*P.card)
    (B : Edge → Prop) (hr : ∀ e ∈ H P, B e ↔ B e.swap)
    (hb : ∀ e ∈ H P, ∀ f ∈ H P, tag e ≠ s → tag e = tag f → (B e ↔ B f))
    (hp : p ∈ P) : ∀ i ∈ rays P p, ∀ j ∈ rays P p, B i ↔ B j := by
  obtain ⟨ho,hi⟩ := (h.tight_counts he).1 p hp
  let Q := fun t => ∃ e ∈ H P, tag e = t ∧ (t = s → e.1=p) ∧ B e
  have hq : ∀ e ∈ H P, (tag e = s → e.1=p) → (Q (tag e) ↔ B e) := by
    intro e he' hs
    constructor
    · rintro ⟨f,hf,ht,hp',hB⟩
      by_cases hte : tag e = s
      · have hmem : e ∈ outgoing P tag s p := out_iff.mpr ⟨ray_iff.mpr ⟨he',hs hte⟩,hte⟩
        have hfmem : f ∈ outgoing P tag s p :=
          out_iff.mpr ⟨ray_iff.mpr ⟨hf,hp' hte⟩,ht.trans hte⟩
        exact (card_le_one.mp ho.le _ hfmem _ hmem) ▸ hB
      exact (hb e he' f hf hte ht.symm).mpr hB
    exact fun hB => ⟨e,he',rfl,hs,hB⟩
  have hfront : ∀ e ∈ rays P p, Q (tag e) ↔ B e :=
    fun _ h' => hq _ (ray_iff.mp h').1 (fun _ => (ray_iff.mp h').2)
  have hother : ∀ e ∈ rays P p, tag e.swap ≠ s → (Q (tag e) ↔ Q (tag e.swap)) := by
    intro e h' hn
    have hE := (ray_iff.mp h').1
    have hrev := hq _ (rev_mem hE) (fun h'' => (hn h'').elim)
    exact (hfront _ h').trans ((hr _ hE).trans hrev.symm)
  have hconst := h.fan p hp Q (h.last_ray hp hi.le Q hother)
  intro e h₁ f h₂
  exact (hfront _ h₁).symm.trans ((hconst e h₁ f h₂).trans (hfront _ h₂))

/-- The same predicate propagates to every dart of the graph. -/
theorem global_uniform (h : FaceAtlas P A tag s) (he : A.card + 3 = 2*P.card)
    (B : Edge → Prop) (hr : ∀ e ∈ H P, B e ↔ B e.swap)
    (hb : ∀ e ∈ H P, ∀ f ∈ H P, tag e ≠ s → tag e = tag f → (B e ↔ B f))
    (hi : i ∈ H P) (hj : j ∈ H P) : B i ↔ B j :=
  h.propagate B hr (fun _ hp => h.fan_uniform he B hr hb hp) hi hj

end GP.FaceAtlas
end

/- GP.FaceBound -/

/-! The incidence bound and the construction of the vertex set by triangles. -/
noncomputable section
open scoped Classical
open Finset
namespace GP.FaceAtlas

variable {D : Type} {P : Finset ℂ} {A : Finset Edge} {tag : Edge → D} {s d : D}
  {p q r : ℂ} {i j : Edge}

/-- Two known endpoints of a dart force the third vertex of its
ordinary triangle, whichever dart was known at the start. -/
theorem triangle_closed (C : ℂ → Prop)
    (hs : ∀ x y z, C x → C y → Carrier P x y → Carrier P x z → Carrier P y z → C z)
    (hpq : Carrier P p q) (hqr : Carrier P q r) (hrp : Carrier P r p)
    (hi : i ∈ ({(p,q),(q,r),(r,p)} : Finset Edge)) :
    (C i.1 ∧ C i.2) ↔ C p ∧ C q ∧ C r := by
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact ⟨fun h => ⟨h.1,h.2,hs _ _ _ h.1 h.2 hpq hrp.symm hqr⟩,
      fun h => ⟨h.1,h.2.1⟩⟩
  · exact ⟨fun h => ⟨hs _ _ _ h.1 h.2 hqr hpq.symm hrp,h.1,h.2⟩,And.right⟩
  exact ⟨fun h => ⟨h.2,hs _ _ _ h.1 h.2 hrp hqr.symm hpq,h.1⟩,
    fun h => ⟨h.2.2,h.1⟩⟩

theorem generate (h : FaceAtlas P A tag s) (he : A.card + 3 = 2*P.card)
    (hi : i ∈ H P) : Generates P i.1 i.2 := by
  intro C ha hb hs
  let B := fun e : Edge => C e.1 ∧ C e.2
  have hr : ∀ e ∈ H P, B e ↔ B e.swap := fun _ _ => and_comm
  have hu : ∀ e ∈ H P, ∀ f ∈ H P, tag e ≠ s → tag e = tag f → (B e ↔ B f) := by
    intro e h₁ f h₂ ht heq
    have hd : tag e ∈ ((H P).image tag).erase s :=
      mem_erase.mpr ⟨ht,mem_image_of_mem tag h₁⟩
    obtain ⟨p,q,r,hpq,hqr,hrp,htri⟩ := h.triangle hd ((h.tight_counts he).2 _ hd)
    have h₃ : e ∈ darts P tag (tag e) := dart_iff.mpr ⟨h₁,rfl⟩
    have h₄ : f ∈ darts P tag (tag e) := dart_iff.mpr ⟨h₂,heq.symm⟩
    rw [htri] at h₃ h₄
    exact (triangle_closed C hs hpq hqr hrp h₃).trans
      (triangle_closed C hs hpq hqr hrp h₄).symm
  intro x hx
  obtain ⟨j,hj,_⟩ := h.touch x hx
  obtain ⟨hj',heq⟩ := ray_iff.mp hj
  have hB := (h.global_uniform he B hr hu hi hj').mp ⟨ha,hb⟩
  rw [← heq]
  exact hB.1

theorem bound (h : FaceAtlas P A tag s) :
    A.card + 3 ≤ 2 * P.card ∧ (A.card + 3 = 2 * P.card → Triangulated P) := by
  refine ⟨h.edge_bound,fun he => ?_⟩
  obtain ⟨e,hi,_⟩ := mem_image.mp h.special_label
  exact ⟨e.1,e.2,mem_H.mp hi,h.generate he hi⟩

end GP.FaceAtlas
end

/- GP.Main -/

/-! The sharp Gilbert–Pollak inequality for finite point sets in ℂ. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
open Motion Sweep

theorem plane_step {P X : Finset ℂ} {γ ε : ℝ} {E : Finset Edge}
    (h : Minimal P X) (ex : Extreme γ ε P X) (hs : Reduced X E) :
    ∃ A, Represents P A ∧ A.card + 3 ≤ 2*P.card ∧
      (A.card + 3 = 2*P.card → Triangulated P) := by
  obtain ⟨c,hc⟩ := choose_coord P
  refine ⟨east P c,hc.rep,?_⟩
  by_cases hm : 3 ≤ X.card
  · obtain ⟨s,ha⟩ := hc.atlas ex.hn h.two (h.clear ex hs hm) hs ex.cover
    exact ha.bound
  have hx := h.two
  have ho := one_open ex hs (h.enough ex hs)
  exact hc.small ex.hn (small_cover (by omega) ho ex.hm ex.cover)

theorem markedGP : MarkedGP := by
  by_contra h
  obtain ⟨P,X,γ,ε,hm,ex⟩ := extreme_exists h
  obtain ⟨E,hs⟩ := reduced_exists ex.hx
  obtain ⟨A,ha,hu,ht⟩ := plane_step hm ex hs
  exact no_extreme ex ha hs (hm.enough ex hs) hu ht

/-- The finite Euclidean Gilbert–Pollak inequality. -/
theorem gilbert_pollak : GilbertPollak := of_marked markedGP

theorem gilbert_pollak_plane (P : Finset ℂ) (hn : 2 ≤ P.card) :
    Real.sqrt 3 / 2 * mstLength P ≤ steinerLength P :=
  gilbert_pollak P hn

/-- Equivalent universal formulation, with no infimum over Steiner networks. -/
theorem gilbert_pollak_network (P : Finset ℂ) (hn : 2 ≤ P.card)
    (E : Finset (ℂ × ℂ)) (hc : Connects E P) :
    Real.sqrt 3 / 2 * mstLength P ≤ ∑ e ∈ E, ‖e.1 - e.2‖ :=
  problem_iff_networks.mp gilbert_pollak P hn E hc

end GP
end

/- GP.Sharp -/

/-! Sharpness test. The lower bound on the MST of a unit equilateral triangle
and the explicit Steiner competitor are independent of the main theorem. -/
noncomputable section
open scoped Classical
open Finset
namespace GP
namespace UnitTriangle
open Grid

def P : Finset ℂ := {turn,0,1}
def center : ℂ := ⟨1/2,σ/3⟩

theorem card : P.card = 3 := by
  have h0 : turn ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [turn] at this
  have h1 : turn ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num [turn] at this
  simp [P,h0,h1]

theorem size : 2 ≤ P.card := by rw [card]; decide

theorem side (a : ℂ) (ha : a ∈ P) (b : ℂ) (hb : b ∈ P) (hn : a ≠ b) :
    ‖a-b‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [P,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact (hn rfl).elim |
      simp only [Complex.sub_re,Complex.sub_im,Complex.zero_re,Complex.zero_im,
        Complex.one_re,Complex.one_im,turn]; nlinarith only [sigma_sq]

theorem mst_lower : 2 ≤ mstLength P := by
  apply le_mst
  intro E hi hc
  let w := fun a b : ℂ => if a = b then (0:ℝ) else 1
  have ws : ∀ a b, w a b = w b a := fun a b => by simp only [w,eq_comm]
  have wn : ∀ a b, 0 ≤ w a b := fun a b => by unfold w; split <;> norm_num
  let V := fun R : Finset ℂ => (R.card : ℝ)
  have step : ∀ R, 0 ∈ R → ∀ a ∈ R, ∀ b ∉ R, V (insert b R) ≤ V R + w a b := by
    intro R _ a ha b hb
    have hn : a ≠ b := by rintro rfl; exact hb ha
    simp [w,V,hn,card_insert_of_notMem hb]
  obtain ⟨R,hs,hR⟩ := grow hc (show (0:ℂ) ∈ P by simp [P]) w wn ws V step
  have hw : weight w E = segLength E := by
    apply sum_congr rfl
    intro e he
    unfold w
    split
    · next h => rw [h,sub_self,norm_zero]
    · next h => exact (side _ (hi _ he).1 _ (hi _ he).2 h).symm
  have h₃ : (3:ℝ) ≤ R.card := by
    exact_mod_cast (card ▸ card_le_card hs : 3 ≤ R.card)
  rw [hw] at hR
  simp only [V,card_singleton,Nat.cast_one] at hR
  linarith

theorem radius (a : ℂ) (ha : a ∈ P) : ‖a-center‖ = 2*σ/3 := by
  have hs := sigma_pos
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [P,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl <;>
    simp only [Complex.sub_re,Complex.sub_im,Complex.zero_re,Complex.zero_im,
      Complex.one_re,Complex.one_im,turn,center] <;> nlinarith only [sigma_sq]

theorem star_upper : steinerLength P ≤ 2*σ := by
  let f : ℂ → Edge := fun z => (z,center)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hc : Connects (P.image f) P := by
    apply connects_of_root (r := center)
    intro a ha
    exact reach_edge (Or.inr (mem_image_of_mem f ha))
  refine (steiner_le hc).trans (le_of_eq ?_)
  rw [segLength,sum_image hi.injOn]
  calc
    _ = ∑ _ ∈ P, 2*σ/3 := sum_congr rfl radius
    _ = 2*σ := by rw [sum_const,nsmul_eq_mul,card]; push_cast; ring

theorem exact_lengths : mstLength P = 2 ∧ steinerLength P = Real.sqrt 3 := by
  have h := gilbert_pollak P size
  have hu := star_upper
  have hm := mst_lower
  have hσ := sigma_pos
  have he : Real.sqrt 3 = 2*σ := by unfold σ; ring
  rw [he]
  constructor <;> nlinarith

end UnitTriangle

theorem positive_lengths (P : Finset ℂ) (hn : 2 ≤ P.card) :
    0 < steinerLength P ∧ 0 < mstLength P := by
  obtain ⟨a,ha,b,hb,h⟩ := one_lt_card.mp hn
  have hs := (norm_sub_pos_iff.mpr h).trans_le (dist_le_steiner hb ha)
  exact ⟨hs,hs.trans_le (steiner_le_mst P)⟩

open UnitTriangle in
theorem sharp : IsGreatest {c : ℝ | ∀ Q : Finset ℂ, 2 ≤ Q.card →
    c * mstLength Q ≤ steinerLength Q} (Real.sqrt 3 / 2) := by
  refine ⟨gilbert_pollak,?_⟩
  intro c hc
  have h := hc P size
  rw [exact_lengths.1,exact_lengths.2] at h
  linarith

open UnitTriangle in
theorem ratio_minimum : IsLeast {x : ℝ | ∃ Q : Finset ℂ, 2 ≤ Q.card ∧
    x = steinerLength Q / mstLength Q} (Real.sqrt 3 / 2) := by
  refine ⟨⟨P,size,by rw [exact_lengths.1,exact_lengths.2]⟩,?_⟩
  rintro x ⟨Q,hQ,rfl⟩
  exact (le_div_iff₀ (positive_lengths Q hQ).2).mpr (gilbert_pollak Q hQ)

end GP
end
