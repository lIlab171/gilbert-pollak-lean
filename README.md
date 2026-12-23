# The Gilbert–Pollak inequality for marked points

**Ilia Bardamov** · [The Steiner ratio of the Euclidean plane](https://arxiv.org/abs/2612.20640v1) · Lean 4.36.0 · [Apache-2.0](LICENSE)

**PROVEN in Lean.** A bound for marks on the edges of minimum spanning trees gives the sharp planar Steiner ratio.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Inequality for marked points | [`GP.markedGP`](Solution.lean#L7716) | [Theorem 2.1](https://arxiv.org/html/2612.20640v1#S2.Thmtheorem1) |
| Gilbert–Pollak inequality | [`GP.gilbert_pollak`](Solution.lean#L7724) | [Theorem 1.1](https://arxiv.org/html/2612.20640v1#S1) |
| Minimum ratio and attainment | [`GP.ratio_minimum`](Solution.lean#L7850) | [Unit equilateral triangle](Solution.lean#L7739) |

## The marked inequality

Let $P$ be a nonempty finite set in the Euclidean plane. Write $M(P)$ for the length of a minimum spanning tree on $P$. Write $S(P)$ for the infimum of lengths of finite networks connecting $P$, allowing extra vertices anywhere in the plane.

An edge is eligible if it occurs in some minimum spanning tree of $P$. Let $X$ be a nonempty finite set of marks on the vertices and eligible edges. Add a hub to the complete Euclidean graph on $P$. A marked vertex connects to the hub for free. A mark inside an eligible edge gives the hub a link to each endpoint, with cost equal to the distance from the mark to that endpoint. Parallel links are allowed.

Let $G_P(X)$ be the decrease in minimum spanning tree cost after adding the hub and its links. Theorem 2.1 states

$$ S(X) \geq \frac{\sqrt{3}}{2} G_P(X). $$

**Why edge marks matter.** Take a unit equilateral triangle. Mark one vertex and the midpoint of the opposite side. The spanning tree cost falls from $2$ to $1$, so $G_P(X)=1$. The two marks are only $\sqrt{3}/2$ apart. Here the marked inequality is sharp and the saving exceeds the ordinary spanning tree length of the marks. This is the example following Theorem 2.1 in the paper.

**Recovering Theorem 1.1.** Set $X=P$. Free links form a spanning tree of cost zero, so [`GP.G_self`](Solution.lean#L625) gives $G_P(P)=M(P)$. Thus [`GP.of_marked`](Solution.lean#L646) gives $S(P)\geq (\sqrt{3}/2)M(P)$ for every finite set with at least two points. The unit equilateral triangle attains equality. The ratio has a minimum since this example realizes the bound and the denominator is positive on the stated domain.

## Reading the formalization

[Challenge.lean](Challenge.lean) gives the complete statements and definitions. Its three `sorry` placeholders specify the claims for Comparator. [Solution.lean](Solution.lean) defines the same objects and proves all three results independently of the Challenge. It contains no proof holes. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

- The complex plane carries its Euclidean norm. Networks are finite sets of ordered pairs. Connectivity ignores orientation, and the length counts each listed segment. A tree can be listed with one orientation per edge. Conversely, retaining a spanning tree of the terminal component can only decrease cost. Thus cycles, loops, extraneous components and repeated orientations do not change the infimum.
- [`GP.Carrier`](Solution.lean#L512) tests whether an edge is shortest across some cut, including ties. This is precisely the eligibility criterion in [Section 2](https://arxiv.org/html/2612.20640v1#S2). A nonempty set of marks with valid attachments forces $P$ to be nonempty. Singletons are allowed in the marked theorem.
- The code uses closed segments. For a mark at an endpoint, the extra link to the far endpoint can be replaced by the free link and the original edge at the same cost. Extra endpoint links therefore leave the optimum unchanged.
- The claim concerns finite networks. The extension to Hausdorff measure in Corollary 7.1 is proved only in the paper.

## Build

With [Elan](https://github.com/leanprover/elan) installed, run the following commands from the project root.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

Only the statement module has the three expected placeholder warnings. The [Comparator configuration](comparator.json) selects the three declarations above. The [Palomar workflow](.github/workflows/palomar.yml) runs only on manual dispatch.

## Provenance

The proof comes from the [Lean 4.36.0 ancillary archive](https://arxiv.org/src/2612.20640v1/anc/lean-atlas.zip) of the paper. This project retains the GP proof, removes the ATLAS interface and uses public Lean modules. The sole direct library dependency is Mathlib [at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [Lean 4.19.0 archive](https://arxiv.org/src/2612.20640v1/anc/lean-proofs.zip) presents the same proof in separate files.

The network definitions follow Section 7 of Tejasvi Singh Tomar’s [The Steiner ratio is at least 0.8564](https://hexagonmath.org/2611.00379v2). The graph and connectivity definitions generalize [his Lean definitions](https://github.com/tejasvi/steiner-ratio-bound/blob/99f1d7369809171ee9d495ba15c58fa4e2d3cc59/lean/S43/Statements.lean#L25-L41) to arbitrary vertex types. The endpoint condition is separated out as `GP.Internal`. This development imports no theorems or certificates from that project.

[Section 1 of the paper](https://arxiv.org/html/2612.20640v1#S1) compares the marked inequality with related work. For $|P|\geq 2$, giving $P$ its bottleneck ultrametric and keeping the sites in their original positions identifies the cost in equation (4) of [Jialin He’s preprint](https://github.com/jeffreyhe2048/gilbert-pollak-conjecture/releases/tag/v1-2026-12-13) with $G_P(X)$. [formalization.yaml](formalization.yaml) lists related proofs and earlier versions of this development. No claim of priority is made.

## Authorship and AI use

Ilia Bardamov set the research task and is the responsible author and maintainer. ChatGPT Pro explored mathematical approaches. OpenAI Codex coordinated those explorations, ran computations and checked intermediate arguments. In a subsequent autonomous search using the available research notes, Codex found the proof. Codex also formalized it in Lean, helped draft and check the manuscript, and prepared this repository. A separate AI agent reviewed an earlier draft of the argument. No independent human review of this package is claimed. See the [paper’s disclosure](https://arxiv.org/html/2612.20640v1#S1.SSx1) and [activity details](formalization.yaml).
