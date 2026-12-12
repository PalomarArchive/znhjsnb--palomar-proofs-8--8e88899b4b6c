/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 znhjsnb.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: Solved Erdős Problems Bundle II: Ramsey Theory, Practical Numbers, and Additive Combinatorics (9 Theorems)

Consolidated statement-only umbrella module containing 9 solved
theorem statements from `google-deepmind/formal-conjectures`:
- `Erdos18.erdos_18_vose`
- `Erdos318.erdos_318.parts.ii`
- `Erdos559.erdos_559.variants.trees`
- `Erdos445.erdos_445.variants.heilbronn`
- `Erdos579.erdos_579.variants.ehss_large_delta`
- `Erdos595.erdos_595.variants.folkman_finite`
- `Erdos615.erdos_615.variants.sudakov`
- `Erdos619.erdos_619.variants.h_three_lower`
- `Erdos620.erdos_620.variants.exponent_half`
See `formalization.yaml` for per-theorem mathematical accounts, sources, and alignment.
-/

@[expose] public section

/-! ### erdos_18 (`Erdos18.erdos_18_vose`) -/
section Bundle_erdos_18

/-- The set of subset sums of a set `A ⊆ M`. -/
def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

/-- If `A ⊆ B`, then `subsetSums A ⊆ subsetSums B`. -/
@[gcongr]
theorem subsetSums_mono {M : Type*} [AddCommMonoid M] {A B : Set M} (h : A ⊆ B) :
    subsetSums A ⊆ subsetSums B :=
  fun _ ⟨C, hC⟩ => ⟨C, hC.1.trans h, hC.2⟩

namespace Nat

/-- A natural number $n$ is *practical* if every positive integer $m ≤ n$ can be represented
as a sum of distinct divisors of $n$. -/
def IsPractical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → m ∈ subsetSums n.divisors

end Nat

open Filter Asymptotics Real

namespace Erdos18

/-- For a practical number $n$, $h(n)$ is the maximum over all $1 ≤ m ≤ n$ of
the minimum number of divisors of $n$ needed to represent $m$ as a sum of
distinct divisors. -/

noncomputable def practicalH (n : ℕ) : ℕ :=
  Finset.sup (Finset.Icc 1 n) fun m =>
    sInf {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧ m ∈ subsetSums D}

/--
**Vose's Theorem.**
Vose proved the existence of infinitely many practical numbers $m$ such that
$h(m) \ll (\log m)^{1/2}$. This gives a positive answer to a weaker form of Conjecture 1.
-/
theorem erdos_18_vose :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ m in atTop, Nat.IsPractical m ∧
      (practicalH m : ℝ) < C * (log m) ^ (1 / 2 : ℝ) := by
  sorry

end Erdos18

end Bundle_erdos_18

/-! ### erdos_318 (`Erdos318.erdos_318.parts.ii`) -/
section Bundle_erdos_318

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Filter.Tendsto (fun (b : β) => S.partialDensity A b) Filter.atTop (nhds α)

def HasPosDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : Prop :=
  ∃ α > 0, S.HasDensity α A

def IsAPOfLengthWith {α : Type*} [AddCommMonoid α]
    (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def IsAPOfLength {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end Set

open Set Real

namespace Erdos318

/-- A set `A : Set ℕ` has property `P₁` if every sign assignment `f : A \ {0} → {-1, 1}`
that takes both signs admits a finite, nonempty subset `S ⊆ A \ {0}` such that
`∑ n ∈ S, f(n) / n = 0`. This is defined in [Sa82b]. -/

def P₁ (A : Set ℕ) : Prop := ∀ (f : ℕ → ℝ),
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => - 1) →
  Set.range f ⊆ {1, -1} →
  ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0

/--
The set of natural-number squares with 1 removed has property `P₁`, as proved by Larsen [La26].
Every nonconstant assignment of signs ±1 to the squares greater than 1 admits a finite, nonempty
subset whose signed reciprocals sum to zero.
-/
theorem erdos_318.parts.ii : P₁ ({n | IsSquare n} \ {1}) := by
  sorry

end Erdos318

end Bundle_erdos_318

/-! ### erdos_559 (`Erdos559.erdos_559.variants.trees`) -/
section Bundle_erdos_559

namespace SimpleGraph

/-- The size Ramsey number `r̂(G, H)` is the minimum number of edges in a graph `F`
such that any 2-coloring of `F`'s edges contains a copy of `G` in one color or `H` in the other. -/
noncomputable def sizeRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { m | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    F.edgeSet.ncard = m ∧
    ∀ (R : SimpleGraph (Fin n)), R ≤ F →
      G.IsContained R ∨ H.IsContained (F \ R) }

end SimpleGraph

open Filter Real SimpleGraph

namespace Erdos559

open scoped Classical in
/-- Friedman and Pippenger [FrPi87] proved the linear bound when $G$ is a tree. -/
theorem erdos_559.variants.trees (d : ℕ) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.IsTree → G.maxDegree ≤ d → (sizeRamsey G G : ℝ) ≤ C * Fintype.card V := by
  sorry

end Erdos559

end Bundle_erdos_559

/-! ### erdos_445 (`Erdos445.erdos_445.variants.heilbronn`) -/
section Bundle_erdos_445

open Filter

namespace Erdos445

/--
The property that there exist $a,b\in(n,n+p^c)$ such that $ab\equiv 1\pmod{p}$.
-/

def Erdos445Prop (c : ℝ) (p n : ℕ) : Prop :=
  ∃ a b : ℕ,
    n < a ∧ (a : ℝ) < (n : ℝ) + (p : ℝ) ^ c ∧
    n < b ∧ (b : ℝ) < (n : ℝ) + (p : ℝ) ^ c ∧
    a * b ≡ 1 [MOD p]

/--
Heilbronn (unpublished) proved this for $c$ sufficiently close to $1$.
-/
theorem erdos_445.variants.heilbronn :
    ∃ c₀ < 1, ∀ c : ℝ, c > c₀ →
      ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n : ℕ, Erdos445Prop c p n := by
  sorry

end Erdos445

end Bundle_erdos_445

/-! ### erdos_579 (`Erdos579.erdos_579.variants.ehss_large_delta`) -/
section Bundle_erdos_579

open Filter SimpleGraph

namespace Erdos579

/-- The octahedron $K_{2,2,2}$: the complete tripartite graph with all three parts of
size $2$. -/
abbrev octahedron : SimpleGraph (Σ _ : Fin 3, Fin 2) :=
  completeMultipartiteGraph (fun _ : Fin 3 => Fin 2)

open scoped Classical in
/--
The partial result of Erdős, Hajnal, Sós, and Szemerédi [EHSS83]: the statement of
`erdos_579` holds whenever the edge-density coefficient exceeds $1/8$. That is, for every
$\delta > 1/8$ there is a $c > 0$ such that for all sufficiently large $n$, every
$K_{2,2,2}$-free graph $G$ on $n$ vertices with at least $\delta n^2$ edges has an independent
set of size at least $c n$.
-/
theorem erdos_579.variants.ehss_large_delta (δ : ℝ) (hδ : 1 / 8 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), octahedron.Free G →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          c * n ≤ (G.indepNum : ℝ) := by
  sorry

end Erdos579

end Bundle_erdos_579

/-! ### erdos_595 (`Erdos595.erdos_595.variants.folkman_finite`) -/
section Bundle_erdos_595

open SimpleGraph Set

namespace Erdos595

/-
## Variants and partial results
-/

/--
**Finite analogue of Erdős Problem 595.** For every `n ≥ 1`, there exists a finite $K_4$-free
graph `G` that is not the union of `n` triangle-free graphs.

More precisely: for every `n : ℕ` with `1 ≤ n`, there exist a finite type `V` and a graph
`G : SimpleGraph V` with:
1. `G.CliqueFree 4` (no $K_4$), and
2. For every family `H : Fin n → SimpleGraph V` of triangle-free graphs, `G ≠ ⨆ i, H i`.

Folkman [Fo70] proved the two-color edge case. Nešetřil and Rödl [NeRo76] extended it to every
positive number of edge colors.
-/
theorem erdos_595.variants.folkman_finite :
    ∀ n : ℕ, 1 ≤ n →
    ∃ (V : Type*) (_ : Fintype V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧
      ∀ (H : Fin n → SimpleGraph V), (∀ i, (H i).CliqueFree 3) → G ≠ ⨆ i, H i := by
  sorry

end Erdos595

end Bundle_erdos_595

/-! ### erdos_615 (`Erdos615.erdos_615.variants.sudakov`) -/
section Bundle_erdos_615

open Filter SimpleGraph

namespace Erdos615

open scoped Classical in
/--
The complementary result of Sudakov [Su03]: if $f(n)/\sqrt{\log n} \to \infty$ then
$\mathrm{rt}(n; 4, ne^{-f(n)}) = o(n^2)$; that is, for every $\epsilon > 0$ and all
sufficiently large $n$, every $K_4$-free graph on $n$ vertices with independence number at
most $ne^{-f(n)}$ has at most $\epsilon n^2$ edges.
-/
theorem erdos_615.variants.sudakov (f : ℕ → ℝ)
    (hf : Tendsto (fun n : ℕ => f n / Real.sqrt (Real.log n)) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        (G.indepNum : ℝ) ≤ n * Real.exp (-f n) →
        (G.edgeFinset.card : ℝ) ≤ ε * n ^ 2 := by
  sorry

end Erdos615

end Bundle_erdos_615

/-! ### erdos_619 (`Erdos619.erdos_619.variants.h_three_lower`) -/
section Bundle_erdos_619

open SimpleGraph

namespace Erdos619

/--
For a graph $G$, `minNewEdges r G` is the smallest number of edges that need to be added
to $G$ so that it has diameter at most $r$, while preserving the property of being
triangle-free. Erdős, Gyárfás and Ruszinkó denote this quantity by $h_r(G)$ in [EGR98].

Adding edges is formalised as passing to a supergraph `H ≥ G` on the same vertex set, the
number of added edges being the (finite) cardinality of the edge set of `H \ G`. We use
the extended diameter `SimpleGraph.ediam` (valued in `ℕ∞`) so that disconnected
supergraphs, which have infinite diameter, do not qualify. If no triangle-free supergraph
of `G` of diameter at most `r` exists, then `minNewEdges r G = 0` by the `Nat.sInf`
convention on the empty set; `erdos_619.variants.add_edges_diam_three` shows this
degenerate case does not occur for connected triangle-free `G` when `3 ≤ r`.
-/

noncomputable def minNewEdges {V : Type*} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ H : SimpleGraph V,
    G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ r ∧ (H \ G).edgeSet.ncard = k}

/--
Erdős, Gyárfás and Ruszinkó [EGR98] show that there is a real constant $c > 0$ such
that for every positive integer $n$ there is a connected triangle-free graph $G$
on $n$ vertices with $h_3(G) \geq n - c$.
-/
theorem erdos_619.variants.h_three_lower :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 0 < n →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ G.Connected ∧ G.CliqueFree 3 ∧
        (n : ℝ) - c ≤ minNewEdges 3 G := by
  sorry

end Erdos619

end Bundle_erdos_619

/-! ### erdos_620 (`Erdos620.erdos_620.variants.exponent_half`) -/
section Bundle_erdos_620

open Asymptotics Filter

namespace Erdos620

/-- The maximum number of vertices of an induced triangle-free subgraph of `G` -- that is, the
largest size of a vertex set of `G` spanning no triangle. -/

noncomputable def triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter
    (fun S : Finset V => G.CliqueFreeOn (S : Set V) 3)).sup Finset.card

/-- `f n` is the largest `m` such that every $K_4$-free graph on `n` vertices contains an
induced triangle-free subgraph on `m` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ triangleFreeNumber G = k}

/--
$f(n) = n^{1/2 + o(1)}$, which follows from the two bounds above. Formally, and weaker than
them: for every $\varepsilon > 0$, $n^{1/2 - \varepsilon} \le f(n) \le n^{1/2 + \varepsilon}$
for all sufficiently large $n$.
-/
theorem erdos_620.variants.exponent_half :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  sorry

end Erdos620

end Bundle_erdos_620
