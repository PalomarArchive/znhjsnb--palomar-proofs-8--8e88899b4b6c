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
# Ten Theorems Related to Erdős Problems (Bundle I): Combinatorial Number Theory, Ramsey Theory, and Graph Theory

This module collects 10 theorem statements from `google-deepmind/formal-conjectures`,
including variants and partial results.
- `Erdos193.erdos_193_z2`
- `Erdos345.kthPowers_isAddComplete`
- `Erdos418.erdos_418.variants.soln`
- `Erdos636.erdos_636.variants.best_possible`
- `Erdos121.erdos_121.variants.three`
- `Erdos305.erdos_305.variants.bleicher_erdos`
- `Erdos61.erdos_61.variants.c5`
- `Erdos43.erdos_43.parts.ii`
- `Erdos88.erdos_88.variants.erdos_mckay`
- `Erdos294.erdos_294.variants.erdos_graham_upper`
See `formalization.yaml` for per-theorem mathematical accounts, sources, and alignment.
-/

@[expose] public section

/-! ### erdos_193 (`Erdos193.erdos_193_z2`) -/
section Bundle_erdos_193

open Set

namespace Erdos193

/-- An $S$-walk is a sequence where every difference is in $S$. -/

def IsSWalk {V : Type*} [AddCommGroup V] (S : Set V) (a : ℕ → V) : Prop :=
  ∀ n, a (n + 1) - a n ∈ S

/-- True if set $A$ contains 3 distinct collinear points over $R$. -/
def HasCollinearTriple (R) {V : Type*} [DivisionRing R] [AddCommGroup V] [Module R V] (A : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear R ({x, y, z} : Set V)

/--
[GeRa79] showed that the answer is yes for $\mathbb{Z}^2$
-/
theorem erdos_193_z2 :
    ∀ S : Set (Fin 2 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 2 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℚ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 2 → ℚ)) := by
  sorry

end Erdos193

end Bundle_erdos_193

/-! ### erdos_345 (`Erdos345.kthPowers_isAddComplete`) -/
section Bundle_erdos_345

/-- The set of subset sums of a set `A ⊆ M`. -/
def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

/-- A set `A ⊆ M` is complete if every sufficiently large element of `M` is a subset sum of `A`. -/
def IsAddComplete {M : Type*} [AddCommMonoid M] [Preorder M] (A : Set M) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subsetSums A

namespace IsAddComplete

def thresholds (A : Set ℕ) : Set ℕ :=
  {m | ∀ n, m ≤ n → n ∈ subsetSums A}

noncomputable def threshold (A : Set ℕ) : ℕ :=
  sInf (thresholds A)

end IsAddComplete

namespace Erdos345

/-- The set of $k$-th powers of positive integers. -/

def kthPowers (k : ℕ) : Set ℕ :=
  {x | ∃ n : ℕ, 0 < n ∧ n ^ k = x}

/-- Every set of positive $k$-th powers with $k\geq 1$ is complete [Ki17]. -/
theorem kthPowers_isAddComplete : ∀ k : ℕ, 0 < k → IsAddComplete (kthPowers k) := by
  sorry

end Erdos345

end Bundle_erdos_345

/-! ### erdos_418 (`Erdos418.erdos_418.variants.soln`) -/
section Bundle_erdos_418

namespace Erdos418

/--
A solution to erdos_418 was shown by Browkin and Schinzel [BrSc95] by showing that any integer of
the form $2^(k + 1)\cdot 509203$ is not of the form $n - \phi(n)$.
-/
theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  sorry

end Erdos418

end Bundle_erdos_418

/-! ### erdos_636 (`Erdos636.erdos_636.variants.best_possible`) -/
section Bundle_erdos_636

open Filter

namespace Erdos636

/--
`G` contains at least `k` many induced subgraphs which pairwise differ in either the number of
vertices or the number of edges, that is, there is a family of at least `k` many sets of vertices
such that any two of them have different sizes or induce different numbers of edges.
-/

def HasManyDistinctInducedSubgraphs {V : Type*} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∃ 𝒮 : Set (Set V), 𝒮.Pairwise (fun s t => s.ncard ≠ t.ncard ∨
      (G.induce s).edgeSet.ncard ≠ (G.induce t).edgeSet.ncard) ∧
    k ≤ (𝒮.ncard : ℝ)

/--
Erdős, Faudree, and Sós note that the exponent $5/2$ would be best possible: there are graphs on
$n$ vertices with no complete graph or independent set on $\gg \log n$ many vertices which contain
only $O(n^{5/2})$ induced subgraphs that pairwise differ in either the number of vertices or the
number of edges. For example, the random graph $G(n, 1/2)$ has this property with high
probability. This is the remark following Theorem 1.1 in [KwSu21], where it is proved in sketch
form by a concentration inequality and a union bound; see also [AlKo09, Section 4].
-/
theorem erdos_636.variants.best_possible :
    ∃ C > (0 : ℝ), ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) < C * Real.log n ∧ (G.indepNum : ℝ) < C * Real.log n ∧
        ¬ HasManyDistinctInducedSubgraphs G (K * (n : ℝ) ^ (5 / 2 : ℝ)) := by
  sorry

end Erdos636

end Bundle_erdos_636

/-! ### erdos_121 (`Erdos121.erdos_121.variants.three`) -/
section Bundle_erdos_121

open Filter Asymptotics

namespace Erdos121

/-- $F_k(N)$ is the size of the largest $A\subseteq \{1,\ldots,N\}$ such that the product of no
$k$ many distinct elements of $A$ is a square. -/

noncomputable def F (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}

/-- The maximum size $F_3(N)$ of a subset of $\{1,\ldots,N\}$ in which no three distinct
elements have a perfect-square product is asymptotic to $N$, by Erdős, Sárközy, and Sós
[ESS95, Theorem 2]. -/
theorem erdos_121.variants.three : (fun N : ℕ => (F 3 N : ℝ)) ~[atTop] fun N : ℕ => (N : ℝ) := by
  sorry

end Erdos121

end Bundle_erdos_121

/-! ### erdos_305 (`Erdos305.erdos_305.variants.bleicher_erdos`) -/
section Bundle_erdos_305

open Filter Real

namespace Erdos305

/--
`D a b` is the minimal value of $n_k$ such that there exist integers $1\leq n_1<\cdots <n_k$ with
$\frac{a}{b}=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$.
-/

noncomputable def D (a b : ℕ) : ℕ :=
  sInf {B | ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B) ∧
    ∑ n ∈ E, (1 : ℚ) / n = a / b}

/-- $D(b)=\max_{1\leq a<b}D(a,b)$. -/
noncomputable def Dmax (b : ℕ) : ℕ := (Finset.Ico 1 b).sup fun a ↦ D a b

/-- Bleicher and Erdős [BlEr76] have shown that $D(b)\ll b(\log b)^2$. -/
theorem erdos_305.variants.bleicher_erdos : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ b : ℕ in atTop, (Dmax b : ℝ) ≤ C * b * (log b) ^ 2 := by
  sorry

end Erdos305

end Bundle_erdos_305

/-! ### erdos_61 (`Erdos61.erdos_61.variants.c5`) -/
section Bundle_erdos_61

open Filter
open SimpleGraph
open Real

namespace Erdos61

/-
For a graph $H$, consider all graphs $G$ that do not contain $H$ as an induced subgraph.
We would like to find a lower bound $f(n)$ such that every such $G$ on $n$ vertices
has a clique or independent set of size $\ge f(n)$ for sufficiently large $n$.
-/

def IsErdosHajnalLowerBound {α : Type*} [Fintype α] [DecidableEq α]
  (H : SimpleGraph α) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
    (¬∃ g : α ↪ Fin n, H = G.comap g) → G.indepNum ≥ f n ∨ G.cliqueNum ≥ f n

/--
Chudnovsky, Scott, Seymour, and Spirkl [CSSS23] proved the conjecture for $H = C_5$, the
cycle on five vertices: every graph with no induced five-cycle has a clique or independent
set of polynomial size.

[CSSS23] Chudnovsky, M., Scott, A., Seymour, P. and Spirkl, S., Erdős–Hajnal for graphs with
no 5-hole. Proc. Lond. Math. Soc. (3) 126 (2023), 997–1014.
-/
theorem erdos_61.variants.c5 :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound (cycleGraph 5) (fun n : ℕ => (n : ℝ) ^ c) := by
  sorry

end Erdos61

end Bundle_erdos_61

/-! ### erdos_43 (`Erdos43.erdos_43.parts.ii`) -/
section Bundle_erdos_43

/-- A Sidon set is a set, such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Finset

open scoped Classical

/-- The maximum size of a Sidon set in the supplied `Finset`. -/
noncomputable def maxSidonSubsetCard {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

end Finset

open scoped Pointwise

namespace Erdos43

/--
Let $f(N)$ be the maximum possible size of a Sidon set in $\{1,\ldots,N\}$.
-/

noncomputable abbrev f (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/--
If $A$ and $B$ are equal-sized Sidon sets in $\{1,\ldots,N\}$ with
$(A-A)\cap(B-B)=\{0\}$, can the bound be improved to
$$\binom{\lvert A\rvert}{2}+\binom{\lvert B\rvert}{2}
    \leq (1-c+o(1))\binom{f(N)}{2}$$
for some constant $c>0$?

The answer is no; the Erdős Problems page records a negative answer due to Barreto.
-/
theorem erdos_43.parts.ii :
    ¬ ∃ᵉ (c > 0), ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ N in Filter.atTop, ∀ (A B : Finset ℕ),
      A ⊆ Finset.Icc 1 N →
      B ⊆ Finset.Icc 1 N →
      IsSidon (A : Set ℕ) →
      IsSidon (B : Set ℕ) →
      A.card = B.card →
      (A - A) ∩ (B - B) = {0} →
      ((A.card.choose 2 + B.card.choose 2 : ℕ) : ℝ) ≤
        (1 - c + o N) * ((f N).choose 2 : ℝ) := by
  sorry

end Erdos43

end Bundle_erdos_43

/-! ### erdos_88 (`Erdos88.erdos_88.variants.erdos_mckay`) -/
section Bundle_erdos_88

open Filter

namespace Erdos88

/--
As Erdős reports, the historical Erdős–McKay result assumed a quadratic edge-density
lower bound (at least $c n^2$ edges for some fixed $c > 0$). It established the
induced edge-count range up to $\delta (\log n)^2$ in place of the $\delta n^2$
range in the Erdős–McKay conjecture.

The Lean theorem `erdos_88.variants.erdos_mckay` assumes only the logarithmic bounds
`G.cliqueNum < ε * log n` and `G.indepNum < ε * log n`, with no explicit edge-density
hypothesis. For every $\varepsilon > 0$, there is a $\delta > 0$ such that every
graph satisfying these bounds has an induced subgraph with exactly $m$ edges for
each natural number $m \leq \delta (\log n)^2$.
-/
theorem erdos_88.variants.erdos_mckay :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) < ε * Real.log n → (G.indepNum : ℝ) < ε * Real.log n →
        ∀ m : ℕ, (m : ℝ) ≤ δ * Real.log n ^ 2 →
          ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).edgeSet.ncard = m := by
  sorry

end Erdos88

end Bundle_erdos_88

/-! ### erdos_294 (`Erdos294.erdos_294.variants.erdos_graham_upper`) -/
section Bundle_erdos_294

open Filter

namespace Erdos294

notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

/-- `HasUnitFractionSolution m N` says that $1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$ for some
integers $m=n_1<\cdots<n_k\leq N$: the $n_i$ form a finite set `s` whose least element is `m`. -/

def HasUnitFractionSolution (m N : ℕ) : Prop :=
  ∃ s : Finset ℕ, m ∈ s ∧ (∀ n ∈ s, m ≤ n ∧ n ≤ N) ∧ ∑ n ∈ s, (1 : ℚ) / n = 1

/-- $t(N)$: the least positive integer $t$ such that there is no solution to
$1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$ with $t=n_1<\cdots<n_k\leq N$. The set of candidates
contains $N+1$, so `sInf` is a true minimum. -/
noncomputable def t (N : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ HasUnitFractionSolution m N}

/--
Erdős and Graham [ErGr80, p. 35] could show that $t(N)\ll\frac{N}{\log N}$. They gave no proof;
one is in [LiSa24, Section 4].
-/
theorem erdos_294.variants.erdos_graham_upper :
    (fun N : ℕ => (t N : ℝ)) ≪ (fun N : ℕ => (N : ℝ) / Real.log N) := by
  sorry

end Erdos294

end Bundle_erdos_294
