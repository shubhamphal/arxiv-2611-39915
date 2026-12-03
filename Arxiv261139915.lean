module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Asymptotic Enumeration of Quantum Levi-Civita Connections on Graphs over `F_2`

We resolve Conjecture 6.6 and the companion asymptotic problems of Sections 6.1 and 8.2 in
Shahn Majid, *Quantum Riemannian geometries on graphs over `F_2`* (arXiv:2611.39915v1, 2026).

Starting from the first-principles definition of bimodule quantum Levi-Civita connections (QLCs)
and star-preserving QLCs for the minimal exterior calculus `Omega_min(G)` and Euclidean metric
over `F_2 = ZMod 2`, and writing `e_n` for the number of connected Eulerian graph isomorphism
classes of order `n`, `Q_{*, n}` for the total number of star-preserving QLCs on connected
graph isomorphism classes of order `n`, `Q_n` for the total number of all QLCs on connected
graph isomorphism classes of order `n`, and `S_n = Q_{*, n} / Q_n`, we prove:

1. **First-principles QLC and derived-cover classification** (`qlc_card_classification`): for
   every connected simple graph `G` on a finite vertex set with `|V| >= 2`,
   `|QLC(G)| = b(G) * 2^{d(G)}` and `|StarQLC(G)| = b(G) * 2^{d^*(G)}`, where
   `b(G) in {0, 1, 2}` counts the Eulerian and co-Eulerian parity conditions, `d^*(G)` is the
   number of connected components of the isolate-removed anti-Gallai graph `D_*(G)`, `d(G)` is
   the number of connected components of its directed two-sheeted cover `D(G)`, and
   `d(G) = d^*(G) + s(G)` with `s(G) <= d^*(G)` counting split components.
2. **Sharp universal Cauchy-Schwarz bound** (`antiGallai_small_comp_le`): for every finite simple
   graph `G` of order `m` and every `M >= 3`, the number `r_{<= M}(G)` of connected components of
   `D_*(G)` of size at most `M` satisfies `18 * r_{<= M}(G) <= m * (m + M)`, with equality for
   `K_3` (`m = 3, M = 3`) and `K_{3, 3, 3} \ 3 K_3` (`m = 9, M = 3`), sharpening the edge bound
   `d^*(G) <= |E(G)| / 3 <= m(m - 1) / 6` by a factor of three.
3. **Elementary quadratic large-deviation bound in `G(m, 1/2)`** (`gnp_smallComp_large_dev`): via
   three pairwise disjoint edge-constraint sets and without Szemeredi regularity, the number of
   labeled graphs on `Fin m` with `r_{<= M}(G) = r >= 1` is at most
   `(m + 1)^{4 M m} * 2^{C(m, 2) - (21 / 10) r + 12 M m}`, strictly beating the base-`4` weight
   `2^{2 r}` at every positive component density.
4. **General Eulerian partition-function phase theorem** (`eulerian_partition_fn_asymptotic`):
   for all real `u > 0` and `v > 0` with `max(u, u * v) <= 17 / 4`, the isomorphism-class
   partition function `Z_n(u, v) = sum_{[G]} u^{d^*(G)} v^{s(G)}` obeys `Z_n(u, v) ~ u e_n`.
5. **Resolution of Conjecture 6.6** (`star_qlc_asymptotic`): `Q_{*, n} / (2 e_n) -> 1` as
   `n -> infinity`.
6. **Total QLCs, star-preserving fraction, mean split count, and automorphism quotients**
   (`total_qlc_asymptotic`, `star_qlc_fraction_tendsto_one`, `mean_split_tendsto_zero`,
   `aut_quotient_qlc_asymptotics`): `Q_n / (2 e_n) -> 1`, `S_n = Q_{*, n} / Q_n -> 1`, the uniform
   connected Eulerian expectation `E[s(G)] -> 0`, and the `Aut(G)`-quotiented counts likewise obey
   `Q_{*, n}^{Aut} / (2 e_n) -> 1`, `Q_n^{Aut} / (2 e_n) -> 1`, and `S_n^{Aut} -> 1`.
7. **Isolated-triangle excess lower bounds** (`isolated_tri_excess_lower_bounds`): with
   `eps_n = C(n, 3) * 2^{-n}`, for every `eps > 0` and all sufficiently large `n`,
   `Q_{*, n} / (2 e_n) - 1 >= (1 - eps) * eps_n`, `Q_n / (2 e_n) - 1 >= (3 - eps) * eps_n`,
   `1 - S_n >= (2 - eps) * eps_n`, and `E[s(G)] >= (1 - eps) * eps_n`; in particular `Q_{*, n} >
   2 e_n`, `Q_n > Q_{*, n}`, `S_n < 1`, and `E[s(G)] > 0` strictly for all sufficiently large `n`.
8. **Binary scalar curvature mean and fluctuation limits** (`binary_scalar_curvature_limits`):
   in the uniform (`beta = 0`) ensemble of star-preserving Eulerian geometries (both at fixed
   order `n` and with cumulative cutoff `4 <= |G| <= n`), the lift-averaged `F_2`-scalar
   curvature has asymptotic mean `1 / 4` and asymptotic standard deviation `1 / 4`.
-/

@[expose] public section

namespace Arxiv261139915

/-! ## Section 1. Graph Calculus over `F_2` and Complete QLC Classification -/

/-- Directed edges (arrows) of `G`. -/
abbrev Arrow {V : Type*} (G : SimpleGraph V) : Type _ :=
  {p : V × V // G.Adj p.1 p.2}

/-- Directed two-paths `x -> y -> z` of `G`. -/
abbrev TwoPath {V : Type*} (G : SimpleGraph V) : Type _ :=
  {p : V × V × V // G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2}

/-- Directed three-paths `a -> b -> c -> d` of `G`. -/
abbrev ThreePath {V : Type*} (G : SimpleGraph V) : Type _ :=
  {p : V × V × V × V // G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2}

/-- One-forms `Omega^1(G)` over `F_2 = ZMod 2`. -/
abbrev Omega1 {V : Type*} (G : SimpleGraph V) : Type _ :=
  Arrow G → ZMod 2

/-- Balanced two-tensors `Omega^1(G) otimes_A Omega^1(G)`. -/
abbrev Tensor2 {V : Type*} (G : SimpleGraph V) : Type _ :=
  TwoPath G → ZMod 2

/-- Balanced three-tensors `Omega^1(G)^{otimes_A 3}`. -/
abbrev Tensor3 {V : Type*} (G : SimpleGraph V) : Type _ :=
  ThreePath G → ZMod 2

/-- Left `A`-action on `Omega^1(G)`. -/
def lmul1 {V : Type*} {G : SimpleGraph V} (f : V → ZMod 2) (ω : Omega1 G) : Omega1 G :=
  fun e => f e.1.1 * ω e

/-- Right `A`-action on `Omega^1(G)`. -/
def rmul1 {V : Type*} {G : SimpleGraph V} (ω : Omega1 G) (f : V → ZMod 2) : Omega1 G :=
  fun e => ω e * f e.1.2

/-- Left `A`-action on `Tensor2 G`. -/
def lmul2 {V : Type*} {G : SimpleGraph V} (f : V → ZMod 2) (η : Tensor2 G) : Tensor2 G :=
  fun p => f p.1.1 * η p

/-- Right `A`-action on `Tensor2 G`. -/
def rmul2 {V : Type*} {G : SimpleGraph V} (η : Tensor2 G) (f : V → ZMod 2) : Tensor2 G :=
  fun p => η p * f p.1.2.2

/-- Degree-zero exterior derivative `(df)(x, y) = f(y) - f(x)`. -/
def extDeriv0 {V : Type*} {G : SimpleGraph V} (f : V → ZMod 2) : Omega1 G :=
  fun e => f e.1.2 - f e.1.1

/-- Canonical inner one-form `theta = sum omega_{xy}`. -/
def thetaForm {V : Type*} (G : SimpleGraph V) : Omega1 G :=
  fun _ => 1

/-- Balanced product `Omega^1 otimes_A Omega^1`. -/
def tmul11 {V : Type*} {G : SimpleGraph V} (ω η : Omega1 G) : Tensor2 G :=
  fun p => ω ⟨(p.1.1, p.1.2.1), p.2.1⟩ * η ⟨(p.1.2.1, p.1.2.2), p.2.2⟩

/-- Balanced product `Tensor2 otimes_A Omega^1`. -/
def tmul21 {V : Type*} {G : SimpleGraph V} (η : Tensor2 G) (ω : Omega1 G) : Tensor3 G :=
  fun t => η ⟨(t.1.1, t.1.2.1, t.1.2.2.1), ⟨t.2.1, t.2.2.1⟩⟩ *
    ω ⟨(t.1.2.2.1, t.1.2.2.2), t.2.2.2⟩

/-- Balanced product `Omega^1 otimes_A Tensor2`. -/
def tmul12 {V : Type*} {G : SimpleGraph V} (ω : Omega1 G) (η : Tensor2 G) : Tensor3 G :=
  fun t => ω ⟨(t.1.1, t.1.2.1), t.2.1⟩ *
    η ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), ⟨t.2.2.1, t.2.2.2⟩⟩

/-- Basis one-form `omega_e` of an arrow `e`. -/
noncomputable def basis1 {V : Type*} {G : SimpleGraph V} (e : Arrow G) : Omega1 G :=
  Set.indicator {e} 1

/-- Basis two-tensor `omega_p` of a two-path `p`. -/
noncomputable def basis2 {V : Type*} {G : SimpleGraph V} (p : TwoPath G) : Tensor2 G :=
  Set.indicator {p} 1

/-- Equality modulo `ker(wedge)` on `Tensor2 G`. -/
def WedgeEq {V : Type*} {G : SimpleGraph V} (η₁ η₂ : Tensor2 G) : Prop :=
  ∀ p q : TwoPath G, p.1.1 = q.1.1 → p.1.2.2 = q.1.2.2 → η₁ p - η₂ p = η₁ q - η₂ q

/-- Representative `theta otimes omega + omega otimes theta` of `d omega`. -/
def extDeriv1Rep {V : Type*} {G : SimpleGraph V} (ω : Omega1 G) : Tensor2 G :=
  tmul11 (thetaForm G) ω + tmul11 ω (thetaForm G)

/-- Star involution `omega_{xy}^* = omega_{yx}` on `Omega^1(G)`. -/
def star1 {V : Type*} {G : SimpleGraph V} (ω : Omega1 G) : Omega1 G :=
  fun e => ω ⟨(e.1.2, e.1.1), G.adj_symm e.2⟩

/-- Dagger involution `dagger(omega_{xyz}) = omega_{zyx}` on `Tensor2 G`. -/
def dagger2 {V : Type*} {G : SimpleGraph V} (η : Tensor2 G) : Tensor2 G :=
  fun p => η ⟨(p.1.2.2, p.1.2.1, p.1.1), ⟨G.adj_symm p.2.2, G.adj_symm p.2.1⟩⟩

/-- Euclidean metric `g = sum omega_{xy} otimes_A omega_{yx}` over `F_2`. -/
noncomputable def euclideanMetric {V : Type*} (G : SimpleGraph V) : Tensor2 G :=
  Set.indicator {p : TwoPath G | p.1.1 = p.1.2.2} 1

/-- Extension `sigma otimes_A id` on `Tensor3 G`. -/
noncomputable def sigma12 {V : Type*} {G : SimpleGraph V}
    (sig : Tensor2 G →ₗ[ZMod 2] Tensor2 G) (ξ : Tensor3 G) : Tensor3 G :=
  fun t => ∑ᶠ p : {p : TwoPath G // p.1.2.2 = t.1.2.2.1},
    ξ ⟨(p.1.1.1, p.1.1.2.1, t.1.2.2.1, t.1.2.2.2),
        ⟨p.1.2.1, Eq.ndrec (motive := fun z => G.Adj p.1.1.2.1 z) p.1.2.2 p.2, t.2.2.2⟩⟩ *
      sig (basis2 p.1) ⟨(t.1.1, t.1.2.1, t.1.2.2.1), ⟨t.2.1, t.2.2.1⟩⟩

/-- Bimodule connection `nabla otimes id + (sigma otimes id)(id otimes nabla)`. -/
noncomputable def nablaTensor2 {V : Type*} {G : SimpleGraph V}
    (nab : Omega1 G →ₗ[ZMod 2] Tensor2 G) (sig : Tensor2 G →ₗ[ZMod 2] Tensor2 G)
    (η : Tensor2 G) : Tensor3 G :=
  ∑ᶠ p : TwoPath G, η p •
    (tmul21 (nab (basis1 ⟨(p.1.1, p.1.2.1), p.2.1⟩)) (basis1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩) +
      sigma12 sig
        (tmul12 (basis1 ⟨(p.1.1, p.1.2.1), p.2.1⟩) (nab (basis1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩))))

/-- Quantum Levi-Civita connection (QLC) on `G` over `F_2`. -/
structure QLC {V : Type*} (G : SimpleGraph V) where
  nabla : Omega1 G →ₗ[ZMod 2] Tensor2 G
  sigma : Tensor2 G →ₗ[ZMod 2] Tensor2 G
  sigma_lmul : ∀ (f : V → ZMod 2) (η : Tensor2 G), sigma (lmul2 f η) = lmul2 f (sigma η)
  sigma_rmul : ∀ (η : Tensor2 G) (f : V → ZMod 2), sigma (rmul2 η f) = rmul2 (sigma η) f
  leibniz_left : ∀ (f : V → ZMod 2) (ω : Omega1 G),
    nabla (lmul1 f ω) = tmul11 (extDeriv0 f) ω + lmul2 f (nabla ω)
  leibniz_right : ∀ (ω : Omega1 G) (f : V → ZMod 2),
    nabla (rmul1 ω f) = rmul2 (nabla ω) f + sigma (tmul11 ω (extDeriv0 f))
  torsion_free : ∀ ω : Omega1 G, WedgeEq (nabla ω) (extDeriv1Rep ω)
  metric_compat : nablaTensor2 nabla sigma (euclideanMetric G) = 0

/-- Star-preservation: `(dagger o sigma)^2 = id` and `sigma o dagger o nabla = nabla o *`. -/
def QLC.IsStarPreserving {V : Type*} {G : SimpleGraph V} (c : QLC G) : Prop :=
  (∀ η : Tensor2 G, dagger2 (c.sigma (dagger2 (c.sigma η))) = η) ∧
    (∀ ω : Omega1 G, c.sigma (dagger2 (c.nabla ω)) = c.nabla (star1 ω))

/-- Graph isomorphism setoid on `SimpleGraph (Fin n)`. -/
def graphIsoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) :=
  ⟨fun G H => Nonempty (G ≃g H),
    ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩⟩

/-- Eulerian graph: every vertex has even degree. -/
def IsEulerian {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x : V, Even (Set.ncard (G.neighborSet x))

/-- Co-Eulerian graph: every pair of distinct vertices has even codegree. -/
def IsCoEulerian {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y : V, x ≠ y → Even (Set.ncard (G.neighborSet x ∩ G.neighborSet y))

/-- Number `e_n` of connected Eulerian isomorphism classes on `Fin n`. -/
noncomputable def connEulerianCount (n : ℕ) : ℕ :=
  Nat.card {C : Quotient (graphIsoSetoid n) // C.out.Connected ∧ IsEulerian C.out}

/-- Total star-preserving QLC count `Q_{*, n}` across connected order-`n` classes. -/
noncomputable def starQLCTotal (n : ℕ) : ℕ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected}
      (fun D => Nat.card {c : QLC D.out // c.IsStarPreserving}) C

/-- Total QLC count `Q_n` across connected order-`n` classes. -/
noncomputable def totalQLCTotal (n : ℕ) : ℕ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected}
      (fun D => Nat.card (QLC D.out)) C

/-- Star-preserving QLC fraction `S_n = Q_{*, n} / Q_n` at order `n`. -/
noncomputable def starQLCFraction (n : ℕ) : ℝ :=
  (starQLCTotal n : ℝ) / (totalQLCTotal n : ℝ)

/-- Triangle edges of `G` (vertices of `D_*(G)`). -/
abbrev TriEdge {V : Type*} (G : SimpleGraph V) : Type _ :=
  {e : Sym2 V // ∃ x y z : V, e = s(x, y) ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x}

/-- Directed triangle edges of `G` (vertices of `D(G)`). -/
abbrev TriArrow {V : Type*} (G : SimpleGraph V) : Type _ :=
  {a : Arrow G // ∃ w : V, G.Adj a.1.1 w ∧ G.Adj a.1.2 w}

/-- Adjacency of `D_*(G)`: distinct edges sharing a triangle of `G`. -/
def antiGallaiAdj {V : Type*} (G : SimpleGraph V) (e₁ e₂ : TriEdge G) : Prop :=
  e₁ ≠ e₂ ∧ ∃ x y z : V, e₁.1 = s(x, y) ∧ e₂.1 = s(x, z) ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x

lemma antiGallaiAdj_symm {V : Type*} (G : SimpleGraph V) :
    Std.Symm (antiGallaiAdj G) :=
  ⟨fun _ _ ⟨hne, x, y, z, h1, h2, hxy, hyz, hzx⟩ =>
    ⟨hne.symm, x, z, y, h2, h1, hzx.symm, hyz.symm, hxy.symm⟩⟩

lemma antiGallaiAdj_loopless {V : Type*} (G : SimpleGraph V) :
    Std.Irrefl (antiGallaiAdj G) :=
  ⟨fun _ h => h.1 rfl⟩

/-- Isolate-removed anti-Gallai graph `D_*(G)`. -/
def antiGallai {V : Type*} (G : SimpleGraph V) : SimpleGraph (TriEdge G) where
  Adj := antiGallaiAdj G
  symm := antiGallaiAdj_symm G
  loopless := antiGallaiAdj_loopless G

/-- Adjacency of `D(G)`, joining `(x, w)` to `(u, x)` on each triangle. -/
def derivedCoverAdj {V : Type*} (G : SimpleGraph V) (a₁ a₂ : TriArrow G) : Prop :=
  (a₁.1.1.1 = a₂.1.1.2 ∧ G.Adj a₁.1.1.2 a₂.1.1.1) ∨
    (a₂.1.1.1 = a₁.1.1.2 ∧ G.Adj a₂.1.1.2 a₁.1.1.1)

lemma derivedCoverAdj_symm {V : Type*} (G : SimpleGraph V) :
    Std.Symm (derivedCoverAdj G) :=
  ⟨fun _ _ h => h.symm⟩

lemma derivedCoverAdj_loopless {V : Type*} (G : SimpleGraph V) :
    Std.Irrefl (derivedCoverAdj G) :=
  ⟨fun a h => h.elim (G.ne_of_adj a.1.2 ·.1) (G.ne_of_adj a.1.2 ·.1)⟩

/-- Directed derived double-cover graph `D(G)`. -/
def derivedCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (TriArrow G) where
  Adj := derivedCoverAdj G
  symm := derivedCoverAdj_symm G
  loopless := derivedCoverAdj_loopless G

/-- Reversal involution `(x, y) |-> (y, x)` on `TriArrow G`. -/
def revTriArrow {V : Type*} {G : SimpleGraph V} (a : TriArrow G) : TriArrow G :=
  ⟨⟨(a.1.1.2, a.1.1.1), G.adj_symm a.1.2⟩,
    ⟨a.2.choose, a.2.choose_spec.2, a.2.choose_spec.1⟩⟩

/-- Double-cover projection `TriArrow G -> TriEdge G`, `(x, y) |-> s(x, y)`. -/
def projTriArrow {V : Type*} {G : SimpleGraph V} (a : TriArrow G) : TriEdge G :=
  ⟨s(a.1.1.1, a.1.1.2), a.1.1.1, a.1.1.2, a.2.choose, rfl, a.1.2,
    a.2.choose_spec.2, G.adj_symm a.2.choose_spec.1⟩

/-- Star-preserving moduli dimension `d^*(G) = |pi_0(D_*(G))|`. -/
noncomputable def dStar {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card (antiGallai G).ConnectedComponent

/-- Full QLC moduli dimension `d(G) = |pi_0(D(G))|`. -/
noncomputable def dTot {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card (derivedCover G).ConnectedComponent

/-- Split component of `D_*(G)`: no directed lift reaches its reversal in `D(G)`. -/
def IsSplitComponent {V : Type*} {G : SimpleGraph V}
    (C : (antiGallai G).ConnectedComponent) : Prop :=
  ∀ a : TriArrow G, (antiGallai G).connectedComponentMk (projTriArrow a) = C →
    ¬(derivedCover G).Reachable a (revTriArrow a)

/-- Split component count `s(G)` of `D(G) -> D_*(G)`. -/
noncomputable def splitCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {C : (antiGallai G).ConnectedComponent // IsSplitComponent C}

/-- Braiding count `b(G) in {0, 1, 2}` from Eulerian and co-Eulerian indicators. -/
noncomputable def braidingCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Set.indicator {H : SimpleGraph V | IsEulerian H} 1 G +
    Set.indicator {H : SimpleGraph V | IsCoEulerian H} 1 G

/-- Eulerian partition function `Z_n(u, v) = sum_{[G]} u^{d^*(G)} v^{s(G)}`. -/
noncomputable def eulerianPartitionFn (n : ℕ) (u v : ℝ) : ℝ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected ∧ IsEulerian D.out}
      (fun D => u ^ dStar D.out * v ^ splitCount D.out) C

/-! ### Elementary `ZMod 2` arithmetic -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  simpa [← two_mul] using mul_eq_zero_of_left (ZMod.natCast_self 2) x

private lemma zmod2_sub (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (zmod2_add_self y)]

private lemma zmod2_eq_iff_add_eq_zero (x y : ZMod 2) : x = y ↔ x + y = 0 :=
  ⟨fun h => h ▸ zmod2_add_self x, fun h => by
    rw [← add_zero x, ← h, ← add_assoc, zmod2_add_self, zero_add]⟩

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | k, hk⟩
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd hk (by change ¬k + 2 < 2; omega)

private lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

private lemma zmod2_natCast_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ Even k := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma zmod2_sum_const {ι : Type*} (s : Finset ι) (c : ZMod 2) :
    ∑ _ ∈ s, c = (s.card : ZMod 2) * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

private lemma s1_zmod2_cancel (x y : ZMod 2) : x + y + y = x := by
  rw [add_assoc, zmod2_add_self, add_zero]

private lemma s1_zmod2_cancel_left (x y : ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self, zero_add]

/-! ### Two-sheeted cover `D(G) -> D_*(G)` and split components -/

private lemma revTriArrow_involutive {V : Type*} {G : SimpleGraph V} :
    Function.Involutive (revTriArrow (G := G)) := fun _ => Subtype.ext (Subtype.ext rfl)

private lemma projTriArrow_rev {V : Type*} {G : SimpleGraph V} (a : TriArrow G) :
    projTriArrow (revTriArrow a) = projTriArrow a := Subtype.ext Sym2.eq_swap

private lemma projTriArrow_eq_iff {V : Type*} {G : SimpleGraph V} (a b : TriArrow G) :
    projTriArrow a = projTriArrow b ↔ a = b ∨ a = revTriArrow b :=
  ⟨fun h => (Sym2.eq_iff.mp (Subtype.ext_iff.mp h)).imp
      (fun h => Subtype.ext (Subtype.ext (Prod.ext h.1 h.2)))
      fun h => Subtype.ext (Subtype.ext (Prod.ext h.1 h.2)),
    by rintro (rfl | rfl); exacts [rfl, projTriArrow_rev b]⟩

private lemma projTriArrow_surjective {V : Type*} {G : SimpleGraph V} :
    Function.Surjective (projTriArrow (G := G)) := fun ⟨_, x, y, z, h, hxy, hyz, hzx⟩ =>
  ⟨⟨⟨(x, y), hxy⟩, z, hzx.symm, hyz⟩, Subtype.ext h.symm⟩

private lemma derivedCover_reachable_rev {V : Type*} {G : SimpleGraph V} {a b : TriArrow G}
    (h : (derivedCover G).Reachable a b) :
    (derivedCover G).Reachable (revTriArrow a) (revTriArrow b) := by
  obtain ⟨w⟩ := h; induction w with
  | nil => exact .refl _
  | cons h _ ih => exact (SimpleGraph.Adj.reachable (h.symm.imp
      (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩)).trans ih

private lemma projTriArrow_reachable {V : Type*} {G : SimpleGraph V} {a b : TriArrow G}
    (h : (derivedCover G).Reachable a b) :
    (antiGallai G).Reachable (projTriArrow a) (projTriArrow b) := by
  have aux : ∀ {u v : TriArrow G}, u.1.1.1 = v.1.1.2 ∧ G.Adj u.1.1.2 v.1.1.1 →
      (antiGallai G).Adj (projTriArrow u) (projTriArrow v) := fun {u v} ⟨e, ha⟩ =>
    ⟨fun hp => ((projTriArrow_eq_iff u v).mp hp).elim (fun h => G.ne_of_adj u.1.2 (h ▸ e))
        fun h => G.ne_of_adj ha (congrArg (·.1.1.2) h),
      u.1.1.1, u.1.1.2, v.1.1.1, rfl, e ▸ Sym2.eq_swap, u.1.2, ha, e.symm ▸ v.1.2⟩
  obtain ⟨w⟩ := h; induction w with
  | nil => exact .refl _
  | cons h _ ih => exact (h.elim aux fun h => (aux h).symm).reachable.trans ih

private lemma lift_antiGallai_reachable {V : Type*} {G : SimpleGraph V}
    {a b : TriArrow G} (h : (antiGallai G).Reachable (projTriArrow a) (projTriArrow b)) :
    (derivedCover G).Reachable a b ∨ (derivedCover G).Reachable a (revTriArrow b) := by
  suffices ∀ {e₁ e₂}, (antiGallai G).Reachable e₁ e₂ → ∀ u, projTriArrow u = e₁ →
      ∃ c, projTriArrow c = e₂ ∧ (derivedCover G).Reachable u c by
    obtain ⟨c, hc, hac⟩ := this h a rfl
    rcases (projTriArrow_eq_iff c b).mp hc with rfl | rfl; exacts [.inl hac, .inr hac]
  intro e₁ e₂ ⟨w⟩; induction w with
  | nil => exact fun u hu => ⟨u, hu, .refl _⟩
  | cons huv _ ih =>
    rintro u rfl; obtain ⟨_, x, y, z, h1, h2, _, hyz, hzx⟩ := huv
    obtain ⟨c, hc, huc⟩ : ∃ c, projTriArrow c = _ ∧ (derivedCover G).Adj u c :=
      (Sym2.eq_iff.mp h1).elim
        (fun ⟨hx, hy⟩ => by subst hx hy; exact ⟨⟨⟨(z, u.1.1.1), hzx⟩, u.1.1.2, hyz.symm, u.1.2⟩,
          Subtype.ext (Sym2.eq_swap.trans h2.symm), .inl ⟨rfl, hyz⟩⟩)
        fun ⟨hx, hy⟩ => by subst hx hy; exact
          ⟨⟨⟨(u.1.1.2, z), hzx.symm⟩, u.1.1.1, u.1.2.symm, hyz.symm⟩,
            Subtype.ext h2.symm, .inr ⟨rfl, hyz.symm⟩⟩
    exact let ⟨d, hd, hcd⟩ := ih c hc; ⟨d, hd, huc.reachable.trans hcd⟩

/-- For a finite graph `G`, `d(G) = d^*(G) + s(G)` and `s(G) <= d^*(G)`. -/
theorem dTot_eq_dStar_add_splitCount {V : Type*} [Finite V] (G : SimpleGraph V) :
    dTot G = dStar G + splitCount G ∧ splitCount G ≤ dStar G := by
  let projC : (derivedCover G).ConnectedComponent → (antiGallai G).ConnectedComponent :=
    Quotient.lift (s := (derivedCover G).reachableSetoid)
      (fun a => (antiGallai G).connectedComponentMk (projTriArrow a))
      fun _ _ h => SimpleGraph.ConnectedComponent.sound (projTriArrow_reachable h)
  have hrep : ∀ C, ∃ a, (antiGallai G).connectedComponentMk (projTriArrow a) = C := fun C =>
    let ⟨e, h⟩ := C.exists_rep
    ⟨_, (congrArg _ (projTriArrow_surjective e).choose_spec).trans h⟩
  let rep (C) := (hrep C).choose
  let sec (C) := (derivedCover G).connectedComponentMk (rep C)
  let rsec (C : {C // IsSplitComponent C}) :=
    (derivedCover G).connectedComponentMk (revTriArrow (rep C.1))
  have hp1 : ∀ C, projC (sec C) = C := fun C => (hrep C).choose_spec
  have hp2 : ∀ C, projC (rsec C) = C.1 := fun C =>
    (congrArg (antiGallai G).connectedComponentMk (projTriArrow_rev _)).trans (hp1 C.1)
  have hno : ∀ C₁ C₂, sec C₁ ≠ rsec C₂ := fun C₁ C₂ h => by
    obtain rfl : C₁ = C₂.1 := by simpa [hp1, hp2] using congrArg projC h
    exact C₂.2 _ (hp1 C₂.1) (SimpleGraph.ConnectedComponent.exact h)
  have hbij : Function.Bijective (Sum.elim sec rsec) := ⟨by
    rintro (C₁ | C₁) (C₂ | C₂) h
    · exact congrArg Sum.inl (by simpa [hp1] using congrArg projC h)
    · exact absurd h (hno C₁ C₂)
    · exact absurd h.symm (hno C₂ C₁)
    · exact congrArg Sum.inr (Subtype.ext (by simpa [hp2] using congrArg projC h)),
    fun D => by
      obtain ⟨b, rfl⟩ := D.exists_rep
      let C := (antiGallai G).connectedComponentMk (projTriArrow b)
      refine (lift_antiGallai_reachable (SimpleGraph.ConnectedComponent.exact (hp1 C))).elim
        (fun h => ⟨.inl C, SimpleGraph.ConnectedComponent.sound h⟩) fun h => ?_
      have h' : (derivedCover G).Reachable (revTriArrow (rep C)) b :=
        revTriArrow_involutive b ▸ derivedCover_reachable_rev h
      by_cases hS : IsSplitComponent C
      · exact ⟨.inr ⟨C, hS⟩, SimpleGraph.ConnectedComponent.sound h'⟩
      · obtain ⟨a, haC, har⟩ : ∃ a, (antiGallai G).connectedComponentMk (projTriArrow a) = C ∧
            (derivedCover G).Reachable a (revTriArrow a) := by
          by_contra hn; exact hS fun a ha hr => hn ⟨a, ha, hr⟩
        have h0 := (lift_antiGallai_reachable (SimpleGraph.ConnectedComponent.exact
          ((hp1 C).trans haC.symm))).elim
            (fun u => u.trans (har.trans (derivedCover_reachable_rev u.symm)))
            fun u => u.trans (har.symm.trans (revTriArrow_involutive a ▸
              derivedCover_reachable_rev u.symm))
        exact ⟨.inl C, SimpleGraph.ConnectedComponent.sound (h0.trans h')⟩⟩
  exact ⟨by unfold dTot dStar splitCount; rw [← Nat.card_congr (.ofBijective _ hbij), Nat.card_sum],
    Finite.card_subtype_le _⟩

private lemma not_isSplitComponent_of_k4 {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂) (h03 : G.Adj v₀ v₃)
    (h12 : G.Adj v₁ v₂) (h13 : G.Adj v₁ v₃) (h23 : G.Adj v₂ v₃) :
    let a01 : TriArrow G := ⟨⟨(v₀, v₁), h01⟩, ⟨v₂, h02, h12⟩⟩
    ¬IsSplitComponent ((antiGallai G).connectedComponentMk (projTriArrow a01)) := by
  intro a01 hS
  let a20 : TriArrow G := ⟨⟨(v₂, v₀), h02.symm⟩, v₁, h12.symm, h01⟩
  let a03 : TriArrow G := ⟨⟨(v₀, v₃), h03⟩, v₁, h01, h13.symm⟩
  have h1 : (derivedCover G).Adj a01 a20 := .inl ⟨rfl, h12⟩
  have h2 : (derivedCover G).Adj a20 a03 := .inr ⟨rfl, h23.symm⟩
  have h3 : (derivedCover G).Adj a03 (revTriArrow a01) := .inl ⟨rfl, h13.symm⟩
  exact hS a01 rfl (h1.reachable.trans (h2.reachable.trans h3.reachable))

/-! ### Inner presentation, torsion-freeness, and metric equations over `F_2` -/

private noncomputable abbrev s1_ind {α : Type*} (a : α) : α → ZMod 2 := Set.indicator {a} 1

private lemma s1_ind_self {α : Type*} (a : α) : s1_ind a a = 1 := Set.indicator_of_mem rfl 1

private lemma s1_ind_ne {α : Type*} {a b : α} (h : b ≠ a) : s1_ind a b = 0 :=
  Set.indicator_of_notMem h 1

private lemma s1_b1_self {V : Type*} {G : SimpleGraph V} (e : Arrow G) : basis1 e e = 1 :=
  s1_ind_self e

private lemma s1_b1_ne {V : Type*} {G : SimpleGraph V} {e a : Arrow G} (h : a ≠ e) :
    basis1 e a = 0 := s1_ind_ne h

private lemma s1_b2_self {V : Type*} {G : SimpleGraph V} (p : TwoPath G) : basis2 p p = 1 :=
  s1_ind_self p

private lemma s1_b2_ne {V : Type*} {G : SimpleGraph V} {p q : TwoPath G} (h : q ≠ p) :
    basis2 p q = 0 := s1_ind_ne h

private lemma s1_basis_expand {α : Type*} [Fintype α] (f : α → ZMod 2) :
    f = ∑ x : α, f x • s1_ind x := funext fun y => by
  rw [Finset.sum_apply, Finset.sum_eq_single y
    (fun x _ h => by rw [Pi.smul_apply, s1_ind_ne h.symm, smul_zero])
    fun h => absurd (Finset.mem_univ y) h, Pi.smul_apply, s1_ind_self, smul_eq_mul, mul_one]

private lemma s1_sum_sub_ite {V α : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid α]
    {P : V → Prop} [DecidablePred P] (j₀ : {j : V // P j}) (f : {j : V // P j} → α) :
    (∑ j : {j : V // P j}, if j.1 = j₀.1 then f j else 0) = f j₀ := by
  rw [Finset.sum_eq_single j₀ (fun j _ hj => if_neg fun h => hj (Subtype.ext h))
    fun h => absurd (Finset.mem_univ _) h, if_pos rfl]

private lemma s1_ind_mul {α β : Type*} (g : α → β) (a x : α) :
    s1_ind (g a) (g x) * s1_ind a x = s1_ind a x := by
  by_cases h : x = a; · subst h; simp
  · simp [s1_ind_ne h]

private lemma sigma_endpoint_zero {V : Type*} {G : SimpleGraph V}
    (sig : Tensor2 G →ₗ[ZMod 2] Tensor2 G)
    (hl : ∀ f η, sig (lmul2 f η) = lmul2 f (sig η))
    (hr : ∀ η f, sig (rmul2 η f) = rmul2 (sig η) f)
    (r p : TwoPath G) (h : p.1.1 ≠ r.1.1 ∨ p.1.2.2 ≠ r.1.2.2) :
    sig (basis2 r) p = 0 := h.elim
  (fun h1 => by
    simpa [lmul2, show lmul2 (s1_ind r.1.1) (basis2 r) = basis2 r from
      funext (s1_ind_mul (fun q : TwoPath G => q.1.1) r), s1_ind_ne h1] using
      congrFun (hl (s1_ind r.1.1) (basis2 r)) p)
  fun h2 => by
    simpa [rmul2, show rmul2 (basis2 r) (s1_ind r.1.2.2) = basis2 r from funext fun q =>
      (mul_comm ..).trans (s1_ind_mul (fun q : TwoPath G => q.1.2.2) r q), s1_ind_ne h2] using
      congrFun (hr (basis2 r) (s1_ind r.1.2.2)) p

private lemma s1_sig_tmul_theta {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (sig : Tensor2 G →ₗ[ZMod 2] Tensor2 G) (hr : ∀ η f, sig (rmul2 η f) = rmul2 (sig η) f)
    (e : Arrow G) (p : TwoPath G) : sig (tmul11 (basis1 e) (thetaForm G)) p =
      if h : G.Adj e.1.2 p.1.2.2 then sig (basis2 ⟨(e.1.1, e.1.2, p.1.2.2), ⟨e.2, h⟩⟩) p
      else 0 := by
  have h1 := congrFun (hr (tmul11 (basis1 e) (thetaForm G)) (s1_ind p.1.2.2)) p
  rw [rmul2, s1_ind_self, mul_one, show rmul2 (tmul11 (basis1 e) (thetaForm G)) (s1_ind p.1.2.2) =
      if h : G.Adj e.1.2 p.1.2.2 then basis2 ⟨(e.1.1, e.1.2, p.1.2.2), ⟨e.2, h⟩⟩ else 0 from
    funext fun ⟨⟨qx, qy, qz⟩, hq1, hq2⟩ => by
      rcases e with ⟨⟨ex, ey⟩, he⟩; simp only [rmul2, tmul11, thetaForm, mul_one]
      by_cases hq : (⟨(qx, qy), hq1⟩ : Arrow G) = ⟨(ex, ey), he⟩ ∧ qz = p.1.2.2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Subtype.ext_iff.mp hq.1); cases hq.2
        rw [s1_b1_self, one_mul, s1_ind_self, dif_pos hq2, s1_b2_self]
      · have h0 : basis1 ⟨(ex, ey), he⟩ ⟨(qx, qy), hq1⟩ * s1_ind p.1.2.2 qz = 0 := by
          by_cases h : (⟨(qx, qy), hq1⟩ : Arrow G) = ⟨(ex, ey), he⟩
          · rw [s1_ind_ne (hq ⟨h, ·⟩), mul_zero]
          · rw [s1_b1_ne h, zero_mul]
        rw [h0]; split_ifs
        · exact (s1_b2_ne fun k => hq ⟨Subtype.ext (Prod.ext (congrArg (·.1.1) k)
            (congrArg (·.1.2.1) k)), congrArg (·.1.2.2) k⟩).symm
        · rfl] at h1
  rw [← h1]; split_ifs <;> simp

private noncomputable def alphaOf {V : Type*} {G : SimpleGraph V} (c : QLC G) (ω : Omega1 G) :
    Tensor2 G := c.nabla ω + tmul11 (thetaForm G) ω + c.sigma (tmul11 ω (thetaForm G))

private lemma alphaOf_support {V : Type*} {G : SimpleGraph V} (c : QLC G) (e : Arrow G)
    (p : TwoPath G) (h : p.1.1 ≠ e.1.1 ∨ p.1.2.2 ≠ e.1.2) : alphaOf c (basis1 e) p = 0 := by
  by_cases h1 : p.1.1 = e.1.1
  · have h2 := h.resolve_left (not_not.mpr h1)
    have hrm : rmul1 (basis1 e) (s1_ind p.1.2.2) = 0 := funext fun a => by
      by_cases ha : a = e; · subst ha; simp [rmul1, s1_ind_ne h2.symm]
      · simp [rmul1, s1_b1_ne ha]
    have htm : tmul11 (basis1 e) (extDeriv0 (s1_ind p.1.2.2)) =
        rmul2 (tmul11 (basis1 e) (thetaForm G)) (s1_ind p.1.2.2) := funext fun q => by
      simp only [tmul11, extDeriv0, rmul2, thetaForm, mul_one]
      by_cases hq : (⟨(q.1.1, q.1.2.1), q.2.1⟩ : Arrow G) = e
      · have hd : s1_ind p.1.2.2 q.1.2.1 = 0 := by
          rw [show q.1.2.1 = e.1.2 from congrArg (·.1.2) hq]; exact s1_ind_ne h2.symm
        rw [hd, sub_zero]
      · simp [s1_b1_ne hq]
    have hR := congrFun (c.leibniz_right (basis1 e) (s1_ind p.1.2.2)) p
    simp only [hrm, map_zero, htm, c.sigma_rmul, Pi.add_apply, rmul2, s1_ind_self, mul_one,
      Pi.zero_apply] at hR
    rw [alphaOf, Pi.add_apply, Pi.add_apply, tmul11, thetaForm, one_mul,
      s1_b1_ne fun k => h2 (congrArg (·.1.2) k), add_zero, ← hR]
  · have hdb : ∀ a : Arrow G, s1_ind e.1.1 a.1.1 * basis1 e a = basis1 e a :=
      s1_ind_mul (fun a : Arrow G => a.1.1) e
    have hL := congrFun (c.leibniz_left (s1_ind e.1.1) (basis1 e)) p
    have hS := congrFun (c.sigma_lmul (s1_ind e.1.1) (tmul11 (basis1 e) (thetaForm G))) p
    rw [show lmul1 (s1_ind e.1.1) (basis1 e) = basis1 e from funext hdb] at hL
    rw [show lmul2 (s1_ind e.1.1) (tmul11 (basis1 e) (thetaForm G)) =
        tmul11 (basis1 e) (thetaForm G) from funext fun q => by
      simpa only [lmul2, tmul11, thetaForm, mul_one] using hdb ⟨(q.1.1, q.1.2.1), q.2.1⟩] at hS
    simp only [Pi.add_apply, tmul11, extDeriv0, lmul2, s1_ind_ne h1, sub_zero, zero_mul,
      add_zero] at hL hS
    rw [alphaOf, Pi.add_apply, Pi.add_apply, hL, hS, add_zero, tmul11, thetaForm, one_mul,
      hdb ⟨(p.1.2.1, p.1.2.2), p.2.2⟩, zmod2_add_self]

private noncomputable def sigmaParam {V : Type*} {G : SimpleGraph V} (c : QLC G)
    (r : TwoPath G) : ZMod 2 := c.sigma (basis2 r) r + 1

private lemma sigma_basis2_apply {V : Type*} {G : SimpleGraph V} (c : QLC G)
    (r p : TwoPath G) (h1 : p.1.1 = r.1.1) (h2 : p.1.2.2 = r.1.2.2) :
    c.sigma (basis2 r) p = basis2 r p + sigmaParam c r := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let e : Arrow G := ⟨(r.1.1, r.1.2.1), r.2.1⟩
  have hnab : ∀ q : TwoPath G, q.1.1 = r.1.1 → q.1.2.2 = r.1.2.2 →
      c.nabla (basis1 e) q - extDeriv1Rep (basis1 e) q = c.sigma (basis2 r) q + basis2 r q := by
    intro q hq1 hq2
    have hnq : c.nabla (basis1 e) q =
        tmul11 (thetaForm G) (basis1 e) q + c.sigma (tmul11 (basis1 e) (thetaForm G)) q :=
      (zmod2_eq_iff_add_eq_zero _ _).mpr <| by
        simpa only [alphaOf, Pi.add_apply, add_assoc] using
          alphaOf_support c e q (.inr (hq2.trans_ne (G.ne_of_adj r.2.2).symm))
    have htm : tmul11 (basis1 e) (thetaForm G) q = basis2 r q := by
      simp only [tmul11, thetaForm, mul_one]; by_cases hqr : q = r
      · subst hqr; rw [s1_b1_self, s1_b2_self]
      · rw [s1_b2_ne hqr, s1_b1_ne fun k =>
          hqr (Subtype.ext (Prod.ext hq1 (Prod.ext (congrArg (·.1.2) k) hq2)))]
    have hadj : G.Adj e.1.2 q.1.2.2 := hq2.symm ▸ r.2.2
    have hr : ∀ t s b : ZMod 2, t + s + (t + b) = t + t + (s + b) := by intros; ring
    rw [zmod2_sub, hnq, extDeriv1Rep, Pi.add_apply, htm, s1_sig_tmul_theta c.sigma c.sigma_rmul,
      dif_pos hadj, show (⟨(e.1.1, e.1.2, q.1.2.2), ⟨e.2, hadj⟩⟩ : TwoPath G) = r from
        Subtype.ext (Prod.ext rfl (Prod.ext rfl hq2)), hr, zmod2_add_self, zero_add]
  have htf := c.torsion_free (basis1 e) p r h1 h2
  rw [hnab p h1 h2, hnab r rfl rfl, s1_b2_self] at htf
  rw [sigmaParam, ← htf, add_comm (basis2 r p), s1_zmod2_cancel]

private noncomputable def alphaParam {V : Type*} {G : SimpleGraph V} (c : QLC G)
    (e : Arrow G) : ZMod 2 :=
  let _ := Classical.propDecidable (∃ u : V, G.Adj e.1.1 u ∧ G.Adj u e.1.2)
  if h : ∃ u : V, G.Adj e.1.1 u ∧ G.Adj u e.1.2 then
    alphaOf c (basis1 e) ⟨(e.1.1, h.choose, e.1.2), h.choose_spec⟩ else 0

private lemma nabla_basis1_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V} (c : QLC G)
    (e : Arrow G) (p : TwoPath G) : c.nabla (basis1 e) p =
      tmul11 (thetaForm G) (basis1 e) p + c.sigma (tmul11 (basis1 e) (thetaForm G)) p +
        if p.1.1 = e.1.1 ∧ p.1.2.2 = e.1.2 then alphaParam c e else 0 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  suffices ha : alphaOf c (basis1 e) p =
      if p.1.1 = e.1.1 ∧ p.1.2.2 = e.1.2 then alphaParam c e else 0 by
    rw [← ha, alphaOf, Pi.add_apply, Pi.add_apply, add_assoc (c.nabla _ p),
      add_comm (c.nabla _ p), s1_zmod2_cancel_left]
  by_cases hp : p.1.1 = e.1.1 ∧ p.1.2.2 = e.1.2
  · have hex : ∃ u, G.Adj e.1.1 u ∧ G.Adj u e.1.2 := ⟨p.1.2.1, hp.1 ▸ p.2.1, hp.2 ▸ p.2.2⟩
    have hblk : ∀ q : TwoPath G, q.1.2.2 = e.1.2 →
        c.nabla (basis1 e) q - extDeriv1Rep (basis1 e) q = alphaOf c (basis1 e) q := fun q hq2 => by
      have hsg : c.sigma (tmul11 (basis1 e) (thetaForm G)) q = 0 := by
        rw [s1_sig_tmul_theta c.sigma c.sigma_rmul e q, dif_neg (hq2.symm ▸ G.loopless.irrefl _)]
      have htm : tmul11 (basis1 e) (thetaForm G) q = 0 := by
        rw [tmul11, thetaForm, mul_one]
        exact s1_b1_ne fun k => G.ne_of_adj q.2.2 ((congrArg (·.1.2) k).trans hq2.symm)
      simp only [zmod2_sub, extDeriv1Rep, alphaOf, Pi.add_apply, hsg, htm, add_zero]
    rw [if_pos hp, alphaParam, dif_pos hex, ← hblk p hp.2, ← hblk _ rfl]
    exact c.torsion_free (basis1 e) p ⟨(e.1.1, hex.choose, e.1.2), hex.choose_spec⟩ hp.1 hp.2
  · rw [if_neg hp]; exact alphaOf_support c e p (not_and_or.mp hp)

/-! ### Explicit evaluation of `nablaTensor2` on the Euclidean metric -/

private abbrev s1_Mid {V : Type*} (G : SimpleGraph V) (a c : V) : Type _ :=
  {j : V // G.Adj a j ∧ G.Adj j c}

private lemma s1_metric_coeff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (nab : Omega1 G →ₗ[ZMod 2] Tensor2 G)
    (sig : Tensor2 G →ₗ[ZMod 2] Tensor2 G) (L : TwoPath G → ZMod 2) (A : TriArrow G → ZMod 2)
    (hsl : ∀ f η, sig (lmul2 f η) = lmul2 f (sig η))
    (hsr : ∀ η f, sig (rmul2 η f) = rmul2 (sig η) f)
    (hsig : ∀ r p : TwoPath G, p.1.1 = r.1.1 → p.1.2.2 = r.1.2.2 →
      sig (basis2 r) p = basis2 r p + L r)
    (hnab : ∀ (e : Arrow G) (p : TwoPath G), nab (basis1 e) p =
      tmul11 (thetaForm G) (basis1 e) p + sig (tmul11 (basis1 e) (thetaForm G)) p +
        if h : p.1.1 = e.1.1 ∧ p.1.2.2 = e.1.2 then
          A ⟨e, p.1.2.1, Eq.ndrec (motive := (G.Adj · p.1.2.1)) p.2.1 h.1,
            G.adj_symm (Eq.ndrec p.2.2 h.2)⟩ else 0)
    (t : ThreePath G) : nablaTensor2 nab sig (euclideanMetric G) t =
      (if t.1.2.1 = t.1.2.2.2 then 1 else 0) +
        (if h : t.1.1 = t.1.2.2.2 then A ⟨⟨(t.1.2.2.2, t.1.2.2.1), t.2.2.2.symm⟩, t.1.2.1,
          Eq.ndrec (motive := (G.Adj · t.1.2.1)) t.2.1 h, t.2.2.1.symm⟩ else 0) +
        ∑ j : s1_Mid G t.1.1 t.1.2.2.1,
          ((if h : G.Adj t.1.1 t.1.2.2.2 then (if t.1.2.2.1 = t.1.1 then 1 else 0) +
              L ⟨(j.1, t.1.1, t.1.2.2.2), ⟨j.2.1.symm, h⟩⟩ else 0) +
            (if h : t.1.2.2.2 = t.1.1 then A ⟨⟨(j.1, t.1.1), j.2.1.symm⟩,
              t.1.2.2.1, j.2.2, G.adj_symm (Eq.ndrec t.2.2.2 h)⟩ else 0)) *
          ((if j.1 = t.1.2.1 then 1 else 0) + L ⟨(t.1.1, j.1, t.1.2.2.1), j.2⟩) := by
  rcases t with ⟨⟨a, b, c₀, d⟩, hab, hbc, hcd⟩
  let loop (e : Arrow G) : TwoPath G := ⟨(e.1.1, e.1.2, e.1.1), ⟨e.2, e.2.symm⟩⟩
  let rev (e : Arrow G) : Arrow G := ⟨(e.1.2, e.1.1), e.2.symm⟩
  unfold nablaTensor2
  rw [finsum_eq_sum_of_fintype, Finset.sum_apply]; simp only [Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  have hloop : ∀ F : TwoPath G → ZMod 2,
      ∑ p, euclideanMetric G p * F p = ∑ e : Arrow G, F (loop e) := fun F =>
    (Finset.sum_of_injOn loop
      (fun _ _ _ _ h => Subtype.ext (Prod.ext (congrArg (·.1.1) h) (congrArg (·.1.2.1) h)))
      (fun _ _ => Finset.mem_univ _)
      (fun p _ hn => by
        have hm : p ∉ {q : TwoPath G | q.1.1 = q.1.2.2} := fun h =>
          hn ⟨⟨(p.1.1, p.1.2.1), p.2.1⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Subtype.ext (Prod.ext rfl (Prod.ext rfl h))⟩
        rw [euclideanMetric, Set.indicator_of_notMem hm, zero_mul])
      fun e _ => by
        have hm : loop e ∈ {q : TwoPath G | q.1.1 = q.1.2.2} := rfl
        rw [euclideanMetric, Set.indicator_of_mem hm]; exact (one_mul _).symm).symm
  rw [hloop]; simp only [loop, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_eq_single (⟨(d, c₀), hcd.symm⟩ : Arrow G)
      (fun e _ hne => by rw [tmul21, s1_b1_ne fun k => hne (Subtype.ext
        (Prod.ext (congrArg (·.1.2) k).symm (congrArg (·.1.1) k).symm)), mul_zero])
      fun h => absurd (Finset.mem_univ _) h, tmul21, s1_b1_self, mul_one, hnab,
      s1_sig_tmul_theta sig hsr, dif_neg (G.loopless.irrefl c₀), add_zero]
    congr 1
    · simp only [tmul11, thetaForm, one_mul]; by_cases h : b = d
      · subst h; rw [if_pos rfl, s1_b1_self]
      · rw [if_neg h, s1_b1_ne fun k => h (congrArg (·.1.1) k)]
    · dsimp only; by_cases h : a = d
      · rw [dif_pos ⟨h, rfl⟩, dif_pos h]
      · rw [dif_neg fun k : a = d ∧ c₀ = c₀ => h k.1, dif_neg h]
  · have hE : ∀ e : Arrow G,
        sigma12 sig (tmul12 (basis1 e) (nab (basis1 (rev e)))) ⟨(a, b, c₀, d), ⟨hab, hbc, hcd⟩⟩ =
        if h : e.1.1 = a ∧ G.Adj e.1.2 c₀ then
          nab (basis1 (rev e)) ⟨(e.1.2, c₀, d), ⟨h.2, hcd⟩⟩ *
            sig (basis2 ⟨(a, e.1.2, c₀), ⟨h.1 ▸ e.2, h.2⟩⟩) ⟨(a, b, c₀), ⟨hab, hbc⟩⟩
        else 0 := fun ⟨⟨x, j⟩, hxj⟩ => by
      unfold sigma12; rw [finsum_eq_sum_of_fintype]; dsimp only
      by_cases hc : x = a ∧ G.Adj j c₀
      · rw [dif_pos hc]; rcases hc with ⟨rfl, hjc⟩
        rw [Finset.sum_eq_single ⟨⟨(x, j, c₀), ⟨hxj, hjc⟩⟩, rfl⟩
          (fun q _ hq => by change (basis1 _ _ * _) * _ = 0; rw [s1_b1_ne fun k => hq (Subtype.ext
            (Subtype.ext (Prod.ext (congrArg (·.1.1) k) (Prod.ext (congrArg (·.1.2) k) q.2)))),
            zero_mul, zero_mul]) fun h => absurd (Finset.mem_univ _) h]
        change (basis1 _ _ * _) * _ = _; rw [s1_b1_self, one_mul]
      · rw [dif_neg hc]; refine Finset.sum_eq_zero fun q _ => ?_
        by_cases he : (⟨(q.1.1.1, q.1.1.2.1), q.1.2.1⟩ : Arrow G) = ⟨(x, j), hxj⟩
        · have h2 : q.1.1.2.1 = j := congrArg (·.1.2) he
          have hqc : G.Adj q.1.1.2.1 c₀ := Eq.ndrec q.1.2.2 q.2
          rw [sigma_endpoint_zero sig hsl hsr q.1 _ (.inl fun ha => hc
            ⟨(congrArg (·.1.1) he).symm.trans ha.symm, h2 ▸ hqc⟩), mul_zero]
        · change (basis1 _ _ * _) * _ = 0; rw [s1_b1_ne he, zero_mul, zero_mul]
    refine (Finset.sum_congr rfl fun e _ => hE e).trans ?_
    rw [← Finset.sum_of_injOn (fun j : s1_Mid G a c₀ => (⟨(a, j.1), j.2.1⟩ : Arrow G))
      (fun _ _ _ _ h => Subtype.ext (congrArg (·.1.2) h)) (fun _ _ => Finset.mem_univ _)
      (fun e _ hn => dif_neg fun h : e.1.1 = a ∧ G.Adj e.1.2 c₀ =>
        hn ⟨⟨e.1.2, h.1 ▸ e.2, h.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
          Subtype.ext (Prod.ext h.1.symm rfl)⟩)
      fun j _ => (dif_pos (⟨rfl, j.2.2⟩ : a = a ∧ G.Adj j.1 c₀)).symm]
    refine Finset.sum_congr rfl fun j _ => congrArg₂ _ ?_ ?_
    · rw [hnab, tmul11, thetaForm, one_mul, s1_b1_ne fun k =>
        G.ne_of_adj j.2.2 (congrArg (·.1.1) k).symm, zero_add, s1_sig_tmul_theta sig hsr]
      dsimp only [rev]; congr 1
      · split_ifs with had hca
        · subst hca; rw [hsig ⟨(j.1, c₀, d), _⟩ ⟨(j.1, c₀, d), _⟩ rfl rfl, s1_b2_self]
        · rw [hsig ⟨(j.1, a, d), _⟩ ⟨(j.1, c₀, d), _⟩ rfl rfl,
            s1_b2_ne fun k => hca (congrArg (·.1.2.1) k)]
        · rfl
      · by_cases h : d = a
        · rw [dif_pos ⟨rfl, h⟩, dif_pos h]
        · rw [dif_neg fun k : j.1 = j.1 ∧ d = a => h k.2, dif_neg h]
    · rw [hsig ⟨(a, j.1, c₀), j.2⟩ ⟨(a, b, c₀), _⟩ rfl rfl]; congr 1; split_ifs with h
      · rw [show (⟨(a, b, c₀), ⟨hab, hbc⟩⟩ : TwoPath G) = ⟨(a, j.1, c₀), j.2⟩ from
          Subtype.ext (Prod.ext rfl (Prod.ext h.symm rfl)), s1_b2_self]
      · exact s1_b2_ne fun k => h (congrArg (·.1.2.1) k).symm

/-! ### Classification of braidings and `alpha`-moduli on connected graphs -/

private lemma s1_ncard_mid {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) : Set.ncard (G.neighborSet a ∩ G.neighborSet b) = Fintype.card (s1_Mid G a b) := by
  let _ : DecidableEq V := Classical.decEq V
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Fintype.card_congr ⟨fun j => ⟨j.1, j.2.1, j.2.2.symm⟩,
    fun j => ⟨j.1, j.2.1, j.2.2.symm⟩, fun _ => rfl, fun _ => rfl⟩

private lemma s1_std_parity_kill {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ZMod 2}
    (hq : (q = 0 ∧ IsEulerian G) ∨ (q = 1 ∧ IsCoEulerian G)) (a c : V) :
    (q + if a = c then 1 else 0) * (Fintype.card (s1_Mid G a c) : ZMod 2) = 0 := by
  rcases hq with ⟨rfl, heu⟩ | ⟨rfl, hco⟩ <;> by_cases h : a = c
  · subst h; rw [(zmod2_natCast_eq_zero_iff _).mpr
      (s1_ncard_mid G a a ▸ Set.inter_self _ ▸ heu a), mul_zero]
  · simp [h]
  · simp [h, zmod2_add_self]
  · rw [(zmod2_natCast_eq_zero_iff _).mpr (s1_ncard_mid G a c ▸ hco a c h), mul_zero]

private lemma s1_qlc_metric_apply {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : QLC G) (t : ThreePath G) :
    (if t.1.2.1 = t.1.2.2.2 then (1 : ZMod 2) else 0) +
      (if t.1.1 = t.1.2.2.2 then alphaParam c ⟨(t.1.2.2.2, t.1.2.2.1), t.2.2.2.symm⟩ else 0) +
      ∑ j : s1_Mid G t.1.1 t.1.2.2.1,
        ((if h : G.Adj t.1.1 t.1.2.2.2 then (if t.1.2.2.1 = t.1.1 then 1 else 0) +
            sigmaParam c ⟨(j.1, t.1.1, t.1.2.2.2), ⟨j.2.1.symm, h⟩⟩ else 0) +
          (if t.1.2.2.2 = t.1.1 then alphaParam c ⟨(j.1, t.1.1), j.2.1.symm⟩ else 0)) *
        ((if j.1 = t.1.2.1 then 1 else 0) + sigmaParam c ⟨(t.1.1, j.1, t.1.2.2.1), j.2⟩) = 0 := by
  simpa only [Pi.zero_apply, s1_metric_coeff c.nabla c.sigma (sigmaParam c)
    (fun ta => alphaParam c ta.1) c.sigma_lmul c.sigma_rmul (sigma_basis2_apply c)
    fun e p => by simpa only [dite_eq_ite] using nabla_basis1_apply c e p, dite_eq_ite] using
    congrFun c.metric_compat t

private lemma metric_distinct_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : QLC G) {a b c₀ d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c₀) (hcd : G.Adj c₀ d) (had : G.Adj a d) :
    (if b = d then (1 : ZMod 2) else 0) +
      (if c₀ = a then 1 + ∑ j : s1_Mid G a a, sigmaParam c ⟨(a, j.1, a), j.2⟩ else 0) +
      sigmaParam c ⟨(b, a, d), ⟨hab.symm, had⟩⟩ +
      ∑ j : s1_Mid G a c₀, sigmaParam c ⟨(j.1, a, d), ⟨j.2.1.symm, had⟩⟩ *
        sigmaParam c ⟨(a, j.1, c₀), j.2⟩ = 0 := by
  have hm := s1_qlc_metric_apply c ⟨(a, b, c₀, d), ⟨hab, hbc, hcd⟩⟩
  simp only [if_neg (G.ne_of_adj had), if_neg (G.ne_of_adj had).symm, dif_pos had, add_zero] at hm
  have hdist : ∀ j : s1_Mid G a c₀,
      ((if c₀ = a then (1 : ZMod 2) else 0) + sigmaParam c ⟨(j.1, a, d), ⟨j.2.1.symm, had⟩⟩) *
        ((if j.1 = b then 1 else 0) + sigmaParam c ⟨(a, j.1, c₀), j.2⟩) =
      (if j.1 = b then (if c₀ = a then 1 else 0) +
          sigmaParam c ⟨(j.1, a, d), ⟨j.2.1.symm, had⟩⟩ else 0) +
        (if c₀ = a then 1 else 0) * sigmaParam c ⟨(a, j.1, c₀), j.2⟩ +
        sigmaParam c ⟨(j.1, a, d), ⟨j.2.1.symm, had⟩⟩ * sigmaParam c ⟨(a, j.1, c₀), j.2⟩ :=
    fun _ => by split_ifs <;> ring
  simp_rw [hdist, Finset.sum_add_distrib, s1_sum_sub_ite (⟨b, hab, hbc⟩ : s1_Mid G a c₀),
    ← Finset.mul_sum] at hm
  convert hm using 1; by_cases hca : c₀ = a
  · subst hca; simp only [↓reduceIte, one_mul]; ring
  · simp only [if_neg hca, zero_mul]; ring

private lemma qlc_sigmaParam_classification {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (c : QLC G) :
    ∃ q : ZMod 2, (∀ r : TwoPath G, sigmaParam c r = q + if r.1.1 = r.1.2.2 then 1 else 0) ∧
      ((q = 0 ∧ IsEulerian G) ∨ (q = 1 ∧ IsCoEulerian G)) := by
  have _ := Fintype.ofFinite V
  let _ := Classical.decRel G.Adj
  let qE (e : Arrow G) : ZMod 2 := sigmaParam c ⟨(e.1.2, e.1.1, e.1.2), ⟨e.2.symm, e.2⟩⟩ + 1
  have hz3 : ∀ x y z u v : ZMod 2, u + x + y + z = 0 → 1 + x + v + z = 0 → y = v + 1 + u := by
    intro x y z u v h1 h2
    have h0 : y + (v + 1 + u) + (x + x) + (z + z) = (u + x + y + z) + (1 + x + v + z) := by ring
    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero, h1, h2, add_zero] at h0
    exact (zmod2_eq_iff_add_eq_zero _ _).mpr h0
  have hL : ∀ r : TwoPath G, sigmaParam c r =
      qE ⟨(r.1.2.1, r.1.2.2), r.2.2⟩ + if r.1.1 = r.1.2.2 then 1 else 0 :=
    fun ⟨⟨_, _, _⟩, h1, h2⟩ => hz3 _ _ _ _ _
      (by simpa using metric_distinct_eq c h1.symm h1 h2 h2)
      (by simpa using metric_distinct_eq c h2 h2.symm h2 h2)
  have hsum0 : ∀ {a b} (f : s1_Mid G a b → ZMod 2),
      (∑ i, f i = 1 → ∀ i, f i = 0) → ∑ i, f i = 0 := fun f hf =>
    (zmod2_eq_zero_or_one _).resolve_right fun h1 =>
      one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun i _ => hf h1 i))
  let H (a : V) : ZMod 2 := ∑ j : s1_Mid G a a, (qE ⟨(j.1, a), j.2.2⟩ + 1)
  have hq_rel : ∀ e : Arrow G,
      qE ⟨(e.1.2, e.1.1), e.2.symm⟩ = H e.1.1 + (1 + H e.1.1) * qE e := fun ⟨⟨a, d⟩, had⟩ => by
    have h2 := metric_distinct_eq c had had.symm had had
    have ht : ∀ j : s1_Mid G a a,
        sigmaParam c ⟨(j.1, a, d), ⟨j.2.1.symm, had⟩⟩ * sigmaParam c ⟨(a, j.1, a), j.2⟩ =
        qE ⟨(a, d), had⟩ * (qE ⟨(j.1, a), j.2.2⟩ + 1) +
          if j.1 = d then qE ⟨(j.1, a), j.2.2⟩ + 1 else 0 := fun j => by
      rw [hL, hL]; dsimp only; rw [if_pos rfl]; split_ifs <;> ring
    simp only [↓reduceIte, show (∑ j : s1_Mid G a a, sigmaParam c ⟨(a, j.1, a), j.2⟩) = H a from
      Finset.sum_congr rfl fun _ _ => by simp [hL]] at h2
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum,
      s1_sum_sub_ite (⟨d, had, had.symm⟩ : s1_Mid G a a)] at h2
    rw [hL, if_pos rfl] at h2
    change 1 + (1 + H a) + (qE _ + 1) + (qE _ * H a + (qE _ + 1)) = 0 at h2
    rcases zmod2_eq_zero_or_one (qE ⟨(a, d), had⟩) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (qE ⟨(d, a), had.symm⟩) with hy | hy <;>
      rcases zmod2_eq_zero_or_one (H a) with hz | hz <;> rw [hx, hy, hz] at h2 ⊢ <;>
      first | rfl | cases h2
  have hH0 : ∀ a, H a = 0 := fun a => by
    refine hsum0 (fun j : s1_Mid G a a => qE ⟨(j.1, a), j.2.2⟩ + 1) fun h1 j => ?_
    have hr : qE ⟨(j.1, a), j.2.2⟩ = H a + (1 + H a) * qE ⟨(a, j.1), j.2.1⟩ :=
      hq_rel ⟨(a, j.1), j.2.1⟩
    rw [show H a = 1 from h1, zmod2_add_self, zero_mul, add_zero] at hr; rw [hr, zmod2_add_self]
  have hq_symm : ∀ e : Arrow G, qE ⟨(e.1.2, e.1.1), e.2.symm⟩ = qE e := fun e => by
    simp [hq_rel e, hH0]
  have hq_inc : ∀ {a c₀ d : V} (had : G.Adj a d) (hcd : G.Adj c₀ d),
      qE ⟨(a, d), had⟩ = qE ⟨(c₀, d), hcd⟩ := fun {a c₀ d} had hcd => by
    by_cases hac : c₀ = a
    · subst hac; rfl
    · let T : ZMod 2 := ∑ j : s1_Mid G a c₀, qE ⟨(j.1, c₀), j.2.2⟩
      have hrel : ∀ {x} (hax : G.Adj a x) (hxc : G.Adj x c₀),
          qE ⟨(x, c₀), hxc⟩ = qE ⟨(a, x), hax⟩ * (1 + T) := fun {x} hax hxc => by
        have hm := metric_distinct_eq c hax hxc hxc.symm hax
        simp only [↓reduceIte, if_neg hac, if_neg (Ne.symm hac), add_zero, hL] at hm
        have ht : ∀ j : s1_Mid G a c₀,
            (qE ⟨(a, x), hax⟩ + if j.1 = x then (1 : ZMod 2) else 0) * qE ⟨(j.1, c₀), j.2.2⟩ =
            qE ⟨(a, x), hax⟩ * qE ⟨(j.1, c₀), j.2.2⟩ +
              if j.1 = x then qE ⟨(j.1, c₀), j.2.2⟩ else 0 := fun _ => by split_ifs <;> ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum,
          s1_sum_sub_ite (⟨x, hax, hxc⟩ : s1_Mid G a c₀)] at hm
        change 1 + _ + (qE ⟨(a, x), hax⟩ * T + _) = 0 at hm
        rcases zmod2_eq_zero_or_one (qE ⟨(a, x), hax⟩) with hu | hu <;>
          rcases zmod2_eq_zero_or_one (qE ⟨(x, c₀), hxc⟩) with hv | hv <;>
          rcases zmod2_eq_zero_or_one T with hw | hw <;> rw [hu, hv, hw] at hm ⊢ <;>
          first | rfl | cases hm
      have hT0 : T = 0 := hsum0 (fun j : s1_Mid G a c₀ => qE ⟨(j.1, c₀), j.2.2⟩) fun h1 j => by
        rw [hrel j.2.1 j.2.2, show T = 1 from h1, zmod2_add_self, mul_zero]
      exact ((hrel had hcd.symm).trans (by simp [hT0])).symm.trans (hq_symm ⟨(c₀, d), hcd⟩)
  by_cases hE : IsEmpty (Arrow G)
  · refine ⟨0, fun r => hE.elim ⟨(r.1.1, r.1.2.1), r.2.1⟩, .inl ⟨rfl, fun x => ?_⟩⟩
    rw [show G.neighborSet x = ∅ from Set.eq_empty_of_forall_notMem fun y h => hE.false ⟨(x, y), h⟩,
      Set.ncard_empty]; exact .zero
  · obtain ⟨e0⟩ := not_isEmpty_iff.mp hE
    have hqc : ∀ e : Arrow G, qE e = qE e0 := fun e => by
      suffices ∀ {u v}, G.Reachable u v → ∀ {w z} (hu : G.Adj w u) (hv : G.Adj z v),
          qE ⟨(w, u), hu⟩ = qE ⟨(z, v), hv⟩ from this (hconn e.1.2 e0.1.2) e.2 e0.2
      intro u v ⟨pw⟩; induction pw with
      | nil => exact hq_inc
      | cons h _ ih => exact fun hu hv =>
          ((hq_inc hu h.symm).trans (hq_symm ⟨(_, _), h⟩)).trans (ih h hv)
    refine ⟨qE e0, fun r => by rw [hL r, hqc], (zmod2_eq_zero_or_one (qE e0)).imp
      (fun h0 => ⟨h0, fun a => ?_⟩) fun h1 => ⟨h1, fun a c₀ hne => ?_⟩⟩
    · rw [← Set.inter_self (G.neighborSet a), s1_ncard_mid, ← zmod2_natCast_eq_zero_iff]
      simpa [H, hqc, h0, zmod2_sum_const] using hH0 a
    · by_cases hex : ∃ d, G.Adj a d ∧ G.Adj d c₀
      · obtain ⟨d, had, hdc⟩ := hex
        have hm := metric_distinct_eq c had hdc hdc.symm had
        simp only [↓reduceIte, if_neg hne.symm, if_neg hne, hL, hqc, h1, zmod2_add_self, add_zero,
          mul_one, Finset.sum_add_distrib, zmod2_sum_const, Finset.card_univ,
          s1_sum_sub_ite (⟨d, had, hdc⟩ : s1_Mid G a c₀)] at hm
        rw [s1_ncard_mid, ← zmod2_natCast_eq_zero_iff]
        exact (zmod2_eq_zero_or_one _).resolve_right fun hk => by rw [hk] at hm; cases hm
      · rw [show G.neighborSet a ∩ G.neighborSet c₀ = ∅ from
          Set.eq_empty_of_forall_notMem fun j ⟨u, v⟩ => hex ⟨j, u, v.symm⟩, Set.ncard_empty]
        exact .zero

/-! ### Construction of `QLC` from `(q, alpha)` and exact cardinality classification -/

private noncomputable def stdSigma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ZMod 2) : Tensor2 G →ₗ[ZMod 2] Tensor2 G where
  toFun η p := η p + (q + if p.1.1 = p.1.2.2 then 1 else 0) *
    ∑ u : s1_Mid G p.1.1 p.1.2.2, η ⟨(p.1.1, u.1, p.1.2.2), u.2⟩
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

private lemma stdSigma_lmul {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (q : ZMod 2) (f : V → ZMod 2) (η : Tensor2 G) :
    stdSigma G q (lmul2 f η) = lmul2 f (stdSigma G q η) := funext fun _ => by
  simp only [stdSigma, lmul2, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.mul_sum]; ring

private lemma stdSigma_rmul {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (q : ZMod 2) (η : Tensor2 G) (f : V → ZMod 2) :
    stdSigma G q (rmul2 η f) = rmul2 (stdSigma G q η) f := funext fun _ => by
  simp only [stdSigma, rmul2, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_mul]; ring

private lemma s1_stdSigma_basis2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ZMod 2) (r p : TwoPath G)
    (h1 : p.1.1 = r.1.1) (h2 : p.1.2.2 = r.1.2.2) :
    stdSigma G q (basis2 r) p = basis2 r p + (q + if r.1.1 = r.1.2.2 then 1 else 0) := by
  rcases r with ⟨⟨_, ry, _⟩, hr1, hr2⟩; rcases p with ⟨⟨_, _, _⟩, _, _⟩; cases h1; cases h2
  simp only [stdSigma, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single ⟨ry, hr1, hr2⟩
    (fun u _ hu => s1_b2_ne fun k => hu (Subtype.ext (congrArg (·.1.2.1) k)))
    fun h => absurd (Finset.mem_univ _) h, s1_b2_self, mul_one]

private lemma stdSigma_dagger_conj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ZMod 2) (η : Tensor2 G) :
    dagger2 (stdSigma G q (dagger2 η)) = stdSigma G q η := funext fun p => by
  simp only [dagger2, stdSigma, LinearMap.coe_mk, AddHom.coe_mk, eq_comm (a := p.1.2.2)]; congr 2
  exact Fintype.sum_equiv ⟨fun u => ⟨u.1, u.2.2.symm, u.2.1.symm⟩,
    fun u => ⟨u.1, u.2.2.symm, u.2.1.symm⟩, fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

private lemma stdSigma_involutive {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ZMod 2}
    (hq : (q = 0 ∧ IsEulerian G) ∨ (q = 1 ∧ IsCoEulerian G)) (η : Tensor2 G) :
    stdSigma G q (stdSigma G q η) = η := funext fun p => by
  simp only [stdSigma, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib]
  have hc : (∑ _ : s1_Mid G p.1.1 p.1.2.2, (q + if p.1.1 = p.1.2.2 then 1 else 0) *
      ∑ v : s1_Mid G p.1.1 p.1.2.2, η ⟨(p.1.1, v.1, p.1.2.2), v.2⟩) =
      (Fintype.card (s1_Mid G p.1.1 p.1.2.2) : ZMod 2) * ((q + if p.1.1 = p.1.2.2 then 1 else 0) *
        ∑ v : s1_Mid G p.1.1 p.1.2.2, η ⟨(p.1.1, v.1, p.1.2.2), v.2⟩) := by
    rw [zmod2_sum_const, Finset.card_univ]
  rw [hc, mul_add, ← add_assoc, s1_zmod2_cancel, ← mul_assoc, s1_std_parity_kill hq p.1.1 p.1.2.2,
    zero_mul, add_zero]

private noncomputable def stdAlpha {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : (derivedCover G).ConnectedComponent → ZMod 2) : Omega1 G →ₗ[ZMod 2] Tensor2 G where
  toFun ω p := if h : G.Adj p.1.1 p.1.2.2 then a ((derivedCover G).connectedComponentMk
    ⟨⟨(p.1.1, p.1.2.2), h⟩, p.1.2.1, p.2.1, p.2.2.symm⟩) * ω ⟨(p.1.1, p.1.2.2), h⟩ else 0
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma s1_stdAlpha_basis1 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : (derivedCover G).ConnectedComponent → ZMod 2)
    (e : Arrow G) (p : TwoPath G) : stdAlpha G a (basis1 e) p =
      if h : p.1.1 = e.1.1 ∧ p.1.2.2 = e.1.2 then a ((derivedCover G).connectedComponentMk
        ⟨e, p.1.2.1, Eq.ndrec (motive := (G.Adj · p.1.2.1)) p.2.1 h.1,
          G.adj_symm (Eq.ndrec p.2.2 h.2)⟩) else 0 := by
  simp only [stdAlpha, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hp : p.1.1 = e.1.1 ∧ p.1.2.2 = e.1.2
  · have hadj : G.Adj p.1.1 p.1.2.2 := hp.1.symm ▸ hp.2.symm ▸ e.2
    have heq : (⟨(p.1.1, p.1.2.2), hadj⟩ : Arrow G) = e := Subtype.ext (Prod.ext hp.1 hp.2)
    rw [dif_pos hadj, dif_pos hp, show basis1 e ⟨(p.1.1, p.1.2.2), hadj⟩ = 1 from
      heq.symm ▸ s1_b1_self e, mul_one]
    exact congrArg (fun x => a ((derivedCover G).connectedComponentMk x)) (Subtype.ext heq)
  · rw [dif_neg hp]; split_ifs
    · rw [s1_b1_ne fun k => hp ⟨congrArg (·.1.1) k, congrArg (·.1.2) k⟩, mul_zero]
    · rfl

private noncomputable def stdNabla {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ZMod 2)
    (a : (derivedCover G).ConnectedComponent → ZMod 2) : Omega1 G →ₗ[ZMod 2] Tensor2 G :=
  LinearMap.mk ⟨tmul11 (thetaForm G), fun _ _ => funext fun _ => mul_add ..⟩
    (fun _ _ => funext fun _ => mul_left_comm ..) +
  (stdSigma G q).comp (LinearMap.mk ⟨fun ω => tmul11 ω (thetaForm G),
    fun _ _ => funext fun _ => add_mul ..⟩ (fun _ _ => funext fun _ => mul_assoc ..) :
    Omega1 G →ₗ[ZMod 2] Tensor2 G) +
  stdAlpha G a

private noncomputable def mkStdQLC {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ZMod 2)
    (hq : (q = 0 ∧ IsEulerian G) ∨ (q = 1 ∧ IsCoEulerian G))
    (a : (derivedCover G).ConnectedComponent → ZMod 2) : QLC G where
  nabla := stdNabla G q a
  sigma := stdSigma G q
  sigma_lmul := stdSigma_lmul q
  sigma_rmul := stdSigma_rmul q
  leibniz_left f ω := by
    dsimp only [stdNabla, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [show tmul11 (lmul1 f ω) (thetaForm G) = lmul2 f (tmul11 ω (thetaForm G)) from
      funext fun _ => mul_assoc .., stdSigma_lmul]; funext p
    simp only [Pi.add_apply, tmul11, thetaForm, lmul1, lmul2, extDeriv0, zmod2_sub, one_mul,
      mul_add, add_mul, s1_zmod2_cancel, ← add_assoc, stdAlpha, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; split_ifs <;> ring
  leibniz_right ω f := by
    dsimp only [stdNabla, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [show tmul11 (rmul1 ω f) (thetaForm G) =
        rmul2 (tmul11 ω (thetaForm G)) f + tmul11 ω (extDeriv0 f) from funext fun _ => by
      simp [tmul11, rmul1, rmul2, thetaForm, extDeriv0, zmod2_sub, ← mul_add, s1_zmod2_cancel_left],
      map_add, stdSigma_rmul]; funext p
    simp only [Pi.add_apply, tmul11, rmul1, rmul2, stdAlpha, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> ring
  torsion_free ω := by
    rintro ⟨⟨x, y₁, z⟩, _⟩ ⟨⟨_, y₂, _⟩, _⟩ rfl rfl
    have hc : ∀ u v s t : ZMod 2, u + (v + s) + t - (u + v) = s + t := fun u v s t => by
      rw [zmod2_sub, show u + (v + s) + t + (u + v) = (u + u) + (v + v) + (s + t) by ring,
        zmod2_add_self, zmod2_add_self, add_zero, zero_add]
    dsimp only [stdNabla, stdSigma, stdAlpha, extDeriv1Rep, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    rw [hc, hc]
  metric_compat := funext fun ⟨⟨a₀, b, c₀, d⟩, hab, hbc, hcd⟩ => by
    rw [Pi.zero_apply, s1_metric_coeff (stdNabla G q a) (stdSigma G q)
      (fun r => q + if r.1.1 = r.1.2.2 then 1 else 0)
      (fun ta => a ((derivedCover G).connectedComponentMk ta)) (stdSigma_lmul q) (stdSigma_rmul q)
      (s1_stdSigma_basis2 G q) fun e p => congrArg
        ((tmul11 (thetaForm G) (basis1 e) p + stdSigma G q (tmul11 (basis1 e) (thetaForm G)) p) + ·)
        (s1_stdAlpha_basis1 G a e p)]
    dsimp only; by_cases he : a₀ = d
    · subst he; have hca := (G.ne_of_adj hcd).symm
      simp only [if_neg (G.ne_of_adj hab).symm, ↓reduceDIte, dif_neg (G.loopless.irrefl a₀),
        if_neg hca, zero_add, add_zero]
      set v := a ((derivedCover G).connectedComponentMk
        ⟨⟨(a₀, c₀), hcd.symm⟩, b, hab, hbc.symm⟩)
      have hc : ∀ j : s1_Mid G a₀ c₀, a ((derivedCover G).connectedComponentMk
          ⟨⟨(j.1, a₀), j.2.1.symm⟩, c₀, j.2.2, hcd.symm⟩) * ((if j.1 = b then 1 else 0) + q) =
          (if j.1 = b then v else 0) + v * q := fun j => by
        have hadj : (derivedCover G).Adj ⟨⟨(j.1, a₀), j.2.1.symm⟩, c₀, j.2.2, hcd.symm⟩
          ⟨⟨(a₀, c₀), hcd.symm⟩, b, hab, hbc.symm⟩ := .inr ⟨rfl, j.2.2.symm⟩
        have heq : a ((derivedCover G).connectedComponentMk _) = v :=
          congrArg a (SimpleGraph.ConnectedComponent.sound hadj.reachable)
        rw [heq, mul_add]; split_ifs <;> simp
      have hk := s1_std_parity_kill hq a₀ c₀; simp only [if_neg hca, add_zero] at hk
      simp_rw [hc, Finset.sum_add_distrib, s1_sum_sub_ite (⟨b, hab, hbc⟩ : s1_Mid G a₀ c₀),
        zmod2_sum_const, Finset.card_univ]
      rw [mul_left_comm, mul_comm _ q, hk, mul_zero, add_zero, zmod2_add_self]
    · simp only [dif_neg he, dif_neg (Ne.symm he), add_zero]
      by_cases had : G.Adj a₀ d
      · simp only [dif_pos had, eq_comm (a := c₀) (b := a₀)]
        set r : ZMod 2 := q + if a₀ = c₀ then 1 else 0
        have ht : ∀ j : s1_Mid G a₀ c₀,
            ((if a₀ = c₀ then (1 : ZMod 2) else 0) + (q + if j.1 = d then 1 else 0)) *
              ((if j.1 = b then 1 else 0) + r) =
            (if j.1 = b then r + if j.1 = d then 1 else 0 else 0) +
              (if j.1 = d then r else 0) + r * r := fun _ => by
          rw [← add_assoc, add_comm _ q]; change (r + _) * _ = _
          split_ifs <;> rcases zmod2_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
        rw [Finset.sum_congr rfl fun j _ => ht j]
        simp_rw [Finset.sum_add_distrib, s1_sum_sub_ite (⟨b, hab, hbc⟩ : s1_Mid G a₀ c₀),
          s1_sum_sub_ite (⟨d, had, hcd.symm⟩ : s1_Mid G a₀ c₀), zmod2_sum_const, Finset.card_univ]
        have hk : (Fintype.card (s1_Mid G a₀ c₀) : ZMod 2) * r = 0 :=
          (mul_comm ..).trans (s1_std_parity_kill hq a₀ c₀)
        rw [← mul_assoc, hk, zero_mul, add_zero, add_comm r, s1_zmod2_cancel, zmod2_add_self]
      · rw [if_neg fun h : b = d => had (h ▸ hab), zero_add]
        exact Finset.sum_eq_zero fun _ _ => by rw [dif_neg had, zero_mul]

private lemma mkStdQLC_isStarPreserving_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ZMod 2}
    (hq : (q = 0 ∧ IsEulerian G) ∨ (q = 1 ∧ IsCoEulerian G))
    (a : (derivedCover G).ConnectedComponent → ZMod 2) :
    (mkStdQLC G q hq a).IsStarPreserving ↔ ∀ ta : TriArrow G,
      a ((derivedCover G).connectedComponentMk (revTriArrow ta)) =
        a ((derivedCover G).connectedComponentMk ta) := by
  have hsa : ∀ ω, stdSigma G q (dagger2 (stdAlpha G a ω)) = dagger2 (stdAlpha G a ω) :=
    fun ω => funext fun p => by
      simp only [stdSigma, dagger2, stdAlpha, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hadj : G.Adj p.1.2.2 p.1.1
      · have hne := (G.ne_of_adj hadj).symm
        have hk := s1_std_parity_kill hq p.1.1 p.1.2.2; simp only [if_neg hne, add_zero] at hk
        let v := a ((derivedCover G).connectedComponentMk
          ⟨⟨(p.1.2.2, p.1.1), hadj⟩, p.1.2.1, p.2.2.symm, p.2.1⟩) * ω ⟨(p.1.2.2, p.1.1), hadj⟩
        simp only [dif_pos hadj, if_neg hne, add_zero]
        change _ + q * ∑ _ : s1_Mid G p.1.1 p.1.2.2, v = _
        rw [zmod2_sum_const, Finset.card_univ, ← mul_assoc, hk, zero_mul, add_zero]
      · simp [dif_neg hadj]
  have hs2 : ∀ ω, stdSigma G q (dagger2 (stdNabla G q a ω)) = stdNabla G q a (star1 ω) ↔
      dagger2 (stdAlpha G a ω) = stdAlpha G a (star1 ω) := fun ω => by
    have hds : ∀ η, dagger2 (stdSigma G q η) = stdSigma G q (dagger2 η) :=
      fun η => stdSigma_dagger_conj G q (dagger2 η)
    simp only [stdNabla, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      show ∀ x y : Tensor2 G, dagger2 (x + y) = dagger2 x + dagger2 y from fun _ _ => rfl, map_add,
      hds, stdSigma_involutive G hq, hsa,
      show dagger2 (tmul11 (thetaForm G) ω) = tmul11 (star1 ω) (thetaForm G) from
        funext fun _ => mul_comm ..,
      show dagger2 (tmul11 ω (thetaForm G)) = tmul11 (thetaForm G) (star1 ω) from
        funext fun _ => mul_comm ..]
    rw [add_comm (stdSigma G q _)]; exact add_right_inj _
  refine ⟨fun ⟨_, h2⟩ ta => ?_, fun hr => ⟨fun η => by
    dsimp only [mkStdQLC]; rw [stdSigma_dagger_conj, stdSigma_involutive G hq],
    fun ω => (hs2 ω).mpr (funext fun p => ?_)⟩⟩
  · obtain ⟨u, h1, h2u⟩ := ta.2
    have hv := congrFun ((hs2 (basis1 ta.1)).mp (h2 (basis1 ta.1)))
      ⟨(ta.1.1.2, u, ta.1.1.1), ⟨h2u, h1.symm⟩⟩
    simp only [dagger2, stdAlpha, star1, LinearMap.coe_mk, AddHom.coe_mk, dif_pos ta.1.2,
      dif_pos ta.1.2.symm, s1_b1_self, mul_one] at hv
    exact hv.symm
  · simp only [dagger2, stdAlpha, star1, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : G.Adj p.1.1 p.1.2.2
    · rw [dif_pos h.symm, dif_pos h]
      exact congrArg (· * _) (hr ⟨⟨(p.1.1, p.1.2.2), h⟩, p.1.2.1, p.2.1, p.2.2.symm⟩)
    · rw [dif_neg (h ∘ G.adj_symm), dif_neg h]

/-- **Theorem 1 (`F_2` Graph QLC Classification):** on finite connected `G` with `|V| >= 2`,
`|QLC(G)| = b(G) * 2^{d(G)}`, `|StarQLC(G)| = b(G) * 2^{d^*(G)}`, `d(G) = d^*(G) + s(G)`. -/
theorem qlc_card_classification {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    Nat.card (QLC G) = braidingCount G * 2 ^ dTot G ∧
      Nat.card {c : QLC G // c.IsStarPreserving} = braidingCount G * 2 ^ dStar G ∧
      dTot G = dStar G + splitCount G ∧
      splitCount G ≤ dStar G := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let Braid := {q : ZMod 2 // (q = 0 ∧ IsEulerian G) ∨ (q = 1 ∧ IsCoEulerian G)}
  have hQ : Nat.card Braid = braidingCount G := by
    let _ := Classical.propDecidable
    have hp : ∀ P : SimpleGraph V → Prop, Nat.card (PLift (P G)) =
        Set.indicator {H | P H} (1 : SimpleGraph V → ℕ) G := fun P => by
      by_cases h : P G
      · have _ : Unique (PLift (P G)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
        have hm : G ∈ {H | P H} := h; rw [Set.indicator_of_mem hm, Nat.card_unique]; rfl
      · have _ : IsEmpty (PLift (P G)) := ⟨(h ·.1)⟩
        have hm : G ∉ {H | P H} := h; rw [Set.indicator_of_notMem hm, Nat.card_of_isEmpty]
    rw [Nat.card_congr (α := Braid) (β := PLift (IsEulerian G) ⊕ PLift (IsCoEulerian G))
      ⟨fun x => if h : x.1 = 0 ∧ IsEulerian G then .inl ⟨h.2⟩ else .inr ⟨(x.2.resolve_left h).2⟩,
        Sum.elim (fun h => ⟨0, .inl ⟨rfl, h.1⟩⟩) fun h => ⟨1, .inr ⟨rfl, h.1⟩⟩,
        fun ⟨_, h⟩ => Subtype.ext (by
          dsimp only; split_ifs with h1; exacts [h1.1.symm, (h.resolve_left h1).1.symm]),
        by rintro (h | h) <;> dsimp only
           exacts [dif_pos ⟨rfl, h.1⟩, dif_neg fun hc => one_ne_zero hc.1]⟩,
      Nat.card_sum, hp IsEulerian, hp IsCoEulerian]; rfl
  let eQLC : Braid × ((derivedCover G).ConnectedComponent → ZMod 2) ≃ QLC G :=
    Equiv.ofBijective (fun x => mkStdQLC G x.1.1 x.1.2 x.2) ⟨by
      rintro ⟨⟨q₁, hq₁⟩, a₁⟩ ⟨⟨q₂, hq₂⟩, a₂⟩ heq
      obtain rfl : q₁ = q₂ := by
        by_contra hne
        have heu : IsEulerian G := hq₁.elim (·.2) fun h1 =>
          hq₂.elim (·.2) fun h2 => absurd (h1.1.trans h2.1.symm) hne
        obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
        obtain ⟨w, hxw⟩ : ∃ w, G.Adj x w := by
          obtain ⟨pw⟩ := hconn x y; cases pw with | nil => cases hxy rfl | cons h _ => exact ⟨_, h⟩
        obtain ⟨k, hk⟩ := heu x
        have : 0 < Set.ncard (G.neighborSet x) := (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hxw⟩
        obtain ⟨w', hxw', _⟩ := Set.exists_ne_of_one_lt_ncard
          (by omega : 1 < Set.ncard (G.neighborSet x)) w
        let r1 : TwoPath G := ⟨(x, w, x), ⟨hxw, hxw.symm⟩⟩
        let r2 : TwoPath G := ⟨(x, w', x), ⟨hxw', hxw'.symm⟩⟩
        have hv := congrFun (LinearMap.congr_fun (congrArg QLC.sigma heq) (basis2 r1)) r2
        dsimp only [mkStdQLC] at hv
        rw [s1_stdSigma_basis2 G q₁ r1 r2 rfl rfl, s1_stdSigma_basis2 G q₂ r1 r2 rfl rfl] at hv
        exact hne (add_right_cancel (add_left_cancel hv))
      refine Prod.ext rfl (funext fun C => ?_)
      obtain ⟨ta, rfl⟩ := C.exists_rep; obtain ⟨u, h1, h2⟩ := ta.2
      let p : TwoPath G := ⟨(ta.1.1.1, u, ta.1.1.2), ⟨h1, h2.symm⟩⟩
      have hv := congrFun (LinearMap.congr_fun (congrArg QLC.nabla heq) (basis1 ta.1)) p
      change _ + _ + stdAlpha G a₁ (basis1 ta.1) p = _ + _ + stdAlpha G a₂ (basis1 ta.1) p at hv
      have ha := add_left_cancel hv
      rwa [s1_stdAlpha_basis1, s1_stdAlpha_basis1, dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩] at ha,
    fun c => by
      obtain ⟨q, hL, hq⟩ := qlc_sigmaParam_classification hconn c
      have hst : ∀ {x u w} (hxu : G.Adj x u) (huw : G.Adj u w) (hwx : G.Adj w x),
          alphaParam c ⟨(x, w), hwx.symm⟩ = alphaParam c ⟨(u, x), hxu.symm⟩ := by
        intro x u w hxu huw hwx; have hxw := (G.ne_of_adj hwx).symm
        let T := ∑ j : s1_Mid G x w, alphaParam c ⟨(j.1, x), j.2.1.symm⟩
        have h1 : ∀ {v} (hxv : G.Adj x v) (hvw : G.Adj v w),
            alphaParam c ⟨(x, w), hwx.symm⟩ + alphaParam c ⟨(v, x), hxv.symm⟩ + q * T = 0 := by
          intro v hxv hvw; have hm := s1_qlc_metric_apply c ⟨(x, v, w, x), ⟨hxv, hvw, hwx⟩⟩
          simp only [if_neg (G.ne_of_adj hxv).symm, ↓reduceIte, dif_neg (G.loopless.irrefl x), hL,
            if_neg hxw, zero_add, add_zero, mul_add, mul_ite, mul_one, mul_zero,
            Finset.sum_add_distrib] at hm
          rwa [s1_sum_sub_ite (⟨v, hxv, hvw⟩ : s1_Mid G x w), ← Finset.sum_mul, mul_comm _ q,
            ← add_assoc] at hm
        have hqT : q * T = 0 := hq.elim (fun h => by simp [h.1]) fun ⟨hq1, hco⟩ => by
          subst hq1; simpa only [one_mul, Finset.sum_add_distrib, zmod2_sum_const, Finset.card_univ,
            (zmod2_natCast_eq_zero_iff _).mpr (s1_ncard_mid G x w ▸ hco x w hxw), zero_mul,
            zero_add, add_zero] using Finset.sum_eq_zero (s := Finset.univ)
              fun (j : s1_Mid G x w) _ => h1 j.2.1 j.2.2
        exact (zmod2_eq_iff_add_eq_zero _ _).mpr (by simpa [hqT] using h1 hxu huw)
      let aF : (derivedCover G).ConnectedComponent → ZMod 2 :=
        Quotient.lift (s := (derivedCover G).reachableSetoid) (fun ta => alphaParam c ta.1)
          fun _ _ (hr : (derivedCover G).Reachable _ _) => by
            obtain ⟨pw⟩ := hr; induction pw with
            | nil => rfl
            | @cons a₁ a₂ _ ha _ ih =>
              rcases a₁ with ⟨⟨⟨_, _⟩, h₁⟩, _⟩; rcases a₂ with ⟨⟨⟨_, _⟩, h₂⟩, _⟩
              refine (?_ : alphaParam c _ = _).trans ih
              rcases ha with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
              exacts [hst h₂.symm hw.symm h₁.symm,
                (hst h₁.symm hw.symm h₂.symm).symm]
      have hsig : stdSigma G q = c.sigma := LinearMap.ext fun η => by
        conv_lhs => rw [s1_basis_expand η]
        conv_rhs => rw [s1_basis_expand η]
        simp_rw [map_sum, map_smul]
        refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun p =>
          if hp : p.1.1 = r.1.1 ∧ p.1.2.2 = r.1.2.2 then
            (s1_stdSigma_basis2 G q r p hp.1 hp.2).trans
              (hL r ▸ (sigma_basis2_apply c r p hp.1 hp.2).symm)
          else (sigma_endpoint_zero _ (stdSigma_lmul q) (stdSigma_rmul q) r p
            (not_and_or.mp hp)).trans
            (sigma_endpoint_zero _ c.sigma_lmul c.sigma_rmul r p (not_and_or.mp hp)).symm)
      have hnab : stdNabla G q aF = c.nabla := LinearMap.ext fun ω => by
        conv_lhs => rw [s1_basis_expand ω]
        conv_rhs => rw [s1_basis_expand ω]
        simp_rw [map_sum, map_smul]
        refine Finset.sum_congr rfl fun e _ => congrArg _ (funext fun p => ?_)
        change _ + stdSigma G q _ p + stdAlpha G aF (basis1 e) p = c.nabla (basis1 e) p
        rw [hsig, s1_stdAlpha_basis1, nabla_basis1_apply]; dsimp only [aF]; split_ifs <;> rfl
      exact ⟨(⟨q, hq⟩, aF), by cases c; dsimp only [mkStdQLC] at hsig hnab ⊢; congr⟩⟩
  let ccA := (antiGallai G).connectedComponentMk
  let ccD := (derivedCover G).connectedComponentMk
  let liftS : ((antiGallai G).ConnectedComponent → ZMod 2) ≃
      {a : (derivedCover G).ConnectedComponent → ZMod 2 //
        ∀ ta, a (ccD (revTriArrow ta)) = a (ccD ta)} :=
    ⟨fun f => ⟨Quotient.lift (s := (derivedCover G).reachableSetoid)
        (fun ta => f (ccA (projTriArrow ta)))
        fun _ _ hr => congrArg f (SimpleGraph.ConnectedComponent.sound (projTriArrow_reachable hr)),
      fun ta => congrArg (f ∘ ccA) (projTriArrow_rev ta)⟩,
      fun a => Quotient.lift (s := (antiGallai G).reachableSetoid)
        (fun e => a.1 (ccD (projTriArrow_surjective e).choose))
        fun e₁ e₂ (hr : (antiGallai G).Reachable e₁ e₂) => by
          rw [← (projTriArrow_surjective e₁).choose_spec,
            ← (projTriArrow_surjective e₂).choose_spec] at hr
          exact (lift_antiGallai_reachable hr).elim
            (fun h => congrArg a.1 (SimpleGraph.ConnectedComponent.sound h))
            fun h => (congrArg a.1 (SimpleGraph.ConnectedComponent.sound h)).trans (a.2 _),
      fun f => funext fun C => by
        obtain ⟨e, rfl⟩ := C.exists_rep
        exact congrArg (f ∘ ccA) (projTriArrow_surjective e).choose_spec,
      fun a => Subtype.ext (funext fun D => by
        obtain ⟨ta, rfl⟩ := D.exists_rep
        exact ((projTriArrow_eq_iff _ ta).mp (projTriArrow_surjective _).choose_spec).elim
          (congrArg (a.1 ∘ ccD)) fun h => (congrArg (a.1 ∘ ccD) h).trans (a.2 ta))⟩
  let eStar : Braid × ((antiGallai G).ConnectedComponent → ZMod 2) ≃
      {c : QLC G // c.IsStarPreserving} :=
    ((Equiv.prodCongr (.refl _) liftS).trans
      ⟨fun x => (⟨(x.1, x.2.1), x.2.2⟩ :
          {y : Braid × (_ → ZMod 2) // ∀ ta, y.2 (ccD (revTriArrow ta)) = y.2 (ccD ta)}),
        fun y => (y.1.1, ⟨y.1.2, y.2⟩), fun _ => rfl, fun _ => rfl⟩).trans
      (Equiv.subtypeEquiv eQLC fun x => (mkStdQLC_isStarPreserving_iff x.1.2 x.2).symm)
  refine ⟨?_, ?_, dTot_eq_dStar_add_splitCount G⟩
  · rw [← Nat.card_congr eQLC, Nat.card_prod, hQ, Nat.card_fun, Nat.card_zmod]; rfl
  · rw [← Nat.card_congr eStar, Nat.card_prod, hQ, Nat.card_fun, Nat.card_zmod]; rfl

/-! ## Section 2. Sharp Universal Anti-Gallai Bound and Co-Eulerian Negligibility -/

/-! ### Graph-isomorphism transport of QLCs and derived-cover invariants -/

/-- Pullback of `1`-forms along a graph isomorphism `f : G ≃g H`. -/
def pullOmega1 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : Omega1 H →ₗ[ZMod 2] Omega1 G where
  toFun ω e := ω ⟨(f e.1.1, f e.1.2), f.map_rel_iff.mpr e.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pullback of balanced `2`-tensors along a graph isomorphism `f : G ≃g H`. -/
def pullTensor2 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : Tensor2 H →ₗ[ZMod 2] Tensor2 G where
  toFun η p := η ⟨(f p.1.1, f p.1.2.1, f p.1.2.2),
    ⟨f.map_rel_iff.mpr p.2.1, f.map_rel_iff.mpr p.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma qlcMapIso_sigma_lmul {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) (g : W → ZMod 2) (η : Tensor2 H) :
    pullTensor2 f.symm (c.sigma (pullTensor2 f (lmul2 g η))) =
      lmul2 g (pullTensor2 f.symm (c.sigma (pullTensor2 f η))) := by
  change pullTensor2 f.symm (c.sigma (lmul2 (g ∘ f) (pullTensor2 f η))) = _
  rw [c.sigma_lmul]; funext p; simp [pullTensor2, lmul2]

lemma qlcMapIso_sigma_rmul {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) (η : Tensor2 H) (g : W → ZMod 2) :
    pullTensor2 f.symm (c.sigma (pullTensor2 f (rmul2 η g))) =
      rmul2 (pullTensor2 f.symm (c.sigma (pullTensor2 f η))) g := by
  change pullTensor2 f.symm (c.sigma (rmul2 (pullTensor2 f η) (g ∘ f))) = _
  rw [c.sigma_rmul]; funext p; simp [pullTensor2, rmul2]

lemma qlcMapIso_leibniz_left {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) (g : W → ZMod 2) (ω : Omega1 H) :
    pullTensor2 f.symm (c.nabla (pullOmega1 f (lmul1 g ω))) =
      tmul11 (extDeriv0 g) ω + lmul2 g (pullTensor2 f.symm (c.nabla (pullOmega1 f ω))) := by
  change pullTensor2 f.symm (c.nabla (lmul1 (g ∘ f) (pullOmega1 f ω))) = _
  rw [c.leibniz_left]; funext p; simp [pullTensor2, pullOmega1, lmul2, tmul11, extDeriv0]

lemma qlcMapIso_leibniz_right {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) (ω : Omega1 H) (g : W → ZMod 2) :
    pullTensor2 f.symm (c.nabla (pullOmega1 f (rmul1 ω g))) =
      rmul2 (pullTensor2 f.symm (c.nabla (pullOmega1 f ω))) g +
        pullTensor2 f.symm (c.sigma (pullTensor2 f (tmul11 ω (extDeriv0 g)))) := by
  change pullTensor2 f.symm (c.nabla (rmul1 (pullOmega1 f ω) (g ∘ f))) =
    _ + pullTensor2 f.symm (c.sigma (tmul11 (pullOmega1 f ω) (extDeriv0 (g ∘ f))))
  rw [c.leibniz_right]; funext p; simp [pullTensor2, rmul2]

private def s1_mapArrow {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (e : Arrow G) : Arrow H := ⟨(f e.1.1, f e.1.2), f.map_rel_iff.mpr e.2⟩

private def s1_mapPath2 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (p : TwoPath G) : TwoPath H :=
  ⟨(f p.1.1, f p.1.2.1, f p.1.2.2), ⟨f.map_rel_iff.mpr p.2.1, f.map_rel_iff.mpr p.2.2⟩⟩

private def s1_mapPath3 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (t : ThreePath G) : ThreePath H :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
    ⟨f.map_rel_iff.mpr t.2.1, f.map_rel_iff.mpr t.2.2.1, f.map_rel_iff.mpr t.2.2.2⟩⟩

lemma qlcMapIso_torsion_free {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) (ω : Omega1 H) :
    WedgeEq (pullTensor2 f.symm (c.nabla (pullOmega1 f ω))) (extDeriv1Rep ω) := fun p q h1 h2 => by
  simpa [s1_mapPath2, extDeriv1Rep, tmul11, thetaForm, pullOmega1, pullTensor2] using
    c.torsion_free (pullOmega1 f ω) (s1_mapPath2 f.symm p) (s1_mapPath2 f.symm q)
      (congrArg f.symm h1) (congrArg f.symm h2)

private lemma s1_ind_equiv {α β : Type*} (e : α ≃ β) (a a' : α) :
    s1_ind (e a) (e a') = s1_ind a a' := by
  by_cases h : a' = a; · subst h; simp
  · rw [s1_ind_ne (h <| e.injective ·), s1_ind_ne h]

private noncomputable def s1_metricTerm {U : Type*} {K : SimpleGraph U}
    (nab : Omega1 K →ₗ[ZMod 2] Tensor2 K) (sig : Tensor2 K →ₗ[ZMod 2] Tensor2 K)
    (p : TwoPath K) : Tensor3 K :=
  euclideanMetric K p • (tmul21 (nab (basis1 ⟨(p.1.1, p.1.2.1), p.2.1⟩))
      (basis1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩) +
    sigma12 sig (tmul12 (basis1 ⟨(p.1.1, p.1.2.1), p.2.1⟩)
      (nab (basis1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩))))

lemma qlcMapIso_metric_compat {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) :
    nablaTensor2 ((pullTensor2 f.symm).comp (c.nabla.comp (pullOmega1 f)))
      ((pullTensor2 f.symm).comp (c.sigma.comp (pullTensor2 f))) (euclideanMetric H) = 0 := by
  let eA : Arrow G ≃ Arrow H := ⟨s1_mapArrow f, s1_mapArrow f.symm,
    fun _ => Subtype.ext (by simp [s1_mapArrow]), fun _ => Subtype.ext (by simp [s1_mapArrow])⟩
  let eP : TwoPath G ≃ TwoPath H := ⟨s1_mapPath2 f, s1_mapPath2 f.symm,
    fun _ => Subtype.ext (by simp [s1_mapPath2]), fun _ => Subtype.ext (by simp [s1_mapPath2])⟩
  let eT : ThreePath G ≃ ThreePath H := ⟨s1_mapPath3 f, s1_mapPath3 f.symm,
    fun _ => Subtype.ext (by simp [s1_mapPath3]), fun _ => Subtype.ext (by simp [s1_mapPath3])⟩
  have hb1 : ∀ e, pullOmega1 f (basis1 (eA e)) = basis1 e := fun e => funext (s1_ind_equiv eA e)
  have hb1q : ∀ e a, basis1 (eA e) a = basis1 e (eA.symm a) := fun e a => by
    simpa only [basis1, eA.apply_symm_apply] using s1_ind_equiv eA e (eA.symm a)
  let nabH := (pullTensor2 f.symm).comp (c.nabla.comp (pullOmega1 f))
  let sigH := (pullTensor2 f.symm).comp (c.sigma.comp (pullTensor2 f))
  have hpull : ∀ p t, s1_metricTerm nabH sigH (eP p) t =
      s1_metricTerm c.nabla c.sigma p (eT.symm t) := fun p t => by
    have hg : euclideanMetric H (eP p) = euclideanMetric G p := by
      by_cases h : p.1.1 = p.1.2.2
      · have hH : eP p ∈ {q : TwoPath H | q.1.1 = q.1.2.2} := congrArg f h
        have hG : p ∈ {q : TwoPath G | q.1.1 = q.1.2.2} := h
        rw [euclideanMetric, Set.indicator_of_mem hH, euclideanMetric, Set.indicator_of_mem hG]; rfl
      · have hH : eP p ∉ {q : TwoPath H | q.1.1 = q.1.2.2} := fun k => h (f.injective k)
        have hG : p ∉ {q : TwoPath G | q.1.1 = q.1.2.2} := h
        rw [euclideanMetric, Set.indicator_of_notMem hH, euclideanMetric,
          Set.indicator_of_notMem hG]
    simp only [s1_metricTerm, Pi.smul_apply, Pi.add_apply, hg,
      show (⟨((eP p).1.1, (eP p).1.2.1), (eP p).2.1⟩ : Arrow H) = eA ⟨(p.1.1, p.1.2.1), p.2.1⟩
        from rfl,
      show (⟨((eP p).1.2.1, (eP p).1.2.2), (eP p).2.2⟩ : Arrow H) = eA ⟨(p.1.2.1, p.1.2.2), p.2.2⟩
        from rfl]; congr 2
    · dsimp only [tmul21, nabH, LinearMap.comp_apply]; rw [hb1, hb1q]; rfl
    · dsimp only [sigma12, tmul12, nabH, sigH, LinearMap.comp_apply]; rw [hb1]
      let eSub : {r : TwoPath G // r.1.2.2 = (eT.symm t).1.2.2.1} ≃
          {r : TwoPath H // r.1.2.2 = t.1.2.2.1} :=
        ⟨fun r => ⟨eP r.1, by change f r.1.1.2.2 = _; rw [r.2]; exact f.apply_symm_apply _⟩,
          fun r => ⟨eP.symm r.1, congrArg f.symm r.2⟩,
          fun r => Subtype.ext (eP.symm_apply_apply r.1),
          fun r => Subtype.ext (eP.apply_symm_apply r.1)⟩
      rw [← finsum_comp_equiv eSub]; refine finsum_congr fun r => ?_
      change (_ * _) * pullTensor2 f.symm (c.sigma (pullTensor2 f (basis2 (eP r.1)))) _ = _
      rw [show pullTensor2 f (basis2 (eP r.1)) = basis2 r.1 from funext (s1_ind_equiv eP r.1)]
      exact congrArg (· * _) (congrArg₂ _
        ((hb1q _ _).trans (congrArg (basis1 _)
          (Subtype.ext (Prod.ext (f.symm_apply_apply _) (f.symm_apply_apply _)))))
        (congrArg (c.nabla _) (Subtype.ext (Prod.ext (f.symm_apply_apply _) rfl))))
  have hsupp : (Function.support fun p => s1_metricTerm nabH sigH (eP p)) =
      Function.support (s1_metricTerm c.nabla c.sigma) := Set.ext fun p => by
    simp only [Function.mem_support, ne_eq, funext_iff, hpull, Pi.zero_apply]
    exact not_congr
      (eT.symm.surjective.forall (p := (s1_metricTerm c.nabla c.sigma p · = 0))).symm
  unfold nablaTensor2; rw [← finsum_comp_equiv eP]; change ∑ᶠ p, s1_metricTerm nabH sigH (eP p) = 0
  by_cases hf : (Function.support (s1_metricTerm c.nabla c.sigma)).Finite
  · have hf1 : (Function.support fun p => s1_metricTerm nabH sigH (eP p)).Finite := hsupp ▸ hf
    funext t; rw [finsum_apply hf1, finsum_congr (hpull · t), ← finsum_apply hf]
    exact congrFun c.metric_compat (eT.symm t)
  · exact finsum_of_infinite_support (hsupp.symm ▸ hf)

/-- Canonical pushforward of a graph QLC along an isomorphism `f : G ≃g H`. -/
noncomputable def qlcMapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) : QLC H where
  nabla := (pullTensor2 f.symm).comp (c.nabla.comp (pullOmega1 f))
  sigma := (pullTensor2 f.symm).comp (c.sigma.comp (pullTensor2 f))
  sigma_lmul := qlcMapIso_sigma_lmul f c
  sigma_rmul := qlcMapIso_sigma_rmul f c
  leibniz_left := qlcMapIso_leibniz_left f c
  leibniz_right := qlcMapIso_leibniz_right f c
  torsion_free := qlcMapIso_torsion_free f c
  metric_compat := qlcMapIso_metric_compat f c

private lemma qlcMapIso_refl {V : Type*} {G : SimpleGraph V} (c : QLC G) :
    qlcMapIso SimpleGraph.Iso.refl c = c := by cases c; rfl

private lemma s1_qlcMapIso_star {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G ≃g H) {d : QLC G} (hd : d.IsStarPreserving) : (qlcMapIso g d).IsStarPreserving := by
  have hp1 : ∀ η, pullTensor2 g (pullTensor2 g.symm η) = η :=
    fun η => funext fun _ => congrArg η (Subtype.ext (by simp))
  refine ⟨fun η => ?_, fun ω => ?_⟩
  · change dagger2 (pullTensor2 g.symm (d.sigma (dagger2 (pullTensor2 g
      (pullTensor2 g.symm (d.sigma (pullTensor2 g η))))))) = η
    rw [hp1]; change pullTensor2 g.symm (dagger2 (d.sigma (dagger2 (d.sigma _)))) = η
    rw [hd.1]; exact funext fun _ => congrArg η (Subtype.ext (by simp))
  · change pullTensor2 g.symm (d.sigma (dagger2 (pullTensor2 g
      (pullTensor2 g.symm (d.nabla (pullOmega1 g ω)))))) = _; rw [hp1, hd.2]; rfl

private lemma qlcMapIso_isStarPreserving {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) :
    (qlcMapIso f c).IsStarPreserving ↔ c.IsStarPreserving :=
  ⟨fun h => by
    have h' : (qlcMapIso (f.trans f.symm) c).IsStarPreserving := by
      cases c; exact s1_qlcMapIso_star f.symm h
    rwa [show f.trans f.symm = SimpleGraph.Iso.refl by ext x; exact f.symm_apply_apply x,
      qlcMapIso_refl] at h', s1_qlcMapIso_star f⟩

private def antiGallaiIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : antiGallai G ≃g antiGallai H where
  toFun e := ⟨e.1.map f, let ⟨x, y, z, he, h1, h2, h3⟩ := e.2
    ⟨f x, f y, f z, he ▸ rfl, f.map_rel_iff.mpr h1, f.map_rel_iff.mpr h2, f.map_rel_iff.mpr h3⟩⟩
  invFun e := ⟨e.1.map f.symm, let ⟨x, y, z, he, h1, h2, h3⟩ := e.2
    ⟨f.symm x, f.symm y, f.symm z, he ▸ rfl, f.symm.map_rel_iff.mpr h1,
      f.symm.map_rel_iff.mpr h2, f.symm.map_rel_iff.mpr h3⟩⟩
  left_inv _ := Subtype.ext (by simp [Sym2.map_map])
  right_inv _ := Subtype.ext (by simp [Sym2.map_map])
  map_rel_iff' := fun {e₁ e₂} =>
    ⟨fun ⟨hne, x, y, z, h1, h2, hxy, hyz, hzx⟩ => ⟨fun h => hne (congrArg _ h),
        f.symm x, f.symm y, f.symm z, by simpa [Sym2.map_map] using congrArg (Sym2.map f.symm) h1,
        by simpa [Sym2.map_map] using congrArg (Sym2.map f.symm) h2,
        f.symm.map_rel_iff.mpr hxy, f.symm.map_rel_iff.mpr hyz, f.symm.map_rel_iff.mpr hzx⟩,
      fun ⟨hne, x, y, z, h1, h2, hxy, hyz, hzx⟩ =>
        ⟨fun h => hne (Subtype.ext (Sym2.map.injective f.injective (Subtype.ext_iff.mp h))),
          f x, f y, f z, by change e₁.1.map f = _; rw [h1]; rfl,
          by change e₂.1.map f = _; rw [h2]; rfl,
          f.map_rel_iff.mpr hxy, f.map_rel_iff.mpr hyz, f.map_rel_iff.mpr hzx⟩⟩

private def derivedCoverIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : derivedCover G ≃g derivedCover H where
  toFun a := ⟨s1_mapArrow f a.1,
    let ⟨w, h1, h2⟩ := a.2; ⟨f w, f.map_rel_iff.mpr h1, f.map_rel_iff.mpr h2⟩⟩
  invFun a := ⟨s1_mapArrow f.symm a.1,
    let ⟨w, h1, h2⟩ := a.2; ⟨f.symm w, f.symm.map_rel_iff.mpr h1, f.symm.map_rel_iff.mpr h2⟩⟩
  left_inv _ := Subtype.ext (Subtype.ext (by simp [s1_mapArrow]))
  right_inv _ := Subtype.ext (Subtype.ext (by simp [s1_mapArrow]))
  map_rel_iff' := or_congr (and_congr f.injective.eq_iff f.map_rel_iff)
    (and_congr f.injective.eq_iff f.map_rel_iff)

private lemma iso_map_reachable {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (g : G₁ ≃g G₂) {a₁ a₂ : A} (h : G₁.Reachable a₁ a₂) : G₂.Reachable (g a₁) (g a₂) := by
  obtain ⟨wk⟩ := h; induction wk with
  | nil => exact .refl _
  | cons ha _ ih => exact (g.map_rel_iff.mpr ha).reachable.trans ih

private def connCompEquivOfIso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (g : G₁ ≃g G₂) : G₁.ConnectedComponent ≃ G₂.ConnectedComponent where
  toFun := Quotient.lift (s := G₁.reachableSetoid) (fun a => G₂.connectedComponentMk (g a))
    fun _ _ h => SimpleGraph.ConnectedComponent.sound (iso_map_reachable g h)
  invFun := Quotient.lift (s := G₂.reachableSetoid) (fun b => G₁.connectedComponentMk (g.symm b))
    fun _ _ h => SimpleGraph.ConnectedComponent.sound (iso_map_reachable g.symm h)
  left_inv C := by obtain ⟨a, rfl⟩ := C.exists_rep; exact congrArg _ (g.symm_apply_apply a)
  right_inv C := by obtain ⟨b, rfl⟩ := C.exists_rep; exact congrArg _ (g.apply_symm_apply b)

private lemma dStar_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : dStar G = dStar H :=
  Nat.card_congr (connCompEquivOfIso (antiGallaiIso f))

private lemma dTot_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : dTot G = dTot H :=
  Nat.card_congr (connCompEquivOfIso (derivedCoverIso f))

private lemma splitCount_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) : splitCount G = splitCount H := by
  have := (dTot_eq_dStar_add_splitCount G).1; have := (dTot_eq_dStar_add_splitCount H).1
  have := dStar_of_iso f; have := dTot_of_iso f; omega

/-! ### Theorem 2: Sharp universal Cauchy-Schwarz bound on small anti-Gallai components -/

/-- Edge count of a connected component `C` of `D_*(G)`. -/
noncomputable def compSize {V : Type*} {G : SimpleGraph V}
    (C : (antiGallai G).ConnectedComponent) : ℕ :=
  Nat.card {e : TriEdge G // (antiGallai G).connectedComponentMk e = C}

/-- Count `r_{<= M}(G)` of components of `D_*(G)` of size at most `M`. -/
noncomputable def smallCompCount {V : Type*} (G : SimpleGraph V) (M : ℕ) : ℕ :=
  Nat.card {C : (antiGallai G).ConnectedComponent // compSize C ≤ M}

/-- Count `r_{> M}(G)` of components of `D_*(G)` of size greater than `M`. -/
noncomputable def largeCompCount {V : Type*} (G : SimpleGraph V) (M : ℕ) : ℕ :=
  Nat.card {C : (antiGallai G).ConnectedComponent // M < compSize C}

private def mkTriEdge {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : TriEdge G :=
  ⟨s(x, y), x, y, z, rfl, hxy, hyz, hzx⟩

private lemma triEdge_same_comp {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    (antiGallai G).connectedComponentMk (mkTriEdge hxy hyz hzx) =
      (antiGallai G).connectedComponentMk
        (mkTriEdge (G.adj_symm hzx) (G.adj_symm hyz) (G.adj_symm hxy)) :=
  SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
    ⟨fun h => (Sym2.eq_iff.mp (Subtype.ext_iff.mp h)).elim
      (fun ⟨_, e⟩ => G.ne_of_adj hyz e) fun ⟨e, _⟩ => G.ne_of_adj hzx e.symm,
      x, y, z, rfl, rfl, hxy, hyz, hzx⟩)

private lemma triEdge_comp_eq_of_val_eq {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : TriEdge G} (h : e₁.1 = e₂.1) :
    (antiGallai G).connectedComponentMk e₁ = (antiGallai G).connectedComponentMk e₂ :=
  congrArg (antiGallai G).connectedComponentMk (Subtype.ext h)

private lemma s1_tri_mem_comp {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) (e : TriEdge G)
    (he : e.1 = s(x, y) ∨ e.1 = s(y, z) ∨ e.1 = s(z, x)) :
    (antiGallai G).connectedComponentMk e =
      (antiGallai G).connectedComponentMk (mkTriEdge hxy hyz hzx) := by
  rcases he with h | h | h
  · exact triEdge_comp_eq_of_val_eq h
  · exact ((triEdge_comp_eq_of_val_eq h).trans
      (triEdge_same_comp hxy.symm hzx.symm hyz.symm).symm).trans
      (triEdge_comp_eq_of_val_eq Sym2.eq_swap)
  · exact (triEdge_comp_eq_of_val_eq (h.trans Sym2.eq_swap)).trans
      (triEdge_same_comp hxy hyz hzx).symm

private lemma s1_tri_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y z u v : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hu : u ∈ ({x, y, z} : Finset V)) (hv : v ∈ ({x, y, z} : Finset V)) (huv : u ≠ v) :
    G.Adj u v ∧ (∃ w, G.Adj v w ∧ G.Adj w u) ∧
      (s(u, v) = s(x, y) ∨ s(u, v) = s(y, z) ∨ s(u, v) = s(z, x)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  exacts [absurd rfl huv, ⟨hxy, ⟨z, hyz, hzx⟩, .inl rfl⟩,
    ⟨hzx.symm, ⟨y, hyz.symm, hxy.symm⟩, .inr (.inr Sym2.eq_swap)⟩,
    ⟨hxy.symm, ⟨z, hzx.symm, hyz.symm⟩, .inl Sym2.eq_swap⟩, absurd rfl huv,
    ⟨hyz, ⟨x, hzx, hxy⟩, .inr (.inl rfl)⟩, ⟨hzx, ⟨y, hxy, hyz⟩, .inr (.inr rfl)⟩,
    ⟨hyz.symm, ⟨x, hxy.symm, hzx.symm⟩, .inr (.inl Sym2.eq_swap)⟩, absurd rfl huv]

private lemma s1_card3 {α : Type*} [DecidableEq α] {a b c : α}
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [h1, h3]), Finset.card_pair h2]

private lemma s1_tri_filter_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y z v : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hv : v ∈ ({x, y, z} : Finset V)) :
    ({w ∈ ({x, y, z} : Finset V) | G.Adj v w}).card = 2 := by
  rw [show {w ∈ ({x, y, z} : Finset V) | G.Adj v w} = ({x, y, z} : Finset V).erase v from
    Finset.ext fun w => ⟨fun h => by obtain ⟨hw, ha⟩ := Finset.mem_filter.mp h
                                     exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ha).symm, hw⟩,
      fun h => by obtain ⟨hne, hw⟩ := Finset.mem_erase.mp h
                  exact Finset.mem_filter.mpr ⟨hw, (s1_tri_pair hxy hyz hzx hv hw hne.symm).1⟩⟩,
    Finset.card_erase_of_mem hv,
    s1_card3 (G.ne_of_adj hxy) (G.ne_of_adj hyz) (G.ne_of_adj hzx).symm]

/-- **Theorem 2 (Sharp Universal Cauchy-Schwarz Bound):** for every finite simple graph `G` on `V`
and every `M : ℕ`, `18 * r_{<= M}(G) <= |V| * (|V| + M)`. -/
theorem antiGallai_small_comp_le {V : Type*} [Fintype V] (G : SimpleGraph V) (M : ℕ) :
    18 * smallCompCount G M ≤ Fintype.card V * (Fintype.card V + M) := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : Fintype (antiGallai G).ConnectedComponent := Fintype.ofFinite _
  let _ : DecidableEq (antiGallai G).ConnectedComponent := Classical.decEq _
  let cE (C) : Finset (TriEdge G) := {e | (antiGallai G).connectedComponentMk e = C}
  let S : Finset (antiGallai G).ConnectedComponent := {C | (cE C).card ≤ M}
  rw [show smallCompCount G M = S.card by
    simp_rw [smallCompCount, compSize, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl]
  set r := S.card; set m := Fintype.card V
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos; · simp [hr0]
  have htri : ∀ C, ∃ t : V × V × V, G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1 ∧
      ∀ e : TriEdge G, (e.1 = s(t.1, t.2.1) ∨ e.1 = s(t.2.1, t.2.2) ∨ e.1 = s(t.2.2, t.1)) →
        (antiGallai G).connectedComponentMk e = C := fun C => by
    obtain ⟨e₀, rfl⟩ := C.exists_rep; obtain ⟨x, y, z, he₀, hxy, hyz, hzx⟩ := e₀.2
    exact ⟨(x, y, z), hxy, hyz, hzx, fun e he =>
      (s1_tri_mem_comp hxy hyz hzx e he).trans (triEdge_comp_eq_of_val_eq he₀.symm)⟩
  let bV (C) : Finset V := {(htri C).choose.1, (htri C).choose.2.1, (htri C).choose.2.2}
  have hbC : ∀ C, (bV C).card = 3 := fun C => let ⟨h1, h2, h3, _⟩ := (htri C).choose_spec
    s1_card3 (G.ne_of_adj h1) (G.ne_of_adj h2) (G.ne_of_adj h3).symm
  have hdegC : ∀ C ∈ S, ∑ v ∈ bV C, G.degree v ≤ m + M := fun C hC => by
    have hCM : (cE C).card ≤ M := (Finset.mem_filter.mp hC).2
    obtain ⟨hxy, hyz, hzx, hmemC⟩ := (htri C).choose_spec
    set B := bV C; have hBc : B.card = 3 := hbC C; have : 3 ≤ m := hBc ▸ Finset.card_le_univ B
    let bE : Finset (TriEdge G) :=
      {mkTriEdge hxy hyz hzx, mkTriEdge hyz hzx hxy, mkTriEdge hzx hxy hyz}
    have hnE : ∀ {a b c} (u : G.Adj a b) (v : G.Adj b c) (w : G.Adj c a),
        mkTriEdge u v w ≠ mkTriEdge v w u := fun u _ w h => (Sym2.eq_iff.mp
      (Subtype.ext_iff.mp h)).elim (G.ne_of_adj u ·.1) (G.ne_of_adj w ·.1.symm)
    have hbEc : bE.card = 3 := s1_card3 (hnE hxy hyz hzx) (hnE hyz hzx hxy) (hnE hzx hxy hyz).symm
    have hbEs : bE ⊆ cE C := by
      intro e he; simp only [bE, cE, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at he ⊢; rcases he with rfl | rfl | rfl
      exacts [hmemC _ (.inl rfl), hmemC _ (.inr (.inl rfl)), hmemC _ (.inr (.inr rfl))]
    have : 3 ≤ (cE C).card := hbEc ▸ Finset.card_le_card hbEs
    let R := Finset.univ \ B
    let cFn (u : V) := ({w ∈ B | G.Adj u w}).card
    let Eu (u : V) : Finset (TriEdge G) := {e ∈ cE C | ∃ w ∈ B, e.1 = s(u, w)}
    have hEu : ∀ u, 2 ≤ cFn u → cFn u ≤ (Eu u).card := fun u h2 => by
      refine (Finset.card_le_card (t := (Eu u).biUnion fun e => {w ∈ B | e.1 = s(u, w)})
        fun w hw => ?_).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun e _ =>
          Finset.card_le_one.mpr fun w₁ h₁ w₂ h₂ => (Sym2.eq_iff.mp
            ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)).elim (·.2)
            fun h => h.2.trans h.1).trans (by simp)))
      obtain ⟨w', hw', hne⟩ := Finset.exists_mem_ne h2 w
      obtain ⟨hwB, huw⟩ := Finset.mem_filter.mp hw; obtain ⟨hw'B, huw'⟩ := Finset.mem_filter.mp hw'
      obtain ⟨ha, _, hor⟩ := s1_tri_pair hxy hyz hzx hwB hw'B hne.symm
      exact Finset.mem_biUnion.mpr ⟨mkTriEdge huw ha huw'.symm, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (triEdge_comp_eq_of_val_eq Sym2.eq_swap).trans
          ((triEdge_same_comp ha huw'.symm huw).symm.trans (hmemC _ hor))⟩, w, hwB, rfl⟩,
        Finset.mem_filter.mpr ⟨hwB, rfl⟩⟩
    have hdisj : (R : Set V).PairwiseDisjoint Eu := fun u₁ h₁ u₂ _ hne =>
      Finset.disjoint_left.mpr fun e e₁ e₂ => hne <| by
        obtain ⟨_, _, hw₁⟩ := (Finset.mem_filter.mp e₁).2
        obtain ⟨_, hw₂B, hw₂⟩ := (Finset.mem_filter.mp e₂).2
        exact (Sym2.eq_iff.mp (hw₁.symm.trans hw₂)).elim (·.1) fun h =>
          absurd (h.1 ▸ hw₂B) (Finset.mem_sdiff.mp h₁).2
    have hex : (∑ u ∈ R, if 2 ≤ cFn u then cFn u else 0) ≤ (cE C).card - 3 := by
      rw [← hbEc, ← Finset.card_sdiff_of_subset hbEs]
      refine (Finset.sum_le_sum fun u _ => by split_ifs with h; exacts [hEu u h, Nat.zero_le _]
        ).trans ((Finset.card_biUnion hdisj).symm.trans_le (Finset.card_le_card fun e he => ?_))
      obtain ⟨u, huR, heU⟩ := Finset.mem_biUnion.mp he
      obtain ⟨heC, w, _, hew⟩ := Finset.mem_filter.mp heU
      refine Finset.mem_sdiff.mpr ⟨heC, fun hb => (Finset.mem_sdiff.mp huR).2 ?_⟩
      have hmu : u ∈ e.1 := hew ▸ Sym2.mem_mk_left u w
      simp only [bE, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp only [mkTriEdge, Sym2.mem_iff] at hmu <;>
        simp only [B, bV, Finset.mem_insert, Finset.mem_singleton] <;> tauto
    have hsplit : ∑ v ∈ B, G.degree v = 6 + ∑ u ∈ R, cFn u := by
      rw [Finset.sum_congr rfl fun v hv => show G.degree v = 2 + ({u ∈ R | G.Adj v u}).card by
        rw [← G.card_neighborFinset_eq_degree, ← s1_tri_filter_card hxy hyz hzx hv,
          ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
        congr 1; ext; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union,
          Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto,
        Finset.sum_add_distrib, Finset.sum_const, hBc]; congr 1
      simp_rw [cFn, Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        if_congr (G.adj_comm v u) rfl rfl
    have hsum : 3 * ∑ u ∈ R, cFn u ≤ 3 * (m - 3) + 2 * ∑ u ∈ R, if 2 ≤ cFn u then cFn u else 0 := by
      rw [show 3 * (m - 3) = ∑ _ ∈ R, 3 by rw [Finset.sum_const, Finset.card_sdiff_of_subset
          (Finset.subset_univ B), Finset.card_univ, hBc, smul_eq_mul, mul_comm],
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => by
        have : cFn u ≤ 3 := hBc ▸ Finset.card_filter_le B _; split_ifs <;> omega
    omega
  let mult (v : V) := ({C ∈ S | v ∈ bV C}).card
  have hmsum : ∑ v : V, mult v = 3 * r := by
    simp_rw [mult, Finset.card_filter]; rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, Finset.filter_univ_mem, hbC, Finset.sum_const, smul_eq_mul,
      mul_comm]; rfl
  have hmdeg : ∀ v, 2 * mult v ≤ G.degree v := fun v => by
    let Sv := {C ∈ S | v ∈ bV C}
    have hdisj : (Sv : Set _).PairwiseDisjoint (fun C => {u ∈ bV C | G.Adj v u}) :=
      fun C₁ h₁ C₂ h₂ hne => Finset.disjoint_left.mpr fun u hu₁ hu₂ => hne <| by
        obtain ⟨a1, a2, a3, m1⟩ := (htri C₁).choose_spec
        obtain ⟨b1, b2, b3, m2⟩ := (htri C₂).choose_spec
        obtain ⟨hvu, ⟨w, huw, hwv⟩, o1⟩ := s1_tri_pair a1 a2 a3 (Finset.mem_filter.mp h₁).2
          (Finset.mem_filter.mp hu₁).1 (G.ne_of_adj (Finset.mem_filter.mp hu₁).2)
        obtain ⟨_, _, o2⟩ := s1_tri_pair b1 b2 b3 (Finset.mem_filter.mp h₂).2
          (Finset.mem_filter.mp hu₂).1 (G.ne_of_adj hvu)
        exact (m1 (mkTriEdge hvu huw hwv) o1).symm.trans (m2 _ o2)
    rw [← G.card_neighborFinset_eq_degree, show 2 * mult v = ∑ _ ∈ Sv, 2 by
      rw [Finset.sum_const, smul_eq_mul, mul_comm], Finset.sum_congr rfl fun C hC =>
      let ⟨a1, a2, a3, _⟩ := (htri C).choose_spec
      (s1_tri_filter_card a1 a2 a3 (Finset.mem_filter.mp hC).2).symm, ← Finset.card_biUnion hdisj]
    exact Finset.card_le_card fun u hu => by
      obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hu
      exact (G.mem_neighborFinset v u).mpr (Finset.mem_filter.mp h).2
  have hdbl : ∑ v : V, 2 * mult v ^ 2 ≤ r * (m + M) := calc
    ∑ v, 2 * mult v ^ 2 ≤ ∑ v, mult v * G.degree v := Finset.sum_le_sum fun v _ => by
        rw [show 2 * mult v ^ 2 = mult v * (2 * mult v) by ring]
        exact Nat.mul_le_mul_left _ (hmdeg v)
    _ = ∑ C ∈ S, ∑ v ∈ bV C, G.degree v := by
        simp_rw [mult, Finset.card_filter, Finset.sum_mul]; rw [Finset.sum_comm]; simp
    _ ≤ r * (m + M) := (Finset.sum_le_sum hdegC).trans (by simp [r])
  have hcs : (3 * r) ^ 2 ≤ m * ∑ v : V, mult v ^ 2 := by
    rw [← hmsum]; suffices h : (∑ v, (mult v : ℤ)) ^ 2 ≤ m * ∑ v, (mult v : ℤ) ^ 2 by
      exact_mod_cast h
    have h0 : (0 : ℤ) ≤ ∑ i : V, ∑ j : V, ((mult i : ℤ) - mult j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm2 : (∑ i : V, 2 * (mult i : ℤ)) = 2 * ∑ i, (mult i : ℤ) := (Finset.mul_sum ..).symm
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hm2] at h0
    linarith
  refine Nat.le_of_mul_le_mul_left ?_ hrpos
  calc r * (18 * r) = 2 * (3 * r) ^ 2 := by ring
    _ ≤ m * ∑ v, 2 * mult v ^ 2 := by rw [← Finset.mul_sum]; linarith
    _ ≤ r * (m * (m + M)) := (Nat.mul_le_mul_left m hdbl).trans_eq (by ring)

/-- Adjacency of the `9`-vertex extremal graph `K_{3, 3, 3} \ 3 K_3` on `Fin 3 x Fin 3`. -/
def tripartiteSixAdj (u v : Fin 3 × Fin 3) : Prop :=
  u.1 ≠ v.1 ∧ (v.2 = u.2 ∨ v.2 = u.2 + (v.1 - u.1))

lemma tripartiteSixAdj_symm : Std.Symm tripartiteSixAdj := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm,
  h.imp Eq.symm fun h2 => (h2 ▸ neg_sub v.1 u.1 ▸ add_neg_cancel_right u.2 (v.1 - u.1)).symm⟩⟩

lemma tripartiteSixAdj_loopless : Std.Irrefl tripartiteSixAdj :=
  ⟨fun _ h => h.1 rfl⟩

/-- The `9`-vertex graph `K_{3, 3, 3} \ 3 K_3` attaining equality in Theorem 2 at `(9, 3)`. -/
def tripartiteSixTriangles : SimpleGraph (Fin 3 × Fin 3) where
  Adj := tripartiteSixAdj
  symm := tripartiteSixAdj_symm
  loopless := tripartiteSixAdj_loopless

private lemma s1_fin3_tri_comp {V : Type*} {G : SimpleGraph V} (g : Fin 3 → V)
    (h01 : G.Adj (g 0) (g 1)) (h12 : G.Adj (g 1) (g 2)) (h20 : G.Adj (g 2) (g 0)) :
    let C := (antiGallai G).connectedComponentMk (mkTriEdge h01 h12 h20)
    (∀ (e : TriEdge G) {i j : Fin 3}, i ≠ j → e.1 = s(g i, g j) →
      (antiGallai G).connectedComponentMk e = C) ∧
    ((∀ e, (antiGallai G).connectedComponentMk e = C → ∃ i j, i ≠ j ∧ e.1 = s(g i, g j)) →
      compSize C ≤ 3) := by
  have hed : ∀ {i j : Fin 3}, i ≠ j →
      ∃ k : Fin 3, (![s(g 0, g 1), s(g 1, g 2), s(g 2, g 0)] : Fin 3 → Sym2 V) k = s(g i, g j) := by
    intro i j h; fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
      | exact ⟨0, Sym2.eq_swap⟩ | exact ⟨1, Sym2.eq_swap⟩ | exact ⟨2, Sym2.eq_swap⟩
  refine ⟨fun e {_ _} hij he => s1_tri_mem_comp h01 h12 h20 e ?_, fun hcov => ?_⟩
  · obtain ⟨k, hk⟩ := hed hij; rw [he, ← hk]
    fin_cases k; exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  · have hf : ∀ e : {e // (antiGallai G).connectedComponentMk e = _},
        ∃ k : Fin 3, ![s(g 0, g 1), s(g 1, g 2), s(g 2, g 0)] k = e.1.1 := fun ⟨e, he⟩ =>
      let ⟨_, _, hij, h⟩ := hcov e he; let ⟨k, hk⟩ := hed hij; ⟨k, hk.trans h.symm⟩
    exact (Nat.card_le_card_of_injective (fun e => (hf e).choose) fun a b h => Subtype.ext
      (Subtype.ext ((hf a).choose_spec.symm.trans ((congrArg _ h).trans (hf b).choose_spec)))).trans
      (Nat.card_fin 3).le

/-- Sharpness of Theorem 2 at `(m, M) = (3, 3)` (`K_3`) and `(m, M) = (9, 3)` (`K_{3,3,3}\3K_3`). -/
theorem antiGallai_small_comp_sharp :
    smallCompCount (⊤ : SimpleGraph (Fin 3)) 3 = 1 ∧
      smallCompCount tripartiteSixTriangles 3 = 6 := by
  constructor
  · obtain ⟨hmk, hsz⟩ := s1_fin3_tri_comp (G := (⊤ : SimpleGraph (Fin 3))) id
      (by simp) (by simp) (by simp)
    have he3 : ∀ e : TriEdge (⊤ : SimpleGraph (Fin 3)), ∃ i j, i ≠ j ∧ e.1 = s(i, j) :=
      fun ⟨_, x, y, _, he, h, _, _⟩ => ⟨x, y, h, he⟩
    have _ : Unique {C : (antiGallai (⊤ : SimpleGraph (Fin 3))).ConnectedComponent //
        compSize C ≤ 3} := ⟨⟨_, hsz fun e _ => he3 e⟩, fun ⟨C, _⟩ => Subtype.ext (by
      obtain ⟨e, rfl⟩ := C.exists_rep; obtain ⟨_, _, h, he⟩ := he3 e; exact hmk e h he)⟩
    exact Nat.card_unique
  · let G9 := tripartiteSixTriangles
    let sl (b : Bool) : Fin 3 := if b then 1 else 0
    let tag (p : Fin 3 × Bool) (i : Fin 3) : Fin 3 × Fin 3 := (i, p.1 + sl p.2 * i)
    have hadj : ∀ p {i j}, i ≠ j → G9.Adj (tag p i) (tag p j) := fun ⟨_, d⟩ {_ _} hij =>
      ⟨hij, by cases d <;> simp [tag, sl]⟩
    have htri : ∀ {u v w}, G9.Adj u v → G9.Adj v w → G9.Adj w u → ∃ p,
        u = tag p u.1 ∧ v = tag p v.1 ∧ w = tag p w.1 := by
      have hsl : ∀ {x y}, G9.Adj x y → ∃ b, y.2 - x.2 = sl b * (y.1 - x.1) := fun ⟨_, h⟩ =>
        h.elim (fun e => ⟨false, by simp [sl, e]⟩) fun e => ⟨true, by simp [sl, e]⟩
      have hd : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → k - j = j - i := by
        intro i j k a b c; fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first | rfl | exact absurd rfl a | exact absurd rfl b | exact absurd rfl c
      intro u v w huv hvw hwu
      obtain ⟨b₁, h₁⟩ := hsl huv; obtain ⟨b₂, h₂⟩ := hsl hvw; obtain ⟨b₃, h₃⟩ := hsl hwu
      have hd1 := hd u.1 v.1 w.1 huv.1 hvw.1 hwu.1
      have hsum : (sl b₁ + sl b₂ + sl b₃) * (v.1 - u.1) = 0 := calc
        (sl b₁ + sl b₂ + sl b₃) * (v.1 - u.1) = (v.2 - u.2) + (w.2 - v.2) + (u.2 - w.2) := by
            simp only [add_mul, h₁, h₂, h₃, hd1, (hd v.1 w.1 u.1 hvw.1 hwu.1 huv.1).trans hd1]
        _ = 0 := by abel
      have hsq : ∀ x : Fin 3, x ≠ 0 → x * x = 1 := fun x h => by
        fin_cases x <;> first | rfl | exact absurd rfl h
      have h0 : sl b₁ + sl b₂ + sl b₃ = 0 := by
        simpa [mul_assoc, hsq _ (sub_ne_zero.mpr huv.1.symm)] using congrArg (· * (v.1 - u.1)) hsum
      obtain rfl : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> cases b₃ <;> first | rfl | cases h0
      have hv2 : v.2 = u.2 - sl b₁ * u.1 + sl b₁ * v.1 := by rw [eq_add_of_sub_eq h₁, mul_sub]; abel
      exact ⟨(u.2 - sl b₁ * u.1, b₁), Prod.ext rfl (by simp [tag]), Prod.ext rfl hv2,
        Prod.ext rfl (by dsimp only [tag]; rw [eq_add_of_sub_eq h₂, hv2, mul_sub]; abel)⟩
    have hown : ∀ e : TriEdge G9, ∃! p, ∃ i j, i ≠ j ∧ e.1 = s(tag p i, tag p j) := fun e => by
      obtain ⟨u, v, w, he, huv, hvw, hwu⟩ := e.2; obtain ⟨p, hu, hv, _⟩ := htri huv hvw hwu
      have hl : ∀ {q i j}, tag p u.1 = tag q i → tag p v.1 = tag q j → q = p := by
        rintro ⟨a', d'⟩ _ _ hx hy; rcases p with ⟨a, d⟩
        obtain ⟨rfl, h1⟩ := Prod.mk.inj hx; obtain ⟨rfl, h2⟩ := Prod.mk.inj hy
        cases d <;> cases d' <;> simp only [sl, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul,
          add_zero] at h1 h2
        exacts [Prod.ext h1.symm rfl, absurd (add_left_cancel (h1.symm.trans h2)) huv.1,
          absurd (add_left_cancel (h2.trans h1.symm)) huv.1.symm,
          Prod.ext (add_right_cancel h1).symm rfl]
      refine ⟨p, ⟨u.1, v.1, huv.1, by rw [he, hu, hv]⟩, fun q ⟨_, _, _, he'⟩ => ?_⟩
      rw [he, hu, hv] at he'; exact (Sym2.eq_iff.mp he').elim (fun h => hl h.1 h.2)
        fun h => hl h.1 h.2
    let own (e) := (hown e).choose
    let mkC (p) := (antiGallai G9).connectedComponentMk
      (mkTriEdge (hadj p (by simp : (0 : Fin 3) ≠ 1)) (hadj p (by simp : (1 : Fin 3) ≠ 2))
        (hadj p (by simp : (2 : Fin 3) ≠ 0)))
    have hreach : ∀ {a b}, (antiGallai G9).Reachable a b → own a = own b := by
      intro a b ⟨wk⟩; induction wk with
      | nil => rfl
      | cons ha _ ih =>
        obtain ⟨_, u, v, w, h1, h2, huv, hvw, hwu⟩ := ha
        obtain ⟨p, hu, hv, hw⟩ := htri huv hvw hwu
        exact (((hown _).choose_spec.2 p ⟨u.1, v.1, huv.1, by rw [h1, hu, hv]⟩).symm.trans
          ((hown _).choose_spec.2 p ⟨u.1, w.1, hwu.1.symm, by rw [h2, hu, hw]⟩)).trans ih
    have hcomp : ∀ e, (antiGallai G9).connectedComponentMk e = mkC (own e) := fun e =>
      let ⟨_, _, hij, he⟩ := (hown e).choose_spec.1
      (s1_fin3_tri_comp (tag (own e)) _ _ _).1 e hij he
    have hinj : Function.Injective mkC := fun p₁ p₂ h =>
      ((hown _).choose_spec.2 p₁ ⟨0, 1, by simp, rfl⟩).trans
        ((hreach (SimpleGraph.ConnectedComponent.exact h)).trans
          ((hown _).choose_spec.2 p₂ ⟨0, 1, by simp, rfl⟩).symm)
    have hbij : Function.Bijective (fun p : Fin 3 × Bool =>
        (⟨mkC p, (s1_fin3_tri_comp (tag p) _ _ _).2 fun e he =>
          hinj ((hcomp e).symm.trans he) ▸ (hown e).choose_spec.1⟩ :
          {C : (antiGallai G9).ConnectedComponent // compSize C ≤ 3})) :=
      ⟨fun _ _ h => hinj (Subtype.ext_iff.mp h), fun ⟨C, _⟩ => by
        obtain ⟨e, rfl⟩ := C.exists_rep; exact ⟨own e, Subtype.ext (hcomp e).symm⟩⟩
    rw [smallCompCount, ← Nat.card_congr (.ofBijective _ hbij), Nat.card_prod, Nat.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_bool]

/-! ### Universal quadratic `d^*(G)` bound and one-vertex deletion inequality -/

private lemma dStar_eq_small_add_large {V : Type*} [Finite V] (G : SimpleGraph V) (M : ℕ) :
    dStar G = smallCompCount G M + largeCompCount G M := by
  let _ := Classical.decPred fun C : (antiGallai G).ConnectedComponent => compSize C ≤ M
  simp only [dStar, smallCompCount, largeCompCount, ← not_le, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _).symm

private lemma largeCompCount_mul_le {V : Type*} [Fintype V] (G : SimpleGraph V) (M : ℕ) :
    2 * ((M + 1) * largeCompCount G M) ≤ Fintype.card V * Fintype.card V := by
  let _ : Fintype (TriEdge G) := Fintype.ofFinite _
  let _ : Fintype (antiGallai G).ConnectedComponent := Fintype.ofFinite _
  let _ : DecidableEq (antiGallai G).ConnectedComponent := Classical.decEq _
  let L : Finset (antiGallai G).ConnectedComponent := {C | M < compSize C}
  let cE (C) : Finset (TriEdge G) := {e | (antiGallai G).connectedComponentMk e = C}
  have hsum : (M + 1) * largeCompCount G M ≤ Fintype.card (TriEdge G) := calc
    (M + 1) * largeCompCount G M = ∑ _ ∈ L, (M + 1) := by
        rw [largeCompCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_const,
          smul_eq_mul, mul_comm]
    _ ≤ ∑ C ∈ L, (cE C).card := Finset.sum_le_sum fun C hC => Nat.succ_le_of_lt (by
        simpa only [compSize, Nat.card_eq_fintype_card, Fintype.card_subtype] using
          (Finset.mem_filter.mp hC).2)
    _ ≤ Fintype.card (TriEdge G) := (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        ).trans_eq (by simp_rw [cE, Finset.card_filter]; rw [Finset.sum_comm]; simp)
  let g (e : TriEdge G) := (projTriArrow_surjective e).choose.1
  let mkS (p : V × V) : Sym2 V := s(p.1, p.2)
  have heq : ∀ {a b}, mkS (g a).1 = mkS (g b).1 → a = b := fun {a b} h => Subtype.ext
    ((Subtype.ext_iff.mp (projTriArrow_surjective a).choose_spec).symm.trans
      (h.trans (Subtype.ext_iff.mp (projTriArrow_surjective b).choose_spec)))
  have hsw : ∀ a b, (g a).1 ≠ (g b).1.swap := fun a b h => by
    obtain rfl := heq ((congrArg mkS h).trans Sym2.eq_swap)
    exact G.ne_of_adj (g a).2 (congrArg Prod.fst h)
  have h2e : 2 * Fintype.card (TriEdge G) ≤ Fintype.card V * Fintype.card V := by
    simpa [two_mul, Fintype.card_prod] using Fintype.card_le_of_injective
      (Sum.elim (fun e => (g e).1) fun e => (g e).1.swap) (by
        rintro (a | a) (b | b) h
        exacts [congrArg Sum.inl (heq (congrArg mkS h)), absurd h (hsw a b),
          absurd h.symm (hsw b a), congrArg Sum.inr (heq (congrArg (mkS ∘ Prod.swap) h))])
  linarith

/-- Universal quadratic bound `d^*(G) <= (1 / 18 + 1 / (2 (M + 1))) |V|^2 + (M / 18) |V|`. -/
theorem dStar_quadratic_le {V : Type*} [Fintype V] (G : SimpleGraph V) (M : ℕ) :
    (dStar G : ℝ) ≤ (1 / 18 + 1 / (2 * ((M : ℝ) + 1))) * (Fintype.card V : ℝ) ^ 2 +
      ((M : ℝ) / 18) * (Fintype.card V : ℝ) := by
  have hd : (dStar G : ℝ) = smallCompCount G M + largeCompCount G M := by
    exact_mod_cast dStar_eq_small_add_large G M
  have hS : (18 : ℝ) * smallCompCount G M ≤ Fintype.card V * (Fintype.card V + M) := by
    exact_mod_cast antiGallai_small_comp_le G M
  have hL : (largeCompCount G M : ℝ) ≤ 1 / (2 * (M + 1)) * (Fintype.card V : ℝ) ^ 2 := by
    have : (2 : ℝ) * ((M + 1) * largeCompCount G M) ≤ Fintype.card V * Fintype.card V := by
      exact_mod_cast largeCompCount_mul_le G M
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- Deleting a single vertex `v_0` decreases `d^*(G)` by at most `(|V| - 1) / 2`. -/
theorem dStar_le_induce_compl_singleton_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v₀ : V) :
    dStar G ≤ dStar (G.induce {x : V | x ≠ v₀}) + (Fintype.card V - 1) / 2 := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : Fintype (TriEdge G) := Fintype.ofFinite _
  let G' : SimpleGraph {x : V // x ≠ v₀} := G.induce {x : V | x ≠ v₀}
  let _ : Fintype (antiGallai G).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (antiGallai G').ConnectedComponent := Fintype.ofFinite _
  let _ : DecidableEq (antiGallai G).ConnectedComponent := Classical.decEq _
  let hom : antiGallai G' →g antiGallai G :=
    ⟨fun e => ⟨e.1.map Subtype.val, let ⟨x, y, z, he, a, b, c⟩ := e.2
        ⟨x.1, y.1, z.1, he ▸ rfl, a, b, c⟩⟩,
      fun {e₁ e₂} ⟨hne, x, y, z, h1, h2, a, b, c⟩ =>
        ⟨fun h => hne (Subtype.ext (Sym2.map.injective Subtype.val_injective
          (Subtype.ext_iff.mp h))), x.1, y.1, z.1,
          by change e₁.1.map _ = _; rw [h1]; rfl, by change e₂.1.map _ = _; rw [h2]; rfl, a, b, c⟩⟩
  let img := Finset.univ.image (SimpleGraph.ConnectedComponent.map hom)
  let rem := Finset.univ \ img
  let fSet (C) : Finset V :=
    {u | u ≠ v₀ ∧ ∃ e : TriEdge G, e.1 = s(v₀, u) ∧ (antiGallai G).connectedComponentMk e = C}
  have h2 : ∀ C ∈ rem, 2 ≤ (fSet C).card := fun C hC => by
    obtain ⟨e, rfl⟩ := C.exists_rep; obtain ⟨x, y, z, he, hxy, hyz, hzx⟩ := e.2
    have hmk : ∀ {a b} (u : G.Adj v₀ a) (v : G.Adj a b) (w : G.Adj b v₀),
        (e.1 = s(v₀, a) ∨ e.1 = s(a, b) ∨ e.1 = s(b, v₀)) → 2 ≤ (fSet _).card :=
      fun {a b} u v w hor => Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.ne_of_adj u).symm, mkTriEdge u v w, rfl, (s1_tri_mem_comp u v w e hor).symm⟩,
        b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.ne_of_adj w,
          mkTriEdge w.symm v.symm u.symm, rfl,
          (s1_tri_mem_comp u v w _ (.inr (.inr Sym2.eq_swap))).trans
            (s1_tri_mem_comp u v w e hor).symm⟩, G.ne_of_adj v⟩
    by_cases hx : x = v₀; · subst hx; exact hmk hxy hyz hzx (.inl he)
    by_cases hy : y = v₀; · subst hy; exact hmk hyz hzx hxy (.inr (.inr he))
    by_cases hz : z = v₀; · subst hz; exact hmk hzx hxy hyz (.inr (.inl he))
    exact absurd (Finset.mem_image.mpr ⟨(antiGallai G').connectedComponentMk
      (@mkTriEdge _ G' ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz hzx), Finset.mem_univ _,
      triEdge_comp_eq_of_val_eq he.symm⟩) (Finset.mem_sdiff.mp hC).2
  have hdisj : (rem : Set _).PairwiseDisjoint fSet := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h₁ h₂ => hne <| by
      obtain ⟨_, _, e₁, c₁⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨_, _, e₂, c₂⟩ := (Finset.mem_filter.mp h₂).2
      exact c₁.symm.trans ((triEdge_comp_eq_of_val_eq (e₁.trans e₂.symm)).trans c₂)
  have h2rem : 2 * rem.card ≤ Fintype.card V - 1 := by
    rw [show 2 * rem.card = ∑ _ ∈ rem, 2 by rw [Finset.sum_const, smul_eq_mul, mul_comm],
      ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ v₀)]
    refine (Finset.sum_le_sum h2).trans ((Finset.card_biUnion hdisj).symm.trans_le
      (Finset.card_le_card fun u hu => ?_))
    obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2.1, Finset.mem_univ u⟩
  have hpart : rem.card + img.card = Fintype.card (antiGallai G).ConnectedComponent :=
    (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ img)).trans Finset.card_univ
  have himg : img.card ≤ Fintype.card (antiGallai G').ConnectedComponent :=
    Finset.card_image_le.trans Finset.card_univ.le
  have : dStar G = Fintype.card (antiGallai G).ConnectedComponent := Nat.card_eq_fintype_card
  have : dStar G' = Fintype.card (antiGallai G').ConnectedComponent := Nat.card_eq_fintype_card
  change dStar G ≤ dStar G' + _; omega

/-! ### Elementary isotropic matrix count and co-Eulerian negligibility -/

private abbrev IsPartialMatching (a b : ℕ) (f : Fin a × Fin b → Bool) : Prop :=
  (∀ i : Fin a, (Finset.univ.filter fun j : Fin b => f (i, j) = true).card ≤ 1) ∧
    (∀ j : Fin b, (Finset.univ.filter fun i : Fin a => f (i, j) = true).card ≤ 1)

private abbrev EdgeSlot (m : ℕ) : Type :=
  {p : Fin m × Fin m // p.1 < p.2}

private def mkSlot {m : ℕ} (u v : Fin m) (h : u ≠ v) : EdgeSlot m :=
  if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

private lemma mkSlot_mem_iff {m : ℕ} {u v a b : Fin m} (huv : u ≠ v) (hab : a ≠ b) :
    mkSlot u v huv = mkSlot a b hab ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  dsimp only [mkSlot]
  split_ifs with h1 h2 h2 <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] <;>
    exact ⟨by tauto, fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | tauto | omega⟩

private lemma card_edgeSlot (m : ℕ) : Fintype.card (EdgeSlot m) = m.choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range fun i => i]
  simpa using Fintype.card_congr
    ⟨fun p : EdgeSlot m => (⟨p.1.2, p.1.1, p.2⟩ : Σ j : Fin m, Fin j.1),
    fun q => ⟨(⟨q.2.1, q.2.2.trans q.1.2⟩, q.1), q.2.2⟩, fun _ => rfl, fun _ => rfl⟩

private lemma s2_card_le_of_rel {α β : Type*} {s : Finset α} {t : Finset β} (R : α → β → Prop)
    (hex : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, ∀ {b}, R a₁ b → R a₂ b → a₁ = a₂) : s.card ≤ t.card := by
  let _ : DecidableEq α := Classical.decEq α
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  exact Finset.card_le_card_of_injOn
    (fun a => if h : a ∈ s then (hex a h).choose else (hex a₀ ha₀).choose)
    (fun a (h : a ∈ s) => by dsimp only; rw [dif_pos h]; exact (hex a h).choose_spec.1)
    fun a₁ (h₁ : a₁ ∈ s) a₂ (h₂ : a₂ ∈ s) h => by
      dsimp only at h; rw [dif_pos h₁, dif_pos h₂] at h
      exact hinj a₁ h₁ a₂ h₂ (h ▸ (hex a₁ h₁).choose_spec.2) (hex a₂ h₂).choose_spec.2

private lemma s2_rpow2_le {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private lemma s2_pow_rpow2 {x e : ℝ} (h0 : 0 ≤ x) (h : x ≤ (2 : ℝ) ^ e) (k : ℕ) :
    x ^ k ≤ (2 : ℝ) ^ (e * k) :=
  (pow_le_pow_left₀ h0 h k).trans_eq <| by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

private lemma s2_two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

private lemma s2_two_mul_choose_two_real (k : ℕ) :
    2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | k; · simp
  simpa using congrArg (Nat.cast (R := ℝ)) (s2_two_mul_choose_two (k + 1))

private abbrev IsSymmSqZero (n : ℕ) (B : Fin n → Fin n → ZMod 2) : Prop :=
  (∀ i j, B i j = B j i) ∧ ∀ i j, ∑ k, B i k * B k j = 0

private abbrev RowIndepSet {n : ℕ} (B : Fin n → Fin n → ZMod 2) (I : Finset (Fin n)) : Prop :=
  ∀ c : Fin n → ZMod 2, (∀ x, ∑ a ∈ I, c a * B a x = 0) → ∀ a ∈ I, c a = 0

open Finset in
private lemma card_symmSqZero_le (n : ℕ) :
    (Finset.univ.filter (IsSymmSqZero n)).card ≤ 2 ^ (3 * n ^ 2 / 8 + 2 * n) := by
  let _ (B) : DecidablePred (RowIndepSet (n := n) B) := Classical.decPred _
  let χ (z : ZMod 2) : ℤ := if z = 0 then 1 else -1
  have hχ (y z) : χ (y + z) = χ y * χ z := by
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one z with rfl | rfl <;> rfl
  have hχs (s : Finset (Fin n)) (f : Fin n → ZMod 2) : χ (∑ x ∈ s, f x) = ∏ x ∈ s, χ (f x) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, hχ, ih]
  have h2r {B} (hB : IsSymmSqZero n B) {I} (hI : RowIndepSet B I) : 2 * I.card ≤ n := by
    let T (c : I → ZMod 2) (x : Fin n) : ZMod 2 := ∑ a : I, c a * B a.1 x
    have hT : Function.Injective T := fun c₁ c₂ h => funext fun a =>
      (zmod2_eq_iff_add_eq_zero _ _).mpr <| by
        simpa [a.2] using hI (fun b => if hb : b ∈ I then c₁ ⟨b, hb⟩ + c₂ ⟨b, hb⟩ else 0)
          (fun x => by
            rw [← sum_attach]
            simpa [T, add_mul, sum_add_distrib] using
              (zmod2_eq_iff_add_eq_zero _ _).mp (congrFun h x)) a.1 a.2
    let Kp : Finset (Fin n → ZMod 2) := {v | ∀ c, ∑ x, v x * T c x = 0}
    have hsub : 2 ^ I.card ≤ Kp.card := by
      simpa using card_le_card_of_injOn T (s := univ)
        (fun c _ => mem_filter.mpr ⟨mem_univ _, fun d => by
      simp_rw [T, sum_mul, mul_sum]; rw [sum_comm]
      refine sum_eq_zero fun a _ => ?_
      rw [sum_comm]; refine sum_eq_zero fun b _ => ?_
      rw [show (∑ x, c a * B a.1 x * (d b * B b.1 x)) = c a * d b * ∑ x, B a.1 x * B x b.1 by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [hB.1 b.1 x]; ring,
        hB.2, mul_zero]⟩) hT.injOn
    have hfour : (Kp.card * 2 ^ I.card : ℤ) = (2 : ℤ) ^ n := by
      calc (Kp.card * 2 ^ I.card : ℤ)
          = ∑ v : Fin n → ZMod 2, ∑ c : I → ZMod 2, χ (∑ x, v x * T c x) := by
            rw [← nsmul_eq_mul, ← sum_const, sum_filter]
            refine sum_congr rfl fun v _ => ?_
            split_ifs with hv
            · simp [χ, hv]
            · have ⟨c₀, hc₀⟩ : ∃ c₀, ∑ x, v x * T c₀ x = 1 := by
                by_contra h; exact hv fun c =>
                  (zmod2_eq_zero_or_one _).resolve_right fun h1 => h ⟨c, h1⟩
              refine (eq_zero_of_neg_eq ?_).symm
              rw [← sum_neg_distrib, ← Equiv.sum_comp (Equiv.addRight c₀)]
              refine sum_congr rfl fun c _ => ?_
              change -χ (∑ x, v x * T (c + c₀) x) = _
              rw [show (∑ x, v x * T (c + c₀) x) = (∑ x, v x * T c x) + ∑ x, v x * T c₀ x by
                simp [T, add_mul, mul_add, sum_add_distrib], hχ, hc₀]; simp [χ]
        _ = ∑ c : I → ZMod 2, ∏ x : Fin n, (χ 0 + χ (T c x)) := by
            rw [sum_comm]; refine sum_congr rfl fun c _ => Eq.symm ?_
            rw [show (∏ x, (χ 0 + χ (T c x))) = ∏ x, ∑ b : ZMod 2, χ (b * T c x) from
              prod_congr rfl fun x _ => by
                rw [show (univ : Finset (ZMod 2)) = {0, 1} from Finset.ext fun b => by
                  simpa using zmod2_eq_zero_or_one b, sum_pair zero_ne_one, zero_mul, one_mul],
              Fintype.prod_sum]
            exact sum_congr rfl fun _ _ => (hχs _ _).symm
        _ = (2 : ℤ) ^ n := by
            rw [sum_eq_single 0 (fun c _ hc => ?_) (by simp)]; · simp [T, χ]
            have ⟨x, hx⟩ : ∃ x, T c x = 1 := by
              by_contra h; exact hc <| hT <| funext fun x => by
                simpa [T] using (zmod2_eq_zero_or_one (T c x)).resolve_right fun h1 => h ⟨x, h1⟩
            exact prod_eq_zero (mem_univ x) (by simp [hx, χ])
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp <| show 2 ^ (I.card + I.card) ≤
      2 ^ n by rw [pow_add]; exact_mod_cast (mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℤ).mpr hsub) (by positivity)).trans_eq hfour
    omega
  have hdep {B I} (hI : RowIndepSet (n := n) B I) {x} (hx : x ∉ I)
      (hni : ¬RowIndepSet B (insert x I)) :
      ∃ c : I → ZMod 2, ∀ y, B x y = ∑ a : I, c a * B a.1 y := by
    have ⟨d, hd, a, ha, hda⟩ : ∃ d : Fin n → ZMod 2, (∀ y, ∑ a ∈ insert x I, d a * B a y = 0) ∧
        ∃ a ∈ insert x I, d a ≠ 0 := by
      by_contra h; exact hni fun d hd a ha => by by_contra h0; exact h ⟨d, hd, a, ha, h0⟩
    simp_rw [sum_insert hx] at hd
    have hdx : d x = 1 := (zmod2_ne_zero_iff _).mp fun h0 => hda <|
      (mem_insert.mp ha).elim (· ▸ h0) (hI d (fun y => by simpa [h0] using hd y) a)
    exact ⟨fun a => d a.1, fun y => (zmod2_eq_iff_add_eq_zero _ _).mpr <| by
      rw [univ_eq_attach, sum_attach I fun a => d a * B a y]; simpa [hdx] using hd y⟩
  let MaxI (B) (I : Finset (Fin n)) :=
    IsSymmSqZero n B ∧ RowIndepSet B I ∧ ∀ x ∉ I, ¬RowIndepSet B (insert x I)
  let _ (I) : DecidablePred fun B => MaxI B I := Classical.decPred _
  refine ((card_le_card (t := univ.biUnion fun I => ({B | MaxI B I} : Finset _)) fun B hB => by
    obtain ⟨I, hI, hm⟩ := ({I | RowIndepSet B I} : Finset _).exists_max_image card
      ⟨∅, by simp [RowIndepSet]⟩
    exact mem_biUnion.mpr ⟨I, mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2,
      (mem_filter.mp hI).2, fun x hx hi => (hm _ (mem_filter.mpr ⟨mem_univ _, hi⟩)).not_gt
        (by rw [card_insert_of_notMem hx]; omega)⟩⟩).trans card_biUnion_le).trans <|
    (sum_le_sum (g := fun _ => 2 ^ (3 * n ^ 2 / 8 + n)) fun I _ => ?_).trans_eq
      (by simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul,
            ← pow_add]; congr 1; omega)
  let AI : Finset _ := {B | MaxI B I}
  rcases AI.eq_empty_or_nonempty with he | ⟨B₀, hB₀⟩; · simp [AI, he]
  set r := I.card
  have hr2 : 2 * r ≤ n := h2r (mem_filter.mp hB₀).2.1 (mem_filter.mp hB₀).2.2.1
  let eI : Fin r ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let cf (B : AI) (x : {x // x ∉ I}) :=
    (hdep (mem_filter.mp B.2).2.2.1 x.2 ((mem_filter.mp B.2).2.2.2 x.1 x.2)).choose
  have hsp (B : AI) (x : {x // x ∉ I}) (y) : B.1 x.1 y = ∑ a : I, cf B x a * B.1 a.1 y :=
    (hdep (mem_filter.mp B.2).2.2.1 x.2 ((mem_filter.mp B.2).2.2.2 x.1 x.2)).choose_spec y
  let UT := {q : Fin r × Fin r // q.1 ≤ q.2}
  have hinj : Function.Injective fun B : AI =>
      (fun q : UT => B.1 (eI q.1.1).1 (eI q.1.2).1, cf B) := fun B₁ B₂ heq => Subtype.ext <| by
    have hs (B : AI) := (mem_filter.mp B.2).2.1.1
    have hII (a b : I) : B₁.1 a.1 b.1 = B₂.1 a.1 b.1 := by
      obtain ⟨i, rfl⟩ := eI.surjective a; obtain ⟨j, rfl⟩ := eI.surjective b
      exact (le_total i j).elim (fun h => congrFun (Prod.mk.inj heq).1 ⟨(i, j), h⟩)
        fun h => by rw [hs B₁, hs B₂]; exact congrFun (Prod.mk.inj heq).1 ⟨(j, i), h⟩
    have hIy (a : I) (y) : B₁.1 a.1 y = B₂.1 a.1 y := if hy : y ∈ I then hII a ⟨y, hy⟩ else by
      rw [hs B₁, hs B₂, hsp B₁ ⟨y, hy⟩, hsp B₂ ⟨y, hy⟩, (Prod.mk.inj heq).2]; simp_rw [hII]
    ext x y; exact if hx : x ∈ I then hIy ⟨x, hx⟩ y else by
      rw [hsp B₁ ⟨x, hx⟩, hsp B₂ ⟨x, hx⟩, (Prod.mk.inj heq).2]; simp_rw [hIy]
  have hUT : Fintype.card UT = r + r.choose 2 := by
    rw [show r + r.choose 2 = (r + 1).choose 2 by simp [Nat.choose_succ_succ], ← card_edgeSlot _]
    exact Fintype.card_congr ⟨fun q => ⟨(q.1.1.castSucc, q.1.2.succ), Nat.lt_succ_of_le q.2⟩,
      fun p => ⟨(⟨p.1.1.1, by omega⟩, ⟨p.1.2.1 - 1, by omega⟩),
        show p.1.1.1 ≤ p.1.2.1 - 1 by have : p.1.1.1 < p.1.2.1 := p.2; omega⟩,
      fun _ => rfl, fun p => Subtype.ext <| Prod.ext rfl <| Fin.ext
        (show p.1.2.1 - 1 + 1 = p.1.2.1 by have : p.1.1.1 < p.1.2.1 := p.2; omega)⟩
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, ZMod.card, hUT,
    Fintype.card_subtype_compl, Fintype.card_fin, ← pow_mul, ← pow_add] at hcard
  refine hcard.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have : 8 * (r.choose 2 + r * (n - r)) ≤ 3 * n ^ 2 := by
    have := (s2_two_mul_choose_two r).trans_le (Nat.mul_le_mul_left r (r.sub_le 1))
    zify [show r ≤ n by omega] at this ⊢; nlinarith
  change r + r.choose 2 + r * (n - r) ≤ _; omega

open Finset Real in
private lemma coEulerian_qlc_class_sum_le (n : ℕ) :
    (∑ᶠ C : Quotient (graphIsoSetoid n),
      Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected ∧ IsCoEulerian D.out}
        (fun D => (2 : ℝ) ^ dTot D.out) C) ≤
      2 * (2 : ℝ) ^ ((492 : ℝ) / 1000 * (n : ℝ) ^ 2 + 27 * (n : ℝ)) := by
  let _ : Fintype (Quotient (graphIsoSetoid n)) := Fintype.ofFinite _
  let _ : DecidablePred fun D : Quotient (graphIsoSetoid n) =>
    D.out.Connected ∧ IsCoEulerian D.out := Classical.decPred _
  let S : Finset (Quotient (graphIsoSetoid n)) := {D | D.out.Connected ∧ IsCoEulerian D.out}
  have hSc : S.card ≤ 2 * 2 ^ (3 * n ^ 2 / 8 + 2 * n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show S = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h =>
        Fin.elim0 (mem_filter.mp h).2.1.nonempty.some]; simp
    let _ (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel G.Adj
    let adjM (G : SimpleGraph (Fin n)) (i j) : ZMod 2 := if G.Adj i j then 1 else 0
    have hsqA {G : SimpleGraph (Fin n)} (hco : IsCoEulerian G) (i j) :
        ∑ k, adjM G i k * adjM G k j = if i = j then (G.degree i : ZMod 2) else 0 := by
      rw [show ∑ k, adjM G i k * adjM G k j = ({k | G.Adj i k ∧ G.Adj j k} : Finset _).card by
        rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun k _ => by
          simp only [adjM, G.adj_comm k j]; split_ifs <;> simp_all]
      split_ifs with h
      · subst h; rw [← G.card_neighborFinset_eq_degree]; congr 2; ext; simp
      · rw [zmod2_natCast_eq_zero_iff, ← Set.ncard_coe_finset]; convert hco i j h using 2; ext; simp
    have hdeg {G : SimpleGraph (Fin n)} (hc : G.Connected) (hco : IsCoEulerian G) (i j) :
        (G.degree i : ZMod 2) = G.degree j := by
      obtain ⟨wk⟩ := hc i j; induction wk with
      | nil => rfl
      | @cons u v _ ha _ ih =>
        have h1 : ∑ a, (∑ k, adjM G u k * adjM G k a) * adjM G a v = G.degree u := by
          simp_rw [hsqA hco u, ite_mul, zero_mul]; simp [adjM, ha]
        have h2 : ∑ k, adjM G u k * ∑ a, adjM G k a * adjM G a v = G.degree v := by
          simp_rw [hsqA hco _ v]; simp [adjM, ha]
        refine Eq.trans ?_ ih
        rw [← h1, ← h2]; simp_rw [sum_mul, mul_sum, mul_assoc]; exact sum_comm
    refine (card_le_card_of_injOn (t := (univ : Finset (ZMod 2)) ×ˢ univ.filter (IsSymmSqZero n))
      (fun C => let δ : ZMod 2 := (C.out.degree ⟨0, hn⟩ : ZMod 2)
        (δ, fun i j => adjM C.out i j + if i = j then δ else 0))
      (fun C hC => by
        obtain ⟨hc, hco⟩ := (mem_filter.mp hC).2
        let δ : ZMod 2 := C.out.degree ⟨0, hn⟩
        have hδ : δ * δ = δ := by rcases zmod2_eq_zero_or_one δ with h | h <;> simp [h]
        refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
          fun i j => by simp [adjM, C.out.adj_comm, eq_comm], ?_⟩⟩
        change ∀ i j, ∑ k, (adjM C.out i k + if i = k then δ else 0) *
          (adjM C.out k j + if k = j then δ else 0) = 0; intro i j
        simp_rw [add_mul, mul_add, sum_add_distrib]
        simp only [mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ,
          ↓reduceIte, hsqA hco i j, hδ, mul_comm δ]
        rw [add_assoc, ← add_assoc (adjM C.out i j * δ), zmod2_add_self, zero_add]
        split_ifs <;> simp [δ, hdeg hc hco _ ⟨0, hn⟩, zmod2_add_self])
      fun C₁ _ C₂ _ h => Quotient.out_inj.mp <| SimpleGraph.ext <| funext fun i =>
        funext fun j => propext <| by
          have h2 := congrFun (congrFun (Prod.mk.inj h).2 i) j
          rw [(Prod.mk.inj h).1] at h2; have := add_right_cancel h2
          by_cases a : C₁.out.Adj i j <;> by_cases b : C₂.out.Adj i j <;> simp_all [adjM]).trans ?_
    rw [card_product, card_univ, ZMod.card]; exact Nat.mul_le_mul_left 2 (card_symmSqZero_le n)
  have hSr : (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ (3 * (n : ℝ) ^ 2 / 8 + 2 * (n : ℝ)) :=
    (show (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ (3 * n ^ 2 / 8 + 2 * n) by exact_mod_cast hSc).trans <|
      mul_le_mul_of_nonneg_left (by
        rw [← rpow_natCast]; refine s2_rpow2_le ?_
        have : (8 : ℝ) * ((3 * n ^ 2 / 8 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
          exact_mod_cast Nat.mul_div_le (3 * n ^ 2) 8
        push_cast; linarith) (by norm_num)
  rw [finsum_eq_sum_of_fintype, show (∑ C : Quotient (graphIsoSetoid n),
      Set.indicator {D | D.out.Connected ∧ IsCoEulerian D.out} (fun D => (2 : ℝ) ^ dTot D.out) C) =
      ∑ C ∈ S, (2 : ℝ) ^ dTot C.out by
    rw [sum_filter]; exact sum_congr rfl fun C _ => by
      by_cases h : C.out.Connected ∧ IsCoEulerian C.out <;> simp [h]]
  refine ((sum_le_sum (g := fun _ => (2 : ℝ) ^ ((117 : ℝ) / 1000 * (n : ℝ) ^ 2 + 25 * n))
    fun C _ => ?_).trans <| by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hSr (by positivity)).trans_eq
        (by rw [mul_assoc, ← rpow_add (by norm_num)]; congr 2; ring))
  have h2 : (dTot C.out : ℝ) ≤ 2 * dStar C.out := by
    have := dTot_eq_dStar_add_splitCount C.out; exact_mod_cast (by omega : dTot C.out ≤ _)
  have hq := dStar_quadratic_le C.out 200; rw [Fintype.card_fin] at hq
  rw [← rpow_natCast]
  exact s2_rpow2_le (by nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n])

/-! ## Section 3. Elementary Quadratic Large Deviations in `G(m, 1 / 2)` -/

/-! ### Finite bipartite pattern counts and independent edge-slot product bound -/

private def s2_rowEquiv (b : ℕ) :
    Option (Fin b) ≃ {r : Fin b → Bool // ({j | r j = true} : Finset _).card ≤ 1} where
  toFun o := ⟨fun j => if o = some j then true else false, by
    cases o with | none => simp | some k => simp [eq_comm (a := k), Finset.filter_eq']⟩
  invFun r := if h : ({j | r.1 j = true} : Finset _).Nonempty then some (Finset.min' _ h) else none
  left_inv o := by
    cases o with
    | none => simp
    | some k =>
      have hk : ({j | (if some k = some j then true else false) = true} : Finset _) = {k} := by
        ext; simp [eq_comm]
      dsimp only; simp_rw [hk]; rw [dif_pos (Finset.singleton_nonempty k), Finset.min'_singleton]
  right_inv r := Subtype.ext <| funext fun j => by
    dsimp only; by_cases h : ({i | r.1 i = true} : Finset _).Nonempty
    · rw [dif_pos h]; split_ifs with h1
      · exact (Finset.mem_filter.mp (Option.some.inj h1 ▸ Finset.min'_mem _ h)).2.symm
      · exact (Bool.eq_false_iff.mpr fun hj => h1 <| congrArg some <| Finset.card_le_one.mp r.2 _
          (Finset.min'_mem _ h) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)).symm
    · rw [dif_neg h]; simpa using (Bool.eq_false_iff.mpr fun hj =>
        h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).symm

open Finset in
private lemma s2_card_pm_eq (a b : ℕ) :
    (Finset.univ.filter (IsPartialMatching a b)).card =
      ({g : Fin a → Option (Fin b) | ∀ i₁ i₂, i₁ < i₂ → g i₁ = none ∨ g i₁ ≠ g i₂} :
        Finset _).card := by
  symm; refine card_bij (fun g _ p => (s2_rowEquiv b (g p.1)).1 p.2)
    (fun g hg => mem_filter.mpr ⟨mem_univ _, fun i => (s2_rowEquiv b (g i)).2,
      fun j => card_le_one.mpr fun i₁ h₁ i₂ h₂ => by
        simp only [s2_rowEquiv, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and, ite_eq_left_iff,
          Bool.false_eq_true, imp_false, Classical.not_not] at h₁ h₂
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · rcases (mem_filter.mp hg).2 i₁ i₂ h with _ | _ <;> simp_all
        · rcases (mem_filter.mp hg).2 i₂ i₁ h with _ | _ <;> simp_all⟩)
    (fun _ _ _ _ h => funext fun i => (s2_rowEquiv b).injective <| Subtype.ext <|
      funext fun j => congrFun h (i, j))
    fun f hf => by
      obtain ⟨_, hr, hc⟩ := mem_filter.mp hf
      let g (i) := (s2_rowEquiv b).symm ⟨fun j => f (i, j), hr i⟩
      have hmv {i k} (hk : g i = some k) : i ∈ ({i | f (i, k) = true} : Finset _) := mem_filter.mpr
        ⟨mem_univ _, by
          have := congrFun (congrArg Subtype.val ((s2_rowEquiv b).symm_apply_eq.mp hk)) k
          simpa [s2_rowEquiv] using this⟩
      refine ⟨g, mem_filter.mpr ⟨mem_univ _, fun i₁ i₂ h => ?_⟩, funext fun ⟨i, j⟩ =>
        congrFun (congrArg Subtype.val ((s2_rowEquiv b).apply_symm_apply _)) j⟩
      rcases h1 : g i₁ with _ | k
      · exact .inl rfl
      · exact .inr fun h2 => h.ne <| card_le_one.mp (hc k) i₁ (hmv h1) i₂ (hmv h2.symm)

private lemma card_k22_partial_matching :
    (Finset.univ.filter (IsPartialMatching 2 2)).card = 7 := by
  let e : (Fin 2 → Option (Fin 2)) ≃ Option (Fin 2) × Option (Fin 2) :=
    ⟨fun g => (g 0, g 1), fun t => ![t.1, t.2], fun g => funext fun i => by fin_cases i <;> rfl,
      fun _ => rfl⟩
  rw [s2_card_pm_eq, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquiv e
      (q := fun t => t.1 = none ∨ t.1 ≠ t.2) fun g =>
      ⟨fun h => h 0 1 (by simp), fun h i j hij => by
        fin_cases i <;> fin_cases j <;> first | exact h | simp at hij⟩),
    Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_option, Fin.sum_univ_two, ne_eq, reduceCtorEq,
    Fin.isValue]; norm_num

private noncomputable def simpleGraphSlotEquiv {W : Type*} [LinearOrder W] :
    SimpleGraph W ≃ ({p : W × W // p.1 < p.2} → Bool) where
  toFun G := by
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    exact fun e => if G.Adj e.1.1 e.1.2 then true else false
  invFun f :=
    { Adj := fun u v => if h : u < v then f ⟨(u, v), h⟩ = true
        else if h' : v < u then f ⟨(v, u), h'⟩ = true
        else False
      symm := ⟨fun u v huv => by
        by_cases h1 : u < v
        · rw [dif_pos h1] at huv; rw [dif_neg (lt_asymm h1), dif_pos h1]; exact huv
        · by_cases h2 : v < u
          · rw [dif_neg h1, dif_pos h2] at huv; rw [dif_pos h2]; exact huv
          · rw [dif_neg h1, dif_neg h2] at huv; exact False.elim huv⟩
      loopless := ⟨fun u h => by simp at h⟩ }
  left_inv G := by
    ext u v; dsimp only
    rcases lt_trichotomy u v with h1 | rfl | h2
    · simp [h1]
    · simp
    · by_cases h : G.Adj u v
      · simp [h2, lt_asymm h2, h, G.adj_symm h]
      · have h' : ¬G.Adj v u := fun hvu => h (G.adj_symm hvu)
        simp [h2, lt_asymm h2, h, h']
  right_inv f := by
    funext ⟨⟨u, v⟩, h⟩; dsimp only; simp [h]

private lemma simpleGraphSlotEquiv_mkSlot {m : ℕ} (G : SimpleGraph (Fin m))
    {u v : Fin m} (h : u ≠ v) :
    simpleGraphSlotEquiv G (mkSlot u v h) = true ↔ G.Adj u v := by
  dsimp only [simpleGraphSlotEquiv, Equiv.coe_fn_mk, mkSlot]
  split_ifs with hlt <;> simp [hlt, G.adj_comm]

private lemma card_simpleGraph_fin (m : ℕ) :
    Fintype.card (SimpleGraph (Fin m)) = 2 ^ m.choose 2 := by
  rw [Fintype.card_congr simpleGraphSlotEquiv, Fintype.card_fun, Fintype.card_bool, card_edgeSlot]

open Finset in
private lemma s2_card_graph_blocks {m : ℕ} {ι : Type*} (I : Finset ι)
    (B : ι → Finset (EdgeSlot m)) (hd : (I : Set ι).PairwiseDisjoint B)
    (g : (i : ι) → (B i → Bool) → Prop) [∀ i, DecidablePred (g i)] (c : ι → ℝ)
    (hc : ∀ i ∈ I, ((Finset.univ.filter (g i)).card : ℝ) ≤ c i * (2 : ℝ) ^ (B i).card)
    (S : Finset (SimpleGraph (Fin m)))
    (hS : ∀ G ∈ S, ∀ i ∈ I, g i fun e => simpleGraphSlotEquiv G e.1) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ m.choose 2 * ∏ i ∈ I, c i := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hblk : ∀ J ⊆ I, ({f : EdgeSlot m → Bool | ∀ i ∈ J, g i fun e => f e.1} : Finset _).card *
      ∏ i ∈ J, 2 ^ (B i).card = 2 ^ m.choose 2 * ∏ i ∈ J, (univ.filter (g i)).card := by
    intro J; induction J using Finset.induction_on with
    | empty => simp [card_edgeSlot]
    | @insert a J ha ih =>
      intro hJI
      have hne {i} (hi : i ∈ J) (e : B i) : e.1 ∉ B a := disjoint_left.mp
        (hd (hJI (mem_insert_of_mem hi)) (hJI (mem_insert_self a J))
          (ne_of_mem_of_not_mem hi ha)) e.2
      let P (r : {x // x ∉ B a} → Bool) := ∀ i (hi : i ∈ J), g i fun e => r ⟨e.1, hne hi e⟩
      let _ : DecidablePred P := Classical.decPred P
      have hsp (h : (B a → Bool) → Prop) [DecidablePred h] :
          ({f : EdgeSlot m → Bool | h (fun e => f e.1) ∧ ∀ i ∈ J, g i fun e => f e.1} :
            Finset _).card = (univ.filter h).card * (univ.filter P).card := by
        rw [← card_product]; refine card_bij (fun f _ => (fun e => f e.1, fun e => f e.1))
          (fun f hf => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.2⟩⟩)
          (fun _ _ _ _ hq => funext fun x => if hx : x ∈ B a then
            congrFun (Prod.mk.inj hq).1 ⟨x, hx⟩ else congrFun (Prod.mk.inj hq).2 ⟨x, hx⟩)
          fun ⟨p, r⟩ hpr => ⟨fun x => if hx : x ∈ B a then p ⟨x, hx⟩ else r ⟨x, hx⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp (mem_product.mp hpr).1).2,
              fun i hi => by
                convert (mem_filter.mp (mem_product.mp hpr).2).2 i hi using 1
                ext e; exact dif_neg (hne hi e)⟩,
            Prod.ext (funext fun e => dif_pos e.2) (funext fun e => dif_neg e.2)⟩
      have h1 : ({f : EdgeSlot m → Bool | ∀ i ∈ insert a J, g i fun e => f e.1} : Finset _).card =
          (univ.filter (g a)).card * (univ.filter P).card := by
        rw [filter_congr fun _ _ => forall_mem_insert _ _ _]; exact hsp (g a)
      have h2 : ({f : EdgeSlot m → Bool | ∀ i ∈ J, g i fun e => f e.1} : Finset _).card =
          2 ^ (B a).card * (univ.filter P).card := by
        rw [show ({f : EdgeSlot m → Bool | ∀ i ∈ J, g i fun e => f e.1} : Finset _) =
          ({f : EdgeSlot m → Bool | True ∧ ∀ i ∈ J, g i fun e => f e.1} : Finset _) from
          filter_congr fun _ _ => (true_and _).symm.to_iff, hsp fun _ => True]; simp
      rw [prod_insert ha, prod_insert ha, h1]
      calc _ = (univ.filter (g a)).card * (2 ^ (B a).card * (univ.filter P).card *
              ∏ i ∈ J, 2 ^ (B i).card) := by ring
        _ = _ := by rw [← h2, ih ((subset_insert a J).trans hJI)]; ring
  have hsub : S.card ≤ ({f : EdgeSlot m → Bool | ∀ i ∈ I, g i fun e => f e.1} : Finset _).card :=
    card_le_card_of_injOn (simpleGraphSlotEquiv ·) (fun G hG => mem_filter.mpr ⟨mem_univ _,
      hS G hG⟩) simpleGraphSlotEquiv.injective.injOn
  refine le_of_mul_le_mul_right ?_ (prod_pos fun i _ => by positivity :
    (0 : ℝ) < ∏ i ∈ I, (2 : ℝ) ^ (B i).card)
  calc (S.card : ℝ) * ∏ i ∈ I, (2 : ℝ) ^ (B i).card
      ≤ (2 : ℝ) ^ m.choose 2 * ∏ i ∈ I, ((univ.filter (g i)).card : ℝ) :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (by positivity)).trans_eq
          (by exact_mod_cast hblk I Subset.rfl)
    _ ≤ (2 : ℝ) ^ m.choose 2 * ∏ i ∈ I, (c i * (2 : ℝ) ^ (B i).card) := by gcongr; exact hc _ ‹_›
    _ = _ := by rw [prod_mul_distrib, mul_assoc]

open Finset in
private lemma card_edgeSlot_three_families {m : ℕ} {ι₁ ι₂ : Type*}
    (I₁ : Finset ι₁) (B₁ : ι₁ → Finset (EdgeSlot m))
    (I₂ : Finset ι₂) (B₂ : ι₂ → Finset (EdgeSlot m))
    (B₃ : Finset (EdgeSlot m))
    (hd1 : (I₁ : Set ι₁).PairwiseDisjoint B₁)
    (hd2 : (I₂ : Set ι₂).PairwiseDisjoint B₂)
    (hd12 : ∀ i ∈ I₁, ∀ j ∈ I₂, Disjoint (B₁ i) (B₂ j))
    (hd13 : ∀ i ∈ I₁, Disjoint (B₁ i) B₃)
    (hd23 : ∀ j ∈ I₂, Disjoint (B₂ j) B₃)
    (g₁ : (i : ι₁) → (B₁ i → Bool) → Prop) [∀ i, DecidablePred (g₁ i)]
    (g₂ : (j : ι₂) → (B₂ j → Bool) → Prop) [∀ j, DecidablePred (g₂ j)]
    (pat₃ : B₃ → Bool)
    {c₁ c₂ : ℝ}
    (hc1 : ∀ i ∈ I₁, ((Finset.univ.filter (g₁ i)).card : ℝ) ≤
      c₁ * (2 : ℝ) ^ (B₁ i).card)
    (hc2 : ∀ j ∈ I₂, ((Finset.univ.filter (g₂ j)).card : ℝ) ≤
      c₂ * (2 : ℝ) ^ (B₂ j).card)
    (hc1_nn : 0 ≤ c₁) (_hc2_nn : 0 ≤ c₂)
    (S : Finset (SimpleGraph (Fin m)))
    (hS : ∀ G ∈ S, (∀ i ∈ I₁, g₁ i (fun e => simpleGraphSlotEquiv G e.1)) ∧
      (∀ j ∈ I₂, g₂ j (fun e => simpleGraphSlotEquiv G e.1)) ∧
      (∀ e : B₃, simpleGraphSlotEquiv G e.1 = pat₃ e)) :
    (S.card : ℝ) ≤
      (2 : ℝ) ^ m.choose 2 * c₁ ^ I₁.card * c₂ ^ I₂.card * ((1 : ℝ) / 2) ^ B₃.card := by
  let _ := hc1_nn
  let blk : I₁ ⊕ I₂ ⊕ Unit → Finset (EdgeSlot m)
    | .inl i => B₁ i.1 | .inr (.inl j) => B₂ j.1 | .inr (.inr _) => B₃
  let gd : (x : I₁ ⊕ I₂ ⊕ Unit) → (blk x → Bool) → Prop
    | .inl i => g₁ i.1 | .inr (.inl j) => g₂ j.1 | .inr (.inr _) => (· = pat₃)
  let _ : (x : I₁ ⊕ I₂ ⊕ Unit) → DecidablePred (gd x)
    | .inl _ => inferInstance | .inr (.inl _) => inferInstance | .inr (.inr _) => inferInstance
  let cf : I₁ ⊕ I₂ ⊕ Unit → ℝ
    | .inl _ => c₁ | .inr (.inl _) => c₂ | .inr (.inr _) => ((1 : ℝ) / 2) ^ B₃.card
  refine (s2_card_graph_blocks univ blk ?_ gd cf ?_ S fun G hG x _ => ?_).trans_eq ?_
  · rintro (i₁ | j₁ | ⟨⟩) _ (i₂ | j₂ | ⟨⟩) _ hne
    · exact hd1 i₁.2 i₂.2 fun h => hne (by simp [Subtype.ext h])
    · exact hd12 i₁.1 i₁.2 j₂.1 j₂.2
    · exact hd13 i₁.1 i₁.2
    · exact (hd12 i₂.1 i₂.2 j₁.1 j₁.2).symm
    · exact hd2 j₁.2 j₂.2 fun h => hne (by simp [Subtype.ext h])
    · exact hd23 j₁.1 j₁.2
    · exact (hd13 i₂.1 i₂.2).symm
    · exact (hd23 j₂.1 j₂.2).symm
    · exact (hne rfl).elim
  · rintro (i | j | ⟨⟩) _
    · exact hc1 i.1 i.2
    · exact hc2 j.1 j.2
    · simp only [gd, blk, cf, filter_eq', mem_univ, ↓reduceIte, card_singleton, Nat.cast_one,
        ← mul_pow]; norm_num
  · rcases x with i | j | ⟨⟩
    · exact (hS G hG).1 i.1 i.2
    · exact (hS G hG).2.1 j.1 j.2
    · exact funext (hS G hG).2.2
  · simp only [cf, Fintype.prod_sum_type, prod_const, card_univ, Fintype.card_coe,
      Fintype.card_unit, pow_one]; ring

private def s2_bipBlock {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (u : α → Fin m) (v : β → Fin m) (hne : ∀ a b, u a ≠ v b) : Finset (EdgeSlot m) :=
  Finset.univ.image fun q : α × β => mkSlot (u q.1) (v q.2) (hne q.1 q.2)

private noncomputable def s2_bipEquiv {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    {u : α → Fin m} {v : β → Fin m} (hu : Function.Injective u) (hv : Function.Injective v)
    (hne : ∀ a b, u a ≠ v b) : α × β ≃ s2_bipBlock u v hne :=
  Equiv.ofBijective (fun q => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩)
    ⟨fun p q h => by
      rcases (mkSlot_mem_iff (hne p.1 p.2) (hne q.1 q.2)).mp (Subtype.ext_iff.mp h) with
        ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (hu h1) (hv h2)
      · exact (hne p.1 q.2 h1).elim,
     fun e => let ⟨q, _, hq⟩ := Finset.mem_image.mp e.2; ⟨q, Subtype.ext hq⟩⟩

private lemma s2_card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (P : (α → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun g : β → Bool => P (g ∘ e)).card = (Finset.univ.filter P).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    ⟨fun g => ⟨g.1 ∘ e, g.2⟩, fun f => ⟨f.1 ∘ e.symm, by convert f.2; ext; simp⟩,
      fun _ => Subtype.ext <| funext fun _ => by simp,
      fun _ => Subtype.ext <| funext fun _ => by simp⟩

/-! ### Theorem 3: Quadratic large deviations for small `D_*(G)` components in `G(m, 1 / 2)` -/

open Real in
private lemma rpow_le_of_pow_le {x e : ℝ} {k : ℕ} (hk : k ≠ 0)
    (h : x ^ k ≤ (2 : ℝ) ^ (e * (k : ℝ))) : x ≤ (2 : ℝ) ^ e := by
  rw [rpow_mul (by norm_num), rpow_natCast] at h
  by_contra hgt; linarith [pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity) hk]

private structure SmallCompWitness (m M t k : ℕ) where
  tri : Fin t → Fin 3 → Fin m
  bad : Fin t → Fin M → Option (Fin m)
  pair : Fin k → Fin 2 → Fin m
  tri_inj : Function.Injective fun p : Fin t × Fin 3 => tri p.1 p.2
  pair_inj : Function.Injective fun p : Fin k × Fin 2 => pair p.1 p.2
  disj_tp : ∀ i a j b, tri i a ≠ pair j b

private def s2_wbad {m M t k : ℕ} (w : SmallCompWitness m M t k) (i : Fin t) : Finset (Fin m) :=
  Finset.univ.biUnion fun s => (w.bad i s).toFinset

private def witnessHolds {m M t k : ℕ} (w : SmallCompWitness m M t k)
    (G : SimpleGraph (Fin m)) : Prop :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let U : Finset (Fin m) := Finset.univ.image fun p : Fin t × Fin 3 => w.tri p.1 p.2
  (∀ i v, v ∉ U → v ∉ s2_wbad w i → ({a | G.Adj v (w.tri i a)} : Finset _).card ≤ 1) ∧
  (∀ i j, i < j → (∀ a, w.tri i a ∉ s2_wbad w j) → (∀ b, w.tri j b ∉ s2_wbad w i) →
    IsPartialMatching 3 3 fun q => if G.Adj (w.tri i q.1) (w.tri j q.2) then true else false) ∧
  (∀ j, G.Adj (w.pair j 0) (w.pair j 1)) ∧
  ∀ j₁ j₂, j₁ < j₂ → ∀ b₁ b₂, ¬G.Adj (w.pair j₁ b₁) (w.pair j₂ b₂)

open Finset in
private lemma s2_card_dirty_pairs {m M t : ℕ} (tri : Fin t → Fin 3 → Fin m)
    (htri : Function.Injective fun p : Fin t × Fin 3 => tri p.1 p.2)
    (bad : Fin t → Finset (Fin m)) (hbad : ∀ i, (bad i).card ≤ M) :
    ({p : EdgeSlot t | ¬((∀ a, tri p.1.1 a ∉ bad p.1.2) ∧ ∀ b, tri p.1.2 b ∉ bad p.1.1)} :
      Finset _).card ≤ M * t := by
  let _ (p : EdgeSlot t) : Decidable (∃ a, tri p.1.1 a ∈ bad p.1.2) := Classical.dec _
  calc _ ≤ (univ.biUnion fun i : Fin t =>
          ({q : Fin t × Fin 3 | tri q.1 q.2 ∈ bad i} : Finset _).image fun q => (i, q.1)).card :=
        card_le_card_of_injOn
          (fun p => if ∃ a, tri p.1.1 a ∈ bad p.1.2 then (p.1.2, p.1.1) else (p.1.1, p.1.2))
          (fun p hp => by
            have h := (mem_filter.mp hp).2; dsimp only; split_ifs with h1
            · obtain ⟨a, ha⟩ := h1; exact mem_biUnion.mpr ⟨_, mem_univ _, mem_image.mpr
                  ⟨(p.1.1, a), mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩⟩
            · have ⟨b, hb⟩ : ∃ b, tri p.1.2 b ∈ bad p.1.1 := by
                by_contra h2; exact h ⟨fun a ha => h1 ⟨a, ha⟩, fun b hb => h2 ⟨b, hb⟩⟩
              exact mem_biUnion.mpr ⟨_, mem_univ _, mem_image.mpr
                  ⟨(p.1.2, b), mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩⟩)
          fun p₁ _ p₂ _ h => Subtype.ext <| by
            have l1 := p₁.2; have l2 := p₂.2; dsimp only at h
            split_ifs at h <;> obtain ⟨e1, e2⟩ := Prod.mk.inj h
            · exact Prod.ext e2 e1
            · exact (lt_asymm l1 (e2 ▸ e1 ▸ l2)).elim
            · exact (lt_asymm l1 (e1 ▸ e2 ▸ l2)).elim
            · exact Prod.ext e1 e2
    _ ≤ M * t := card_biUnion_le.trans <| (sum_le_sum fun i _ =>
        card_image_le.trans <| (card_le_card_of_injOn (fun q : _ × _ => tri q.1 q.2)
          (fun _ h => (mem_filter.mp h).2) htri.injOn).trans (hbad i)).trans
        (by simp [mul_comm])

open Finset Real in
private lemma card_witnessHolds_le {m M t k : ℕ} (w : SmallCompWitness m M t k) :
    let _ : DecidablePred (witnessHolds w) := Classical.decPred _
    ((Finset.univ.filter (witnessHolds w)).card : ℝ) ≤
      (2 : ℝ) ^ ((m.choose 2 : ℝ) - (t : ℝ) * ((m : ℝ) - 3 * (t : ℝ)) -
        (31 : ℝ) / 8 * (t.choose 2 : ℝ) - 2 * (k : ℝ) ^ 2 + (k : ℝ) + 5 * (M : ℝ) * (t : ℝ)) := by
  intro _
  let _ (G : SimpleGraph (Fin m)) : DecidableRel G.Adj := Classical.decRel G.Adj
  have tinj {i₁ i₂ a₁ a₂} (h : w.tri i₁ a₁ = w.tri i₂ a₂) : i₁ = i₂ ∧ a₁ = a₂ :=
    Prod.mk.inj (@w.tri_inj (i₁, a₁) (i₂, a₂) h)
  have pinj {j₁ j₂ b₁ b₂} (h : w.pair j₁ b₁ = w.pair j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ :=
    Prod.mk.inj (@w.pair_inj (j₁, b₁) (j₂, b₂) h)
  let U : Finset (Fin m) := univ.image fun p : Fin t × Fin 3 => w.tri p.1 p.2
  have hmU (i a) : w.tri i a ∈ U := mem_image_of_mem _ (mem_univ (i, a))
  have hUc : U.card = 3 * t := by
    rw [card_image_of_injective _ w.tri_inj]; simp [mul_comm]
  have h3t : 3 * t ≤ m := hUc ▸ (card_le_univ U).trans (by simp)
  have hbad (i) : (s2_wbad w i).card ≤ M := card_biUnion_le.trans <|
    (sum_le_sum (g := fun _ => 1) fun s _ => by cases w.bad i s <;> simp).trans (by simp)
  let Wset : Finset (Fin m) := univ \ U
  let I₁ : Finset (Fin t × Wset) := {p | p.2.1 ∉ s2_wbad w p.1}
  have hI1 : t * (m - 3 * t) ≤ I₁.card + M * t := by
    have ht := card_filter_add_card_filter_not (s := (univ : Finset (Fin t × Wset)))
      fun p => p.2.1 ∈ s2_wbad w p.1
    have hc : ({p : Fin t × Wset | p.2.1 ∈ s2_wbad w p.1} : Finset _).card ≤ M * t := by
      simp_rw [card_filter, Fintype.sum_prod_type, ← card_filter]
      exact (sum_le_sum fun i _ => (card_le_card_of_injOn Subtype.val
        (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn).trans
        (hbad i)).trans (by simp [mul_comm])
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      card_sdiff_of_subset (subset_univ U), card_fin, hUc] at ht
    change _ + I₁.card = _ at ht; omega
  let I₂ : Finset (EdgeSlot t) :=
    {p | (∀ a, w.tri p.1.1 a ∉ s2_wbad w p.1.2) ∧ ∀ b, w.tri p.1.2 b ∉ s2_wbad w p.1.1}
  have hI2 : t.choose 2 ≤ I₂.card + M * t := by
    have ht := card_filter_add_card_filter_not (s := (univ : Finset (EdgeSlot t)))
      fun p => (∀ a, w.tri p.1.1 a ∉ s2_wbad w p.1.2) ∧ ∀ b, w.tri p.1.2 b ∉ s2_wbad w p.1.1
    rw [card_univ, card_edgeSlot] at ht
    linarith [s2_card_dirty_pairs w.tri w.tri_inj (s2_wbad w) hbad]
  have h1ne (p : Fin t × Wset) (_ : Unit) (a : Fin 3) : p.2.1 ≠ w.tri p.1 a := fun h =>
    (mem_sdiff.mp p.2.2).2 (h.symm ▸ hmU p.1 a)
  let B₁ (p : Fin t × Wset) := s2_bipBlock (fun _ : Unit => p.2.1) (w.tri p.1) (h1ne p)
  let e₁ (p : Fin t × Wset) : Fin 3 ≃ B₁ p := (Equiv.punitProd (Fin 3)).symm.trans <|
    s2_bipEquiv (fun _ _ _ => rfl) (fun _ _ h => (tinj h).2) (h1ne p)
  have h2ne (p : EdgeSlot t) (a b : Fin 3) : w.tri p.1.1 a ≠ w.tri p.1.2 b := fun h =>
    p.2.ne (tinj h).1
  let B₂ (p : EdgeSlot t) := s2_bipBlock (w.tri p.1.1) (w.tri p.1.2) (h2ne p)
  let e₂ (p : EdgeSlot t) : Fin 3 × Fin 3 ≃ B₂ p :=
    s2_bipEquiv (fun _ _ h => (tinj h).2) (fun _ _ h => (tinj h).2) (h2ne p)
  let P : Finset (Fin m) := univ.image fun q : Fin k × Fin 2 => w.pair q.1 q.2
  have hPc : P.card = 2 * k := by rw [card_image_of_injective _ w.pair_inj]; simp [mul_comm]
  let B₃ : Finset (EdgeSlot m) := {e | e.1.1 ∈ P ∧ e.1.2 ∈ P}
  have hB3c : B₃.card = (2 * k).choose 2 := by
    let oP := (P.orderIsoOfFin hPc).symm
    rw [← card_edgeSlot (2 * k), ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun e => ⟨(oP ⟨_, (mem_filter.mp e.2).2.1⟩,
        oP ⟨_, (mem_filter.mp e.2).2.2⟩), oP.lt_iff_lt.mpr e.1.2⟩,
      fun p => ⟨⟨((oP.symm p.1.1).1, (oP.symm p.1.2).1), oP.symm.lt_iff_lt.mpr p.2⟩,
        mem_filter.mpr ⟨mem_univ _, (oP.symm p.1.1).2, (oP.symm p.1.2).2⟩⟩,
      fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩
  let B₃in : Finset (EdgeSlot m) := univ.image fun j : Fin k =>
    mkSlot (w.pair j 0) (w.pair j 1) fun h => by simpa using (pinj h).2
  have hB3U {u v} (h : u ≠ v) (hu : u ∈ U) : mkSlot u v h ∉ B₃ := fun hm => by
    have ⟨h1, h2⟩ := (mem_filter.mp hm).2
    have hp : u ∈ P := by dsimp only [mkSlot] at h1 h2; split_ifs at h1 h2 <;> assumption
    obtain ⟨q, _, hq⟩ := mem_image.mp hp; obtain ⟨p, _, hp'⟩ := mem_image.mp hu
    exact w.disj_tp p.1 p.2 q.1 q.2 (hp'.trans hq.symm)
  let g₁ (p) (f : B₁ p → Bool) := ({a | (f ∘ e₁ p) a = true} : Finset _).card ≤ 1
  let g₂ (p) (f : B₂ p → Bool) := IsPartialMatching 3 3 (f ∘ e₂ p)
  let _ (p) : DecidablePred (g₁ p) := Classical.decPred _
  let _ (p) : DecidablePred (g₂ p) := Classical.decPred _
  have hk33 : (univ.filter (IsPartialMatching 3 3)).card = 34 := by
    let e : (Fin 3 → Option (Fin 3)) ≃ Option (Fin 3) × Option (Fin 3) × Option (Fin 3) :=
      ⟨fun g => (g 0, g 1, g 2), fun t => ![t.1, t.2.1, t.2.2],
        fun g => funext fun i => by fin_cases i <;> rfl, fun _ => rfl⟩
    rw [s2_card_pm_eq, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquiv e
        (q := fun t => (t.1 = none ∨ t.1 ≠ t.2.1) ∧ (t.1 = none ∨ t.1 ≠ t.2.2) ∧
          (t.2.1 = none ∨ t.2.1 ≠ t.2.2)) fun g =>
        ⟨fun h => ⟨h 0 1 (by simp), h 0 2 (by simp), h 1 2 (by simp)⟩,
          fun ⟨h1, h2, h3⟩ i j hij => by
            fin_cases i <;> fin_cases j <;> first | exact h1 | exact h2 | exact h3 | simp at hij⟩),
      Fintype.card_subtype, card_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fin.sum_univ_three, ne_eq, reduceCtorEq,
      Option.some.injEq, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
  have hmain := card_edgeSlot_three_families I₁ B₁ I₂ B₂ B₃
    (fun p₁ _ p₂ _ hne => disjoint_left.mpr fun _ h1 h2 => hne <| by
      obtain ⟨⟨_, a₁⟩, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, he⟩ := mem_image.mp h2
      exact ((mkSlot_mem_iff _ _).mp he).elim
        (fun ⟨hv, ht⟩ => Prod.ext (tinj ht).1.symm (Subtype.ext hv.symm))
        fun ⟨hv, _⟩ => ((mem_sdiff.mp p₂.2.2).2 (by dsimp only at hv; exact hv ▸ hmU p₁.1 a₁)).elim)
    (fun p₁ _ p₂ _ hne => disjoint_left.mpr fun _ h1 h2 => hne <| Subtype.ext <| by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, he⟩ := mem_image.mp h2
      exact ((mkSlot_mem_iff _ _).mp he).elim
        (fun ⟨ha, hb⟩ => Prod.ext (tinj ha).1.symm (tinj hb).1.symm)
        fun ⟨ha, hb⟩ => (lt_asymm p₁.2 ((tinj ha).1 ▸ (tinj hb).1 ▸ p₂.2)).elim)
    (fun p₁ _ _ _ => disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, he⟩ := mem_image.mp h2
      rcases (mkSlot_mem_iff _ _).mp he with ⟨h, _⟩ | ⟨_, h⟩ <;>
        (dsimp only at h; exact (mem_sdiff.mp p₁.2.2).2 (h.symm ▸ hmU ..)))
    (fun p _ => disjoint_left.mpr fun _ h1 h3 => by
      obtain ⟨q, _, rfl⟩ := mem_image.mp h1
      exact hB3U (h1ne p () q.2).symm (hmU _ _) (((mkSlot_mem_iff _ _).mpr (.inr ⟨rfl, rfl⟩)) ▸ h3))
    (fun _ _ => disjoint_left.mpr fun _ h2 h3 => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h2; exact hB3U _ (hmU _ _) h3)
    g₁ g₂ (fun e => if e.1 ∈ B₃in then true else false) (c₁ := 1 / 2) (c₂ := 17 / 256)
    (fun p _ => by
      have hc : (B₁ p).card = 3 := by simpa using (Fintype.card_congr (e₁ p)).symm
      have hg : (univ.filter (g₁ p)).card = 4 :=
        (congrArg (fun d => (@Finset.filter _ (g₁ p) d univ).card) (Subsingleton.elim _ _)).trans <|
          (s2_card_filter_equiv (e₁ p) fun f : Fin 3 → Bool =>
            ({a | f a = true} : Finset _).card ≤ 1).trans
            (by rw [← Fintype.card_subtype, ← Fintype.card_congr (s2_rowEquiv 3)]; simp)
      rw [hg, hc]; norm_num)
    (fun p _ => by
      have hc : (B₂ p).card = 9 := by simpa using (Fintype.card_congr (e₂ p)).symm
      have hg : (univ.filter (g₂ p)).card = 34 :=
        (congrArg (fun d => (@Finset.filter _ (g₂ p) d univ).card) (Subsingleton.elim _ _)).trans <|
          (s2_card_filter_equiv (e₂ p) (IsPartialMatching 3 3)).trans hk33
      rw [hg, hc]; norm_num)
    (by norm_num) (by norm_num) (univ.filter (witnessHolds w)) fun G hG => by
      obtain ⟨hw1, hw2, hw3, hw4⟩ := (mem_filter.mp hG).2
      refine ⟨fun p hp => by
          have he1 (a) : (e₁ p a).1 = mkSlot p.2.1 (w.tri p.1 a) (h1ne p () a) := rfl
          simp only [g₁, Function.comp_apply, he1, simpleGraphSlotEquiv_mkSlot]
          exact hw1 p.1 p.2.1 (mem_sdiff.mp p.2.2).2 (mem_filter.mp hp).2,
        fun p hp => by
          have he2 (q) : (e₂ p q).1 = mkSlot (w.tri p.1.1 q.1) (w.tri p.1.2 q.2)
            (h2ne p q.1 q.2) := rfl
          have hpm := hw2 p.1.1 p.1.2 p.2 (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
          simp only [g₂, IsPartialMatching, Function.comp_apply, he2,
            simpleGraphSlotEquiv_mkSlot] at hpm ⊢; simpa using hpm,
        fun e => ?_⟩
      split_ifs with hin
      · obtain ⟨j, _, he⟩ := mem_image.mp hin
        exact he ▸ (simpleGraphSlotEquiv_mkSlot G _).mpr (hw3 j)
      · obtain ⟨⟨j₁, b₁⟩, _, e1⟩ := mem_image.mp (mem_filter.mp e.2).2.1
        obtain ⟨⟨j₂, b₂⟩, _, e2⟩ := mem_image.mp (mem_filter.mp e.2).2.2
        have hmk : e.1 = mkSlot e.1.1.1 e.1.1.2 e.1.2.ne := by simp [mkSlot, e.1.2]
        have hj : j₁ ≠ j₂ := fun hj => hin <| by
          subst hj; refine mem_image.mpr ⟨j₁, mem_univ _, ?_⟩
          have : b₁ ≠ b₂ := fun hb => e.1.2.ne (by rw [← e1, ← e2, hb])
          rw [hmk]; simp_rw [← e1, ← e2]
          rw [mkSlot_mem_iff]
          fin_cases b₁ <;> fin_cases b₂ <;> first | exact (this rfl).elim | simp
        refine Bool.eq_false_iff.mpr fun ht => ?_
        have ha := (simpleGraphSlotEquiv_mkSlot G e.1.2.ne).mp (hmk ▸ ht); rw [← e1, ← e2] at ha
        exact (lt_or_gt_of_ne hj).elim (fun h => hw4 _ _ h _ _ ha) fun h => hw4 _ _ h _ _ ha.symm
  have hh (a : ℕ) : ((1 : ℝ) / 2) ^ a = (2 : ℝ) ^ (-(a : ℝ)) := by
    rw [one_div, inv_pow, ← rpow_natCast, rpow_neg (by norm_num)]
  refine (hmain.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s2_pow_rpow2
    (by norm_num) (rpow_le_of_pow_le (e := -(31 : ℝ) / 8) (k := 8) (by norm_num) (by norm_num))
    I₂.card) (by positivity)) (by positivity)).trans ?_
  rw [← rpow_natCast (2 : ℝ), hh, hh]; simp only [← rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine s2_rpow2_le ?_
  have : (t : ℝ) * ((m : ℝ) - 3 * t) ≤ I₁.card + (M : ℝ) * t := by
    simpa [Nat.cast_sub h3t] using Nat.cast_le (α := ℝ).mpr hI1
  have : (B₃.card : ℝ) = 2 * (k : ℝ) ^ 2 - k := by
    have := s2_two_mul_choose_two_real (2 * k); rw [hB3c]; push_cast at this ⊢; linarith
  linarith [show (t.choose 2 : ℝ) ≤ I₂.card + (M : ℝ) * t by exact_mod_cast hI2,
    show (0 : ℝ) ≤ (M : ℝ) * t by positivity]

private lemma s2_tri_comp_step {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) {e : TriEdge G} (he : e.1 = s(x, y)) :
    (antiGallai G).connectedComponentMk (mkTriEdge hzx.symm hyz.symm hxy.symm) =
      (antiGallai G).connectedComponentMk e :=
  (triEdge_same_comp hxy hyz hzx).symm.trans (triEdge_comp_eq_of_val_eq he.symm)

private lemma s2_comp_tri {m : ℕ} {G : SimpleGraph (Fin m)}
    (C : (antiGallai G).ConnectedComponent) :
    ∃ f : Fin 3 → Fin m, Function.Injective f ∧ (∀ a b, a ≠ b → G.Adj (f a) (f b)) ∧
      ∀ a b, a ≠ b → ∀ e : TriEdge G, e.1 = s(f a, f b) →
        (antiGallai G).connectedComponentMk e = C := by
  obtain ⟨e₀, rfl⟩ := C.exists_rep; obtain ⟨x, y, z, he₀, hxy, hyz, hzx⟩ := e₀.2
  let f : Fin 3 → Fin m := ![x, y, z]
  have hadj (a b : Fin 3) (h : a ≠ b) : G.Adj (f a) (f b) := by
    fin_cases a <;> fin_cases b <;>
      first | exact (h rfl).elim | exact hxy | exact hyz | exact hzx |
        exact hxy.symm | exact hyz.symm | exact hzx.symm
  have hlt {a b : Fin 3} (h : a < b) {e : TriEdge G} (he : e.1 = s(f a, f b)) :
      (antiGallai G).connectedComponentMk e = (antiGallai G).connectedComponentMk e₀ := by
    have c01 := triEdge_comp_eq_of_val_eq (e₁ := mkTriEdge hxy hyz hzx) he₀.symm
    have c02 := s2_tri_comp_step hxy hyz hzx he₀
    have c12 := s2_tri_comp_step hxy.symm hzx.symm hyz.symm (he₀.trans Sym2.eq_swap)
    fin_cases a <;> fin_cases b <;>
      first | exact (triEdge_comp_eq_of_val_eq he).trans c01 |
        exact (triEdge_comp_eq_of_val_eq he).trans c02 |
        exact (triEdge_comp_eq_of_val_eq he).trans c12 | simp at h
  exact ⟨f, fun a b h => by by_contra hne; exact (hadj a b hne).ne h, hadj, fun a b h _ he =>
    (lt_or_gt_of_ne h).elim (fun l => hlt l he) fun l => hlt l (he.trans Sym2.eq_swap)⟩

open Finset in
private lemma exists_smallCompWitness {m M r' : ℕ}
    (G : SimpleGraph (Fin m)) (hr' : 1 ≤ r') (hle : r' ≤ smallCompCount G M) :
    ∃ (t k : ℕ) (w : SmallCompWitness m M t k),
      1 ≤ t ∧ 3 * t ≤ m ∧ 2 * k ≤ m ∧
      (r' : ℝ) ≤ 3 / 2 * (t : ℝ) ^ 2 + 3 * (t : ℝ) * (k : ℝ) + 9 * (M : ℝ) * (t : ℝ) ∧
      witnessHolds w G := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableEq (TriEdge G) := Classical.decEq _
  let _ : Fintype (antiGallai G).ConnectedComponent := Fintype.ofFinite _
  let _ : DecidableEq (antiGallai G).ConnectedComponent := Classical.decEq _
  let cEdges (C : (antiGallai G).ConnectedComponent) : Finset (TriEdge G) :=
    {e | (antiGallai G).connectedComponentMk e = C}
  have hsc : smallCompCount G M = ({C | (cEdges C).card ≤ M} : Finset _).card := by
    simp only [smallCompCount, compSize, cEdges, Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (hsc ▸ hle)
  let tf (C) := (s2_comp_tri (G := G) C).choose
  let tset (C) : Finset (Fin m) := univ.image (tf C)
  let _ : DecidablePred fun D : Finset (antiGallai G).ConnectedComponent =>
    (D : Set _).PairwiseDisjoint tset := Classical.decPred _
  obtain ⟨C₀, hC₀⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨D, hDF, hDmax⟩ := (S.powerset.filter fun D : Finset (antiGallai G).ConnectedComponent =>
    (D : Set (antiGallai G).ConnectedComponent).PairwiseDisjoint tset).exists_max_image
    card ⟨{C₀}, by simp [hC₀]⟩
  obtain ⟨hDS, hDdisj⟩ := mem_filter.mp hDF
  rw [mem_powerset] at hDS
  set t := D.card
  have ht1 : 1 ≤ t := by simpa using hDmax {C₀} (by simp [hC₀])
  let U : Finset (Fin m) := D.biUnion tset
  have hmaxD {C} (hC : C ∈ S) : (tset C ∩ U).Nonempty := by
    rw [← not_disjoint_iff_nonempty_inter]; intro hd
    have hnD : C ∉ D := fun h => disjoint_left.mp hd
      (mem_image_of_mem _ (mem_univ 0))
      (mem_biUnion.mpr ⟨C, h, mem_image_of_mem _ (mem_univ 0)⟩)
    have := hDmax (insert C D) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hC, hDS⟩), by
        rw [coe_insert]; exact hDdisj.insert fun _ hC' _ =>
          hd.mono_right (subset_biUnion_of_mem tset hC')⟩)
    rw [card_insert_of_notMem hnD] at this; omega
  let eD : Fin t ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let triFn (i : Fin t) (a : Fin 3) : Fin m := tf (eD i).1 a
  have htri_inj : Function.Injective fun p : Fin t × Fin 3 => triFn p.1 p.2 := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
    by_cases hi : i₁ = i₂
    · subst hi; exact Prod.ext rfl ((s2_comp_tri (eD i₁).1).choose_spec.1 h)
    · exact (disjoint_left.mp
        (hDdisj (eD i₁).2 (eD i₂).2 fun e => hi (eD.injective (Subtype.ext e)))
        (mem_image_of_mem _ (mem_univ a₁))
        (by change tf (eD i₁).1 a₁ = tf (eD i₂).1 a₂ at h
            rw [h]; exact mem_image_of_mem _ (mem_univ a₂))).elim
  have hU_eq : U = univ.image fun p : Fin t × Fin 3 => triFn p.1 p.2 := by
    ext v; simp only [U, tset, triFn, mem_biUnion, mem_image, mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨C, hC, a, h⟩ => ⟨eD.symm ⟨C, hC⟩, a, by simpa using h⟩,
      fun ⟨i, a, h⟩ => ⟨(eD i).1, (eD i).2, a, h⟩⟩
  have hUc : U.card = 3 * t := by
    rw [hU_eq, card_image_of_injective _ htri_inj]; simp [mul_comm]
  have h3t : 3 * t ≤ m := hUc ▸ (card_le_univ U).trans (by simp)
  let rawBad (i : Fin t) : Finset (Fin m) :=
    {v ∈ univ \ tset (eD i).1 | 1 < ({a | G.Adj v (triFn i a)} : Finset _).card}
  have hrawBad (i : Fin t) : (rawBad i).card ≤ M := by
    obtain ⟨_, hadj, hmemC⟩ := (s2_comp_tri (eD i).1).choose_spec
    refine (s2_card_le_of_rel (fun v (e : TriEdge G) => ∃ a, e.1 = s(tf (eD i).1 a, v))
      (fun v hv => by
        obtain ⟨a₁, h₁, a₂, h₂, hne⟩ := one_lt_card.mp (mem_filter.mp hv).2
        have g1 : G.Adj v (tf (eD i).1 a₁) := (mem_filter.mp h₁).2
        have g2 : G.Adj v (tf (eD i).1 a₂) := (mem_filter.mp h₂).2
        have g12 := hadj a₁ a₂ hne
        exact ⟨_, mem_filter.mpr ⟨mem_univ _,
          (s2_tri_comp_step g12 g2.symm g1 (e := mkTriEdge g12 g2.symm g1) rfl).trans
            (hmemC a₁ a₂ hne _ rfl)⟩, a₁, rfl⟩)
      fun v₁ h₁ v₂ _ _ ⟨_, e₁⟩ ⟨a₂, e₂⟩ =>
        (Sym2.eq_iff.mp (e₁.symm.trans e₂)).elim And.right fun ⟨_, hv⟩ =>
          ((mem_sdiff.mp (mem_filter.mp h₁).1).2
            (hv ▸ mem_image_of_mem _ (mem_univ a₂))).elim).trans
      (mem_filter.mp (hSsub (hDS (eD i).2))).2
  have hle1 {i v} (hnt : v ∉ tset (eD i).1) (hnb : v ∉ rawBad i) :
      ({a | G.Adj v (triFn i a)} : Finset _).card ≤ 1 := by
    by_contra h; exact hnb (mem_filter.mpr ⟨by simp [hnt], not_le.mp h⟩)
  have hnt {i j : Fin t} (hij : i ≠ j) (a) : triFn i a ∉ tset (eD j).1 := fun hm =>
    let ⟨b, _, hb⟩ := mem_image.mp hm
    hij (Prod.mk.inj (@htri_inj (i, a) (j, b) hb.symm)).1
  let S1 : Finset _ := {C ∈ S | (tset C ∩ U).card = 1}
  let S2 : Finset _ := {C ∈ S | 2 ≤ (tset C ∩ U).card}
  have hSpart : S.card = S1.card + S2.card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
    congr 1; ext C; simp only [S1, S2, mem_union, mem_filter]
    exact ⟨fun hC => if h1 : (tset C ∩ U).card = 1 then .inl ⟨hC, h1⟩ else
      .inr ⟨hC, by have := (hmaxD hC).card_pos; omega⟩, fun h => h.elim And.left And.left⟩
  have hS2 : S2.card ≤ t + 3 * t.choose 2 + 9 * (M * t) := by
    have hsp : S2.card ≤ t + (S2 \ D).card := by
      have := card_sdiff_add_card_inter S2 D
      have : (S2 ∩ D).card ≤ t := card_le_card inter_subset_right; omega
    let cnt (p : EdgeSlot t) :=
      ({q : Fin 3 × Fin 3 | G.Adj (triFn p.1.1 q.1) (triFn p.1.2 q.2)} : Finset _).card
    let Act : Finset (EdgeSlot t × Fin 3 × Fin 3) :=
      {x | G.Adj (triFn x.1.1.1 x.2.1) (triFn x.1.1.2 x.2.2)}
    have hfind (C) (hC : C ∈ S2 \ D) : ∃ x ∈ Act, ∃ e : TriEdge G,
        e.1 = s(triFn x.1.1.1 x.2.1, triFn x.1.1.2 x.2.2) ∧
        (antiGallai G).connectedComponentMk e = C := by
      obtain ⟨hCS2, hnD⟩ := mem_sdiff.mp hC
      obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := one_lt_card.mp (mem_filter.mp hCS2).2
      obtain ⟨a₁, _, rfl⟩ := mem_image.mp (mem_inter.mp hu₁).1
      obtain ⟨a₂, _, rfl⟩ := mem_image.mp (mem_inter.mp hu₂).1
      obtain ⟨⟨i₁, b₁⟩, _, e₁⟩ := mem_image.mp (hU_eq ▸ (mem_inter.mp hu₁).2)
      obtain ⟨⟨i₂, b₂⟩, _, e₂⟩ := mem_image.mp (hU_eq ▸ (mem_inter.mp hu₂).2)
      obtain ⟨_, hadj, hmemC⟩ := (s2_comp_tri C).choose_spec
      have ha12 : a₁ ≠ a₂ := fun h => hne (by rw [h])
      obtain ⟨a₃, ha₃⟩ := exists_mem_notMem_of_card_lt_card (s := ({a₁, a₂} : Finset _))
        (t := univ) (card_le_two.trans_lt (by simp))
      simp only [mem_univ, mem_insert, mem_singleton, not_or, true_and] at ha₃
      let et := mkTriEdge (hadj a₁ a₂ ha12) (hadj a₂ a₃ (Ne.symm ha₃.2)) (hadj a₃ a₁ ha₃.1)
      have hCeq := hmemC a₁ a₂ ha12 et rfl
      have hine : i₁ ≠ i₂ := fun hi => by
        subst hi; exact hnD <| (hCeq.symm.trans ((s2_comp_tri (eD i₁).1).choose_spec.2.2 b₁ b₂
          (fun h => hne (by rw [← e₁, ← e₂, h])) et
          (by change s(tf C a₁, tf C a₂) = s(triFn i₁ b₁, triFn i₁ b₂); rw [e₁, e₂]))) ▸
          (eD i₁).2
      have g12 : G.Adj (triFn i₁ b₁) (triFn i₂ b₂) := by rw [e₁, e₂]; exact hadj a₁ a₂ ha12
      rcases lt_or_gt_of_ne hine with h | h
      · exact ⟨(⟨(i₁, i₂), h⟩, b₁, b₂), by simp [Act, g12], et,
          by change s(_, _) = _; rw [e₁, e₂], hCeq⟩
      · exact ⟨(⟨(i₂, i₁), h⟩, b₂, b₁), by simp [Act, g12.symm], et,
          by change s(_, _) = _; rw [e₁, e₂, Sym2.eq_swap], hCeq⟩
    have hout : (S2 \ D).card ≤ ∑ p : EdgeSlot t, cnt p := by
      rw [show ∑ p : EdgeSlot t, cnt p = Act.card by
        simp_rw [Act, cnt, card_filter, Fintype.sum_prod_type]]
      exact s2_card_le_of_rel
        (fun C x => ∃ e : TriEdge G, e.1 = s(triFn x.1.1.1 x.2.1, triFn x.1.1.2 x.2.2) ∧
          (antiGallai G).connectedComponentMk e = C) hfind
        fun _ _ _ _ _ ⟨_, v₁, c₁⟩ ⟨_, v₂, c₂⟩ =>
          c₁.symm.trans ((triEdge_comp_eq_of_val_eq (v₁.trans v₂.symm)).trans c₂)
    let Pred (p : EdgeSlot t) :=
      (∀ a, triFn p.1.1 a ∉ rawBad p.1.2) ∧ ∀ b, triFn p.1.2 b ∉ rawBad p.1.1
    rw [← sum_filter_add_sum_filter_not univ Pred] at hout
    have h1 : ∑ p ∈ univ.filter Pred, cnt p ≤ 3 * t.choose 2 :=
      (sum_le_sum (g := fun _ => 3) fun p hp => by
        simp_rw [cnt, card_filter, Fintype.sum_prod_type, ← card_filter]
        exact (sum_le_sum fun a _ =>
          hle1 (hnt p.2.ne a) ((mem_filter.mp hp).2.1 a)).trans (by simp)).trans
        (by simpa [mul_comm, ← card_edgeSlot] using
          Nat.mul_le_mul_left 3 (card_filter_le univ Pred))
    have h2 : ∑ p ∈ univ.filter (fun p => ¬Pred p), cnt p ≤ 9 * (M * t) :=
      (sum_le_sum (g := fun _ => 9) fun _ _ => (card_filter_le _ _).trans (by simp)).trans
        (by rw [sum_const, smul_eq_mul, mul_comm _ 9]
            exact Nat.mul_le_mul_left 9 (s2_card_dirty_pairs triFn htri_inj rawBad hrawBad))
    linarith
  let fib (u : Fin m) : Finset _ := {C ∈ S1 | u ∈ tset C}
  obtain ⟨u₀, hu₀, hu0_max⟩ := U.exists_max_image (fun u => (fib u).card)
    (card_pos.mp (by omega))
  set k := (fib u₀).card
  have hS1 : S1.card ≤ 3 * t * k :=
    calc S1.card = ∑ C ∈ S1, (tset C ∩ U).card := by
          rw [sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_const, smul_eq_mul, mul_one]
      _ = ∑ u ∈ U, (fib u).card := by
          simp_rw [fib, inter_comm _ U, ← filter_mem_eq_inter, card_filter]; exact sum_comm
      _ ≤ 3 * t * k := (sum_le_sum fun u hu => hu0_max u hu).trans_eq (by simp [hUc])
  have hfib (C) (hC : C ∈ fib u₀) : ∃ p : Fin 2 → Fin m,
      p 0 ≠ p 1 ∧ (∀ b, p b ∉ U) ∧ G.Adj (p 0) (p 1) ∧ (∀ b, G.Adj u₀ (p b)) ∧
      ∀ b, ∀ e : TriEdge G, e.1 = s(u₀, p b) → (antiGallai G).connectedComponentMk e = C := by
    obtain ⟨hCS1, hu0C⟩ := mem_filter.mp hC
    obtain ⟨a₀, _, rfl⟩ := mem_image.mp hu0C
    obtain ⟨hinj, hadj, hmemC⟩ := (s2_comp_tri C).choose_spec
    have hne (b : Fin 2) : a₀ ≠ a₀.succAbove b := (a₀.succAbove_ne b).symm
    exact ⟨tf C ∘ a₀.succAbove, fun h => by simpa using Fin.succAbove_right_injective (hinj h),
      fun b hU => (hne b).symm <| hinj <| card_le_one.mp (mem_filter.mp hCS1).2.le
        _ (mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), hU⟩)
        _ (mem_inter.mpr ⟨hu0C, hu₀⟩),
      hadj _ _ fun h => by simpa using Fin.succAbove_right_injective h,
      fun b => hadj _ _ (hne b), fun b => hmemC _ _ (hne b)⟩
  let eK : Fin k ≃ fib u₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe (fib u₀))).symm
  let pairFn (j : Fin k) := (hfib (eK j).1 (eK j).2).choose
  have hsp (j) := (hfib (eK j).1 (eK j).2).choose_spec
  have hcross {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) (b₁ b₂ : Fin 2) :
      pairFn j₁ b₁ ≠ pairFn j₂ b₂ ∧ ¬G.Adj (pairFn j₁ b₁) (pairFn j₂ b₂) := by
    have hCne : (eK j₁).1 ≠ (eK j₂).1 := fun h => hne (eK.injective (Subtype.ext h))
    obtain ⟨_, _, g12, gu1, hm1⟩ := hsp j₁; obtain ⟨_, _, _, gu2, hm2⟩ := hsp j₂
    refine ⟨fun heq => hCne ?_, fun hadj => hCne <|
      (hm1 b₁ (mkTriEdge (gu1 b₁) hadj (gu2 b₂).symm) rfl).symm.trans
        ((triEdge_same_comp (gu1 b₁) hadj (gu2 b₂).symm).trans (hm2 b₂ _ rfl))⟩
    have ⟨e, he⟩ : ∃ e : TriEdge G, e.1 = s(u₀, pairFn j₁ b₁) := by
      fin_cases b₁
      · exact ⟨mkTriEdge (gu1 0) g12 (gu1 1).symm, rfl⟩
      · exact ⟨mkTriEdge (gu1 1) g12.symm (gu1 0).symm, rfl⟩
    exact (hm1 b₁ e he).symm.trans (hm2 b₂ e (by change e.1 = s(u₀, pairFn j₂ b₂); rwa [← heq]))
  have hpair_inj : Function.Injective fun p : Fin k × Fin 2 => pairFn p.1 p.2 := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
    by_cases hj : j₁ = j₂
    · subst hj; fin_cases b₁ <;> fin_cases b₂ <;>
        first | rfl | exact ((hsp j₁).1 h).elim | exact ((hsp j₁).1 h.symm).elim
    · exact ((hcross hj b₁ b₂).1 h).elim
  let es (i) := (Fintype.equivFinOfCardEq (Fintype.card_coe (rawBad i))).symm
  let wit : SmallCompWitness m M t k := ⟨triFn,
    fun i s => if h : s.1 < (rawBad i).card then some (es i ⟨s.1, h⟩).1 else none, pairFn,
    htri_inj, hpair_inj, fun i a j b h => (hsp j).2.1 b
      (by change pairFn j b ∈ U; rw [← h, hU_eq]; exact mem_image_of_mem _ (mem_univ (i, a)))⟩
  have hnb {i v} (h : v ∉ s2_wbad wit i) : v ∉ rawBad i := fun hv => h <| mem_biUnion.mpr <|
    let j := (es i).symm ⟨v, hv⟩
    ⟨⟨j.1, j.2.trans_le (hrawBad i)⟩, mem_univ _, Option.mem_toFinset.mpr <| by
      dsimp only [wit]; rw [dif_pos j.2]
      exact congrArg (fun x : rawBad i => some x.1) ((es i).apply_symm_apply ⟨v, hv⟩)⟩
  refine ⟨t, k, wit, ht1, h3t,
    by simpa [mul_comm] using Fintype.card_le_of_injective _ hpair_inj, ?_,
    fun i v hvU hv => hle1 (fun hm => hvU <| let ⟨a, _, ha⟩ := mem_image.mp hm
      ha ▸ mem_image_of_mem _ (mem_univ (i, a))) (hnb hv),
    fun i j hij ha hb =>
      ⟨fun a => by convert hle1 (hnt hij.ne a) (hnb (ha a)) using 2; ext b; simp [wit],
       fun b => by convert hle1 (hnt hij.ne' b) (hnb (hb b)) using 2; ext a
                   simp [wit, G.adj_comm (triFn i a)]⟩,
    fun j => (hsp j).2.2.1, fun _ _ h b₁ b₂ => (hcross h.ne b₁ b₂).2⟩
  have : (r' : ℝ) ≤ 3 * (t : ℝ) * k + (t + 3 * (t.choose 2 : ℝ) + 9 * ((M : ℝ) * t)) := by
    exact_mod_cast (show r' ≤ 3 * t * k + (t + 3 * t.choose 2 + 9 * (M * t)) by omega)
  linarith [s2_two_mul_choose_two_real t, show (0 : ℝ) < t by exact_mod_cast ht1]

private lemma s2_regime_one_rate {ρ τ : ℝ} (hρ : ρ ≤ 1 / 18) (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 3) :
    (21 : ℝ) / 10 * ρ ≤ τ * (1 - 3 * τ) + 31 / 16 * τ ^ 2 +
      1 / 2 * (max 0 (2 * (ρ - 3 / 2 * τ ^ 2) / (3 * τ))) ^ 2 := by
  by_cases hc : ρ ≤ 3 / 2 * τ ^ 2
  · by_cases h5 : τ ≤ 1 / 5 <;> nlinarith [sq_nonneg (max 0 (2 * (ρ - 3 / 2 * τ ^ 2) / (3 * τ)))]
  rw [max_eq_right (div_nonneg (by linarith) (by linarith)), ← sub_nonneg]
  refine nonneg_of_mul_nonneg_right ?_ (show (0 : ℝ) < 9 * τ ^ 2 by positivity)
  rw [show 9 * τ ^ 2 * (τ * (1 - 3 * τ) + 31 / 16 * τ ^ 2 +
      1 / 2 * (2 * (ρ - 3 / 2 * τ ^ 2) / (3 * τ)) ^ 2 - 21 / 10 * ρ) =
      2 * (ρ - 249 / 40 * τ ^ 2) ^ 2 + 9 * τ ^ 3 * (1 - 7339 / 800 * τ) by
    field_simp [hτ0.ne']; ring]
  by_cases hs : (249 : ℝ) / 40 * τ ^ 2 ≤ 1 / 18
  · have : τ ≤ 1 / 10 := by nlinarith
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
  have : τ ≤ 1 / 5 := by nlinarith
  nlinarith [show τ ^ 4 ≤ 1 / 5 * τ ^ 3 by nlinarith [pow_pos hτ0 3],
    show 0 ≤ (71 : ℝ) / 80 * (τ - 664 / 5751) ^ 2 * (τ + 332 / 5751) from
      mul_nonneg (by positivity) (by linarith),
    show ((1 : ℝ) / 18 - 249 / 40 * τ ^ 2) ^ 2 ≤ (ρ - 249 / 40 * τ ^ 2) ^ 2 by nlinarith]

private lemma s2_smallComp_exp_le {m M r r' t k : ℕ} (hMr : (3 : ℝ) ≤ M) (hMmr : (M : ℝ) ≤ m)
    (hr18 : 18 * (r' : ℝ) ≤ (m : ℝ) ^ 2)
    (hr_diff : (21 : ℝ) / 10 * r ≤ (21 : ℝ) / 10 * r' + (M : ℝ) * m)
    (ht1 : 1 ≤ t) (h3t : 3 * t ≤ m) (h2k : 2 * k ≤ m)
    (hrb : (r' : ℝ) ≤ 3 / 2 * (t : ℝ) ^ 2 + 3 * t * k + 9 * M * t) :
    (m.choose 2 : ℝ) - (t : ℝ) * (m - 3 * t) - 31 / 8 * (t.choose 2 : ℝ) -
      2 * (k : ℝ) ^ 2 + k + 5 * M * t ≤
      (m.choose 2 : ℝ) - (21 : ℝ) / 10 * r + 12 * M * m := by
  have hm0 : (0 : ℝ) < m := by linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have h3tr : 3 * (t : ℝ) ≤ m := by exact_mod_cast h3t
  have h2kr : 2 * (k : ℝ) ≤ m := by exact_mod_cast h2k
  let ρ : ℝ := (r' : ℝ) / (m : ℝ) ^ 2
  let τ : ℝ := (t : ℝ) / m
  set α : ℝ := max 0 (2 * (ρ - 3 / 2 * τ ^ 2) / (3 * τ))
  have hrate := s2_regime_one_rate (ρ := ρ) (τ := τ)
    (by rw [div_le_iff₀ (by positivity)]; linarith) (by positivity)
    (by rw [div_le_iff₀ hm0]; linarith)
  have hrm : (21 : ℝ) / 10 * r' ≤
      (t : ℝ) * (m - 3 * t) + 31 / 16 * (t : ℝ) ^ 2 + 1 / 2 * α ^ 2 * (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hrate (sq_nonneg (m : ℝ))
    have : (21 : ℝ) / 10 * ρ * (m : ℝ) ^ 2 = 21 / 10 * r' := by
      dsimp only [ρ]; field_simp [hm0.ne']
    have : (τ * (1 - 3 * τ) + 31 / 16 * τ ^ 2 + 1 / 2 * α ^ 2) * (m : ℝ) ^ 2 =
        (t : ℝ) * (m - 3 * t) + 31 / 16 * (t : ℝ) ^ 2 + 1 / 2 * α ^ 2 * (m : ℝ) ^ 2 := by
      dsimp only [τ]; field_simp [hm0.ne']
    linarith
  set x : ℝ := α * m / 2
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (le_max_left _ _) hm0.le) (by norm_num)
  have hxk : x ≤ k + 3 * M := by
    have : α * m ≤ 2 * ((k : ℝ) + 3 * M) := by
      rw [max_mul_of_nonneg _ _ hm0.le, zero_mul]; refine max_le (by positivity) ?_
      rw [show 2 * (ρ - 3 / 2 * τ ^ 2) / (3 * τ) * m = 2 * (r' - 3 / 2 * (t : ℝ) ^ 2) / (3 * t)
        by dsimp only [ρ, τ]; field_simp [hm0.ne', ht0.ne'], div_le_iff₀ (by positivity)]; linarith
    dsimp only [x]; linarith
  have : 5 * (M : ℝ) * t ≤ 2 * M * m := by nlinarith
  have : (k : ℝ) + 2 * t ≤ 2 * M * m := by nlinarith
  have := s2_two_mul_choose_two_real t
  by_cases hxm : x ≤ (m : ℝ) / 3
  · have : x ^ 2 - (k : ℝ) ^ 2 ≤ 2 * M * m := by
      by_cases h : x ≤ k
      · linarith [sq_le_sq' (by linarith) h, mul_nonneg (show (0 : ℝ) ≤ M by linarith) hm0.le]
      · linarith [show (x - k) * (x + k) ≤ 3 * M * (2 / 3 * m) from
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)]
    linarith [show 2 * x ^ 2 = 1 / 2 * α ^ 2 * (m : ℝ) ^ 2 by dsimp only [x]; ring]
  · have : (7 : ℝ) / 60 * (m : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 4 * M * m := by
      by_cases h9 : 9 * (M : ℝ) ≤ m
      · have h1 := sq_le_sq' (a := (m : ℝ) / 3 - 3 * M) (b := k) (by linarith) (by linarith)
        have h2 : 2 * ((m : ℝ) / 3 - 3 * M) ^ 2 + 4 * M * m - 7 / 60 * (m : ℝ) ^ 2 =
            19 / 180 * (m : ℝ) ^ 2 + 18 * (M : ℝ) ^ 2 := by ring
        linarith [show (0 : ℝ) ≤ 19 / 180 * (m : ℝ) ^ 2 + 18 * (M : ℝ) ^ 2 by positivity]
      · linarith [sq_nonneg (k : ℝ), mul_le_mul_of_nonneg_right
          (show (7 : ℝ) / 60 * m ≤ 4 * M by linarith) hm0.le]
    linarith [mul_nonneg ht0.le (show (0 : ℝ) ≤ m - 3 * t by linarith),
      Nat.cast_nonneg (α := ℝ) (t.choose 2)]

open Finset in
/-- **Theorem 3 (Elementary Quadratic Large-Deviation Bound in `G(m, 1 / 2)`).**
For `M, m >= 3` and `r >= 1`, `|{G : SimpleGraph (Fin m) | r_{<= M}(G) = r}|` is at most
`(m + 1)^{4 M m} * 2^{C(m, 2) - (21 / 10) r + 12 M m}`. -/
theorem gnp_smallComp_large_dev {m M r : ℕ} (hM : 3 ≤ M) (hm : 3 ≤ m) (hr : 1 ≤ r) :
    (Nat.card {G : SimpleGraph (Fin m) // smallCompCount G M = r} : ℝ) ≤
      ((m : ℝ) + 1) ^ (4 * M * m) *
        (2 : ℝ) ^ ((m.choose 2 : ℝ) - (21 : ℝ) / 10 * (r : ℝ) + 12 * (M : ℝ) * (m : ℝ)) := by
  rcases isEmpty_or_nonempty {G : SimpleGraph (Fin m) // smallCompCount G M = r} with _ | ⟨G₀, hG₀⟩
  · rw [Nat.card_of_isEmpty, Nat.cast_zero]; positivity
  have hagr : (18 : ℝ) * r ≤ (m : ℝ) * (m + M) := by
    exact_mod_cast (show 18 * r ≤ m * (m + M) by simpa [hG₀] using antiGallai_small_comp_le G₀ M)
  have hMr : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hmr : (3 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hmM : m < M ∨ m ≤ 4
  · refine ((show (Nat.card {G : SimpleGraph (Fin m) // smallCompCount G M = r} : ℝ) ≤
        (2 : ℝ) ^ (m.choose 2 : ℝ) by
      rw [Real.rpow_natCast]; exact_mod_cast (Finite.card_subtype_le _).trans
        (by rw [Nat.card_eq_fintype_card, card_simpleGraph_fin]))).trans ?_
    rw [← one_mul ((2 : ℝ) ^ (m.choose 2 : ℝ))]
    refine mul_le_mul (one_le_pow₀ (by linarith)) (s2_rpow2_le ?_) (by positivity) (by positivity)
    exact hmM.elim (fun h => by nlinarith [show (m : ℝ) < M by exact_mod_cast h])
      fun h => by nlinarith [show (m : ℝ) ≤ 4 by exact_mod_cast h]
  have hm5 : 5 ≤ m := by omega
  have hMmr : (M : ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
  let r' := min r (m ^ 2 / 18)
  have hr'1 : 1 ≤ r' := le_min hr (Nat.div_pos (by nlinarith) (by norm_num))
  have hr18 : 18 * (r' : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (show 18 * r' ≤ m ^ 2 by have : r' ≤ m ^ 2 / 18 := min_le_right _ _; omega)
  have hr_diff : (21 : ℝ) / 10 * r ≤ (21 : ℝ) / 10 * r' + (M : ℝ) * m := by
    by_cases h : r ≤ m ^ 2 / 18
    · rw [show r' = r from min_eq_left h]; nlinarith
    · have : r' = m ^ 2 / 18 := min_eq_right (le_of_not_ge h)
      have : (m : ℝ) ^ 2 < 18 * ((r' : ℝ) + 1) := by
        exact_mod_cast (show m ^ 2 < 18 * (r' + 1) by omega)
      nlinarith
  set E : ℝ := (m.choose 2 : ℝ) - (21 : ℝ) / 10 * r + 12 * M * m
  let _ : DecidablePred fun G : SimpleGraph (Fin m) => smallCompCount G M = r := Classical.decPred _
  let _ (a b) (w : SmallCompWitness m M a b) : DecidablePred (witnessHolds w) := Classical.decPred _
  have hwinj (a b) :
      Function.Injective fun w : SmallCompWitness m M a b => (w.tri, w.bad, w.pair) := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
  let _ (a b) : Fintype (SmallCompWitness m M a b) := Fintype.ofInjective _ (hwinj a b)
  let TK : Finset (ℕ × ℕ) := {p ∈ range (m + 1) ×ˢ range (m + 1) |
    1 ≤ p.1 ∧ 3 * p.1 ≤ m ∧ 2 * p.2 ≤ m ∧
    (r' : ℝ) ≤ 3 / 2 * (p.1 : ℝ) ^ 2 + 3 * p.1 * p.2 + 9 * M * p.1}
  have hwcard {a b} (ha : 3 * a ≤ m) (hb : 2 * b ≤ m) :
      Fintype.card (SmallCompWitness m M a b) ≤ (m + 1) ^ (3 * M * m) := by
    refine (Fintype.card_le_of_injective _ (hwinj a b)).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      ← pow_mul]
    have hp {c d} (h : c ≤ d) : m ^ c ≤ (m + 1) ^ d :=
      (Nat.pow_le_pow_left m.le_succ _).trans (Nat.pow_le_pow_right (by omega) h)
    refine (Nat.mul_le_mul (hp ha) (Nat.mul_le_mul
      (Nat.pow_le_pow_right m.succ_pos (Nat.mul_le_mul_left M (show a ≤ m by omega)))
      (hp hb))).trans ?_
    rw [← mul_assoc, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right m.succ_pos (by nlinarith)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hunion : ({G : SimpleGraph (Fin m) | smallCompCount G M = r} : Finset _).card ≤
      ∑ p ∈ TK, ∑ w : SmallCompWitness m M p.1 p.2, (univ.filter (witnessHolds w)).card := by
    rw [card_filter, show (∑ p ∈ TK, ∑ w : SmallCompWitness m M p.1 p.2,
        (univ.filter (witnessHolds w)).card) = ∑ G, ∑ p ∈ TK, ∑ w : SmallCompWitness m M p.1 p.2,
        if witnessHolds w G then 1 else 0 by
      rw [sum_comm]; exact sum_congr rfl fun _ _ =>
        (sum_congr rfl fun _ _ => card_filter _ _).trans sum_comm]
    refine sum_le_sum fun G _ => ?_; split_ifs with hG; swap; · exact Nat.zero_le _
    obtain ⟨t, k, w, ht1, h3t, h2k, hrb, hw⟩ :=
      exists_smallCompWitness (M := M) G hr'1 (by rw [hG]; exact min_le_left _ _)
    have hp : (t, k) ∈ TK := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ht1, h3t, h2k, hrb⟩
    exact (if_pos hw ▸ single_le_sum (f := fun w => if witnessHolds w G then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ w)).trans
      (single_le_sum (f := fun p : ℕ × ℕ => ∑ w : SmallCompWitness m M p.1 p.2,
        if witnessHolds w G then 1 else 0) (fun _ _ => Nat.zero_le _) hp)
  refine (Nat.cast_le.mpr hunion).trans ?_; push_cast
  calc ∑ p ∈ TK, ∑ w : SmallCompWitness m M p.1 p.2, ((univ.filter (witnessHolds w)).card : ℝ)
      ≤ ∑ p ∈ TK, ((m : ℝ) + 1) ^ (3 * M * m) * (2 : ℝ) ^ E := sum_le_sum fun p hp => by
          obtain ⟨_, ht1, h3t, h2k, hrb⟩ := mem_filter.mp hp
          refine (sum_le_sum fun w _ => (card_witnessHolds_le w).trans
            (s2_rpow2_le (s2_smallComp_exp_le hMr hMmr hr18 hr_diff ht1 h3t h2k hrb))).trans ?_
          rw [sum_const, card_univ, nsmul_eq_mul]; gcongr; exact_mod_cast hwcard h3t h2k
    _ ≤ ((m : ℝ) + 1) ^ 2 * (((m : ℝ) + 1) ^ (3 * M * m) * (2 : ℝ) ^ E) := by
        rw [sum_const, nsmul_eq_mul]; gcongr
        exact_mod_cast (card_filter_le _ _).trans (by simp [sq])
    _ ≤ ((m : ℝ) + 1) ^ (4 * M * m) * (2 : ℝ) ^ E := by
        rw [← mul_assoc, ← pow_add]; gcongr; exacts [by linarith, by nlinarith]

/-! ### Exponential upper-tail suppression of `Lambda^{d^*(G)}` for `Lambda <= 17 / 4` -/

private lemma nat_add_one_le_two_pow_div {A m : ℕ} (hA : 1 ≤ A) (hm : 16 * A ^ 2 ≤ m) :
    ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (m / A) := by
  have h2 (k : ℕ) (hk : 16 ≤ k) : k ^ 2 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      exact (show (k + 1) ^ 2 ≤ 2 * k ^ 2 by nlinarith).trans
        ((Nat.mul_le_mul_left 2 ih).trans_eq (pow_succ' 2 k).symm)
  have hk : 16 * A ≤ m / A := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hlt : m + 1 ≤ A * (m / A + 1) := by
    have := Nat.div_add_mod m A; have := Nat.mod_lt m (show 0 < A by omega); nlinarith
  exact_mod_cast hlt.trans ((show A * (m / A + 1) ≤ (m / A) ^ 2 by nlinarith).trans
    (h2 _ (by nlinarith)))

private lemma s2_add_one_le_rpow {A m : ℕ} (hA : 1 ≤ A) (hm : 16 * A ^ 2 ≤ m) :
    (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((m : ℝ) / A) :=
  (nat_add_one_le_two_pow_div hA hm).trans <| by
    rw [← Real.rpow_natCast]; refine s2_rpow2_le ?_
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < A by omega))]
    exact_mod_cast Nat.div_mul_le_self m A

private lemma seventeen_div_four_le_rpow :
    (17 : ℝ) / 4 ≤ (2 : ℝ) ^ ((23 : ℝ) / 11) := by
  exact rpow_le_of_pow_le (k := 11) (by norm_num) (by norm_num)

private lemma s2_pow_lambda_le {Λ : ℝ} (h0 : 0 < Λ) (hΛ : Λ ≤ 17 / 4) (d : ℕ) :
    Λ ^ d ≤ (2 : ℝ) ^ ((23 : ℝ) / 11 * d) :=
  s2_pow_rpow2 h0.le (hΛ.trans seventeen_div_four_le_rpow) d

open Finset Real in
private lemma gnp_high_dStar_weighted_tail :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ Λ : ℝ, 0 < Λ → Λ ≤ 17 / 4 →
      (∑ G : SimpleGraph (Fin m), if m ^ 2 ≤ 500000 * dStar G then Λ ^ dStar G else 0) ≤
        (2 : ℝ) ^ ((m.choose 2 : ℝ) - (m : ℝ) ^ 2 / 250000000) := by
  let M : ℕ := 150000000
  let A : ℕ := 2000000000 * M
  refine ⟨16 * A ^ 2, fun m hm Λ hΛ0 hΛ => ?_⟩
  have hmb : (16 : ℝ) * (A : ℝ) ^ 2 ≤ m := by exact_mod_cast hm
  have hm3 : 3 ≤ m := by exact_mod_cast (by norm_num [A, M] : (3 : ℝ) ≤ 16 * (A : ℝ) ^ 2).trans hmb
  have hpow := s2_pow_rpow2 (x := (m : ℝ) + 1) (by positivity)
    (s2_add_one_le_rpow (by norm_num [A, M] : 1 ≤ A) hm)
  have hlb {G : SimpleGraph (Fin m)} (hG : m ^ 2 ≤ 500000 * dStar G) :
      m ^ 2 ≤ 600000 * smallCompCount G M ∧
        (dStar G : ℝ) ≤ smallCompCount G M + (m : ℝ) ^ 2 / (2 * M) := by
    have hsp : (dStar G : ℝ) = smallCompCount G M + largeCompCount G M := by
      exact_mod_cast dStar_eq_small_add_large G M
    have hLr : (2 : ℝ) * ((M + 1) * largeCompCount G M) ≤ (m : ℝ) ^ 2 := by
      simpa [sq] using Nat.cast_le (α := ℝ).mpr (largeCompCount_mul_le G M)
    have hLd : (largeCompCount G M : ℝ) ≤ (m : ℝ) ^ 2 / (2 * M) := (le_div_iff₀
      (by norm_num [M])).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (largeCompCount G M)])
    exact ⟨by exact_mod_cast (show (m : ℝ) ^ 2 ≤ 600000 * smallCompCount G M by
      norm_num [M] at hLd; linarith [show (m : ℝ) ^ 2 ≤ 500000 * dStar G by exact_mod_cast hG]),
      by linarith⟩
  let S : Finset (SimpleGraph (Fin m)) := {G | m ^ 2 ≤ 500000 * dStar G}
  let Rset : Finset ℕ := {r ∈ range (m ^ 2 + 1) | m ^ 2 ≤ 600000 * r}
  have hmaps : ∀ G ∈ S, smallCompCount G M ∈ Rset := fun G hG => mem_filter.mpr ⟨mem_range.mpr <| by
    have : (18 : ℝ) * smallCompCount G M ≤ (m : ℝ) * (m + M) := by
      simpa using Nat.cast_le (α := ℝ).mpr (antiGallai_small_comp_le G M)
    exact_mod_cast (show (smallCompCount G M : ℝ) < (m : ℝ) ^ 2 + 1 by
      nlinarith [le_trans (by norm_num [A, M] : (M : ℝ) ≤ _) hmb]), (hlb (mem_filter.mp hG).2).1⟩
  rw [← sum_filter]
  calc ∑ G ∈ S, Λ ^ dStar G
      ≤ ∑ G ∈ S, (2 : ℝ) ^ ((23 : ℝ) / 11 * (smallCompCount G M + (m : ℝ) ^ 2 / (2 * M))) :=
        sum_le_sum fun _ h => (s2_pow_lambda_le hΛ0 hΛ _).trans <| s2_rpow2_le (by
          linarith [(hlb (mem_filter.mp h).2).2])
    _ ≤ ∑ r ∈ Rset, (({G : SimpleGraph (Fin m) | smallCompCount G M = r} : Finset _).card : ℝ) *
          (2 : ℝ) ^ ((23 : ℝ) / 11 * (r + (m : ℝ) ^ 2 / (2 * M))) := by
        rw [← sum_fiberwise_of_maps_to hmaps]; refine sum_le_sum fun r _ => ?_
        rw [sum_congr rfl fun G h => by rw [(mem_filter.mp h).2], sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <| card_le_card fun _ h =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩) (by positivity)
    _ ≤ ∑ _r ∈ Rset, (2 : ℝ) ^ ((m.choose 2 : ℝ) - (m : ℝ) ^ 2 / 200000000) :=
        sum_le_sum fun r hr => by
          have hld := gnp_smallComp_large_dev (m := m) (M := M) (r := r) (by norm_num [M]) hm3
            (by have := (mem_filter.mp hr).2; nlinarith)
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hld
          refine (mul_le_mul_of_nonneg_right (hld.trans <| mul_le_mul_of_nonneg_right
            (hpow (4 * M * m)) (by positivity)) (by positivity)).trans ?_
          simp only [← rpow_add (by norm_num : (0 : ℝ) < 2)]; refine s2_rpow2_le ?_
          have hrlb : (m : ℝ) ^ 2 ≤ 600000 * r := by exact_mod_cast (mem_filter.mp hr).2
          have h1 : (12 : ℝ) * M * m ≤ (m : ℝ) ^ 2 / 1000000000 := by
            have := le_trans (by norm_num [A, M] : (12 : ℝ) * 150000000 * 1000000000 ≤ _) hmb
            dsimp only [M]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
          push_cast; dsimp only [A, M] at h1 ⊢; norm_num at h1 ⊢; linarith
    _ ≤ (2 : ℝ) ^ ((m : ℝ) / A * (2 : ℕ)) *
          (2 : ℝ) ^ ((m.choose 2 : ℝ) - (m : ℝ) ^ 2 / 200000000) := by
        rw [sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right (le_trans ?_ (hpow 2))
          (by positivity); exact_mod_cast (card_filter_le _ _).trans (by rw [card_range]; nlinarith)
    _ ≤ _ := by
        rw [← rpow_add (by norm_num)]; refine s2_rpow2_le ?_
        have := le_trans (by norm_num [A, M] : (1000000000 : ℝ) ≤ _) hmb
        push_cast; dsimp only [A, M]; norm_num; nlinarith

/-! ## Section 4. Pseudorandom Anti-Gallai Collapse and Labeled Eulerian Asymptotics -/

/-! ### Elementary tilted-sum lower-tail bounds on `G(m, 1 / 2)` -/

private lemma three_fourths_le_rpow : (3 : ℝ) / 4 ≤ (2 : ℝ) ^ (-(2 : ℝ) / 5) :=
  rpow_le_of_pow_le (k := 5) (by norm_num) (by norm_num)

open Finset in
private lemma s2_card_tilted_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (P : β → Prop) [DecidablePred P] (a : ℕ) :
    (({f : α → β | ({x | P (f x)} : Finset _).card ≤ a} : Finset _).card : ℝ) ≤
      (2 : ℝ) ^ a * (∑ b : β, if P b then (1 : ℝ) / 2 else 1) ^ Fintype.card α := by
  have hsum : (∑ f : α → β, ((1 : ℝ) / 2) ^ ({x | P (f x)} : Finset _).card) =
      (∑ b : β, if P b then (1 : ℝ) / 2 else 1) ^ Fintype.card α := by
    rw [← card_univ, ← prod_const, Fintype.prod_sum]
    exact sum_congr rfl fun _ _ => by
      rw [prod_ite, prod_const_one, mul_one, prod_const]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < ((1 : ℝ) / 2) ^ a)
  rw [show (2 : ℝ) ^ a * (∑ b, if P b then (1 : ℝ) / 2 else 1) ^ Fintype.card α * (1 / 2) ^ a =
      (∑ b, if P b then (1 : ℝ) / 2 else 1) ^ Fintype.card α by
      rw [mul_right_comm, ← mul_pow]; norm_num, ← hsum, ← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun _ hf =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hf).2).trans
    (sum_le_univ_sum_of_nonneg fun _ => by positivity)

open Finset Real in
private lemma card_bipartite_low_edges_le {m : ℕ} (X Y : Finset (Fin m)) (hd : Disjoint X Y)
    (a : ℕ) :
    let _ (G : SimpleGraph (Fin m)) : DecidableRel G.Adj := Classical.decRel G.Adj
    (({G : SimpleGraph (Fin m) | ({p ∈ X ×ˢ Y | G.Adj p.1 p.2}).card ≤ a} : Finset _).card : ℝ) ≤
      (2 : ℝ) ^ ((m.choose 2 : ℝ) + a - (2 : ℝ) / 5 * ((X.card * Y.card : ℕ) : ℝ)) := by
  intro _
  have hne (x : X) (y : Y) : x.1 ≠ y.1 := fun h => disjoint_left.mp hd x.2 (h ▸ y.2)
  let B := s2_bipBlock (Subtype.val : X → _) (Subtype.val : Y → _) hne
  let eB : X × Y ≃ B := s2_bipEquiv Subtype.val_injective Subtype.val_injective hne
  have hBc : B.card = X.card * Y.card := by simpa using (Fintype.card_congr eB).symm
  refine (s2_card_graph_blocks ({()} : Finset Unit) (fun _ => B) (by simp)
    (fun _ g => ({e | g e = true} : Finset _).card ≤ a)
    (fun _ => (2 : ℝ) ^ a * ((3 : ℝ) / 4) ^ B.card)
    (fun _ _ => by
      refine (s2_card_tilted_le (α := B) (· = true) a).trans_eq ?_
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Fintype.card_coe, mul_assoc,
        ← mul_pow]; norm_num) _
    fun G hG _ _ => (card_le_card_of_injOn (fun e => ((eB.symm e).1.1, (eB.symm e).2.1))
      (fun e he => mem_filter.mpr ⟨mem_product.mpr ⟨(eB.symm e).1.2, (eB.symm e).2.2⟩, by
          have ht : simpleGraphSlotEquiv G e.1 = true := (mem_filter.mp he).2
          have hv : e.1 = mkSlot (eB.symm e).1.1 (eB.symm e).2.1 (hne _ _) :=
            congrArg Subtype.val (eB.apply_symm_apply e).symm
          rwa [hv, simpleGraphSlotEquiv_mkSlot] at ht⟩)
      fun _ _ _ _ h => eB.symm.injective <| Prod.ext (Subtype.ext (Prod.mk.inj h).1)
        (Subtype.ext (Prod.mk.inj h).2)).trans (mem_filter.mp hG).2).trans ?_
  rw [prod_singleton, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (s2_pow_rpow2 (by norm_num) three_fourths_le_rpow _)
    (by positivity)).trans_eq ?_
  simp only [hBc, ← rpow_natCast, ← rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

/-! ### Edge-density pseudorandomness and deterministic anti-Gallai collapse -/

private def IsCentDense {W : Type*} [Fintype W] (G' : SimpleGraph W) : Prop :=
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  ∀ X Y : Finset W, Disjoint X Y → Fintype.card W ≤ 100 * X.card →
    Fintype.card W ≤ 100 * Y.card →
    X.card * Y.card < 3 * ((X ×ˢ Y).filter fun p => G'.Adj p.1 p.2).card

open Finset in
private lemma s2_card_cover_le {α ι : Type*} [Fintype α] (I : Finset ι)
    (P : α → Prop) [DecidablePred P] (Q : ι → α → Prop) [∀ i, DecidablePred (Q i)] {B : ℝ}
    (hcov : ∀ a, P a → ∃ i ∈ I, Q i a)
    (hB : ∀ i ∈ I, ((Finset.univ.filter (Q i)).card : ℝ) ≤ B) :
    ((Finset.univ.filter P).card : ℝ) ≤ I.card * B := by
  let _ : DecidableEq α := Classical.decEq α
  refine (Nat.cast_le.mpr <| (card_le_card fun a ha => ?_).trans
    (card_biUnion_le (s := I) (t := fun i => univ.filter (Q i)))).trans
    (by push_cast; exact (sum_le_sum hB).trans_eq (by simp))
  obtain ⟨i, hi, hq⟩ := hcov a (mem_filter.mp ha).2
  exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hq⟩⟩

open Finset in
private lemma card_not_isCentDense_le (m : ℕ) :
    let _ : DecidablePred (IsCentDense (W := Fin m)) := Classical.decPred _
    ((Finset.univ.filter fun G' : SimpleGraph (Fin m) => ¬IsCentDense G').card : ℝ) ≤
      (4 : ℝ) ^ m * (2 : ℝ) ^ ((m.choose 2 : ℝ) - (m : ℝ) ^ 2 / 150000) := by
  intro _
  let _ (G' : SimpleGraph (Fin m)) : DecidableRel G'.Adj := Classical.decRel G'.Adj
  let I : Finset (Finset (Fin m) × Finset (Fin m)) :=
    {p | Disjoint p.1 p.2 ∧ m ≤ 100 * p.1.card ∧ m ≤ 100 * p.2.card}
  refine (s2_card_cover_le I (fun G' => ¬IsCentDense G')
    (fun p G' => ({q ∈ p.1 ×ˢ p.2 | G'.Adj q.1 q.2}).card ≤ p.1.card * p.2.card / 3)
    (fun G' h => by
      by_contra hno; refine h fun X Y hd hX hY => ?_; by_contra hle
      exact hno ⟨(X, Y), mem_filter.mpr ⟨mem_univ _, hd, by simpa using hX,
        by simpa using hY⟩, (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)⟩)
    fun p hp => by
      obtain ⟨_, hd, hX, hY⟩ := mem_filter.mp hp
      refine (card_bipartite_low_edges_le p.1 p.2 hd _).trans
        (s2_rpow2_le ?_)
      have : (3 : ℝ) * ((p.1.card * p.2.card / 3 : ℕ) : ℝ) ≤ ((p.1.card * p.2.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_le (p.1.card * p.2.card) 3
      have : (m : ℝ) ^ 2 ≤ 10000 * ((p.1.card * p.2.card : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        nlinarith [show (m : ℝ) ≤ 100 * p.1.card by exact_mod_cast hX,
          show (m : ℝ) ≤ 100 * p.2.card by exact_mod_cast hY]
      linarith).trans (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_filter_le _ _)).trans_eq (by simp [← mul_pow]))
        (by positivity))

private noncomputable def lowDegSet {W : Type*} [Fintype W] (G' : SimpleGraph W) : Finset W :=
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  Finset.univ.filter fun v => 10 * (G'.neighborFinset v).card < 3 * Fintype.card W

private def IsLowCodeg {W : Type*} [Fintype W] (G' : SimpleGraph W) (x y : W) : Prop :=
  let _ : DecidableEq W := Classical.decEq W
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  x ≠ y ∧ 50 * (G'.neighborFinset x ∩ G'.neighborFinset y).card ≤ Fintype.card W

private noncomputable def maxLowCodegMatch {W : Type*} [Fintype W] (G' : SimpleGraph W) : ℕ :=
  let _ : DecidablePred fun k : ℕ => ∃ p : Fin k → Fin 2 → W,
    Function.Injective (fun q : Fin k × Fin 2 => p q.1 q.2) ∧ ∀ i, IsLowCodeg G' (p i 0) (p i 1) :=
    Classical.decPred _
  ((Finset.range (Fintype.card W + 1)).filter fun k => ∃ p : Fin k → Fin 2 → W,
    Function.Injective (fun q : Fin k × Fin 2 => p q.1 q.2) ∧
    ∀ i, IsLowCodeg G' (p i 0) (p i 1)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
      fun i => Fin.elim0 i, fun ⟨i, _⟩ => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

private noncomputable def pseudoDefect {W : Type*} [Fintype W] (G' : SimpleGraph W) : ℕ :=
  (lowDegSet G').card + 2 * maxLowCodegMatch G'

open Finset in
private lemma exists_maxLowCodegMatch {W : Type*} [Fintype W] [DecidableEq W]
    (G' : SimpleGraph W) :
    ∃ p : Fin (maxLowCodegMatch G') → Fin 2 → W,
      Function.Injective (fun q : Fin (maxLowCodegMatch G') × Fin 2 => p q.1 q.2) ∧
      (∀ i, IsLowCodeg G' (p i 0) (p i 1)) ∧
      let M := Finset.univ.image fun q : Fin (maxLowCodegMatch G') × Fin 2 => p q.1 q.2
      ∀ x ∉ M, ∀ y ∉ M, ¬IsLowCodeg G' x y := by
  let pred (r : ℕ) := ∃ p : Fin r → Fin 2 → W,
    Function.Injective (fun q : Fin r × Fin 2 => p q.1 q.2) ∧ ∀ i, IsLowCodeg G' (p i 0) (p i 1)
  let _ : DecidablePred pred := Classical.decPred _
  set k := maxLowCodegMatch G'
  obtain ⟨p, hinj, hlc⟩ : pred k := (mem_filter.mp (max'_mem ((range (Fintype.card W + 1)).filter
    pred) ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), fun i => i.elim0, fun q => q.1.elim0,
      fun i => i.elim0⟩⟩)).2
  refine ⟨p, hinj, hlc, fun x hx y hy hxy => ?_⟩
  let p' : Fin (k + 1) → Fin 2 → W := Fin.snoc p ![x, y]
  have hn (b : Fin 2) (i b') : ![x, y] b ≠ p i b' := fun h => by
    have hm := mem_image_of_mem (fun q : Fin k × Fin 2 => p q.1 q.2) (mem_univ (i, b'))
    fin_cases b
    exacts [hx (by rwa [show x = p i b' from h]), hy (by rwa [show y = p i b' from h])]
  have hinj' : Function.Injective fun q : Fin (k + 1) × Fin 2 => p' q.1 q.2 := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    refine i₁.lastCases ?_ (fun i₁ => ?_) <;> refine i₂.lastCases ?_ (fun i₂ => ?_) <;> intro h <;>
      simp only [p', Fin.snoc_last, Fin.snoc_castSucc] at h
    · fin_cases b₁ <;> fin_cases b₂ <;>
        first | rfl | exact (hxy.1 h).elim | exact (hxy.1 h.symm).elim
    · exact (hn b₁ i₂ b₂ h).elim
    · exact (hn b₂ i₁ b₁ h.symm).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@hinj (i₁, b₁) (i₂, b₂) h); rfl
  have : 2 * (k + 1) ≤ Fintype.card W := by
    simpa [mul_comm] using Fintype.card_le_of_injective _ hinj'
  exact (le_max' ((range (Fintype.card W + 1)).filter pred) (k + 1) (mem_filter.mpr
    ⟨mem_range.mpr (by omega), p', hinj', fun i => i.lastCases (by simpa [p'] using hxy)
      fun i => by simpa [p'] using hlc i⟩)).not_gt (Nat.lt_succ_self k)

open Finset Real in
private lemma card_pseudoDefect_ge_le {m q : ℕ} (hq : 16 * q ≤ m) :
    ((Finset.univ.filter fun G' : SimpleGraph (Fin m) => q ≤ pseudoDefect G').card : ℝ) ≤
      2 * ((m : ℝ) + 1) ^ (q + 1) * (2 : ℝ) ^ ((m.choose 2 : ℝ) - (q : ℝ) * (m : ℝ) / 40) := by
  let _ : DecidableEq (SimpleGraph (Fin m)) := Classical.decEq _
  let _ (G' : SimpleGraph (Fin m)) : DecidableRel G'.Adj := Classical.decRel G'.Adj
  let s := (q + 1) / 2; let k := (q + 3) / 4
  set E : ℝ := (m.choose 2 : ℝ) - (q : ℝ) * m / 40
  have hch (a : ℕ) : ∀ b, a.choose b ≤ (a + 1) ^ b := by
    induction a with
    | zero => rintro (_ | _) <;> simp
    | succ a ih =>
      rintro (_ | b); · simp
      rw [Nat.choose_succ_succ, pow_succ]
      exact (Nat.add_le_add (ih b) (ih (b + 1))).trans <| by
        rw [show (a + 1) ^ b + (a + 1) ^ (b + 1) = (a + 1) ^ b * (a + 2) by rw [pow_succ]; ring]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) b)
  have h1 : (({G' : SimpleGraph (Fin m) | s ≤ (lowDegSet G').card} : Finset _).card : ℝ) ≤
      ((m : ℝ) + 1) ^ (q + 1) * (2 : ℝ) ^ E := by
    refine (s2_card_cover_le ((univ : Finset (Fin m)).powersetCard s)
      (fun G' => s ≤ (lowDegSet G').card)
      (fun L G' => ∀ v ∈ L, 10 * (G'.neighborFinset v).card < 3 * m)
      (fun _ h => let ⟨L, hL, hc⟩ := exists_subset_card_eq h
        ⟨L, mem_powersetCard.mpr ⟨subset_univ _, hc⟩,
          fun v hv => by simpa using (mem_filter.mp (hL hv)).2⟩)
      fun L hL => by
        have hLc := (mem_powersetCard.mp hL).2
        refine ((Nat.cast_le.mpr <| card_le_card fun G' hG' => mem_filter.mpr ⟨mem_univ _,
          show ({p ∈ L ×ˢ (univ \ L) | G'.Adj p.1 p.2}).card ≤ 3 * s * m / 10 from
            (Nat.le_div_iff_mul_le (by norm_num)).mpr <| by
              rw [mul_comm _ 10, card_filter, sum_product, mul_sum]
              exact (sum_le_sum (g := fun _ => 3 * m) fun v hv => (Nat.mul_le_mul_left 10 <| by
                  rw [← card_filter]; exact card_le_card fun u hu =>
                    (G'.mem_neighborFinset v u).mpr (mem_filter.mp hu).2).trans
                  ((mem_filter.mp hG').2 v hv).le).trans_eq (by simp [hLc]; ring)⟩).trans
          (card_bipartite_low_edges_le L (univ \ L) disjoint_sdiff _)).trans (s2_rpow2_le ?_)
        have : (10 : ℝ) * ((3 * s * m / 10 : ℕ) : ℝ) ≤ 3 * s * m := by
          exact_mod_cast Nat.mul_div_le (3 * s * m) 10
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hLc, Nat.cast_mul,
          Nat.cast_sub (by omega)]; dsimp only [E]
        nlinarith [show (8 : ℝ) * s ≤ m by exact_mod_cast (by omega : 8 * s ≤ m),
          show (q : ℝ) ≤ 2 * s by exact_mod_cast (by omega : q ≤ 2 * s),
          Nat.cast_nonneg (α := ℝ) s]).trans <| mul_le_mul_of_nonneg_right
      (le_trans (by simpa using Nat.cast_le (α := ℝ).mpr (hch m s)) <| pow_le_pow_right₀
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by omega)) (by positivity)
  have h2 : (({G' : SimpleGraph (Fin m) | k ≤ maxLowCodegMatch G'} : Finset _).card : ℝ) ≤
      ((m : ℝ) + 1) ^ (q + 1) * (2 : ℝ) ^ E := by
    let _ : DecidablePred fun p : Fin k → Fin 2 → Fin m =>
      Function.Injective fun q : Fin k × Fin 2 => p q.1 q.2 := Classical.decPred _
    refine (s2_card_cover_le {p : Fin k → Fin 2 → Fin m |
        Function.Injective fun q : Fin k × Fin 2 => p q.1 q.2}
      (fun G' => k ≤ maxLowCodegMatch G')
      (fun p G' => ∀ i, 50 * (G'.neighborFinset (p i 0) ∩ G'.neighborFinset (p i 1)).card ≤ m)
      (fun G' h => by
        obtain ⟨p₀, hinj₀, hlc₀, _⟩ := exists_maxLowCodegMatch G'
        refine ⟨fun i => p₀ (Fin.castLE h i), mem_filter.mpr ⟨mem_univ _, fun q₁ q₂ he => by
            obtain ⟨e1, e2⟩ := Prod.mk.inj (@hinj₀ (Fin.castLE h q₁.1, q₁.2)
              (Fin.castLE h q₂.1, q₂.2) he)
            exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val e1)) e2⟩, fun i => ?_⟩
        simpa [congrArg (fun d => (@Inter.inter _ (@instInter _ d)
          (G'.neighborFinset (p₀ (Fin.castLE h i) 0))
          (G'.neighborFinset (p₀ (Fin.castLE h i) 1))).card)
          (Subsingleton.elim _ (Classical.decEq _))] using (hlc₀ (Fin.castLE h i)).2)
      fun p hp => by
        have hinj := (mem_filter.mp hp).2
        have pinj {i₁ i₂ b₁ b₂} (h : p i₁ b₁ = p i₂ b₂) := Prod.mk.inj (@hinj (i₁, b₁) (i₂, b₂) h)
        let R : Finset (Fin m) := univ \ univ.image fun x : Fin k × Fin 2 => p x.1 x.2
        have hRc : R.card = m - 2 * k := by
          rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hinj]; simp [mul_comm]
        have hne (i b) (z : R) : p i b ≠ z.1 := fun h =>
          (mem_sdiff.mp z.2).2 (h ▸ mem_image_of_mem _ (mem_univ (i, b)))
        let blk (i) := s2_bipBlock (p i) (Subtype.val : R → _) (hne i)
        let eB (i) : Fin 2 × R ≃ blk i :=
          s2_bipEquiv (fun _ _ h => (pinj h).2) Subtype.val_injective (hne i)
        let gd (i) (g : blk i → Bool) :=
          ({z : R | g (eB i (0, z)) = true ∧ g (eB i (1, z)) = true} : Finset _).card ≤ m / 50
        let _ (i) : DecidablePred (gd i) := Classical.decPred _
        refine (s2_card_graph_blocks univ blk
          (fun i₁ _ i₂ _ hi => disjoint_left.mpr fun _ a1 a2 => hi <| by
            obtain ⟨q₁, _, rfl⟩ := mem_image.mp a1; obtain ⟨q₂, _, he⟩ := mem_image.mp a2
            exact ((mkSlot_mem_iff _ _).mp he).elim (fun h => (pinj h.1).1.symm)
              fun h => (hne i₂ q₂.1 q₁.2 h.1).elim)
          gd (fun _ => (2 : ℝ) ^ (m / 50) * ((7 : ℝ) / 8) ^ R.card)
          (fun i _ => by
            have hbc : (blk i).card = 2 * R.card := by simpa using (Fintype.card_congr (eB i)).symm
            let eqv : (blk i → Bool) ≃ (R → Bool × Bool) :=
              ⟨fun g z => (g (eB i (0, z)), g (eB i (1, z))),
               fun f e => if ((eB i).symm e).1 = 0 then (f ((eB i).symm e).2).1
                 else (f ((eB i).symm e).2).2,
               fun g => funext fun e => by
                 obtain ⟨⟨b, z⟩, rfl⟩ := (eB i).surjective e; fin_cases b <;> simp,
               fun _ => funext fun _ => by simp⟩
            rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquiv eqv (p := gd i)
                (q := fun f => ({z | (f z).1 = true ∧ (f z).2 = true} : Finset _).card ≤ m / 50)
                fun _ => Iff.rfl), Fintype.card_subtype, hbc, pow_mul, mul_assoc, ← mul_pow]
            exact (s2_card_tilted_le (α := R) (fun x : Bool × Bool => x.1 = true ∧ x.2 = true)
              (m / 50)).trans_eq (by simp [Fintype.sum_prod_type]; norm_num)) _
          fun G hG i _ => by
            have heq (b z) : (eB i (b, z)).1 = mkSlot (p i b) z.1 (hne i b z) := rfl
            simp only [gd, heq, simpleGraphSlotEquiv_mkSlot]
            exact (card_le_card_of_injOn Subtype.val (fun z hz => mem_inter.mpr
                ⟨(G.mem_neighborFinset ..).mpr (mem_filter.mp hz).2.1,
                 (G.mem_neighborFinset ..).mpr (mem_filter.mp hz).2.2⟩)
              Subtype.val_injective.injOn).trans ((Nat.le_div_iff_mul_le (by norm_num)).mpr
                (by linarith [(mem_filter.mp hG).2 i]))).trans ?_
        have hbase : (2 : ℝ) ^ (m / 50) * ((7 : ℝ) / 8) ^ R.card ≤ (2 : ℝ) ^ (-(m : ℝ) / 10) := by
          refine (mul_le_mul_of_nonneg_left (s2_pow_rpow2 (by norm_num)
            (rpow_le_of_pow_le (e := -(1 : ℝ) / 6) (k := 6) (by norm_num) (by norm_num)) _)
            (by positivity)).trans ?_
          rw [← rpow_natCast, ← rpow_add (by norm_num)]; refine s2_rpow2_le ?_
          have : (50 : ℝ) * ((m / 50 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 50
          have : (8 : ℝ) * k ≤ m := by exact_mod_cast (by omega : 8 * k ≤ m)
          rw [hRc, Nat.cast_sub (by omega)]; push_cast; linarith
        simp only [prod_const, card_univ, Fintype.card_fin]
        refine (mul_le_mul_of_nonneg_left (s2_pow_rpow2 (by positivity) hbase k)
          (by positivity)).trans ?_
        rw [← rpow_natCast, ← rpow_add (by norm_num)]; refine s2_rpow2_le ?_
        dsimp only [E]; nlinarith [mul_le_mul_of_nonneg_right
          (show (q : ℝ) ≤ 4 * k by exact_mod_cast (by omega : q ≤ 4 * k))
          (Nat.cast_nonneg (α := ℝ) m)]).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (card_filter_le _ _).trans <| by
      simp only [card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
      exact (Nat.pow_le_pow_left m.le_succ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine (Nat.cast_le (α := ℝ).mpr <| (card_le_card (t := ({G' | s ≤ (lowDegSet G').card} :
      Finset _) ∪ ({G' | k ≤ maxLowCodegMatch G'} : Finset _)) fun G' h => ?_).trans
    (card_union_le _ _)).trans (by rw [Nat.cast_add]; linarith)
  have : q ≤ (lowDegSet G').card + 2 * maxLowCodegMatch G' := (mem_filter.mp h).2
  simp only [s, mem_union, mem_filter, mem_univ, true_and]; dsimp only [k]; omega

open Finset Real in
private lemma gnp_nonpseudo_weighted_tail :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ Λ : ℝ, 0 < Λ → Λ ≤ 17 / 4 →
      let _ : DecidablePred (IsCentDense (W := Fin m)) := Classical.decPred _
      (∑ G' : SimpleGraph (Fin m),
        if ¬(IsCentDense G' ∧ 4500 * pseudoDefect G' ≤ m) then Λ ^ dStar G' else 0) ≤
        (2 : ℝ) ^ ((m.choose 2 : ℝ) - (m : ℝ) ^ 2 / 300000000) := by
  obtain ⟨m₁, hm₁⟩ := gnp_high_dStar_weighted_tail
  refine ⟨max m₁ (16 * 500000 ^ 2), fun m hm Λ hΛ0 hΛ => ?_⟩
  intro _; let _ : DecidableEq (SimpleGraph (Fin m)) := Classical.decEq _
  have hmb : 16 * 500000 ^ 2 ≤ m := (le_max_right _ _).trans hm
  have hmr : (16 : ℝ) * 500000 ^ 2 ≤ m := by exact_mod_cast hmb
  have hhalf {a b : ℝ} (h : a ≤ -1 + b) : (2 : ℝ) ^ a ≤ 1 / 2 * (2 : ℝ) ^ b := by
    rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num, ← rpow_add (by norm_num)]
    exact s2_rpow2_le h
  let q₀ := m / 4500 + 1
  let Bad (G' : SimpleGraph (Fin m)) := ¬(IsCentDense G' ∧ 4500 * pseudoDefect G' ≤ m)
  set E₁ : ℝ := (m.choose 2 : ℝ) - (m : ℝ) ^ 2 / 190000
  have hcard : ((univ.filter Bad).card : ℝ) ≤ (2 : ℝ) ^ E₁ := by
    have hc1 : (({G' : SimpleGraph (Fin m) | ¬IsCentDense G'} : Finset _).card : ℝ) ≤
        1 / 2 * (2 : ℝ) ^ E₁ := (card_not_isCentDense_le m).trans <| by
      rw [show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * (m : ℝ)) by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, ← rpow_natCast]; push_cast; rfl,
        ← rpow_add (by norm_num)]
      exact hhalf (by dsimp only [E₁]; nlinarith)
    have hc2 : (({G' : SimpleGraph (Fin m) | q₀ ≤ pseudoDefect G'} : Finset _).card : ℝ) ≤
        1 / 2 * (2 : ℝ) ^ E₁ := (card_pseudoDefect_ge_le (q := q₀) (by omega)).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s2_pow_rpow2 (by positivity)
        (s2_add_one_le_rpow (A := 500000) (by norm_num) hmb) _) (by norm_num))
        (by positivity)).trans <| by
        rw [show (2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) / (500000 : ℕ) * (q₀ + 1 : ℕ)) =
          (2 : ℝ) ^ (1 + (m : ℝ) / (500000 : ℕ) * (q₀ + 1 : ℕ)) by
          rw [rpow_add (by norm_num), rpow_one], ← rpow_add (by norm_num)]
        refine hhalf ?_; dsimp only [E₁]; push_cast
        nlinarith [show (m : ℝ) ≤ 4500 * q₀ by exact_mod_cast (by omega : m ≤ 4500 * q₀),
          show (q₀ : ℝ) + 1 ≤ m by exact_mod_cast (by omega : q₀ + 1 ≤ m)]
    refine (Nat.cast_le (α := ℝ).mpr <| (card_le_card (t := ({G' | ¬IsCentDense G'} : Finset _) ∪
      ({G' | q₀ ≤ pseudoDefect G'} : Finset _)) fun G' h => ?_).trans
      (card_union_le _ _)).trans (by rw [Nat.cast_add]; linarith)
    by_cases hc : IsCentDense G'
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        by have : ¬4500 * pseudoDefect G' ≤ m := fun h2 => (mem_filter.mp h).2 ⟨hc, h2⟩; omega⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hc⟩)
  set M₀ : ℝ := (23 : ℝ) / 11 * ((m : ℝ) ^ 2 / 500000)
  have hsplit : (∑ G' : SimpleGraph (Fin m), if Bad G' then Λ ^ dStar G' else 0) ≤
      (∑ G' : SimpleGraph (Fin m), if m ^ 2 ≤ 500000 * dStar G' then Λ ^ dStar G' else 0) +
      ∑ G' : SimpleGraph (Fin m), if Bad G' then (2 : ℝ) ^ M₀ else 0 := by
    rw [← sum_add_distrib]; refine sum_le_sum fun G' _ => ?_
    split_ifs with h1 h2
    · exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add]; refine (s2_pow_lambda_le hΛ0 hΛ _).trans (s2_rpow2_le ?_); dsimp only [M₀]
      linarith [show (500000 : ℝ) * dStar G' ≤ m ^ 2 by exact_mod_cast (not_le.mp h2).le]
    · positivity
    · norm_num
  have hlow : (∑ G' : SimpleGraph (Fin m), if Bad G' then (2 : ℝ) ^ M₀ else 0) ≤
      1 / 2 * (2 : ℝ) ^ ((m.choose 2 : ℝ) - (m : ℝ) ^ 2 / 300000000) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
      (by rw [← rpow_add (by norm_num)]; exact hhalf (by dsimp only [E₁, M₀]; nlinarith))
  linarith [(hm₁ m ((le_max_left _ _).trans hm) Λ hΛ0 hΛ).trans
    (hhalf (b := (m.choose 2 : ℝ) - (m : ℝ) ^ 2 / 300000000) (by nlinarith))]

open Finset in
private lemma s2_centDense_few_low {W : Type*} [Fintype W] [DecidableEq W] {G' : SimpleGraph W}
    (hcd : IsCentDense G') (U : Finset W) {k d : ℕ}
    (hU : Fintype.card W ≤ 100 * (U.card - (Fintype.card W / 100 + 1)))
    (hd : 3 * d ≤ k * (U.card - (Fintype.card W / 100 + 1))) (hk : 0 < k) :
    let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
    ({z | k * (G'.neighborFinset z ∩ U).card < d} : Finset W).card <
      Fintype.card W / 100 + 1 := by
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  by_contra hge; obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (not_lt.mp hge)
  have hUB : U.card - (Fintype.card W / 100 + 1) ≤ (U \ B).card := by
    have := card_sdiff_add_card_inter U B
    have := hBc ▸ card_le_card (inter_subset_right (s₁ := U) (s₂ := B)); omega
  have hgt := hcd B (U \ B) disjoint_sdiff (by omega) (by omega)
  have hub : k * ({p ∈ B ×ˢ (U \ B) | G'.Adj p.1 p.2}).card ≤ B.card * d := by
    rw [card_filter, sum_product, mul_sum]
    refine (sum_le_sum (g := fun _ => d) fun z hz => (Nat.mul_le_mul_left k ?_).trans
      (mem_filter.mp (hB hz)).2.le).trans (by simp)
    rw [← card_filter]; exact card_le_card fun u hu => mem_inter.mpr
      ⟨(G'.mem_neighborFinset ..).mpr (mem_filter.mp hu).2, (mem_sdiff.mp (mem_filter.mp hu).1).1⟩
  nlinarith [hd.trans (Nat.mul_le_mul_left k hUB), show 0 < B.card by omega]

open Finset in
private lemma s2_card_erase_comp_le {V : Type*} {G : SimpleGraph V}
    [Fintype (antiGallai G).ConnectedComponent] [DecidableEq (antiGallai G).ConnectedComponent]
    (K : Finset V) (C₀ : (antiGallai G).ConnectedComponent)
    (hother : ∀ C ≠ C₀, ∃ e : TriEdge G, (antiGallai G).connectedComponentMk e = C ∧
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ e.1 = s(a, b)) :
    (Finset.univ.erase C₀).card ≤ K.card.choose 2 := by
  let _ : DecidableEq V := Classical.decEq V
  rw [← card_powersetCard 2 K]
  exact s2_card_le_of_rel (fun C P => ∃ e : TriEdge G,
      (antiGallai G).connectedComponentMk e = C ∧ ∀ v, v ∈ P ↔ v ∈ e.1)
    (fun C hC => let ⟨e, heC, a, ha, b, hb, hab, he⟩ := hother C (ne_of_mem_erase hC)
      ⟨{a, b}, mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩,
        card_pair hab⟩, e, heC, fun _ => by simp [he]⟩)
    fun _ _ _ _ _ ⟨e₁, c₁, m₁⟩ ⟨e₂, c₂, m₂⟩ => by
      obtain ⟨a₁, b₁, _, v₁, g₁, _, _⟩ := e₁.2; obtain ⟨a₂, b₂, _, v₂, _, _, _⟩ := e₂.2
      have hm (u) (h : u ∈ s(a₁, b₁)) :=
        Sym2.mem_iff.mp (v₂ ▸ (m₂ u).mp ((m₁ u).mpr (v₁.symm ▸ h)))
      have := g₁.ne; refine c₁.symm.trans ((triEdge_comp_eq_of_val_eq ?_).trans c₂)
      rw [v₁, v₂, Sym2.eq_iff]
      rcases hm a₁ (Sym2.mem_mk_left ..) with rfl | rfl <;>
        rcases hm b₁ (Sym2.mem_mk_right ..) with rfl | rfl <;> tauto

open Finset in
private lemma supergraph_dStar_of_centDense {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Ext : Finset V)
    (hcd : IsCentDense (SimpleGraph.comap (Subtype.val : {x : V // x ∉ Ext} → V) G))
    (hm : 1000 ≤ Fintype.card {x : V // x ∉ Ext}) :
    let G' := SimpleGraph.comap (Subtype.val : {x : V // x ∉ Ext} → V) G
    ∃ (K : Finset V) (C₀ : (antiGallai G).ConnectedComponent),
      Ext ⊆ K ∧ K.card ≤ Ext.card + pseudoDefect G' ∧ ¬IsSplitComponent C₀ ∧
      (∀ x : V, x ∉ K → ∃ y z : V, y ∉ Ext ∧ z ∉ Ext ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) ∧
      (∀ (x y : V), x ∉ K → y ∉ K → ∀ e : TriEdge G, e.1 = s(x, y) →
        (antiGallai G).connectedComponentMk e = C₀) ∧
      (∀ C : (antiGallai G).ConnectedComponent, C ≠ C₀ →
        ∃ e : TriEdge G, (antiGallai G).connectedComponentMk e = C ∧
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ e.1 = s(a, b)) ∧
      dStar G ≤ 1 + K.card.choose 2 ∧ splitCount G ≤ K.card.choose 2 := by
  let W := {x : V // x ∉ Ext}
  let G' : SimpleGraph W := SimpleGraph.comap Subtype.val G
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have adj {u v} (h : v ∈ G'.neighborFinset u) : G.Adj u.1 v.1 := (G'.mem_neighborFinset u v).mp h
  set m := Fintype.card W with hmeq; set c := m / 100 + 1 with hceq
  have hcedge {X Y : Finset W} (hd : Disjoint X Y) (hX : m ≤ 100 * X.card) (hY : m ≤ 100 * Y.card) :
      ∃ a ∈ X, ∃ b ∈ Y, G'.Adj a b := by
    have : X.card * Y.card < 3 * ({p ∈ X ×ˢ Y | G'.Adj p.1 p.2}).card := hcd X Y hd hX hY
    obtain ⟨⟨a, b⟩, h⟩ := card_pos.mp (show 0 < ({p ∈ X ×ˢ Y | G'.Adj p.1 p.2}).card by
      have : 0 < X.card * Y.card := Nat.mul_pos (by omega) (by omega); omega)
    exact ⟨a, (mem_product.mp (mem_filter.mp h).1).1, b, (mem_product.mp (mem_filter.mp h).1).2,
      (mem_filter.mp h).2⟩
  have hcin {S : Finset W} (hS : 2 * c ≤ S.card) : ∃ a ∈ S, ∃ b ∈ S, G'.Adj a b := by
    obtain ⟨X, hXS, hXc⟩ := exists_subset_card_eq (show c ≤ S.card by omega)
    obtain ⟨Y, hYS, hYc⟩ := exists_subset_card_eq (s := S \ X)
      (by rw [card_sdiff_of_subset hXS]; omega : c ≤ _)
    obtain ⟨a, ha, b, hb, hab⟩ := hcedge (disjoint_sdiff.mono_right hYS) (by omega) (by omega)
    exact ⟨a, hXS ha, b, (mem_sdiff.mp (hYS hb)).1, hab⟩
  have hfew (U : Finset W) {k d : ℕ} (hU : m ≤ 100 * (U.card - c))
      (hd : 3 * d ≤ k * (U.card - c)) (hk : 0 < k) :
      ({z | k * (G'.neighborFinset z ∩ U).card < d} : Finset W).card < c :=
    s2_centDense_few_low hcd U (by rw [← hmeq, ← hceq]; exact hU)
      (by rw [← hmeq, ← hceq]; exact hd) hk
  have hlow : (lowDegSet G').card < c := by
    simpa [lowDegSet, ← hmeq] using hfew univ (k := 10) (d := 3 * m) (by rw [card_univ]; omega)
      (by rw [card_univ]; omega) (by norm_num)
  have hdeg {w : W} (hw : w ∉ lowDegSet G') : 3 * m ≤ 10 * (G'.neighborFinset w).card :=
    not_lt.mp fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨pM, hinjM, _, hmaxM⟩ := exists_maxLowCodegMatch G'
  let Mset : Finset W := univ.image fun q : Fin (maxLowCodegMatch G') × Fin 2 => pM q.1 q.2
  let K : Finset V := Ext ∪ (lowDegSet G' ∪ Mset).image Subtype.val
  have hKcard : K.card ≤ Ext.card + pseudoDefect G' :=
    (card_union_le _ _).trans <| Nat.add_le_add_left (card_image_le.trans <|
      (card_union_le _ _).trans <| by
        rw [card_image_of_injective _ hinjM]; simp [pseudoDefect, mul_comm]) _
  have hnl {w : W} (hw : w.1 ∉ K) : w ∉ lowDegSet G' := fun h =>
    hw (mem_union_right _ (mem_image_of_mem _ (mem_union_left _ h)))
  let _ (w : W) (C) : DecidablePred fun u : W =>
    ∃ e : TriEdge G, e.1 = s(w.1, u.1) ∧ (antiGallai G).connectedComponentMk e = C :=
    Classical.decPred _
  let uSet (w : W) (C) : Finset W := {u ∈ G'.neighborFinset w |
    ∃ e : TriEdge G, e.1 = s(w.1, u.1) ∧ (antiGallai G).connectedComponentMk e = C}
  have hsat {w C} (hw : w ∉ lowDegSet G') (huc : c ≤ (uSet w C).card) :
      28 * m ≤ 100 * (uSet w C).card := by
    have hrem : (G'.neighborFinset w \ uSet w C).card < c := by
      by_contra hge
      obtain ⟨u, hu, v, hv, hadj⟩ :=
        hcedge (X := uSet w C) (Y := G'.neighborFinset w \ uSet w C) disjoint_sdiff
          (by omega) (by omega)
      obtain ⟨huN, e₀, he₀, hC₀⟩ := mem_filter.mp hu; obtain ⟨hvN, hnv⟩ := mem_sdiff.mp hv
      exact hnv (mem_filter.mpr ⟨hvN, _, rfl,
        (s2_tri_comp_step (adj huN) hadj (adj hvN).symm he₀).trans hC₀⟩)
    rw [card_sdiff_of_subset (filter_subset _ _)] at hrem
    change (G'.neighborFinset w).card - (uSet w C).card < c at hrem
    have := hdeg hw; have : (uSet w C).card ≤ (G'.neighborFinset w).card := card_filter_le ..; omega
  have hglob {w C} (hw : w ∉ lowDegSet G') (huc : c ≤ (uSet w C).card) :
      ∃ B : Finset W, B.card < c ∧ ∀ z ∉ lowDegSet G', z ∉ B → 28 * m ≤ 100 * (uSet z C).card := by
    have := hsat hw huc
    refine ⟨({z | (G'.neighborFinset z ∩ uSet w C).card < 3 * c} : Finset W), by
        simpa using hfew (uSet w C) (k := 1) (d := 3 * c) (by omega) (by omega) (by norm_num),
      fun z hz1 hz2 => hsat hz1 ?_⟩
    have : 3 * c ≤ (G'.neighborFinset z ∩ uSet w C).card :=
      not_lt.mp fun h => hz2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have : ((G'.neighborFinset z ∩ uSet w C) \ uSet z C).card < 2 * c := by
      by_contra hge; obtain ⟨a, ha, b, hb, hab⟩ := hcin (not_lt.mp hge)
      obtain ⟨haI, hna⟩ := mem_sdiff.mp ha; obtain ⟨hza, haU⟩ := mem_inter.mp haI
      obtain ⟨hzb, hbU⟩ := mem_inter.mp (mem_sdiff.mp hb).1
      obtain ⟨hwa, e₀, he₀, hC₀⟩ := mem_filter.mp haU
      exact hna (mem_filter.mpr ⟨hza, _, Sym2.eq_swap,
        (s2_tri_comp_step (G := G) hab (adj hzb).symm (adj hza) rfl).trans <|
          (s2_tri_comp_step (adj hwa).symm (adj (mem_filter.mp hbU).1) hab.symm
            (he₀.trans Sym2.eq_swap)).trans hC₀⟩)
    have := card_sdiff_add_card_inter (G'.neighborFinset z ∩ uSet w C) (uSet z C)
    refine le_trans ?_ (card_le_card
      (inter_subset_right (s₁ := G'.neighborFinset z ∩ uSet w C))); omega
  have hmerge {w₁ w₂ C₁ C₂} (h1 : w₁ ∉ lowDegSet G') (c1 : c ≤ (uSet w₁ C₁).card)
      (h2 : w₂ ∉ lowDegSet G') (c2 : c ≤ (uSet w₂ C₂).card) : C₁ = C₂ := by
    obtain ⟨B₁, _, g1⟩ := hglob h1 c1; obtain ⟨B₂, _, g2⟩ := hglob h2 c2
    obtain ⟨r, hr⟩ := card_pos.mp (show 0 < (univ \ (lowDegSet G' ∪ B₁ ∪ B₂)).card by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have := (card_union_le (lowDegSet G' ∪ B₁) B₂).trans
        (Nat.add_le_add_right (card_union_le _ _) _); omega)
    simp only [mem_sdiff, mem_univ, mem_union, not_or, true_and] at hr
    have := g1 r hr.1.1 hr.1.2; have := g2 r hr.1.1 hr.2
    by_cases hi : Disjoint (uSet r C₁) (uSet r C₂)
    · obtain ⟨a, ha, b, hb, hab⟩ := hcedge hi (by omega) (by omega)
      obtain ⟨haN, e₁, he1, hc1⟩ := mem_filter.mp ha; obtain ⟨hbN, e₂, he2, hc2⟩ := mem_filter.mp hb
      exact ((s2_tri_comp_step (adj haN) hab (adj hbN).symm he1).trans hc1).symm.trans
        ((triEdge_comp_eq_of_val_eq he2.symm).trans hc2)
    · obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.mp hi
      obtain ⟨_, _, he1, hc1⟩ := mem_filter.mp hu1; obtain ⟨_, _, he2, hc2⟩ := mem_filter.mp hu2
      exact hc1.symm.trans ((triEdge_comp_eq_of_val_eq (he1.trans he2.symm)).trans hc2)
  obtain ⟨w₀, hw₀⟩ := card_pos.mp (show 0 < (univ \ lowDegSet G').card by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega)
  have hw0 : w₀ ∉ lowDegSet G' := (mem_sdiff.mp hw₀).2
  have := hdeg hw0
  let Sm : Finset W := {u | (G'.neighborFinset u ∩ G'.neighborFinset w₀).card < 2 * c}
  have : Sm.card < c := by
    simpa [Sm] using hfew _ (k := 1) (d := 2 * c) (by omega) (by omega) (by norm_num)
  obtain ⟨w₁, hw₁⟩ := card_pos.mp (show 0 < (G'.neighborFinset w₀ \ Sm).card by
    have := card_sdiff_add_card_inter (G'.neighborFinset w₀) Sm
    have := card_le_card (inter_subset_right (s₁ := G'.neighborFinset w₀) (s₂ := Sm)); omega)
  have hZ : 2 * c ≤ (G'.neighborFinset w₁ ∩ G'.neighborFinset w₀).card :=
    not_lt.mp fun h => (mem_sdiff.mp hw₁).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨w₂, hw₂, w₃, hw₃, h23⟩ := hcin hZ
  have h01 := adj (mem_sdiff.mp hw₁).1
  have h02 := adj (mem_inter.mp hw₂).2; have h12 := adj (mem_inter.mp hw₂).1
  have hns := not_isSplitComponent_of_k4 h01 h02 (adj (mem_inter.mp hw₃).2) h12
    (adj (mem_inter.mp hw₃).1) h23
  set C₀ :=
    (antiGallai G).connectedComponentMk (projTriArrow ⟨⟨(w₀.1, w₁.1), h01⟩, ⟨w₂.1, h02, h12⟩⟩)
  have hw0c : c ≤ (uSet w₀ C₀).card := (show c ≤ 2 * c by omega).trans <| hZ.trans <|
    card_le_card fun z hz => mem_filter.mpr ⟨(mem_inter.mp hz).2, _, rfl,
      s2_tri_comp_step h01 (adj (mem_inter.mp hz).1) (adj (mem_inter.mp hz).2).symm rfl⟩
  have hedge (x y : V) (hx : x ∉ K) (hy : y ∉ K) (e : TriEdge G) (he : e.1 = s(x, y)) :
      (antiGallai G).connectedComponentMk e = C₀ := by
    have hxy : G.Adj x y := by
      obtain ⟨a, b, _, hab, h, _, _⟩ := e.2
      rcases Sym2.eq_iff.mp (he.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h, h.symm]
    let wx : W := ⟨x, fun h => hx (mem_union_left _ h)⟩
    let wy : W := ⟨y, fun h => hy (mem_union_left _ h)⟩
    have hnm {u : W} (hu : u.1 ∉ K) : u ∉ Mset := fun h =>
      hu (mem_union_right _ (mem_image_of_mem _ (mem_union_right _ h)))
    have : m < 50 * (G'.neighborFinset wx ∩ G'.neighborFinset wy).card := not_le.mp fun hle =>
      hmaxM wx (hnm hx) wy (hnm hy) ⟨fun h => hxy.ne (congrArg Subtype.val h), by
        simpa [congrArg (fun d => (@Inter.inter _ (@instInter _ d) (G'.neighborFinset wx)
          (G'.neighborFinset wy)).card) (Subsingleton.elim (Classical.decEq _) _)] using hle⟩
    exact hmerge (hnl hx) ((show c ≤ (G'.neighborFinset wx ∩ G'.neighborFinset wy).card by
      omega).trans <| card_le_card fun z hz => mem_filter.mpr
      ⟨(mem_inter.mp hz).1, _, rfl, s2_tri_comp_step hxy (adj (mem_inter.mp hz).2)
        (adj (mem_inter.mp hz).1).symm he⟩) hw0 hw0c
  have hother (C : (antiGallai G).ConnectedComponent) (hC : C ≠ C₀) :
      ∃ e : TriEdge G, (antiGallai G).connectedComponentMk e = C ∧
        ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ e.1 = s(a, b) := by
    obtain ⟨e₀, rfl⟩ := C.exists_rep; obtain ⟨x, y, z, he₀, hxy, hyz, hzx⟩ := e₀.2
    have c12 : (antiGallai G).connectedComponentMk (mkTriEdge hxy hyz hzx) = _ :=
      triEdge_comp_eq_of_val_eq he₀.symm
    have c13 := s2_tri_comp_step hxy hyz hzx he₀
    have c23 := s2_tri_comp_step hxy.symm hzx.symm hyz.symm (he₀.trans Sym2.eq_swap)
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> by_cases hz : z ∈ K <;> first
      | exact ⟨_, c12, x, hx, y, hy, hxy.ne, rfl⟩ | exact ⟨_, c13, x, hx, z, hz, hzx.ne.symm, rfl⟩
      | exact ⟨_, c23, y, hy, z, hz, hyz.ne, rfl⟩
      | exact (hC (c12.symm.trans (hedge x y hx hy _ rfl))).elim
      | exact (hC (c13.symm.trans (hedge x z hx hz _ rfl))).elim
      | exact (hC (c23.symm.trans (hedge y z hy hz _ rfl))).elim
  let _ : Fintype (antiGallai G).ConnectedComponent := Fintype.ofFinite _
  let _ : DecidableEq (antiGallai G).ConnectedComponent := Classical.decEq _
  let _ : DecidablePred (IsSplitComponent (G := G)) := Classical.decPred _
  have hrem := s2_card_erase_comp_le K C₀ hother
  refine ⟨K, C₀, subset_union_left, hKcard, hns, fun x hx => ?_, hedge, hother, ?_, ?_⟩
  · let wx : W := ⟨x, fun h => hx (mem_union_left _ h)⟩
    have := hdeg (hnl (w := wx) hx)
    obtain ⟨y, hy, z, hz, hyz⟩ := hcin (S := G'.neighborFinset wx) (by omega)
    exact ⟨y.1, z.1, y.2, z.2, adj hy, hyz, (adj hz).symm⟩
  · unfold dStar; rw [Nat.card_eq_fintype_card, ← card_univ]
    linarith [card_erase_add_one (mem_univ C₀)]
  · unfold splitCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (card_le_card fun _ h => mem_erase.mpr
      ⟨by rintro rfl; exact hns (mem_filter.mp h).2, mem_univ _⟩).trans hrem

/-! ### Prescribed-parity bijection, labeled partition function, and isolated-triangle term -/

private lemma s3_two_mul_choose_two (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd

private lemma s3_choose_two_real (a : ℕ) : 2 * (a.choose 2 : ℝ) = a * (a - 1) := by
  rcases a with _ | a
  · simp
  · have h := congrArg (Nat.cast (R := ℝ)) (s3_two_mul_choose_two (a + 1))
    push_cast at h ⊢; linarith

private lemma s3_choose_two_le_sq (a : ℕ) : (a.choose 2 : ℝ) ≤ (a : ℝ) ^ 2 / 2 := by
  nlinarith [s3_choose_two_real a, Nat.cast_nonneg (α := ℝ) a]

private lemma s3_rpow_le {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private lemma s3_rpow_add (a b : ℝ) : (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
  (Real.rpow_add (by norm_num) a b).symm

private lemma s3_rpow_pow (e : ℝ) (k : ℕ) : ((2 : ℝ) ^ e) ^ k = (2 : ℝ) ^ (e * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

private lemma s3_pow_le_rpow {Λ : ℝ} (h0 : 0 ≤ Λ) (hΛ : Λ ≤ 17 / 4) (a : ℕ) :
    Λ ^ a ≤ (2 : ℝ) ^ ((23 : ℝ) / 11 * a) :=
  (pow_le_pow_left₀ h0 (hΛ.trans seventeen_div_four_le_rpow) a).trans_eq (s3_rpow_pow _ a)

private lemma s3_add_one_le_rpow {m : ℕ} (hm : 16 * 2000 ^ 2 ≤ m) :
    (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((m : ℝ) / 2000) :=
  (nat_add_one_le_two_pow_div (A := 2000) (by norm_num) hm).trans <| by
    rw [← Real.rpow_natCast]
    exact s3_rpow_le ((le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast m.div_mul_le_self 2000))

private lemma s3_rpow_le_quarter {e t : ℝ} (h : e ≤ -2 + t) : (2 : ℝ) ^ e ≤ 1 / 4 * (2 : ℝ) ^ t :=
  by
  rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, s3_rpow_add]; exact s3_rpow_le h

private lemma s3_zpow_inv {α β : Type*} (f : Equiv.Perm α) (φ : α → β) (h : ∀ x, φ (f x) = φ x)
    (j : ℤ) (x : α) : φ ((f ^ j) x) = φ x := by
  induction j with
  | zero => rfl
  | succ _ ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.coe_mul, Function.comp_apply, h, ih]
  | pred _ ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.coe_mul,
      Function.comp_apply, ← h (f⁻¹ _), Equiv.Perm.inv_def, Equiv.apply_symm_apply, ih]

open Finset in
private lemma s3_bound_all {f g : ℕ → ℝ} {N n₀ : ℕ} {B : ℝ} (hB : 0 < B)
    (hg : ∀ k ≥ n₀, 0 < g k) (hl : ∀ k ≥ N, f k ≤ B * g k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≥ n₀, f k ≤ C * g k := by
  let S : Finset ℝ := insert B ((range N).image fun k => f k / g k)
  refine ⟨S.max' ⟨B, mem_insert_self B _⟩, hB.trans_le (le_max' S B (mem_insert_self B _)),
    fun k hk => if h : k < N then (div_le_iff₀ (hg k hk)).mp
      (le_max' S _ (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr h))))
    else (hl k (not_lt.mp h)).trans
      (mul_le_mul_of_nonneg_right (le_max' S B (mem_insert_self B _)) (hg k hk).le)⟩

private lemma s3_uv_pow_le {V : Type*} [Finite V] (G : SimpleGraph V) {u v Λ : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hΛ : max u (u * v) ≤ Λ) :
    u ^ dStar G * v ^ splitCount G ≤ Λ ^ dStar G := by
  have hd := Nat.sub_add_cancel (dTot_eq_dStar_add_splitCount G).2
  have h1 := (le_max_left _ _).trans hΛ
  rw [← hd, pow_add, pow_add, mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ hu h1 _)
    (pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans hΛ) _)
    (by positivity) (pow_nonneg (hu.trans h1) _)

private def s3_antiGallaiComapHom {W V : Type*} (f : W → V) (G : SimpleGraph V) :
    antiGallai (G.comap f) →g antiGallai G where
  toFun e := ⟨e.1.map f, let ⟨a, b, c, h, x, y, z⟩ := e.2; ⟨f a, f b, f c, h ▸ rfl, x, y, z⟩⟩
  map_rel' := fun {d₁ d₂} ⟨_, a, b, c, h1, h2, x, y, z⟩ => ⟨fun he => by
      have hv : d₁.1.map f = d₂.1.map f := Subtype.ext_iff.mp he; rw [h1, h2] at hv
      exact (Sym2.eq_iff.mp hv).elim (fun h => G.ne_of_adj y h.2) fun h => G.ne_of_adj z h.1.symm,
    f a, f b, f c, by change d₁.1.map f = _; rw [h1]; rfl,
    by change d₂.1.map f = _; rw [h2]; rfl, x, y, z⟩

open Finset in
private noncomputable def s3_maxMatch {W : Type*} [Fintype W] (R : W → W → Prop) : ℕ :=
  let P (k : ℕ) := ∃ p : Fin k → Fin 2 → W,
    Function.Injective (fun q : Fin k × Fin 2 => p q.1 q.2) ∧ ∀ i, R (p i 0) (p i 1)
  let _ := Classical.decPred P
  ((range (Fintype.card W + 1)).filter P).max'
    ⟨0, mem_filter.mpr ⟨by simp, Fin.elim0, fun q => q.1.elim0, fun i => i.elim0⟩⟩

open Finset in
private lemma s3_maxMatch_eq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] (e : W₁ ≃ W₂)
    {R₁ : W₁ → W₁ → Prop} {R₂ : W₂ → W₂ → Prop} (hR : ∀ x y, R₂ x y ↔ R₁ (e.symm x) (e.symm y)) :
    s3_maxMatch R₂ = s3_maxMatch R₁ := by
  let _ := Classical.decPred fun k : ℕ => ∃ p : Fin k → Fin 2 → W₁,
    Function.Injective (fun q : Fin k × Fin 2 => p q.1 q.2) ∧ ∀ i, R₁ (p i 0) (p i 1)
  let _ := Classical.decPred fun k : ℕ => ∃ p : Fin k → Fin 2 → W₂,
    Function.Injective (fun q : Fin k × Fin 2 => p q.1 q.2) ∧ ∀ i, R₂ (p i 0) (p i 1)
  have heq : ((range (Fintype.card W₂ + 1)).filter fun k => ∃ p : Fin k → Fin 2 → W₂,
      Function.Injective (fun q : Fin k × Fin 2 => p q.1 q.2) ∧ ∀ i, R₂ (p i 0) (p i 1)) =
    ((range (Fintype.card W₁ + 1)).filter fun k => ∃ p : Fin k → Fin 2 → W₁,
      Function.Injective (fun q : Fin k × Fin 2 => p q.1 q.2) ∧ ∀ i, R₁ (p i 0) (p i 1)) := by
    ext k; simp only [mem_filter, mem_range, Fintype.card_congr e]
    exact and_congr_right' ⟨fun ⟨p, hi, hp⟩ => ⟨fun i b => e.symm (p i b),
      fun _ _ h => hi (e.symm.injective h), fun i => (hR _ _).mp (hp i)⟩,
      fun ⟨p, hi, hp⟩ => ⟨fun i b => e (p i b), fun _ _ h => hi (e.injective h),
        fun i => (hR _ _).mpr (by simpa using hp i)⟩⟩
  dsimp only [s3_maxMatch]; congr 1

private lemma s3_card_lt_pairs {n : ℕ} (A : Finset (Fin n)) :
    Fintype.card {q : A × A // q.1.1 < q.2.1} = A.card.choose 2 := by
  let o := A.orderIsoOfFin rfl
  simpa only [card_edgeSlot] using Fintype.card_congr (β := EdgeSlot A.card)
    ⟨fun q => ⟨(o.symm q.1.1, o.symm q.1.2), o.symm.lt_iff_lt.mpr q.2⟩,
     fun q => ⟨(o q.1.1, o q.1.2), o.lt_iff_lt.mpr q.2⟩,
     fun _ => by ext <;> simp, fun _ => by ext <;> simp⟩

open Finset in
private lemma s3_sum_deg_zmod2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x : V, (G.degree x : ZMod 2)) = 0 := by
  let e := Fintype.equivFin V
  have hsub : (∑ p : V × V with ¬e p.1 < e p.2, if G.Adj p.1 p.2 then (1 : ZMod 2) else 0) =
      ∑ p : V × V with e p.2 < e p.1, if G.Adj p.1 p.2 then 1 else 0 :=
    (sum_subset (fun _ h => by simpa using not_lt_of_gt (mem_filter.mp h).2) fun p h1 h2 => if_neg
      fun ha => G.ne_of_adj ha <| e.injective <| le_antisymm
        (not_lt.mp fun h => h2 (mem_filter.mpr ⟨mem_univ p, h⟩))
        (not_lt.mp (mem_filter.mp h1).2)).symm
  rw [show (∑ x, (G.degree x : ZMod 2)) = ∑ p : V × V, if G.Adj p.1 p.2 then 1 else 0 by
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun x _ => ?_
      rw [← G.card_neighborFinset_eq_degree, sum_boole]; congr 2; ext; simp,
    ← sum_filter_add_sum_filter_not _ (fun p : V × V => e p.1 < e p.2), hsub,
    show (∑ p : V × V with e p.2 < e p.1, if G.Adj p.1 p.2 then (1 : ZMod 2) else 0) =
      ∑ p with e p.1 < e p.2, if G.Adj p.1 p.2 then 1 else 0 from
      sum_equiv (Equiv.prodComm V V) (by simp) fun p _ => if_congr (G.adj_comm p.1 p.2) rfl rfl,
    zmod2_add_self]

open Finset in
private lemma s3_compl_deg_zmod2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (w : {x : V // x ≠ v₀}) :
    let G' := G.comap (Subtype.val : {x : V // x ≠ v₀} → V)
    let _ := Classical.decRel G'.Adj
    (G.degree w.1 : ZMod 2) = (G'.degree w : ZMod 2) + if G.Adj v₀ w.1 then 1 else 0 := by
  intro G' _
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset w.1 =
      (G'.neighborFinset w).map (.subtype _) ∪ if G.Adj v₀ w.1 then {v₀} else ∅ by
      ext u; by_cases hu : u = v₀
      · subst hu; by_cases ha : G.Adj u w.1 <;> simp [ha, G.adj_comm]
      · split_ifs <;> simp [G', hu],
    card_union_of_disjoint (by split_ifs <;> simp), card_map, G'.card_neighborFinset_eq_degree,
    Nat.cast_add]; split_ifs <;> simp

open Finset in
private noncomputable def parityGraphEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (p : V → ZMod 2) (hp : ∑ x : V, p x = 0) :
    {G : SimpleGraph V // ∀ x : V, ((Set.ncard (G.neighborSet x) : ℕ) : ZMod 2) = p x} ≃
      SimpleGraph {x : V // x ≠ v₀} where
  toFun G := SimpleGraph.comap Subtype.val G.1
  invFun G' := let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
    let star (w : {x : V // x ≠ v₀}) : Prop := p w.1 + (G'.degree w : ZMod 2) = 1
    let _ : DecidablePred star := Classical.decPred star
    let adj (x y : V) : Prop := if hx : x = v₀ then (if hy : y = v₀ then False else star ⟨y, hy⟩)
      else if hy : y = v₀ then star ⟨x, hx⟩
      else G'.Adj ⟨x, hx⟩ ⟨y, hy⟩
    let G : SimpleGraph V := ⟨adj, ⟨fun x y h => by
        dsimp only [adj] at h ⊢
        by_cases hx : x = v₀ <;> by_cases hy : y = v₀ <;> simp_all [G'.adj_comm]⟩,
       ⟨fun x h => by by_cases hx : x = v₀ <;> simp_all [adj]⟩⟩
    ⟨G, fun x => by
      let _ := Classical.decRel G.Adj
      have hw (w : {u : V // u ≠ v₀}) : (G.degree w.1 : ZMod 2) = p w.1 := by
        let _ := Classical.decRel (G.comap (Subtype.val : {u // u ≠ v₀} → V)).Adj
        have hd : (G.comap (Subtype.val : {u // u ≠ v₀} → V)).degree w = G'.degree w := by
          simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext ⟨u, hu⟩; simp [G, adj, w.2, hu]
        rw [s3_compl_deg_zmod2 G v₀ w, hd,
          if_congr (show G.Adj v₀ w.1 ↔ star w by simp [G, adj, w.2]) rfl rfl]
        dsimp only [star]
        rcases zmod2_eq_zero_or_one (p w.1) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (G'.degree w : ZMod 2) with h2 | h2 <;>
          simp [h1, h2, zmod2_add_self]
      rw [← G.coe_neighborFinset x, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
      by_cases hx : x = v₀
      · subst hx
        have h1 := (add_sum_erase _ (fun u => (G.degree u : ZMod 2)) (mem_univ x)).trans
          (s3_sum_deg_zmod2 G)
        rw [sum_congr rfl fun u hu => hw ⟨u, ne_of_mem_erase hu⟩,
          ← (add_sum_erase _ p (mem_univ x)).trans hp] at h1
        exact add_right_cancel h1
      · exact hw ⟨x, hx⟩⟩
  left_inv := fun ⟨G, hG⟩ => Subtype.ext <| by
    let _ := Classical.decRel G.Adj
    let G' := G.comap (Subtype.val : {x : V // x ≠ v₀} → V)
    let _ := Classical.decRel G'.Adj
    have hst (w : {x : V // x ≠ v₀}) : p w.1 + (G'.degree w : ZMod 2) = 1 ↔ G.Adj v₀ w.1 := by
      rw [← hG w.1, ← G.coe_neighborFinset w.1, Set.ncard_coe_finset,
        G.card_neighborFinset_eq_degree, s3_compl_deg_zmod2 G v₀ w, add_right_comm,
        zmod2_add_self, zero_add]
      by_cases ha : G.Adj v₀ w.1 <;> simp [ha]
    ext x y; dsimp only; by_cases hx : x = v₀ <;> by_cases hy : y = v₀
    · subst hx hy; simp
    · subst hx; simp only [↓reduceDIte, hy]; convert hst ⟨y, hy⟩
    · subst hy; simp only [hx, ↓reduceDIte, G.adj_comm x y]; convert hst ⟨x, hx⟩
    · simp [hx, hy]
  right_inv G' := by ext ⟨x, hx⟩ ⟨y, hy⟩; simp [hx, hy]

private lemma card_compl_singleton_fin {n : ℕ} (v₀ : Fin n) :
    Fintype.card {x : Fin n // x ≠ v₀} = n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private noncomputable def s3_eulerianEquiv {n m : ℕ} (v₀ : Fin n) (eW : {x // x ≠ v₀} ≃ Fin m) :
    {G : SimpleGraph (Fin n) // IsEulerian G} ≃ SimpleGraph (Fin m) :=
  ((Equiv.subtypeEquivRight fun _ => forall_congr' fun _ =>
    (zmod2_natCast_eq_zero_iff _).symm).trans (parityGraphEquiv v₀ 0 (by simp))).trans
    ⟨SimpleGraph.comap eW.symm, SimpleGraph.comap eW, fun _ => by ext; simp, fun _ => by ext; simp⟩

private lemma s3_card_labeled_eulerian (n : ℕ) (hn : 1 ≤ n) :
    let _ := Classical.decPred (IsEulerian (V := Fin n))
    ({G : SimpleGraph (Fin n) | IsEulerian G} : Finset _).card = 2 ^ (n - 1).choose 2 := by
  intro _; rw [← Fintype.card_subtype, ← card_simpleGraph_fin (n - 1)]
  exact Fintype.card_congr (s3_eulerianEquiv ⟨0, hn⟩
    (Fintype.equivFinOfCardEq (card_compl_singleton_fin _)))

open Finset in
private lemma s3_isCentDense_comap {A B : Type*} [Fintype A] [Fintype B]
    (f : A ≃ B) {H : SimpleGraph A} (hH : IsCentDense H) : IsCentDense (H.comap f.symm) := by
  intro X Y hd hX hY
  let _ := Classical.decRel H.Adj; let _ := Classical.decRel (H.comap f.symm).Adj
  have h := hH (X.map f.symm.toEmbedding) (Y.map f.symm.toEmbedding) (by simpa)
    (by simpa [Fintype.card_congr f]) (by simpa [Fintype.card_congr f])
  simpa only [card_map, card_filter, sum_product, sum_map, Function.Embedding.coeFn_mk,
    SimpleGraph.comap_adj] using h

open Finset in
private lemma isCentDense_and_defect_map {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (G₁ : SimpleGraph W₁) :
    (IsCentDense (SimpleGraph.comap e.symm G₁) ↔ IsCentDense G₁) ∧
      pseudoDefect (SimpleGraph.comap e.symm G₁) = pseudoDefect G₁ := by
  set G₂ := SimpleGraph.comap e.symm G₁
  let _ := Classical.decRel G₁.Adj; let _ := Classical.decRel G₂.Adj
  let _ := Classical.decEq W₁; let _ := Classical.decEq W₂
  have hmap (x : W₂) : (G₂.neighborFinset x).map e.symm.toEmbedding =
      G₁.neighborFinset (e.symm x) := by ext a; simp [G₂]
  have hnb (x) : (G₂.neighborFinset x).card = (G₁.neighborFinset (e.symm x)).card := by
    rw [← hmap, card_map]
  have hld : (lowDegSet G₂).card = (lowDegSet G₁).card := card_equiv e.symm fun x => by
    simp only [lowDegSet, mem_filter, mem_univ, true_and, Fintype.card_congr e]
    convert Iff.rfl using 3; exact (hnb x).symm
  have hmc : maxLowCodegMatch G₂ = maxLowCodegMatch G₁ := by
    change s3_maxMatch (IsLowCodeg G₂) = s3_maxMatch (IsLowCodeg G₁)
    refine s3_maxMatch_eq e fun x y => ?_
    simp only [IsLowCodeg, ne_eq, e.symm.injective.ne_iff, Fintype.card_congr e]
    exact and_congr_right' (by
      convert Iff.rfl using 3; rw [← hmap x, ← hmap y, ← map_inter, card_map])
  refine ⟨⟨fun h => ?_, s3_isCentDense_comap e⟩, by simp [pseudoDefect, hld, hmc]⟩
  have h' := s3_isCentDense_comap e.symm h
  rwa [show G₂.comap e.symm.symm = G₁ by ext; simp [G₂]] at h'

open Finset in
private lemma s3_defect_band_le {m k : ℕ} (hm : 16 * 2000 ^ 2 ≤ m)
    {Λ : ℝ} (hΛ0 : 0 < Λ) (hΛ : Λ ≤ 17 / 4) :
    let _ := Classical.decPred (IsCentDense (W := Fin m))
    (∑ G' : SimpleGraph (Fin m),
      if IsCentDense G' ∧ 1 ≤ pseudoDefect G' ∧ 4500 * pseudoDefect G' ≤ m then
        Λ ^ (1 + (k + 1 + pseudoDefect G').choose 2) else 0) ≤
      (2 : ℝ) ^ ((m.choose 2 : ℝ) + 11 / 10 * ((k : ℝ) + 1) ^ 2 - m / 60) := by
  intro _; have hmr : (16 : ℝ) * 2000 ^ 2 ≤ m := by exact_mod_cast hm
  have hml := s3_add_one_le_rpow hm
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := Icc 1 (m / 4500)) (g := pseudoDefect) fun _ h
    => let ⟨_, h1, h2⟩ := (mem_filter.mp h).2; mem_Icc.mpr ⟨h1, by omega⟩]
  set E := (m.choose 2 : ℝ) + 11 / 10 * ((k : ℝ) + 1) ^ 2 - m / 55
  refine ((sum_le_sum fun q hq => show _ ≤ (2 : ℝ) ^ E from ?_).trans
    (show _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2000) * (2 : ℝ) ^ E by
      rw [sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right (le_trans ?_ hml) (by
        positivity)
      rw [Nat.card_Icc]; exact_mod_cast (show m / 4500 + 1 - 1 ≤ m + 1 by omega))).trans
    (by rw [s3_rpow_add]; exact s3_rpow_le (by dsimp [E]; linarith))
  obtain ⟨hq1, hq2⟩ := mem_Icc.mp hq
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqr : (4500 : ℝ) * q ≤ m := by exact_mod_cast show 4500 * q ≤ m by omega
  rw [sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2], sum_const, nsmul_eq_mul]
  have hch := s3_choose_two_le_sq (k + 1 + q); push_cast at hch
  refine (mul_le_mul (((Nat.cast_le.mpr (card_le_card fun G' h => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp h).2.ge⟩)).trans (card_pseudoDefect_ge_le (by omega))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hml _).trans_eq (s3_rpow_pow _ _)) zero_le_two)
        (by positivity)))
    ((s3_pow_le_rpow hΛ0.le hΛ _).trans (s3_rpow_le
      (show _ ≤ 3 + (11 : ℝ) / 10 * (k + 1) ^ 2 + 22 * (q : ℝ) ^ 2 by
        push_cast; nlinarith [sq_nonneg ((k : ℝ) + 1 - 20 * q)])))
    (by positivity) (by positivity)).trans ?_
  rw [show (2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2000 * ↑(q + 1)) = (2 : ℝ) ^ (1 + (m : ℝ) / 2000 * (q +
    1))
    by rw [← s3_rpow_add, Real.rpow_one, Nat.cast_add, Nat.cast_one], s3_rpow_add, s3_rpow_add]
  exact s3_rpow_le (by dsimp [E]; nlinarith)

open Finset in
private lemma labeled_eulerian_obs_approx :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (F : SimpleGraph (Fin n) → ℝ) {Λ L δ : ℝ},
      1 ≤ Λ → Λ ≤ 17 / 4 → 0 ≤ L → L ≤ 17 / 4 → 0 ≤ δ →
      (∀ G, IsEulerian G → 0 ≤ F G ∧ F G ≤ Λ ^ dStar G) →
      (∀ (G : SimpleGraph (Fin n)) (K : Finset (Fin n)), IsEulerian G → K.card ≤ 1 →
        dStar G = 1 → splitCount G = 0 →
        (∀ y ∉ K, ∃ u w : Fin n, u ≠ w ∧ u ≠ y ∧ G.Adj y u ∧ G.Adj y w ∧ G.Adj u w) →
        |F G - L| ≤ δ) →
      let _ : DecidablePred (IsEulerian (V := Fin n)) := Classical.decPred _
      |(2 : ℝ) ^ (-((n - 1).choose 2 : ℝ)) *
          (∑ G ∈ Finset.univ.filter (IsEulerian (V := Fin n)), F G) - L| ≤
        δ + (2 : ℝ) ^ (-(n : ℝ) / 70) := by
  obtain ⟨m₀, hm₀⟩ := gnp_nonpseudo_weighted_tail
  refine ⟨max (m₀ + 2) 400000002, fun n hn F {Λ L δ} hΛ1 hΛ hL0 hL hδ0 hFb hFtyp => ?_⟩
  intro _; set m := n - 1
  have hm5 : 16 * 2000 ^ 2 ≤ m := by omega
  have hmr : (400000000 : ℝ) ≤ m := by exact_mod_cast (show 400000000 ≤ m by omega)
  have hnr : (n : ℝ) = m + 1 := by exact_mod_cast (show n = m + 1 by omega)
  let v₀ : Fin n := ⟨0, by omega⟩
  let eW : {x // x ≠ v₀} ≃ Fin m := Fintype.equivFinOfCardEq (card_compl_singleton_fin v₀)
  let eW' : {x // x ∉ ({v₀} : Finset _)} ≃ Fin m :=
    (Equiv.subtypeEquivRight fun _ => notMem_singleton).trans eW
  let eEu := s3_eulerianEquiv v₀ eW
  let _ := Classical.decPred (IsCentDense (W := Fin m))
  let ps (H : SimpleGraph (Fin m)) := IsCentDense H ∧ 4500 * pseudoDefect H ≤ m
  have hpt (H : SimpleGraph (Fin m)) : |F (eEu.symm H).1 - L| ≤ δ +
      ((if IsCentDense H ∧ 1 ≤ pseudoDefect H ∧ 4500 * pseudoDefect H ≤ m then
          Λ ^ (1 + (0 + 1 + pseudoDefect H).choose 2) else 0) +
       (if 1 ≤ pseudoDefect H then L else 0) +
       (2 : ℝ) ^ ((23 : ℝ) / 22 * m) * if ¬ps H then Λ ^ dStar H else 0) := by
    set G := (eEu.symm H).1; have hFG := hFb G (eEu.symm H).2
    have hpar : G.comap (Subtype.val : {x // x ≠ v₀} → Fin n) = H.comap eW :=
      (parityGraphEquiv v₀ 0 (by simp)).apply_symm_apply _
    by_cases hps : ps H
    · have hco : G.comap (Subtype.val : {x // x ∉ ({v₀} : Finset _)} → Fin n) =
          H.comap eW'.symm.symm := by
        ext x y; exact Iff.of_eq <| congrFun (congrFun (congrArg SimpleGraph.Adj hpar)
          ⟨x.1, notMem_singleton.mp x.2⟩) ⟨y.1, notMem_singleton.mp y.2⟩
      have htr := isCentDense_and_defect_map eW'.symm H
      obtain ⟨K, C₀, _, hKc, _, htri, _, _, hdS, hsp⟩ := supergraph_dStar_of_centDense G {v₀}
        (hco ▸ htr.1.mpr hps.1) (by rw [Fintype.card_congr eW', Fintype.card_fin]; omega)
      rw [card_singleton, hco, htr.2] at hKc
      by_cases hq1 : 1 ≤ pseudoDefect H
      · simp only [ps, hps.1, hq1, hps.2, and_self, not_true_eq_false, ↓reduceIte, mul_zero]
        have := hFG.2.trans (pow_le_pow_right₀ hΛ1
          (hdS.trans (Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) 1)))
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · have : K.card.choose 2 = 0 := by
          rcases (show K.card = 0 ∨ K.card = 1 by omega) with h | h <;> simp [h]
        refine (hFtyp G K (eEu.symm H).2 (by omega)
          (le_antisymm (by omega) (@Nat.card_pos _ ⟨C₀⟩ inferInstance)) (by omega) fun y hy =>
            let ⟨u, w, _, _, a, b, c⟩ := htri y hy
            ⟨u, w, G.ne_of_adj b, (G.ne_of_adj a).symm, a, c.symm, b⟩).trans
          (le_add_of_nonneg_right ?_)
        simp only [ps, hps, hq1, false_and, and_false, ↓reduceIte]; positivity
    · have hdel := dStar_le_induce_compl_singleton_add G v₀
      rw [Fintype.card_fin, dStar_of_iso (G := G.induce {x | x ≠ v₀}) (H := H)
        ⟨eW, (Iff.of_eq <| congrFun (congrFun (congrArg SimpleGraph.Adj hpar) _) _).symm⟩] at hdel
      have hM : max (F G) L ≤ (2 : ℝ) ^ ((23 : ℝ) / 22 * m) * Λ ^ dStar H := max_le
        ((hFG.2.trans (pow_le_pow_right₀ hΛ1 (show dStar G ≤ m / 2 + dStar H by omega))).trans <| by
          rw [pow_add]; refine mul_le_mul_of_nonneg_right ((s3_pow_le_rpow (by positivity) hΛ
            _).trans (s3_rpow_le ?_)) (by positivity)
          linarith [show (2 : ℝ) * (m / 2 : ℕ) ≤ m by exact_mod_cast m.mul_div_le 2])
        ((show L ≤ (2 : ℝ) ^ (3 : ℝ) * 1 by norm_num; linarith).trans (mul_le_mul
          (s3_rpow_le (by linarith)) (one_le_pow₀ hΛ1) (by norm_num) (by positivity)))
      simp only [show ¬(IsCentDense H ∧ 1 ≤ pseudoDefect H ∧ 4500 * pseudoDefect H ≤ m) from
        fun h => hps ⟨h.1, h.2.2⟩, hps, not_false_eq_true, ↓reduceIte, zero_add]
      have : (0 : ℝ) ≤ if 1 ≤ pseudoDefect H then L else 0 := by split_ifs <;> positivity
      exact abs_sub_le_iff.mpr ⟨by linarith [le_max_left (F G) L],
        by linarith [le_max_right (F G) L]⟩
  set E := (m.choose 2 : ℝ) - n / 70
  have hb1 := (s3_defect_band_le (k := 0) hm5 (by positivity) hΛ).trans
    (s3_rpow_le_quarter (t := E) (by dsimp [E]; linarith))
  have hb2 : (∑ H : SimpleGraph (Fin m), if 1 ≤ pseudoDefect H then L else 0) ≤
      1 / 4 * (2 : ℝ) ^ E := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine ((mul_le_mul_of_nonneg_left
      (by simpa using card_pseudoDefect_ge_le (m := m) (q := 1) (by omega)) hL0).trans
      (show _ ≤ (2 : ℝ) ^ (4 : ℝ) * ((2 : ℝ) ^ ((m : ℝ) / 2000)) ^ 2 * _ by
        rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul
          (show L * 2 ≤ (2 : ℝ) ^ (4 : ℝ) by norm_num; linarith)
          (pow_le_pow_left₀ (by positivity) (s3_add_one_le_rpow hm5) 2)
          (by positivity) (by positivity)) (by positivity))).trans
      (by rw [s3_rpow_pow, Nat.cast_ofNat, s3_rpow_add, s3_rpow_add]
          exact s3_rpow_le_quarter (by dsimp [E]; linarith))
  have hb3 : (2 : ℝ) ^ ((23 : ℝ) / 22 * m) * (∑ H, if ¬ps H then Λ ^ dStar H else 0) ≤
      1 / 4 * (2 : ℝ) ^ E :=
    (mul_le_mul_of_nonneg_left (hm₀ m (by omega) Λ (by positivity) hΛ) (by positivity)).trans <| by
      rw [s3_rpow_add]; refine s3_rpow_le_quarter ?_
      have := mul_le_mul_of_nonneg_right hmr (Nat.cast_nonneg m); dsimp [E]; linarith [sq (m : ℝ)]
  have hs := sum_le_sum fun H (_ : H ∈ univ) => hpt H
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, card_simpleGraph_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at hs
  have heq : (∑ G with IsEulerian G, (F G - L)) = ∑ H, (F (eEu.symm H).1 - L) :=
    (sum_subtype _ (by simp) fun G => F G - L).trans
      (Fintype.sum_equiv eEu _ (fun H => F (eEu.symm H).1 - L) fun _ => by simp)
  rw [show (2 : ℝ) ^ (-((n - 1).choose 2 : ℝ)) * (∑ G with IsEulerian G, F G) - L =
      (2 : ℝ) ^ (-(m.choose 2 : ℝ)) * ∑ H, (F (eEu.symm H).1 - L) by
      rw [← heq, sum_sub_distrib, sum_const, nsmul_eq_mul, s3_card_labeled_eulerian n (by omega),
        Nat.cast_pow, Nat.cast_ofNat, mul_sub, ← mul_assoc, Real.rpow_neg (by norm_num),
        Real.rpow_natCast, inv_mul_cancel₀ (by positivity), one_mul],
    abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (hs.trans
    (show _ ≤ (2 : ℝ) ^ m.choose 2 * δ + (2 : ℝ) ^ E by
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ E by positivity]))) (by positivity)).trans_eq ?_
  rw [mul_add, ← mul_assoc, s3_rpow_add, Real.rpow_neg (by norm_num), Real.rpow_natCast,
    inv_mul_cancel₀ (by positivity), one_mul,
    show -(m.choose 2 : ℝ) + E = -n / 70 by dsimp [E]; ring]

private lemma s3_labeled_partition_approx :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {u v : ℝ}, 0 < u → 0 < v → max u (u * v) ≤ 17 / 4 →
      let _ := Classical.decPred (IsEulerian (V := Fin n))
      |(2 : ℝ) ^ (-((n - 1).choose 2 : ℝ)) *
          (∑ G : SimpleGraph (Fin n) with IsEulerian G, u ^ dStar G * v ^ splitCount G) - u| ≤
        (2 : ℝ) ^ (-(n : ℝ) / 70) := by
  obtain ⟨n₀, hn₀⟩ := labeled_eulerian_obs_approx
  exact ⟨n₀, fun n hn {u v} hu hv huv => by
    simpa using hn₀ n hn (fun G => u ^ dStar G * v ^ splitCount G) (Λ := max 1 (max u (u * v)))
      (le_max_left _ _) (max_le (by norm_num) huv) hu.le ((le_max_left _ _).trans huv) le_rfl
      (fun G _ => ⟨by positivity, s3_uv_pow_le G hu.le hv.le (le_max_right _ _)⟩)
      (fun _ _ _ _ h1 h0 _ => by simp [h1, h0])⟩

open Finset in
private lemma labeled_disconn_eulerian_weighted_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
      let _ : DecidablePred fun G : SimpleGraph (Fin n) => IsEulerian G ∧ ¬G.Connected :=
        Classical.decPred _
      (∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => IsEulerian G ∧ ¬G.Connected),
        ((17 : ℝ) / 4) ^ dStar G) ≤ C * (n : ℝ) * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - (n : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := s3_labeled_partition_approx
  let _ (k : ℕ) := Classical.decPred (IsEulerian (V := Fin k))
  obtain ⟨B, hB0, hFB⟩ := s3_bound_all (N := n₀) (n₀ := 0) (B := 6) (by norm_num)
    (f := fun k => ∑ G : SimpleGraph (Fin k) with IsEulerian G, ((17 : ℝ) / 4) ^ dStar G)
    (g := fun k => (2 : ℝ) ^ (k - 1).choose 2) (fun _ _ => by positivity) fun k hk => by
      have ha := hn₀ k hk (u := 17 / 4) (v := 1) (by norm_num) (by norm_num) (by norm_num)
      simp only [one_pow, mul_one] at ha
      have h1 : (2 : ℝ) ^ (-(k : ℝ) / 70) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-((k - 1).choose 2 : ℝ)) *
          (∑ G : SimpleGraph (Fin k) with IsEulerian G, ((17 : ℝ) / 4) ^ dStar G) ≤ 6 by
          linarith [(abs_sub_le_iff.mp ha).1])
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1).choose 2)
      rwa [mul_right_comm, ← Real.rpow_natCast 2 ((k - 1).choose 2), s3_rpow_add, neg_add_cancel,
        Real.rpow_zero, one_mul, Real.rpow_natCast] at h
  refine ⟨12 * B ^ 2, by positivity, fun n hn => ?_⟩
  intro _; let Aset : Finset (Finset (Fin n)) := {A | 1 ≤ A.card ∧ 2 * A.card ≤ n}
  let cut (A : Finset (Fin n)) (G : SimpleGraph (Fin n)) :=
    IsEulerian G ∧ ∀ x ∈ A, ∀ y ∉ A, ¬G.Adj x y
  let _ (A) := Classical.decPred (cut A)
  have hsub {G : SimpleGraph (Fin n)} (hE : IsEulerian G) (S : Finset (Fin n))
      (hcl : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) (eS : S ≃ Fin S.card) :
      let f := Subtype.val ∘ eS.symm
      IsEulerian (G.comap f) ∧ ∀ (e : TriEdge G) {x y z}, e.1 = s(x, y) → G.Adj x y → G.Adj y z →
        G.Adj z x → x ∈ S → ∃ c, SimpleGraph.ConnectedComponent.map (s3_antiGallaiComapHom f G) c =
          (antiGallai G).connectedComponentMk e := by
    intro f; exact ⟨fun i => by
      have hEi := hE (f i)
      rwa [show G.neighborSet (f i) = f '' (G.comap f).neighborSet i from Set.ext fun u =>
        ⟨fun h => ⟨eS ⟨u, hcl _ (eS.symm i).2 u h⟩, by simpa [f], by simp [f]⟩,
         fun ⟨_, h, hj⟩ => hj ▸ h⟩,
        Set.ncard_image_of_injective _ (Subtype.val_injective.comp eS.symm.injective)] at hEi,
     fun e {x y z} he hxy hyz hzx hx =>
      ⟨(antiGallai _).connectedComponentMk ⟨_, eS ⟨x, hx⟩, eS ⟨y, hcl x hx y hxy⟩,
        eS ⟨z, hcl x hx z (G.adj_symm hzx)⟩, rfl, by simpa [f], by simpa [f], by simpa [f]⟩,
       triEdge_comp_eq_of_val_eq (by change Sym2.map f s(_, _) = e.1; simp [f, he])⟩⟩
  have hcut (A) (hA : A ∈ Aset) : (∑ G with cut A G, ((17 : ℝ) / 4) ^ dStar G) ≤
      B ^ 2 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - ↑(A.card * (n - A.card) - 1)) := by
    obtain ⟨ha1, ha2⟩ := (mem_filter.mp hA).2; let Ac := univ \ A
    let eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
    let eB : Ac ≃ Fin Ac.card := Fintype.equivFinOfCardEq (Fintype.card_coe Ac)
    let toP (G : SimpleGraph (Fin n)) :=
      (G.comap (Subtype.val ∘ eA.symm), G.comap (Subtype.val ∘ eB.symm))
    have hinj : Set.InjOn toP ({G | cut A G} : Finset _) := fun G₁ h₁ G₂ h₂ heq => by
      obtain ⟨p1, p2⟩ := Prod.ext_iff.mp heq; ext x y; by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simpa [toP] using Iff.of_eq
          (congrFun (congrFun (congrArg SimpleGraph.Adj p1) (eA ⟨x, hx⟩)) (eA ⟨y, hy⟩))
      · simp [(mem_filter.mp h₁).2.2 x hx y hy, (mem_filter.mp h₂).2.2 x hx y hy]
      · exact iff_of_false (fun h => (mem_filter.mp h₁).2.2 y hy x hx h.symm)
          fun h => (mem_filter.mp h₂).2.2 y hy x hx h.symm
      · simpa [toP] using Iff.of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj p2)
          (eB ⟨x, by simp [Ac, hx]⟩)) (eB ⟨y, by simp [Ac, hy]⟩))
    have hmaps {G} (hG : G ∈ ({G | cut A G} : Finset _)) :
        toP G ∈ ({H | IsEulerian H} : Finset _) ×ˢ ({H | IsEulerian H} : Finset _) ∧
        dStar G ≤ dStar (toP G).1 + dStar (toP G).2 := by
      obtain ⟨hEu, hno⟩ := (mem_filter.mp hG).2
      have sA := hsub hEu A (fun x hx y h => Classical.byContradiction fun hy => hno x hx y hy h) eA
      have sB := hsub hEu Ac (fun x hx y h => mem_sdiff.mpr
        ⟨mem_univ y, fun hy => hno y hy x (mem_sdiff.mp hx).2 h.symm⟩) eB
      refine ⟨by simp [toP, sA.1, sB.1], ?_⟩; rw [dStar, dStar, dStar, ← Nat.card_sum]
      refine Nat.card_le_card_of_surjective (Sum.elim (SimpleGraph.ConnectedComponent.map
        (s3_antiGallaiComapHom _ G)) (SimpleGraph.ConnectedComponent.map
          (s3_antiGallaiComapHom _ G))) fun C => ?_
      obtain ⟨e, rfl⟩ := C.exists_rep; obtain ⟨x, y, z, he, xy, yz, zx⟩ := e.2
      exact if hx : x ∈ A then let ⟨c, hc⟩ := sA.2 e he xy yz zx hx; ⟨Sum.inl c, hc⟩
        else let ⟨c, hc⟩ := sB.2 e he xy yz zx (by simp [Ac, hx]); ⟨Sum.inr c, hc⟩
    have hch : (((A.card - 1).choose 2 + (Ac.card - 1).choose 2 : ℕ) : ℝ) =
        (n - 1).choose 2 - ↑(A.card * (n - A.card) - 1) := by
      have : Ac.card = n - A.card := by simp [Ac, card_sdiff_of_subset (subset_univ A)]
      rw [this]; set a := A.card; set b := n - a
      have h1 := s3_choose_two_real (a - 1); have h2 := s3_choose_two_real (b - 1)
      have h3 := s3_choose_two_real (n - 1); have : (b : ℝ) = n - a := Nat.cast_sub (by omega)
      rw [Nat.cast_sub ha1] at h1; rw [Nat.cast_sub (by omega : 1 ≤ b)] at h2
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at h3
      rw [Nat.cast_add, Nat.cast_sub (Nat.mul_pos ha1 (by omega)), Nat.cast_mul]
      push_cast at h1 h2 h3 ⊢; nlinarith
    let _ := Classical.decEq (SimpleGraph (Fin A.card) × SimpleGraph (Fin Ac.card))
    refine ((sum_le_sum fun G hG => (pow_le_pow_right₀ (by norm_num) (hmaps hG).2).trans_eq
      (pow_add _ _ _)).trans ?_).trans ((mul_le_mul (hFB _ (Nat.zero_le _)) (hFB _ (Nat.zero_le _))
        (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq
          (by rw [mul_mul_mul_comm, ← sq, ← pow_add, ← Real.rpow_natCast 2, hch]))
    rw [← sum_image (f := fun P : SimpleGraph (Fin A.card) × SimpleGraph (Fin Ac.card) =>
      ((17 : ℝ) / 4) ^ dStar P.1 * ((17 : ℝ) / 4) ^ dStar P.2) hinj, sum_mul_sum, ← sum_product']
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun _ h => (hmaps h).1)
      fun _ _ _ => by positivity
  refine (show (∑ G : SimpleGraph (Fin n) with IsEulerian G ∧ ¬G.Connected, ((17 : ℝ) / 4) ^ dStar
      G) ≤ ∑ A ∈ Aset, ∑ G with cut A G, ((17 : ℝ) / 4) ^ dStar G by
    simp_rw [sum_filter (p := cut _)]; rw [sum_comm, sum_filter]; refine sum_le_sum fun G _ => ?_
    split_ifs with hG
    · let v0 : Fin n := ⟨0, by omega⟩; let _ : Nonempty (Fin n) := ⟨v0⟩
      obtain ⟨v1, hv1⟩ : ∃ v, ¬G.Reachable v0 v := Classical.byContradiction fun h => hG.2
        ⟨fun u w => (of_not_not (not_exists.mp h u)).symm.trans (of_not_not (not_exists.mp h w))⟩
      let _ := Classical.decPred (G.Reachable v0); let C0 : Finset (Fin n) := {v | G.Reachable v0 v}
      let A := if 2 * C0.card ≤ n then C0 else univ \ C0
      have hA : A ∈ Aset := mem_filter.mpr ⟨mem_univ _, by
        have := card_pos.mpr ⟨v0, show v0 ∈ C0 by simp [C0]⟩
        have := card_pos.mpr ⟨v1, show v1 ∈ univ \ C0 by simp [C0, hv1]⟩
        have hsc := card_sdiff_add_card_eq_card (subset_univ C0)
        rw [card_univ, Fintype.card_fin] at hsc; dsimp only [A]; split_ifs <;> omega⟩
      refine (if_pos (show cut A G from ⟨hG.1, fun x hx y hy ha => by
        dsimp only [A] at hx hy; split_ifs at hx hy <;> simp only [C0, mem_sdiff, mem_filter,
          mem_univ, true_and, Classical.not_not] at hx hy
        · exact hy (hx.trans ha.reachable)
        · exact hx (hy.trans ha.symm.reachable)⟩)).symm.trans_le
        (single_le_sum (f := fun B => if cut B G then ((17 : ℝ) / 4) ^ dStar G else 0)
          (fun _ _ => by split_ifs <;> positivity) hA)
    · exact sum_nonneg fun _ _ => by split_ifs <;> positivity).trans ((sum_le_sum hcut).trans ?_)
  rw [← mul_sum, ← sum_fiberwise_of_maps_to (t := Icc 1 (n / 2)) (g := card) (fun A h =>
    mem_Icc.mpr ⟨(mem_filter.mp h).2.1, by have := (mem_filter.mp h).2.2; omega⟩),
    mul_assoc, mul_assoc, mul_left_comm 12]
  set E := ((n - 1).choose 2 : ℝ) - n
  refine mul_le_mul_of_nonneg_left ((sum_congr (s₁ := Icc 1 (n / 2)) rfl fun a ha =>
    show (∑ A ∈ Aset with A.card = a, (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - ↑(A.card * (n - A.card) -
      1))) = (n.choose a : ℝ) * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - ↑(a * (n - a) - 1)) by
      obtain ⟨_, _⟩ := mem_Icc.mp ha
      rw [sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2], sum_const, nsmul_eq_mul,
        show ({A ∈ Aset | A.card = a} : Finset _) = univ.powersetCard a from Finset.ext fun A => by
          simp only [Aset, mem_filter, mem_powersetCard, subset_univ, mem_univ, true_and]
          exact ⟨And.right, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩,
        card_powersetCard, card_univ, Fintype.card_fin]).trans_le ?_) (sq_nonneg B)
  rw [show Icc 1 (n / 2) = insert 1 (Icc 2 (n / 2)) by ext; simp; omega, sum_insert (by simp)]
  have ht1 : (n.choose 1 : ℝ) * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - ↑(1 * (n - 1) - 1)) =
      4 * (n * (2 : ℝ) ^ E) := by
    rw [Nat.choose_one_right, one_mul, show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega),
      Nat.cast_ofNat, show ((n - 1).choose 2 : ℝ) - (n - 2) = E + 2 by dsimp [E]; ring,
      ← s3_rpow_add]; norm_num; ring
  have hr : (∑ a ∈ Icc 2 (n / 2),
      (n.choose a : ℝ) * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - ↑(a * (n - a) - 1))) ≤
      8 * (n * (2 : ℝ) ^ E) :=
    ((sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
      (s3_rpow_le (b := ((n - 1).choose 2 : ℝ) - ↑(2 * n - 5)) (by
        obtain ⟨_, _⟩ := mem_Icc.mp ha; have : 2 * a ≤ n := by omega
        have : 2 * n ≤ a * (n - a) + 4 := by zify [show a ≤ n by omega]; nlinarith
        linarith [show ((2 * n - 5 : ℕ) : ℝ) ≤ ↑(a * (n - a) - 1) by exact_mod_cast (by omega)]))
      (by positivity)).trans (show _ ≤ (2 : ℝ) ^ n * _ by
        rw [← sum_mul]; exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
          (t := range (n + 1)) (fun a h => mem_range.mpr (by have := (mem_Icc.mp h).2; omega))
          fun _ _ _ => Nat.cast_nonneg _).trans (by exact_mod_cast (Nat.sum_range_choose n).le))
          (by positivity))).trans <| by
      rw [← Real.rpow_natCast 2 n, s3_rpow_add, Nat.cast_sub (by omega : 5 ≤ 2 * n)]
      push_cast; rw [show (n : ℝ) + (((n - 1).choose 2 : ℝ) - (2 * n - 5)) = 5 + E by
        dsimp [E]; ring, ← s3_rpow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by norm_num; linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn]) (by positivity)
  linarith

/-! ## Section 5. Weighted Burnside Reduction, Partition Function, and Conjecture 6.6 -/

private def permGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) :=
  SimpleGraph.comap π.symm G

private abbrev s3_supp {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) := {x | π x ≠ x}

private lemma s3_card_perm_fin (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
  induction n with
  | zero => exact Nat.card_unique
  | succ n ih =>
    let p : Fin (n + 1) → Prop := (· ≠ 0)
    have he : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm {x // p x} :=
      ⟨fun π => (π 0, (Equiv.swap 0 (π 0) * π).subtypePerm fun x => not_congr
        ⟨fun h => (Equiv.swap 0 (π 0) * π).injective (by simpa using h), fun h => by simp [h]⟩),
       fun ⟨a, σ⟩ => Equiv.swap 0 a * σ.ofSubtype, fun π => Equiv.ext fun x => by
         by_cases hx : p x
         · rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.ofSubtype_apply_of_mem _ hx]
           simp
         · obtain rfl : x = 0 := Classical.not_not.mp hx
           rw [Equiv.Perm.coe_mul, Function.comp_apply,
             Equiv.Perm.ofSubtype_apply_of_not_mem (p := p) _ hx]; simp,
       fun ⟨a, σ⟩ => by
         have h0 : ¬p 0 := by simp [p]
         exact Prod.ext (by
           dsimp only; rw [Equiv.Perm.coe_mul, Function.comp_apply,
             Equiv.Perm.ofSubtype_apply_of_not_mem (p := p) σ h0]; simp) <|
           Equiv.ext fun x => Subtype.ext <| by
             dsimp only; simp only [Equiv.Perm.subtypePerm_apply, Equiv.Perm.coe_mul,
               Function.comp_apply, Equiv.Perm.ofSubtype_apply_of_not_mem (p := p) σ h0,
               Equiv.swap_apply_left, Equiv.Perm.ofSubtype_apply_of_mem σ x.2,
               Equiv.swap_apply_self]⟩
    rw [Nat.card_congr he, Nat.card_prod, Nat.card_fin, Nat.card_congr (Equiv.permCongr
      ⟨fun x => x.1.pred x.2, fun i => ⟨i.succ, i.succ_ne_zero⟩,
        fun _ => by simp, fun _ => by simp⟩), ih, Nat.factorial_succ]

open Finset in
private lemma weighted_burnside {n : ℕ} (w : SimpleGraph (Fin n) → ℝ)
    (hw : ∀ {G H : SimpleGraph (Fin n)}, Nonempty (G ≃g H) → w G = w H) :
    let _ : Fintype (Quotient (graphIsoSetoid n)) := Fintype.ofFinite _
    let _ : Fintype (Equiv.Perm (Fin n)) := Fintype.ofFinite _
    let _ : ∀ π : Equiv.Perm (Fin n), DecidablePred fun G => permGraph π G = G :=
      fun _ => Classical.decPred _
    (n.factorial : ℝ) * (∑ C : Quotient (graphIsoSetoid n), w C.out) =
      (∑ G : SimpleGraph (Fin n), w G) + ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
          ∑ G ∈ Finset.univ.filter (fun G => permGraph π G = G), w G := by
  intro _ _ _; let _ := Classical.decEq (SimpleGraph (Fin n))
  let _ := Classical.decEq (Quotient (graphIsoSetoid n))
  have hmul (σ τ : Equiv.Perm (Fin n)) (H) : permGraph (σ * τ) H = permGraph σ (permGraph τ H) := by
    ext; simp [permGraph, Equiv.Perm.mul_def]
  have horb (C : Quotient (graphIsoSetoid n)) :
      (∑ G with Quotient.mk (graphIsoSetoid n) G = C, ∑ π, if permGraph π G = G then w G else 0) =
        n.factorial * w C.out := by
    have hfib : ∀ G ∈ ({G | Quotient.mk (graphIsoSetoid n) G = C} : Finset _),
        ({π | permGraph π C.out = G} : Finset _).card =
          ({π | permGraph π G = G} : Finset _).card := fun G hG => by
      obtain ⟨f⟩ : Nonempty (C.out ≃g G) := @Quotient.exact _ (graphIsoSetoid n) _ _
        ((Quotient.out_eq C).trans (mem_filter.mp hG).2.symm)
      let π₀ : Equiv.Perm (Fin n) := f.toEquiv
      have hf : permGraph π₀ C.out = G := by
        ext x y; exact (f.map_rel_iff (a := f.symm x) (b := f.symm y)).symm.trans (by simp)
      have hfi : permGraph π₀⁻¹ G = C.out := by
        rw [← hf, ← hmul, inv_mul_cancel]; ext; simp [permGraph, Equiv.Perm.one_def]
      exact card_equiv (Equiv.mulRight π₀⁻¹) fun π => by simp [hmul, hfi]
    have hmap : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin n))),
        permGraph π C.out ∈ ({G | Quotient.mk (graphIsoSetoid n) G = C} : Finset _) := fun π _ =>
      mem_filter.mpr ⟨mem_univ _, (@Quotient.sound _ (graphIsoSetoid n) _ _
        ⟨(⟨π, by simp [permGraph]⟩ : C.out ≃g permGraph π C.out).symm⟩).trans (Quotient.out_eq C)⟩
    rw [sum_congr rfl fun G hG => show _ = (({π | permGraph π G = G} : Finset _).card : ℝ) * w C.out
        by rw [← sum_filter, sum_const, nsmul_eq_mul,
          hw (Quotient.exact ((mem_filter.mp hG).2.trans (Quotient.out_eq C).symm))],
      ← sum_mul, ← Nat.cast_sum, ← sum_congr rfl hfib, sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem hmap, card_univ, ← Nat.card_eq_fintype_card, s3_card_perm_fin]
  rw [mul_sum, ← sum_congr rfl fun C _ => horb C, sum_fiberwise, sum_comm,
    ← add_sum_erase _ _ (mem_univ (1 : Equiv.Perm (Fin n)))]
  simp_rw [← sum_filter]
  rw [filter_true_of_mem fun G _ => show permGraph 1 G = G by ext; simp [permGraph,
    Equiv.Perm.one_def]]

open Finset in
private lemma s3_orbit_reps {α : Type*} [LinearOrder α] (f : Equiv.Perm α) (S : Finset α)
    (hS : ∀ x ∈ S, f x ∈ S) :
    ∃ R ⊆ S, 2 * R.card ≤ S.card + ({x ∈ S | f x = x} : Finset _).card ∧
      ∀ x ∈ S, ∃ r ∈ R, ∃ j : ℤ, (f ^ j) r = x := by
  let _ := Classical.decPred fun x : α => ∀ y ∈ S, (∃ j : ℤ, (f ^ j) x = y) → x ≤ y
  let R : Finset α := {x ∈ S | ∀ y ∈ S, (∃ j : ℤ, (f ^ j) x = y) → x ≤ y}
  refine ⟨R, filter_subset _ S, ?_, fun x hx => ?_⟩
  · have hdj : Disjoint R (({x ∈ R | ¬f x = x} : Finset _).image f) :=
      disjoint_left.mpr fun _ hz hzf => by
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hzf; obtain ⟨hrR, hne⟩ := mem_filter.mp hr
        obtain ⟨hrS, hrmin⟩ := mem_filter.mp hrR
        exact hne (le_antisymm ((mem_filter.mp hz).2 r hrS ⟨-1, by simp⟩)
          (hrmin (f r) (hS r hrS) ⟨1, by simp⟩))
    have hcu := (card_union_of_disjoint hdj).symm.trans_le <| card_le_card <|
      union_subset (filter_subset _ S) <| image_subset_iff.mpr fun r hr =>
        hS r (mem_filter.mp (mem_filter.mp hr).1).1
    rw [card_image_of_injective _ f.injective] at hcu
    linarith [card_filter_add_card_filter_not (s := R) (fun x => f x = x),
      card_le_card (filter_subset_filter (fun x => f x = x) (filter_subset _ S : R ⊆ S))]
  · let _ := Classical.decPred fun y : α => ∃ j : ℤ, (f ^ j) x = y
    let O : Finset α := {y ∈ S | ∃ j : ℤ, (f ^ j) x = y}
    have hne : O.Nonempty := ⟨x, mem_filter.mpr ⟨hx, 0, rfl⟩⟩
    obtain ⟨hrS, j₀, hj₀⟩ := mem_filter.mp (O.min'_mem hne)
    exact ⟨O.min' hne, mem_filter.mpr ⟨hrS, fun y hy ⟨j, hj⟩ => O.min'_le y (mem_filter.mpr
      ⟨hy, j + j₀, by rw [zpow_add, Equiv.Perm.coe_mul, Function.comp_apply, hj₀, hj]⟩)⟩,
      -j₀, by simp [← hj₀]⟩

private def s3_slotPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (EdgeSlot n) :=
  have inv (σ : Equiv.Perm (Fin n)) (e : EdgeSlot n) :
      let d := mkSlot (σ e.1.1) (σ e.1.2) (σ.injective.ne e.2.ne)
      mkSlot (σ.symm d.1.1) (σ.symm d.1.2) (σ.symm.injective.ne d.2.ne) = e := by
    intro d; conv_rhs => rw [show e = mkSlot e.1.1 e.1.2 e.2.ne by simp [mkSlot, e.2]]
    rw [mkSlot_mem_iff]; dsimp only [d, mkSlot]; split_ifs <;> simp
  ⟨fun e => mkSlot (π e.1.1) (π e.1.2) (π.injective.ne e.2.ne),
   fun e => mkSlot (π.symm e.1.1) (π.symm e.1.2) (π.symm.injective.ne e.2.ne), inv π, inv π.symm⟩

open Finset in
private lemma s3_card_fix_fiber_le {n : ℕ} (π : Equiv.Perm (Fin n)) (v₀ : Fin n)
    (F : Finset (SimpleGraph (Fin n))) (hF : ∀ G ∈ F, permGraph π G = G ∧ IsEulerian G)
    (hco : ∀ G₁ ∈ F, ∀ G₂ ∈ F, ∀ x ∉ insert v₀ (s3_supp π), ∀ y ∉ insert v₀ (s3_supp π),
      G₁.Adj x y ↔ G₂.Adj x y) :
    F.card ≤ 2 ^ ((s3_supp π).card * (2 * n - (s3_supp π).card) / 4) := by
  set M := s3_supp π; set k := M.card
  have hkn : k ≤ n := (card_filter_le _ _).trans_eq (by simp)
  let S : Finset (EdgeSlot n) := {e | e.1.1 ∈ M ∨ e.1.2 ∈ M}
  let eL := Fintype.equivFin (EdgeSlot n)
  obtain ⟨R, _, h2R, hhit⟩ := @s3_orbit_reps _ (LinearOrder.lift' eL eL.injective)
    (s3_slotPerm π) S fun e he => mem_filter.mpr ⟨mem_univ _, by
      have pm {x} (h : x ∈ M) : π x ∈ M := by simpa [M] using (mem_filter.mp h).2
      let d := mkSlot (π e.1.1) (π e.1.2) (π.injective.ne e.2.ne); change d.1.1 ∈ M ∨ d.1.2 ∈ M
      dsimp only [d, mkSlot]; split_ifs <;> exact (mem_filter.mp he).2.elim (by simp [pm ·])
        (by simp [pm ·])⟩
  have hcomp : ((univ : Finset (EdgeSlot n)) \ S).card = (n - k).choose 2 := by
    rw [← Fintype.card_coe, show n - k = (univ \ M).card by
      simp [card_sdiff_of_subset (subset_univ M), k], ← s3_card_lt_pairs]
    exact Fintype.card_congr
      ⟨fun e => have h := not_or.mp (by simpa [S] using (mem_sdiff.mp e.2).2)
        ⟨(⟨e.1.1.1, by simp [h.1]⟩, ⟨e.1.1.2, by simp [h.2]⟩), e.1.2⟩,
       fun q => ⟨⟨(q.1.1.1, q.1.2.1), q.2⟩,
        by simp [S, (mem_sdiff.mp q.1.1.2).2, (mem_sdiff.mp q.1.2.2).2]⟩,
       fun _ => rfl, fun _ => rfl⟩
  let Sfix : Finset (EdgeSlot n) := {e ∈ S | s3_slotPerm π e = e}
  have hfix : 2 * Sfix.card ≤ k := by
    have sw {e} (he : e ∈ Sfix) : π e.1.1 = e.1.2 ∧ π e.1.2 = e.1.1 := by
      have hm : mkSlot (π e.1.1) (π e.1.2) (π.injective.ne e.2.ne) = mkSlot e.1.1 e.1.2 e.2.ne :=
        (mem_filter.mp he).2.trans (by simp [mkSlot, e.2])
      exact ((mkSlot_mem_iff _ _).mp hm).resolve_left fun ⟨a, b⟩ =>
        (mem_filter.mp (mem_filter.mp he).1).2.elim (fun h => (mem_filter.mp h).2 a)
          fun h => (mem_filter.mp h).2 b
    have hc := Fintype.card_le_of_injective (fun q : Sfix × Fin 2 =>
      (⟨if q.2 = 0 then q.1.1.1.1 else q.1.1.1.2, mem_filter.mpr ⟨mem_univ _, by
        split_ifs
        · exact (sw q.1.2).1 ▸ q.1.1.2.ne'
        · exact (sw q.1.2).2 ▸ q.1.1.2.ne⟩⟩ : M))
      fun ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h => by
        have hv := congrArg Subtype.val h; obtain ⟨a1, c1⟩ := sw e₁.2; obtain ⟨a2, c2⟩ := sw e₂.2
        by_cases h1 : b₁ = 0 <;> by_cases h2 : b₂ = 0 <;> simp only [h1, h2, ↓reduceIte] at hv
        · exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext hv (by rw [← a1, hv, a2]))))
            (h1.trans h2.symm)
        · exact (lt_asymm e₁.1.2 (by have := e₂.1.2; rwa [← c2, ← hv, a1] at this)).elim
        · exact (lt_asymm e₂.1.2 (by have := e₁.1.2; rwa [← c1, hv, a2] at this)).elim
        · exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext (by rw [← c1, hv, c2]) hv)))
            (by fin_cases b₁ <;> fin_cases b₂ <;> trivial)
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc; omega
  have hRk : R.card ≤ k * (2 * n - k) / 4 := (Nat.le_div_iff_mul_le (by norm_num)).mpr <| by
    have h2 : 2 * (n - k).choose 2 + 2 * S.card = 2 * n.choose 2 := by
      have := card_sdiff_add_card_eq_card (subset_univ S)
      rw [hcomp, card_univ, card_edgeSlot] at this; omega
    rw [s3_two_mul_choose_two, s3_two_mul_choose_two] at h2
    have : 2 * R.card ≤ S.card + Sfix.card := by convert h2R
    rcases eq_or_lt_of_le hkn with hk | _
    · rw [hk] at h2 hfix ⊢; rw [tsub_self] at h2; rcases n with _ | m
      · omega
      · simp only [zero_mul, zero_add, Nat.add_sub_cancel] at h2
        rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega]; nlinarith
    · zify [hkn, show 1 ≤ n - k by omega, show 1 ≤ n by omega, show k ≤ 2 * n by omega] at h2 ⊢
      linarith
  refine le_trans (b := (univ : Finset (R → Bool)).card) ?_
    (by simpa using Nat.pow_le_pow_right (by norm_num) hRk)
  refine card_le_card_of_injOn (fun G (r : R) => simpleGraphSlotEquiv G r.1) (fun _ _ => mem_univ _)
    fun G₁ h₁ G₂ h₂ heq => ?_
  obtain ⟨p1, E1⟩ := hF G₁ h₁; obtain ⟨p2, E2⟩ := hF G₂ h₂
  have inv {G} (hG : permGraph π G = G) (e : EdgeSlot n) :
      simpleGraphSlotEquiv G (s3_slotPerm π e) = simpleGraphSlotEquiv G e := by
    have ha : G.Adj (π e.1.1) (π e.1.2) ↔ G.Adj e.1.1 e.1.2 := by
      simpa [permGraph] using (congrFun (congrFun (congrArg SimpleGraph.Adj hG)
        (π e.1.1)) (π e.1.2)).symm
    conv_rhs => rw [show e = mkSlot e.1.1 e.1.2 e.2.ne by simp [mkSlot, e.2]]
    exact Bool.eq_iff_iff.mpr ((simpleGraphSlotEquiv_mkSlot G (π.injective.ne e.2.ne)).trans
      (ha.trans (simpleGraphSlotEquiv_mkSlot G e.2.ne).symm))
  have aM {x y} (hx : x ∈ M) : G₁.Adj x y ↔ G₂.Adj x y := if hxy : x = y then by simp [hxy] else by
    obtain ⟨r, hr, j, hj⟩ := hhit (mkSlot x y hxy)
      (by dsimp [S, mkSlot]; split_ifs <;> simp [hx])
    rw [← simpleGraphSlotEquiv_mkSlot G₁ hxy, ← simpleGraphSlotEquiv_mkSlot G₂ hxy, ← hj,
      s3_zpow_inv _ _ (inv p1) j r, s3_zpow_inv _ _ (inv p2) j r,
      show simpleGraphSlotEquiv G₁ r = simpleGraphSlotEquiv G₂ r from congrFun heq ⟨r, hr⟩]
  have a0 {w} (hw : w ∉ insert v₀ M) : G₁.Adj w v₀ ↔ G₂.Adj w v₀ := by
    let _ := Classical.decRel G₁.Adj; let _ := Classical.decRel G₂.Adj
    have hd {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hE : IsEulerian G) :
        (if G.Adj w v₀ then (1 : ZMod 2) else 0) +
          ∑ u ∈ univ.erase v₀, (if G.Adj w u then 1 else 0) = 0 := by
      rw [add_sum_erase _ (fun u => if G.Adj w u then (1 : ZMod 2) else 0) (mem_univ v₀), sum_boole,
        filter_congr (fun _ _ => (G.mem_neighborFinset w _).symm), filter_mem_eq_inter, univ_inter,
        ← Set.ncard_coe_finset, G.coe_neighborFinset, zmod2_natCast_eq_zero_iff]; exact hE w
    have h12 := (hd E1).trans (hd E2).symm
    rw [sum_congr rfl fun u hu => if_congr (if hm : u ∈ M then
      (G₁.adj_comm w u).trans ((aM hm).trans (G₂.adj_comm u w))
      else hco G₁ h₁ G₂ h₂ w hw u (by simp [ne_of_mem_erase hu, hm])) rfl rfl] at h12
    have := add_right_cancel h12; by_cases G₁.Adj w v₀ <;> by_cases G₂.Adj w v₀ <;> simp_all
  have out {x y} (hx : x ∉ M) (hy : y ∉ M) : G₁.Adj x y ↔ G₂.Adj x y := by
    by_cases x0 : x = v₀ <;> by_cases y0 : y = v₀
    · simp [x0, y0]
    · rw [x0, G₁.adj_comm, G₂.adj_comm]; exact a0 (by simp [y0, hy])
    · exact y0 ▸ a0 (by simp [x0, hx])
    · exact hco G₁ h₁ G₂ h₂ x (by simp [x0, hx]) y (by simp [y0, hy])
  ext x y; exact if hx : x ∈ M then aM hx else if hy : y ∈ M then
    (G₁.adj_comm x y).trans ((aM hy).trans (G₂.adj_comm y x)) else out hx hy

/-! ### Zero-codegree matchings and non-identity Burnside suppression -/

private def IsZeroCodegEdge {W : Type*} (G' : SimpleGraph W) (x y : W) : Prop :=
  G'.Adj x y ∧ ∀ z : W, ¬(G'.Adj x z ∧ G'.Adj y z)

private noncomputable def zeroCodegMatch {W : Type*} [Fintype W] (G' : SimpleGraph W) : ℕ :=
  s3_maxMatch (IsZeroCodegEdge G')

open Finset in
private lemma exists_zeroCodegMatch {W : Type*} [Fintype W] (G' : SimpleGraph W) :
    ∃ p : Fin (zeroCodegMatch G') → Fin 2 → W,
      Function.Injective (fun q : Fin (zeroCodegMatch G') × Fin 2 => p q.1 q.2) ∧
      (∀ i, IsZeroCodegEdge G' (p i 0) (p i 1)) ∧
      ∀ x y : W, IsZeroCodegEdge G' x y → ∃ i b, p i b = x ∨ p i b = y := by
  let P (k : ℕ) := ∃ p : Fin k → Fin 2 → W,
    Function.Injective (fun q : Fin k × Fin 2 => p q.1 q.2) ∧ ∀ i, IsZeroCodegEdge G' (p i 0) (p i
      1)
  let _ := Classical.decPred P; let S := (range (Fintype.card W + 1)).filter P
  let k := zeroCodegMatch G'
  obtain ⟨p, hinj, hzc⟩ : P k := (mem_filter.mp (S.max'_mem
    ⟨0, mem_filter.mpr ⟨by simp, Fin.elim0, fun q => q.1.elim0, fun i => i.elim0⟩⟩)).2
  refine ⟨p, hinj, hzc, fun x y hxy => Classical.byContradiction fun hno => ?_⟩
  let p' : Fin (k + 1) → Fin 2 → W := Fin.lastCases (fun b => if b = 0 then x else y) p
  have hinj' : Function.Injective (fun q : Fin (k + 1) × Fin 2 => p' q.1 q.2) := by
    have hit {i b} {c : Fin 2} (e : p i b = if c = 0 then x else y) : False := by
      fin_cases c <;> exact hno ⟨i, b, by simp_all⟩
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    refine i₁.lastCases (fun h => i₂.lastCases (fun h => Prod.ext rfl (by
        simp only [p', Fin.lastCases_last] at h; have hne := G'.ne_of_adj hxy.1
        fin_cases b₁ <;> fin_cases b₂
        · rfl
        · exact (hne (by simpa using h)).elim
        · exact (hne (by simpa using h.symm)).elim
        · rfl)) (fun _ h => (hit (by simpa [p'] using h.symm)).elim) h)
      (fun i h => i₂.lastCases (fun h => (hit (by simpa [p'] using h)).elim)
        (fun j h => by simpa [Prod.ext_iff] using @hinj (i, b₁) (j, b₂) (by simpa [p'] using h)) h)
      h
  have hc := Fintype.card_le_of_injective _ hinj'; simp at hc
  exact Nat.not_succ_le_self k <| le_max' S (k + 1) <| mem_filter.mpr ⟨mem_range.mpr (by omega),
    p', hinj', Fin.lastCases (by simpa [p'] using hxy) fun i => by simpa [p'] using hzc i⟩

private lemma s3_zeroCodegMatch_comap {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (G₁ : SimpleGraph W₁) : zeroCodegMatch (G₁.comap e.symm) = zeroCodegMatch G₁ :=
  s3_maxMatch_eq e fun _ _ =>
    and_congr_right' ⟨fun h z hz => h (e z) (by simpa using hz), fun h z hz => h (e.symm z) hz⟩

open Finset in
private lemma dStar_le_of_fix_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (v₀ : Fin n)
    (G : SimpleGraph (Fin n)) (hfix : permGraph π G = G) :
    let Ext := insert v₀ (s3_supp π)
    let G' := G.comap (Subtype.val : {x // x ∉ Ext} → Fin n)
    dStar G ≤ dStar G' + ((s3_supp π).card / 2 + 1) * zeroCodegMatch G' + Ext.card.choose 2 := by
  intro Ext G'; set M := s3_supp π; let W := {x // x ∉ Ext}
  obtain ⟨R₀, _, h2R0, hhit⟩ := s3_orbit_reps π M fun _ h => by simpa [M] using (mem_filter.mp h).2
  let Rep := insert v₀ R₀
  have hRep : Rep.card ≤ M.card / 2 + 1 := (card_insert_le v₀ R₀).trans (by
    rw [show ({y ∈ M | π y = y} : Finset _) = ∅ by ext; simp [M], card_empty] at h2R0; omega)
  have hradj {y} (hy : y ∈ Ext) : ∃ r ∈ Rep, ∀ w : W, G.Adj y w.1 ↔ G.Adj r w.1 :=
    (mem_insert.mp hy).elim (fun h => ⟨y, h ▸ mem_insert_self v₀ R₀, fun _ => Iff.rfl⟩) fun hyM =>
      let ⟨r, hr, j, hj⟩ := hhit y hyM
      ⟨r, mem_insert_of_mem hr, fun w => hj ▸ Iff.of_eq (s3_zpow_inv π (G.Adj · w.1) (fun u =>
        propext <| by
          have hw : π w.1 = w.1 := Classical.byContradiction fun h => w.2 (by simp [Ext, h])
          simpa [permGraph, hw, π.symm_apply_eq.mpr hw.symm] using
            (congrFun (congrFun (congrArg SimpleGraph.Adj hfix) (π u)) (π w.1)).symm) j r)⟩
  obtain ⟨p, _, hzc, hmax⟩ := exists_zeroCodegMatch G'
  let Pair := {q : Ext × Ext // q.1.1 < q.2.1}
  let T := (antiGallai G').ConnectedComponent ⊕ (Rep × Fin (zeroCodegMatch G')) ⊕ Pair
  let _ (P : Prop) := Classical.propDecidable P; let mkC := (antiGallai G).connectedComponentMk
  let pick (s : Sym2 (Fin n)) := if h : ∃ e : TriEdge G, e.1 = s then some (mkC h.choose) else none
  have hpick {s} (e : TriEdge G) (he : e.1 = s) : pick s = some (mkC e) :=
    let hx : ∃ e' : TriEdge G, e'.1 = s := ⟨e, he⟩
    (dif_pos hx).trans (congrArg some (triEdge_comp_eq_of_val_eq (hx.choose_spec.trans he.symm)))
  have hadjE {e : TriEdge G} {u v} (h : e.1 = s(u, v)) : G.Adj u v :=
    let ⟨_, _, _, hc, a, _, _⟩ := e.2
    (Sym2.eq_iff.mp (h.symm.trans hc)).elim (fun ⟨x, y⟩ => x ▸ y ▸ a)
      fun ⟨x, y⟩ => x ▸ y ▸ G.adj_symm a
  let φ : T → Option (antiGallai G).ConnectedComponent
    | Sum.inl c' => some (SimpleGraph.ConnectedComponent.map (s3_antiGallaiComapHom _ G) c')
    | Sum.inr (Sum.inl ri) => (pick s(ri.1.1, (p ri.2 0).1)).or (pick s(ri.1.1, (p ri.2 1).1))
    | Sum.inr (Sum.inr q) => pick s(q.1.1.1, q.1.2.1)
  have hE0 {u w z : W} (h1 : G.Adj u.1 w.1) (h2 : G.Adj w.1 z.1) (h3 : G.Adj z.1 u.1) :
      ∃ t, φ t = some (mkC (mkTriEdge h1 h2 h3)) :=
    ⟨Sum.inl ((antiGallai G').connectedComponentMk ⟨_, u, w, z, rfl, h1, h2, h3⟩),
      congrArg some (triEdge_comp_eq_of_val_eq rfl)⟩
  have hE2 {a b c} (ha : a ∈ Ext) (hb : b ∈ Ext) (h1 : G.Adj a b) (h2 : G.Adj b c)
      (h3 : G.Adj c a) : ∃ t, φ t = some (mkC (mkTriEdge h1 h2 h3)) :=
    (lt_or_gt_of_ne (G.ne_of_adj h1)).elim
      (fun h => ⟨Sum.inr (Sum.inr ⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩), hpick _ rfl⟩)
      fun h => ⟨Sum.inr (Sum.inr ⟨(⟨b, hb⟩, ⟨a, ha⟩), h⟩), hpick _ Sym2.eq_swap⟩
  have rot {a b c} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) :
      mkC (mkTriEdge h1 h2 h3) = mkC (mkTriEdge h2 h3 h1) :=
    (triEdge_comp_eq_of_val_eq Sym2.eq_swap).trans (triEdge_same_comp h1.symm h3.symm h2.symm)
  have hE1 {y} (hy : y ∈ Ext) {u w : W} (h1 : G.Adj u.1 w.1) (h2 : G.Adj w.1 y)
      (h3 : G.Adj y u.1) : ∃ t, φ t = some (mkC (mkTriEdge h1 h2 h3)) := by
    by_cases hz : IsZeroCodegEdge G' u w
    · obtain ⟨r, hr, hra⟩ := hradj hy
      have ru := (hra u).mp h3; have rw' := (hra w).mp (G.adj_symm h2)
      have hC0 : mkC (mkTriEdge ru h1 rw'.symm) = mkC (mkTriEdge h1 h2 h3) := rot ru h1 rw'.symm
      obtain ⟨i, b, hpb⟩ := hmax u w hz
      obtain ⟨e, he, heC⟩ : ∃ e : TriEdge G, e.1 = s(r, (p i b).1) ∧ mkC e = _ := hpb.elim
        (fun h => ⟨_, by rw [h]; rfl, hC0⟩)
        fun h => ⟨_, by rw [h]; rfl, (triEdge_same_comp ru h1 rw'.symm).symm.trans hC0⟩
      refine ⟨Sum.inr (Sum.inl (⟨r, hr⟩, i)), ?_⟩; fin_cases b <;> dsimp only [φ]
      · rw [hpick e (by simpa using he), heC]; rfl
      · by_cases h0 : ∃ e' : TriEdge G, e'.1 = s(r, (p i 0).1)
        · have he1 : e.1 = s(r, (p i 1).1) := by simpa using he
          rw [hpick h0.choose h0.choose_spec, Option.some_or, Option.some.injEq, ← heC]
          exact (triEdge_comp_eq_of_val_eq h0.choose_spec).trans <| (triEdge_same_comp
            (hadjE h0.choose_spec) (hzc i).1 (hadjE he1).symm).trans
            (triEdge_comp_eq_of_val_eq he1.symm)
        · rw [show pick s(r, (p i 0).1) = none from dif_neg h0, Option.none_or,
            hpick e (by simpa using he), heC]
    · obtain ⟨z, uz, wz⟩ : ∃ z, G'.Adj u z ∧ G'.Adj w z :=
        Classical.byContradiction fun h => hz ⟨h1, fun z hz' => h ⟨z, hz'⟩⟩
      exact hE0 h1 wz uz.symm
  have hsurj (C) : ∃ t : T, φ t = some C := by
    obtain ⟨e₀, rfl⟩ := C.exists_rep; obtain ⟨x, y, z, he₀, xy, yz, zx⟩ := e₀.2
    change ∃ t, φ t = some (mkC e₀)
    rw [show mkC e₀ = mkC (mkTriEdge xy yz zx) from triEdge_comp_eq_of_val_eq he₀]
    by_cases hx : x ∈ Ext <;> by_cases hy : y ∈ Ext <;> by_cases hz : z ∈ Ext
    · exact hE2 hx hy xy yz zx
    · exact hE2 hx hy xy yz zx
    · rw [rot, rot]; exact hE2 hz hx zx xy yz
    · rw [rot]; exact hE1 (u := ⟨y, hy⟩) (w := ⟨z, hz⟩) hx yz zx xy
    · rw [rot]; exact hE2 hy hz yz zx xy
    · rw [rot, rot]; exact hE1 (u := ⟨z, hz⟩) (w := ⟨x, hx⟩) hy zx xy yz
    · exact hE1 (u := ⟨x, hx⟩) (w := ⟨y, hy⟩) hz xy yz zx
    · exact hE0 (u := ⟨x, hx⟩) (w := ⟨y, hy⟩) (z := ⟨z, hz⟩) xy yz zx
  let _ : Fintype (antiGallai G').ConnectedComponent := Fintype.ofFinite _
  refine (Nat.card_le_card_of_injective (fun C => (hsurj C).choose) fun _ _ h => Option.some.inj <|
    ((hsurj _).choose_spec.symm.trans (congrArg φ h)).trans (hsurj _).choose_spec).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fin, show Fintype.card Pair = Ext.card.choose 2 by
      convert s3_card_lt_pairs Ext, ← Nat.card_eq_fintype_card, ← add_assoc, ← dStar]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hRep) _) _

open Finset in
private lemma card_zeroCodegMatch_ge_le {m r : ℕ} (hr : 13 * r ≤ 6 * m + 25) :
    (({G' : SimpleGraph (Fin m) | r ≤ zeroCodegMatch G'} : Finset _).card : ℝ) ≤
      ((m : ℝ) + 1) ^ (2 * r) * (2 : ℝ) ^ ((m.choose 2 : ℝ) - 3 / 10 * r * m) := by
  by_cases h2r : m < 2 * r
  · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun G' _ h => by
      obtain ⟨_, hi, _, _⟩ := exists_zeroCodegMatch G'
      have hc := Fintype.card_le_of_injective _ hi; simp at hc; omega), Nat.cast_zero]; positivity
  let _ := Classical.decPred fun p : Fin r → Fin 2 → Fin m =>
    Function.Injective (fun q : Fin r × Fin 2 => p q.1 q.2)
  let Fams : Finset (Fin r → Fin 2 → Fin m) :=
    {p | Function.Injective (fun q : Fin r × Fin 2 => p q.1 q.2)}
  let _ (p : Fin r → Fin 2 → Fin m) :=
    Classical.decPred fun G' : SimpleGraph (Fin m) => ∀ i, IsZeroCodegEdge G' (p i 0) (p i 1)
  have hfix (p) (hp : p ∈ Fams) :
      (({G' | ∀ i, IsZeroCodegEdge G' (p i 0) (p i 1)} : Finset _).card : ℝ) ≤
        (2 : ℝ) ^ ((m.choose 2 : ℝ) - 3 / 10 * r * m) := by
    have hinj := (mem_filter.mp hp).2
    have pi {i₁ i₂ b₁ b₂} (h : p i₁ b₁ = p i₂ b₂) : i₁ = i₂ ∧ b₁ = b₂ :=
      Prod.ext_iff.mp (@hinj (i₁, b₁) (i₂, b₂) h)
    let R : Finset (Fin m) := univ \ univ.image fun q : Fin r × Fin 2 => p q.1 q.2
    have hRc : R.card = m - 2 * r := by
      rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ (mem_filter.mp hp).2]
      simp [mul_comm]
    have n1 (q : EdgeSlot r) (a b : Fin 2) : p q.1.1 a ≠ p q.1.2 b := fun h => q.2.ne (pi h).1
    have n2 (i : Fin r) (z : R) (b : Fin 2) : p i b ≠ z.1 := fun h =>
      (mem_sdiff.mp z.2).2 (h ▸ mem_image_of_mem _ (mem_univ (i, b)))
    have n3 (i : Fin r) : p i 0 ≠ p i 1 := fun h => zero_ne_one (pi h).2
    let B₁ (q : EdgeSlot r) := univ.image fun ab : Fin 2 × Fin 2 =>
      mkSlot (p q.1.1 ab.1) (p q.1.2 ab.2) (n1 q _ _)
    let B₂ (q : Fin r × R) := univ.image fun b : Fin 2 => mkSlot (p q.1 b) q.2.1 (n2 q.1 q.2 b)
    let B₃ := univ.image fun i : Fin r => mkSlot (p i 0) (p i 1) (n3 i)
    let _ (v : Fin m) := Classical.dec (∃ q : Fin r × Fin 2, p q.1 q.2 = v)
    let idx (v : Fin m) : Option (Fin r) :=
      if h : ∃ q : Fin r × Fin 2, p q.1 q.2 = v then some h.choose.1 else none
    have ip (i b) : idx (p i b) = some i :=
      let h : ∃ q : Fin r × Fin 2, p q.1 q.2 = p i b := ⟨(i, b), rfl⟩
      (dif_pos h).trans (congrArg some (pi h.choose_spec).1)
    have iR (z : R) : idx z.1 = none := dif_neg fun ⟨_, h⟩ => n2 _ z _ h
    let tag (e : EdgeSlot m) : Sym2 (Option (Fin r)) := s(idx e.1.1, idx e.1.2)
    have tmk {u v} (h : u ≠ v) : tag (mkSlot u v h) = s(idx u, idx v) := by
      dsimp only [tag, mkSlot]; split_ifs
      · rfl
      · exact Sym2.eq_swap
    have t1 {q e} (h : e ∈ B₁ q) : tag e = s(some q.1.1, some q.1.2) := by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h; simp [tmk, ip]
    have t2 {q e} (h : e ∈ B₂ q) : tag e = s(some q.1, none) ∧ (e.1.1 = q.2.1 ∨ e.1.2 = q.2.1) := by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h
      exact ⟨by simp [tmk, ip, iR], by dsimp [mkSlot]; split_ifs <;> simp⟩
    have t3 {e} (h : e ∈ B₃) : ∃ i, tag e = s(some i, some i) := by
      obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact ⟨i, by simp [tmk, ip]⟩
    have hd1 : (↑(univ : Finset (EdgeSlot r)) : Set _).PairwiseDisjoint B₁ :=
      fun q₁ _ q₂ _ hne => disjoint_left.mpr fun _ h1 h2 => hne <| Subtype.ext <| by
        rcases Sym2.eq_iff.mp ((t1 h1).symm.trans (t1 h2)) with ⟨a, b⟩ | ⟨a, b⟩
        · exact Prod.ext (Option.some.inj a) (Option.some.inj b)
        · exact (lt_asymm q₁.2 (Option.some.inj b ▸ Option.some.inj a ▸ q₂.2)).elim
    have hd2 : (↑(univ : Finset (Fin r × R)) : Set _).PairwiseDisjoint B₂ :=
      fun q₁ _ q₂ _ hne => disjoint_left.mpr fun e h1 h2 => hne <| by
        obtain ⟨a1, z1⟩ := t2 h1; obtain ⟨a2, z2⟩ := t2 h2
        refine Prod.ext (by simpa [Sym2.eq_iff] using a1.symm.trans a2) (Subtype.ext ?_)
        rcases z1 with u1 | u1 <;> rcases z2 with u2 | u2
        · exact u1.symm.trans u2
        · simp [tag, u1, u2, iR] at a1
        · simp [tag, u1, u2, iR] at a1
        · exact u1.symm.trans u2
    let mk1 (q : EdgeSlot r) (ab : Fin 2 × Fin 2) : B₁ q :=
      ⟨mkSlot (p q.1.1 ab.1) (p q.1.2 ab.2) (n1 q _ _), mem_image_of_mem _ (mem_univ ab)⟩
    let mk2 (q : Fin r × R) (b : Fin 2) : B₂ q :=
      ⟨mkSlot (p q.1 b) q.2.1 (n2 q.1 q.2 b), mem_image_of_mem _ (mem_univ b)⟩
    let g₁ (q) (f : B₁ q → Bool) := IsPartialMatching 2 2 (f ∘ mk1 q)
    let g₂ (q) (f : B₂ q → Bool) := ¬(f (mk2 q 0) = true ∧ f (mk2 q 1) = true)
    let _ (q) := Classical.decPred (g₁ q); let _ (q) := Classical.decPred (g₂ q)
    have hc1 : ∀ q ∈ univ, ((univ.filter (g₁ q)).card : ℝ) ≤ 7 / 16 * (2 : ℝ) ^ (B₁ q).card :=
      fun q _ => by
        let e1 : Fin 2 × Fin 2 ≃ B₁ q := Equiv.ofBijective (mk1 q)
          ⟨fun x y h => ((mkSlot_mem_iff (n1 q x.1 x.2) (n1 q y.1 y.2)).mp
            (Subtype.ext_iff.mp h)).elim (fun h => Prod.ext (pi h.1).2 (pi h.2).2)
              fun h => (q.2.ne (pi h.1).1).elim,
           fun ⟨_, he⟩ => let ⟨ab, _, h⟩ := mem_image.mp he; ⟨ab, Subtype.ext h⟩⟩
        rw [show (B₁ q).card = 4 by rw [← Fintype.card_coe, ← Fintype.card_congr e1]; simp,
          show (univ.filter (g₁ q)).card = 7 by
            rw [← card_k22_partial_matching, ← Fintype.card_subtype, ← Fintype.card_subtype]
            exact Fintype.card_congr
              ((Equiv.arrowCongr e1 (Equiv.refl Bool)).symm.subtypeEquiv fun _ => Iff.rfl)]
        norm_num
    have hc2 : ∀ q ∈ univ, ((univ.filter (g₂ q)).card : ℝ) ≤ 3 / 4 * (2 : ℝ) ^ (B₂ q).card :=
      fun q _ => by
        have hBc : (B₂ q).card = 2 := by
          rw [card_image_of_injective _ fun b₁ b₂ h => ((mkSlot_mem_iff (n2 q.1 q.2 b₁)
            (n2 q.1 q.2 b₂)).mp h).elim (fun h => (pi h.1).2) fun h => (n2 _ _ _ h.1).elim]; simp
        have hle := card_le_card (s := univ.filter (g₂ q)) (t := univ.erase fun _ => true)
          fun _ h => mem_erase.mpr ⟨fun e => (mem_filter.mp h).2 (by simp [e]), mem_univ _⟩
        simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, hBc] at hle
        rw [hBc]; norm_num; exact_mod_cast (show (univ.filter (g₂ q)).card ≤ 3 by omega)
    have hno {G} {i z} {b₁ b₂ : Fin 2} (h : b₁ ≠ b₂) (a1 : G.Adj (p i b₁) z)
        (a2 : G.Adj (p i b₂) z) (hz : IsZeroCodegEdge G (p i 0) (p i 1)) : False := by
      fin_cases b₁ <;> fin_cases b₂
      · exact h rfl
      · exact hz.2 z ⟨a1, a2⟩
      · exact hz.2 z ⟨a2, a1⟩
      · exact h rfl
    have hB3 : B₃.card = r := by
      rw [card_image_of_injective _ fun _ _ h =>
        ((mkSlot_mem_iff _ _).mp h).elim (fun h => (pi h.1).1) fun h => (pi h.1).1]; simp
    have h7 : (7 : ℝ) / 16 ≤ (2 : ℝ) ^ (-(7 : ℝ) / 6) :=
      rpow_le_of_pow_le (k := 6) (by norm_num) (by norm_num)
    refine (card_edgeSlot_three_families univ B₁ univ B₂ B₃ hd1 hd2
      (fun _ _ _ _ => disjoint_left.mpr fun _ h1 h2 => by
        simpa [Sym2.eq_iff] using (t1 h1).symm.trans (t2 h2).1)
      (fun q _ => disjoint_left.mpr fun _ h1 h3 => let ⟨_, hi⟩ := t3 h3
        (Sym2.eq_iff.mp ((t1 h1).symm.trans hi)).elim
          (fun ⟨a, b⟩ => q.2.ne (by simpa using a.trans b.symm))
          fun ⟨a, b⟩ => q.2.ne (by simpa using a.trans b.symm))
      (fun _ _ => disjoint_left.mpr fun _ h2 h3 =>
        let ⟨_, hi⟩ := t3 h3; by simpa [Sym2.eq_iff] using (t2 h2).1.symm.trans hi)
      g₁ g₂ (fun _ => true) hc1 hc2 (by norm_num) (by norm_num)
      {G' | ∀ i, IsZeroCodegEdge G' (p i 0) (p i 1)} fun G hG => by
        have hz := (mem_filter.mp hG).2
        have sl {u v} (h : u ≠ v) (s : simpleGraphSlotEquiv G (mkSlot u v h) = true) :=
          (simpleGraphSlotEquiv_mkSlot G h).mp s
        exact ⟨fun q _ => ⟨fun _ => card_le_one.mpr fun _ h1 _ h2 => Classical.byContradiction
            fun h => hno h (sl (n1 q _ _) (mem_filter.mp h1).2).symm
              (sl (n1 q _ _) (mem_filter.mp h2).2).symm (hz q.1.2),
          fun _ => card_le_one.mpr fun _ h1 _ h2 => Classical.byContradiction
            fun h => hno h (sl (n1 q _ _) (mem_filter.mp h1).2)
              (sl (n1 q _ _) (mem_filter.mp h2).2) (hz q.1.1)⟩,
          fun q _ ⟨a, b⟩ => (hz q.1).2 q.2.1 ⟨sl (n2 q.1 q.2 0) a, sl (n2 q.1 q.2 1) b⟩,
          fun ⟨_, he⟩ => let ⟨i, _, hi⟩ := mem_image.mp he
            hi ▸ (simpleGraphSlotEquiv_mkSlot G (n3 i)).mpr (hz i).1⟩).trans ?_
    simp only [card_univ, card_edgeSlot, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      hRc, hB3]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) h7 _) (by positivity))
      (pow_le_pow_left₀ (by norm_num) three_fourths_le_rpow _) (by positivity) (by positivity))
      (show ((1 : ℝ) / 2) ^ r ≤ ((2 : ℝ) ^ (-1 : ℝ)) ^ r by norm_num)
      (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_natCast 2 (m.choose 2)]; simp only [s3_rpow_pow, s3_rpow_add]
    refine s3_rpow_le ?_; rw [Nat.cast_mul, Nat.cast_sub (not_lt.mp h2r), Nat.cast_mul]
    push_cast; nlinarith [s3_choose_two_real r, show (13 : ℝ) * r ≤ 6 * m + 25 by exact_mod_cast hr]
  have hun : ({G' : SimpleGraph (Fin m) | r ≤ zeroCodegMatch G'} : Finset _).card ≤
      ∑ p ∈ Fams, ({G' | ∀ i, IsZeroCodegEdge G' (p i 0) (p i 1)} : Finset _).card := by
    simp_rw [card_filter]; rw [sum_comm]; refine sum_le_sum fun G' _ => ?_
    split_ifs with h
    · obtain ⟨p₀, hi₀, hz₀, _⟩ := exists_zeroCodegMatch G'
      let p (i : Fin r) := p₀ (Fin.castLE h i)
      refine (if_pos (show ∀ i, IsZeroCodegEdge G' (p i 0) (p i 1) from fun _ =>
        hz₀ _)).symm.trans_le
        (single_le_sum (f := fun q => if ∀ i, IsZeroCodegEdge G' (q i 0) (q i 1) then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ p, fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ e => by
            simpa [Prod.ext_iff, Fin.ext_iff] using @hi₀ (Fin.castLE h i₁, b₁)
              (Fin.castLE h i₂, b₂) e⟩))
    · exact Nat.zero_le _
  refine (Nat.cast_le.mpr hun).trans ?_; rw [Nat.cast_sum]; refine (sum_le_sum hfix).trans ?_
  rw [sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hc : Fams.card ≤ (m + 1) ^ (2 * r) := (card_filter_le _ _).trans
    (by simpa [← pow_mul, mul_comm 2 r] using Nat.pow_le_pow_left m.le_succ (2 * r))
  exact_mod_cast hc

open Finset in
private lemma s3_card_perm_supp_le (n k : ℕ) :
    let _ : Fintype (Equiv.Perm (Fin n)) := Fintype.ofFinite _
    ({π : Equiv.Perm (Fin n) | (s3_supp π).card = k} : Finset _).card ≤ n ^ k := by
  intro _
  rw [← filter_true_of_mem (s := {π | (s3_supp π).card = k}) (fun π h =>
      mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp h).2⟩),
    ← sum_card_fiberwise_eq_card_filter]
  refine ((sum_le_sum fun M hM => show _ ≤ k.factorial from ?_).trans_eq
    (by simp [card_powersetCard, mul_comm])).trans
    ((Nat.descFactorial_eq_factorial_mul_choose n k).symm.trans_le (n.descFactorial_le_pow k))
  let _ : Fintype (Equiv.Perm M) := Fintype.ofFinite _
  rw [← s3_card_perm_fin k, ← Nat.card_congr (Equiv.permCongr
    (Fintype.equivFinOfCardEq ((Fintype.card_coe M).trans (mem_powersetCard.mp hM).2))),
    Nat.card_eq_fintype_card, ← card_univ]
  refine card_le_card_of_injOn (fun π => if h : s3_supp π = M then
      π.subtypePerm fun x => by simp [← h] else 1) (fun _ _ => mem_univ _)
    fun π₁ h₁ π₂ h₂ heq => Equiv.ext fun x => ?_
  have m1 := (mem_filter.mp h₁).2; have m2 := (mem_filter.mp h₂).2
  simp only [m1, m2, ↓reduceDIte] at heq
  by_cases hx : x ∈ M
  · exact Subtype.ext_iff.mp (Equiv.congr_fun heq ⟨x, hx⟩)
  · exact (by simpa [← m1] using hx : π₁ x = x).trans (by simpa [← m2] using hx : π₂ x = x).symm

private lemma s3_burnside_small_exp {n k : ℕ} (hn : 8000000000 ≤ n) (hsmall : 100 * k < 28 * n) :
    let m := n - k - 1
    let r₀ := (46 * n - 120 * k) * m / (100 * n) + 1
    let sub : ℝ := (k : ℝ) * (2 * n - k - 6) / 4
    let rhs : ℝ := -2 - (k : ℝ) * n / 2000 - 6 / 5 * n
    13 * r₀ ≤ 6 * m + 25 ∧
      (23 : ℝ) / 11 * ↑((k / 2 + 1) * r₀ + (k + 1).choose 2) -
        (m : ℝ) ^ 2 / 300000000 - sub ≤ rhs ∧
      (n : ℝ) / 2000 * ↑(2 * r₀) - 3 / 10 * r₀ * m + (1183 / 10000 * (n : ℝ) ^ 2 + 60 * n) -
        sub ≤ rhs := by
  intro m r₀ sub rhs; have hnr : (8000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hkr : (k : ℝ) ≤ 28 / 100 * n := by
    linarith [show (100 : ℝ) * k ≤ 28 * n by exact_mod_cast hsmall.le]
  have hmr : (m : ℝ) = n - k - 1 := by
    rw [show m = n - (k + 1) by omega, Nat.cast_sub (show k + 1 ≤ n by omega)]; push_cast; ring
  set x : ℝ := k / n; have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 28 / 100 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hkx : (k : ℝ) = x * n := (div_mul_cancel₀ _ (by positivity)).symm
  set α : ℝ := 23 / 50 - 6 / 5 * x
  have hα : α * (100 * n) = ((46 * n - 120 * k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 120 * k ≤ 46 * n by omega)]; push_cast; simp only [α, hkx]; ring
  have hr_lb : α * m ≤ r₀ := by
    have h : (((46 * n - 120 * k) * m : ℕ) : ℝ) ≤ 100 * n * r₀ := by
      exact_mod_cast (Nat.lt_mul_div_succ _ (show 0 < 100 * n by omega)).le
    rw [Nat.cast_mul, ← hα] at h; nlinarith
  have hr_ub : (r₀ : ℝ) ≤ α * m + 1 := by
    have h : (((r₀ - 1) * (100 * n) : ℕ) : ℝ) ≤ ((46 * n - 120 * k) * m : ℕ) := by
      exact_mod_cast Nat.div_mul_le_self ((46 * n - 120 * k) * m) (100 * n)
    rw [Nat.cast_mul, Nat.cast_sub (Nat.succ_pos _), Nat.cast_mul (46 * n - 120 * k), ← hα] at h
    dsimp only [r₀]; push_cast at h ⊢; nlinarith
  have hr_n : (r₀ : ℝ) ≤ n := by dsimp only [α] at hr_ub; nlinarith
  clear_value m r₀; clear hα; refine ⟨by
    exact_mod_cast (show (13 : ℝ) * r₀ ≤ 6 * m + 25 by dsimp [α] at hr_ub; nlinarith), ?_, ?_⟩
  · push_cast
    have hkd : ((k / 2 : ℕ) + 1 : ℝ) * r₀ ≤ ((k : ℝ) / 2 + 1) * r₀ := mul_le_mul_of_nonneg_right
      (by linarith [show (2 : ℝ) * (k / 2 : ℕ) ≤ k by exact_mod_cast k.mul_div_le 2])
      (by positivity)
    have hch := s3_choose_two_le_sq (k + 1); push_cast at hch
    have h1 := mul_le_mul_of_nonneg_left
      (show (r₀ : ℝ) ≤ α * (1 - x) * n + 1 by nlinarith [show 0 ≤ α by dsimp [α]; linarith])
      (Nat.cast_nonneg (α := ℝ) k)
    have h2 := mul_le_mul_of_nonneg_right
      (show 23 / 22 * α * (1 - x) + 23 / 22 * x - (2 - x) / 4 ≤ -1 / 60 by dsimp [α]; nlinarith)
      (by positivity : (0 : ℝ) ≤ k * n)
    dsimp only [sub, rhs]; linarith [show (k : ℝ) ^ 2 = x * (k * n) by rw [hkx]; ring,
      show (k : ℝ) * (2 * n - k) / 4 = (2 - x) / 4 * (k * n) by rw [hkx]; ring,
      show 2000000000 * (n : ℝ) ≤ m ^ 2 by nlinarith,
      Nat.cast_nonneg (α := ℝ) k, show (0 : ℝ) ≤ k * n by positivity]
  · push_cast
    have hf : (128 : ℝ) / 1000 ≤ 3 / 10 * α * (1 - x) ^ 2 + x * (2 - x) / 4 := by
      linarith [show 3 / 10 * α * (1 - x) ^ 2 + x * (2 - x) / 4 - 128 / 1000 =
          9 / 25 * (x ^ 2 * (28 / 100 - x)) + 317 / 625 * (x - 85 / 634) ^ 2 + 7 / 7925 by
          dsimp [α]; ring,
        mul_nonneg (sq_nonneg x) (show 0 ≤ 28 / 100 - x by linarith), sq_nonneg (x - 85 / 634)]
    have hrm : α * (1 - x) ^ 2 * (n : ℝ) ^ 2 - 2 * n ≤ r₀ * m :=
      have h2 : (1 - x) ^ 2 * (n : ℝ) ^ 2 - 2 * n ≤ m ^ 2 := by
        rw [show (m : ℝ) = (1 - x) * n - 1 by linarith]; nlinarith
      by nlinarith [mul_le_mul_of_nonneg_right hr_lb (show (0 : ℝ) ≤ m by linarith),
        mul_le_mul_of_nonneg_left h2 (show 0 ≤ α by dsimp [α]; linarith),
        show α ≤ 1 by dsimp [α]; linarith]
    have hfn := mul_le_mul_of_nonneg_right hf (sq_nonneg (n : ℝ))
    have hkx2 : (k : ℝ) * (2 * n - k) / 4 = x * (2 - x) / 4 * n ^ 2 := by rw [hkx]; ring
    dsimp only [sub, rhs]; linarith [Nat.cast_nonneg (α := ℝ) k, show (0 : ℝ) ≤ k * n by positivity,
      show 400000000 * (n : ℝ) ≤ n ^ 2 by nlinarith, show (k : ℝ) * n ≤ n ^ 2 by nlinarith,
      show (r₀ : ℝ) * n ≤ n ^ 2 by nlinarith]

private noncomputable def s3_fixSum {n : ℕ} (π : Equiv.Perm (Fin n)) : ℝ :=
  let _ := Classical.decPred fun G => permGraph π G = G ∧ IsEulerian G
  ∑ G with permGraph π G = G ∧ IsEulerian G, ((17 : ℝ) / 4) ^ dStar G

open Finset in
private lemma s3_burnside_sum {N₀ : ℕ} (hN₀ : 16 * 2000 ^ 2 ≤ N₀)
    (hper : ∀ n ≥ N₀, ∀ (π : Equiv.Perm (Fin n)) (k : ℕ), (s3_supp π).card = k → 2 ≤ k → k ≤ n →
      s3_fixSum π ≤ if k = 2 then 9000 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n)
        else (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - (k : ℝ) * n / 2000 - 6 / 5 * n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 4,
      let _ : Fintype (Equiv.Perm (Fin n)) := Fintype.ofFinite _
      (∑ π ∈ univ.erase (1 : Equiv.Perm (Fin n)), s3_fixSum π) ≤
        C * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n)) := by
  let _ (k : ℕ) : Fintype (Equiv.Perm (Fin k)) := Fintype.ofFinite _
  refine s3_bound_all (f := fun k => ∑ π ∈ univ.erase (1 : Equiv.Perm (Fin k)), s3_fixSum π)
    (g := fun k => (k : ℝ) ^ 2 * (2 : ℝ) ^ (((k - 1).choose 2 : ℝ) - k)) (N := N₀) (n₀ := 4)
    (B := 10000) (by norm_num) (fun k hk => by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      positivity) fun n hn => ?_
  have hnl : (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2000) :=
    (le_add_of_nonneg_right zero_le_one).trans (s3_add_one_le_rpow (hN₀.trans hn))
  rw [← sum_fiberwise_of_maps_to (t := Icc 2 n) (g := fun π => (s3_supp π).card) (fun π hπ => by
      obtain ⟨x, hx⟩ : ∃ x, π x ≠ x := Classical.byContradiction fun h =>
        ne_of_mem_erase hπ (Equiv.ext fun x => Classical.not_not.mp (not_exists.mp h x))
      exact mem_Icc.mpr ⟨(card_pair hx.symm).symm.trans_le (card_le_card
        (insert_subset_iff.mpr ⟨by simp [hx], by simp [π.injective.ne hx]⟩)),
        (card_filter_le _ _).trans_eq (by simp)⟩),
    show Icc 2 n = insert 2 (Icc 3 n) by ext; simp; omega, sum_insert (by simp)]
  have hpk (k) : (({π ∈ univ.erase (1 : Equiv.Perm (Fin n)) |
      (s3_supp π).card = k} : Finset _).card : ℝ) ≤ (n : ℝ) ^ k :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (erase_subset _ _)))).trans
      (by exact_mod_cast s3_card_perm_supp_le n k)
  have hk2 : (∑ π ∈ univ.erase (1 : Equiv.Perm (Fin n)) with (s3_supp π).card = 2, s3_fixSum π) ≤
      (n : ℝ) ^ 2 * (9000 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n)) :=
    (sum_le_sum fun π h => by
      simpa using hper n hn π 2 (mem_filter.mp h).2 le_rfl (by omega)).trans
      (by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hpk 2) (by positivity))
  have hk3 : (∑ k ∈ Icc 3 n,
      ∑ π ∈ univ.erase (1 : Equiv.Perm (Fin n)) with (s3_supp π).card = k, s3_fixSum π) ≤
      n * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) := by
    refine (sum_le_sum fun k hk =>
      show _ ≤ (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) from ?_).trans ?_
    · obtain ⟨_, hkn⟩ := mem_Icc.mp hk
      have hpw := (hpk k).trans ((pow_le_pow_left₀ (by positivity) hnl k).trans_eq
        (s3_rpow_pow _ k))
      refine ((sum_le_sum fun π h => by
        simpa [show k ≠ 2 by omega] using hper n hn π k (mem_filter.mp h).2 (by omega) hkn).trans
        (show _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2000 * k) * _ by
          rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hpw (by positivity))).trans
        (by rw [s3_rpow_add]; exact s3_rpow_le (by linarith))
    · rw [sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Nat.card_Icc]; exact_mod_cast (show n + 1 - 3 ≤ n by omega)
  have hE : (0 : ℝ) ≤ (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) := by positivity
  have hns : (n : ℝ) ≤ n ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)]
  linarith [mul_le_mul_of_nonneg_right hns hE, mul_nonneg (sq_nonneg (n : ℝ)) hE]

private lemma s3_burnside_decay {n k : ℕ} (hn : 1000 ≤ n) (h3 : 3 ≤ k) (h28 : 100 * k < 28 * n) :
    (11 : ℝ) / 10 * ((k : ℝ) + 1) ^ 2 - k * (2 * n - k - 6) / 4 ≤
      -5 - (k : ℝ) * n / 2000 - 6 / 5 * n := by
  have : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have : (100 : ℝ) * k ≤ 28 * n := by exact_mod_cast h28.le
  by_cases hk : k ≤ 11
  · nlinarith [show (k : ℝ) ≤ 11 by exact_mod_cast hk]
  · have : (12 : ℝ) ≤ k := by exact_mod_cast show 12 ≤ k by omega
    have := mul_le_mul_of_nonneg_left
      (show (27 : ℝ) / 20 * k - n / 2 ≤ -122 / 1000 * n by linarith) (Nat.cast_nonneg (α := ℝ) k)
    nlinarith

open Finset in
private lemma burnside_nonid_eulerian_weighted_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
      let _ : Fintype (Equiv.Perm (Fin n)) := Fintype.ofFinite _
      let _ : ∀ π : Equiv.Perm (Fin n), DecidablePred fun G =>
        permGraph π G = G ∧ IsEulerian G := fun _ => Classical.decPred _
      (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
        ∑ G ∈ Finset.univ.filter (fun G => permGraph π G = G ∧ IsEulerian G),
          ((17 : ℝ) / 4) ^ dStar G) ≤
        C * (n : ℝ) ^ 2 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - (n : ℝ)) := by
  obtain ⟨m₀, hm₀⟩ := gnp_nonpseudo_weighted_tail
  obtain ⟨C, hC0, hC⟩ := s3_burnside_sum (N₀ := max (2 * m₀ + 10) 18000000000) (by omega)
    fun n hn π k hk hk2 hkn => by
    dsimp only [s3_fixSum]; let _ := Classical.decPred fun G => permGraph π G = G ∧ IsEulerian G
    have hnr : (18000000000 : ℝ) ≤ n := by exact_mod_cast show 18000000000 ≤ n by omega
    set U := (2 : ℝ) ^ ((1183 : ℝ) / 10000 * (n : ℝ) ^ 2 + 60 * n)
    have hdG (G : SimpleGraph (Fin n)) : ((17 : ℝ) / 4) ^ dStar G ≤ U :=
      (s3_pow_le_rpow (by norm_num) le_rfl _).trans <| s3_rpow_le <| by
        have hq := dStar_quadratic_le G 500; rw [Fintype.card_fin] at hq
        linarith [mul_le_mul_of_nonneg_right
          (by norm_num : (1 : ℝ) / 18 + 1 / (2 * (500 + 1)) ≤ 1018 / 18000) (sq_nonneg (n : ℝ))]
    have hq4 : ((k * (2 * n - k) / 4 : ℕ) : ℝ) ≤ (k : ℝ) * (2 * n - k) / 4 := by
      have h : (4 : ℝ) * (k * (2 * n - k) / 4 : ℕ) ≤ ((k * (2 * n - k) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_le _ 4
      rw [Nat.cast_mul, Nat.cast_sub (show k ≤ 2 * n by omega)] at h; push_cast at h; linarith
    have hbig_end (hb : 28 * n ≤ 100 * k) :
        (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - (k : ℝ) * (2 * n - k) / 4 + 3 * n) * U ≤
          (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - (k : ℝ) * n / 2000 - 6 / 5 * n) := by
      dsimp only [U]; rw [s3_rpow_add]; refine s3_rpow_le ?_
      have hkr : (28 : ℝ) / 100 * n ≤ k := by
        linarith [show (28 : ℝ) * n ≤ 100 * k by exact_mod_cast hb]
      have hknr : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have nn := Nat.cast_nonneg (α := ℝ) n
      linarith [mul_nonneg (sub_nonneg.mpr hkr) (sub_nonneg.mpr hknr),
        show ((k : ℝ) - 28 / 100 * n) * (n - k) =
          k * (2 * n - k) - 72 / 100 * (k * n) - 28 / 100 * n ^ 2 by ring,
        mul_le_mul_of_nonneg_right hkr nn, mul_le_mul_of_nonneg_right hknr nn,
        mul_le_mul_of_nonneg_right hnr nn, sq (n : ℝ)]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp only [show k ≠ 2 by omega, ↓reduceIte]
      have hfull := eq_univ_of_card _ (hk.trans (Fintype.card_fin k).symm)
      refine ((sum_le_sum fun G _ => hdG G).trans ?_).trans (hbig_end (by omega))
      rw [sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
        (s3_card_fix_fiber_le π ⟨0, by omega⟩ _ (fun _ h => (mem_filter.mp h).2)
          fun _ _ _ _ x hx => (hx (by simp [hfull])).elim)).trans ?_) (by positivity)
      rw [hk, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      have hc := s3_choose_two_real (k - 1); rw [Nat.cast_sub (show 1 ≤ k by omega)] at hc
      push_cast at hc; exact s3_rpow_le
        (by linarith [show ((k : ℝ) - 1) * (k - 1 - 1) = k * (2 * k - k) - 3 * k + 2 by ring])
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (show 0 < (univ \ s3_supp π).card by
      simp [card_sdiff_of_subset (subset_univ _), hk]; omega)
    set m := n - k - 1
    have hEc : (insert v₀ (s3_supp π)).card = k + 1 := by
      rw [card_insert_of_notMem (mem_sdiff.mp hv₀).2, hk]
    let eW : {x // x ∉ insert v₀ (s3_supp π)} ≃ Fin m := Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hEc, Fintype.card_fin]; omega)
    have hch : ((n - 1).choose 2 : ℝ) - m.choose 2 = (k : ℝ) * (2 * n - k - 3) / 2 := by
      have h1 := s3_choose_two_real (n - 1); have h2 := s3_choose_two_real m
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h1
      rw [show (m : ℝ) = n - (k + 1) by
        rw [show m = n - (k + 1) by omega, Nat.cast_sub (by omega)]; push_cast; rfl] at h2
      linarith [show 2 * (((n - 1).choose 2 : ℝ) - m.choose 2) = k * (2 * n - k - 3) by
        rw [mul_sub, h1, h2]; ring]
    have hfib (wt : SimpleGraph (Fin m) → ℝ) (hwt : ∀ H, 0 ≤ wt H)
        (hpt : ∀ G, permGraph π G = G ∧ IsEulerian G →
          ((17 : ℝ) / 4) ^ dStar G ≤ wt ((G.comap Subtype.val).comap eW.symm)) :
        (∑ G with permGraph π G = G ∧ IsEulerian G, ((17 : ℝ) / 4) ^ dStar G) ≤
          (2 : ℝ) ^ (k * (2 * n - k) / 4) * ∑ H, wt H := by
      let _ := Classical.decEq (SimpleGraph (Fin m))
      refine (sum_le_sum fun G h => hpt G (mem_filter.mp h).2).trans ?_
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun G : SimpleGraph (Fin n) =>
        (G.comap Subtype.val).comap eW.symm) (fun _ _ => mem_univ _), mul_sum]
      refine sum_le_sum fun H _ => ?_
      rw [sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2], sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hwt H)
      exact_mod_cast hk ▸ s3_card_fix_fiber_le π v₀ _
        (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2) fun _ h1 _ h2 x hx y hy => by
          simpa using congrFun (congrFun (congrArg SimpleGraph.Adj
            ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)) (eW ⟨x, hx⟩)) (eW ⟨y, hy⟩)
    by_cases hbig : 28 * n ≤ 100 * k
    · simp only [show k ≠ 2 by omega, ↓reduceIte]
      refine ((hfib (fun _ => U) (fun _ => by positivity) fun G _ => hdG G).trans ?_).trans
        (hbig_end hbig)
      rw [sum_const, card_univ, card_simpleGraph_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow,
        Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast, s3_rpow_add]
      exact mul_le_mul_of_nonneg_right
        (s3_rpow_le (by linarith [show (k : ℝ) ≤ n by exact_mod_cast hlt.le])) (by positivity)
    have hsmall : 100 * k < 28 * n := not_le.mp hbig
    let _ := Classical.decPred (IsCentDense (W := Fin m))
    let ps (H : SimpleGraph (Fin m)) := IsCentDense H ∧ 4500 * pseudoDefect H ≤ m
    let r₀ := (46 * n - 120 * k) * m / (100 * n) + 1
    let c₁ : ℝ := ((17 : ℝ) / 4) ^ (1 + (k + 1).choose 2)
    let c₃ : ℝ := ((17 : ℝ) / 4) ^ ((k / 2 + 1) * r₀ + (k + 1).choose 2)
    let w₂ (H : SimpleGraph (Fin m)) : ℝ :=
      if IsCentDense H ∧ 1 ≤ pseudoDefect H ∧ 4500 * pseudoDefect H ≤ m then
        ((17 : ℝ) / 4) ^ (1 + (k + 1 + pseudoDefect H).choose 2) else 0
    let w₃ (H : SimpleGraph (Fin m)) : ℝ := if ¬ps H then ((17 : ℝ) / 4) ^ dStar H else 0
    let w₄ (H : SimpleGraph (Fin m)) : ℝ := if r₀ ≤ zeroCodegMatch H then U else 0
    have hwn (H) : 0 ≤ w₂ H ∧ 0 ≤ c₃ * w₃ H ∧ 0 ≤ w₄ H :=
      ⟨by dsimp [w₂]; split_ifs <;> positivity, by dsimp [w₃]; split_ifs <;> positivity,
       by dsimp [w₄]; split_ifs <;> positivity⟩
    set sub : ℝ := (k : ℝ) * (2 * n - k - 6) / 4
    set Bexp := ((n - 1).choose 2 : ℝ) - m.choose 2 - sub
    set Texp : ℝ := if k = 2 then ((n - 1).choose 2 : ℝ) - n
      else ((n - 1).choose 2 : ℝ) - (k : ℝ) * n / 2000 - 6 / 5 * n
    have hstep := (hfib (fun H => c₁ + w₂ H + c₃ * w₃ H + w₄ H)
      (fun H => by obtain ⟨_, _, _⟩ := hwn H; linarith [show 0 ≤ c₁ by positivity]) fun G hG => by
        set G₀ := G.comap (Subtype.val : {x // x ∉ insert v₀ (s3_supp π)} → Fin n)
        set H := G₀.comap eW.symm; obtain ⟨_, _, _⟩ := hwn H; have : 0 ≤ c₁ := by positivity
        have htr := isCentDense_and_defect_map eW G₀
        by_cases hps : ps H
        · obtain ⟨_, _, _, hKc, _, _, _, _, hdS, _⟩ := supergraph_dStar_of_centDense G _
            (htr.1.mp hps.1) (by rw [Fintype.card_congr eW, Fintype.card_fin]; omega)
          rw [hEc, ← htr.2] at hKc
          have hle : ((17 : ℝ) / 4) ^ dStar G ≤
              ((17 : ℝ) / 4) ^ (1 + (k + 1 + pseudoDefect H).choose 2) :=
            pow_le_pow_right₀ (by norm_num) (hdS.trans (by gcongr))
          by_cases hq : pseudoDefect H = 0
          · linarith [show _ ≤ c₁ by simpa [c₁, hq] using hle]
          · linarith [show _ ≤ w₂ H by
              simpa [w₂, hps.1, hps.2, show 1 ≤ pseudoDefect H by omega] using hle]
        · by_cases hr : r₀ ≤ zeroCodegMatch H
          · linarith [show _ ≤ w₄ H by simpa [w₄, hr] using hdG G]
          · have hdb := dStar_le_of_fix_perm π v₀ G hG.1
            change dStar G ≤ dStar G₀ + (_ / 2 + 1) * zeroCodegMatch G₀ +
              (insert v₀ (s3_supp π)).card.choose 2 at hdb
            rw [dStar_of_iso (G := G₀) (H := H) ⟨eW, by simp [H]⟩, hk,
              ← s3_zeroCodegMatch_comap eW G₀, hEc] at hdb
            refine le_trans (b := c₃ * w₃ H) ?_ (by linarith)
            simp only [c₃, w₃, hps, not_false_eq_true, ↓reduceIte, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (hdb.trans <| by
              have : zeroCodegMatch H ≤ r₀ := by omega
              linarith [Nat.mul_le_mul_left (k / 2 + 1) this])).trans
      (mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ Bexp by
        rw [← Real.rpow_natCast]; exact s3_rpow_le (by dsimp [Bexp, sub]; linarith))
        (sum_nonneg fun H _ => by obtain ⟨_, _, _⟩ := hwn H; linarith [show 0 ≤ c₁ by positivity]))
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, card_simpleGraph_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (m.choose 2), mul_add] at hstep
    have hq {e} (he : Bexp + e ≤ -2 + Texp) :
        (2 : ℝ) ^ Bexp * (2 : ℝ) ^ e ≤ 1 / 4 * (2 : ℝ) ^ Texp := by
      rw [s3_rpow_add]; exact s3_rpow_le_quarter he
    have htl {a} (ha : a - sub ≤ -2 - (k : ℝ) * n / 2000 - 6 / 5 * n) :
        Bexp + (m.choose 2 + a) ≤ -2 + Texp := by
      dsimp [Bexp, Texp]; split_ifs <;> linarith [show (0 : ℝ) ≤ k * n by positivity]
    obtain ⟨hr13, ht3, ht4⟩ := s3_burnside_small_exp (n := n) (k := k) (by omega) hsmall
    have hdec (h : k ≠ 2) := s3_burnside_decay (by omega) (by omega) hsmall
    have hb2 : (2 : ℝ) ^ Bexp * ∑ H, w₂ H ≤ 1 / 4 * (2 : ℝ) ^ Texp :=
      (mul_le_mul_of_nonneg_left (s3_defect_band_le (k := k) (by omega) (by norm_num) le_rfl)
        (by positivity)).trans <| hq <| by
          dsimp [Bexp, Texp, sub]; split_ifs with h2
          · subst h2; rw [show m = n - 3 by omega, Nat.cast_sub (by omega)]; push_cast; linarith
          · linarith [Nat.cast_nonneg (α := ℝ) m, hdec h2]
    have hb3 : (2 : ℝ) ^ Bexp * (c₃ * ∑ H, w₃ H) ≤ 1 / 4 * (2 : ℝ) ^ Texp :=
      (mul_le_mul_of_nonneg_left (mul_le_mul (s3_pow_le_rpow (by norm_num) le_rfl _)
        (hm₀ m (by omega) _ (by norm_num) le_rfl)
        (sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)) (by positivity)).trans
        (by rw [s3_rpow_add]; exact hq (by linarith [htl ht3]))
    have hb4 : (2 : ℝ) ^ Bexp * ∑ H, w₄ H ≤ 1 / 4 * (2 : ℝ) ^ Texp := by
      have hml : (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) / 2000) :=
        (show (m : ℝ) + 1 ≤ n + 1 by exact_mod_cast (show m + 1 ≤ n + 1 by omega)).trans
          (s3_add_one_le_rpow (by omega))
      dsimp [w₄]; rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((card_zeroCodegMatch_ge_le hr13).trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (by positivity) hml _).trans_eq (s3_rpow_pow _ _)) (by positivity)))
        (by positivity)) (by positivity)).trans ?_
      dsimp [U]; rw [s3_rpow_add, s3_rpow_add]; exact hq (by linarith [htl ht4])
    split_ifs with he2
    · have : (2 : ℝ) ^ Bexp * ((2 : ℝ) ^ (m.choose 2 : ℝ) * c₁) ≤ 8999 * (2 : ℝ) ^ Texp := by
        rw [← mul_assoc, s3_rpow_add, show Bexp + m.choose 2 = 4 + Texp by
          simp [Bexp, Texp, sub, he2]; ring, ← s3_rpow_add, mul_right_comm]; dsimp [c₁]; rw [he2]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      simp only [Texp, he2, ↓reduceIte] at *
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) by positivity]
    · have : (2 : ℝ) ^ Bexp * ((2 : ℝ) ^ (m.choose 2 : ℝ) * c₁) ≤ 1 / 4 * (2 : ℝ) ^ Texp :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (s3_pow_le_rpow (by norm_num) le_rfl _) (by positivity)) (by positivity)).trans <| by
            rw [s3_rpow_add]; refine hq (htl ?_)
            have hch' := s3_choose_two_le_sq (k + 1); dsimp only [sub]; push_cast at hch' ⊢
            linarith [sq_nonneg ((k : ℝ) + 1), hdec he2]
      simp only [Texp, he2, ↓reduceIte] at *; linarith
  exact ⟨C, hC0, fun n hn => by
    intro _ _; exact (le_of_eq (sum_congr rfl fun _ _ => rfl)).trans
      ((hC n hn).trans_eq (mul_assoc _ _ _).symm)⟩

/-! ### Theorems 4--7: Eulerian partition function, Conjecture 6.6, and isolated-triangle excess -/

/-- Mean split-component count across connected Eulerian isomorphism classes of order `n`. -/
noncomputable def meanSplitCount (n : ℕ) : ℝ :=
  (∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected ∧ IsEulerian D.out}
      (fun D => (splitCount D.out : ℝ)) C) / (connEulerianCount n : ℝ)

/-- Automorphism equivalence relation on QLCs of `G` via pushforward along `f : G ≃g G`. -/
def qlcAutSetoid {V : Type*} (G : SimpleGraph V) : Setoid (QLC G) :=
  ⟨fun c₁ c₂ => ∃ f : G ≃g G, qlcMapIso f c₁ = c₂,
    ⟨fun c => ⟨SimpleGraph.Iso.refl, match c with | ⟨_, _, _, _, _, _, _, _⟩ => rfl⟩,
     fun {c₁ _} ⟨f, hf⟩ => ⟨f.symm, hf ▸ (show qlcMapIso f.symm (qlcMapIso f c₁) =
         qlcMapIso (f.trans f.symm) c₁ from match c₁ with | ⟨_, _, _, _, _, _, _, _⟩ => rfl).trans
       ((congrArg (fun g : G ≃g G => qlcMapIso g c₁) (RelIso.ext f.symm_apply_apply)).trans
         (show qlcMapIso SimpleGraph.Iso.refl c₁ = c₁ from
           match c₁ with | ⟨_, _, _, _, _, _, _, _⟩ => rfl))⟩,
     fun {c₁ _ _} ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ =>
       ⟨f₁.trans f₂, h₂ ▸ h₁ ▸ match c₁ with | ⟨_, _, _, _, _, _, _, _⟩ => rfl⟩⟩⟩

/-- Automorphism equivalence relation on star-preserving QLCs of `G`. -/
def starQLCAutSetoid {V : Type*} (G : SimpleGraph V) :
    Setoid {c : QLC G // c.IsStarPreserving} :=
  Setoid.comap Subtype.val (qlcAutSetoid G)

/-- Total `Aut(G)`-orbits `Q_{*, n}^{Aut}` of star-preserving QLCs on connected order-`n` graphs. -/
noncomputable def starQLCAutTotal (n : ℕ) : ℕ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected}
      (fun D => Nat.card (Quotient (starQLCAutSetoid D.out))) C

/-- Total `Aut(G)`-orbits `Q_n^{Aut}` of all QLCs on connected order-`n` graphs. -/
noncomputable def totalQLCAutTotal (n : ℕ) : ℕ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected}
      (fun D => Nat.card (Quotient (qlcAutSetoid D.out))) C

/-- `Aut(G)`-quotiented star-preserving fraction `S_n^{Aut} = Q_{*, n}^{Aut} / Q_n^{Aut}`. -/
noncomputable def starQLCAutFraction (n : ℕ) : ℝ :=
  (starQLCAutTotal n : ℝ) / (totalQLCAutTotal n : ℝ)

/-- Leading isolated-triangle excess rate `eps_n = C(n, 3) * 2^{-n}`. -/
noncomputable def isolatedTriRate (n : ℕ) : ℝ :=
  (n.choose 3 : ℝ) / (2 : ℝ) ^ n

private lemma iso_preserves_conn_eulerian {n : ℕ} {G H : SimpleGraph (Fin n)} (f : G ≃g H) :
    (G.Connected ↔ H.Connected) ∧ (IsEulerian G ↔ IsEulerian H) := by
  have hc {A B : SimpleGraph (Fin n)} (g : A ≃g B) (h : A.Connected) : B.Connected :=
    let _ := h.nonempty
    ⟨fun u v => by simpa using iso_map_reachable g (h.preconnected (g.symm u) (g.symm v))⟩
  have he {A B : SimpleGraph (Fin n)} (g : A ≃g B) (h : IsEulerian A) (x) :
      Even (B.neighborSet x).ncard := by
    rw [show B.neighborSet x = g '' A.neighborSet (g.symm x) from Set.ext fun y =>
      ⟨fun hy => ⟨g.symm y, g.symm.map_rel_iff.mpr hy, g.apply_symm_apply y⟩,
       fun ⟨_, hz, hy⟩ => hy ▸ by simpa using g.map_rel_iff.mpr hz⟩,
      Set.ncard_image_of_injective _ g.injective]; exact h _
  exact ⟨⟨hc f, hc f.symm⟩, ⟨he f, he f.symm⟩⟩

private lemma ind_nonneg {α : Type*} {s : Set α} {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) (x : α) :
    0 ≤ Set.indicator s f x := by
  by_cases h : x ∈ s <;> simp [h, hf]

private lemma tendsto_pow_mul_two_rpow_neg (a : ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ a * (2 : ℝ) ^ (-c * (n : ℝ)))
      Filter.atTop (nhds 0) := by
  set α := c * Real.log 2; have hα : 0 < α := mul_pos hc (Real.log_pos (by norm_num))
  have heq (n : ℕ) : (n : ℝ) ^ a * (2 : ℝ) ^ (-c * n) =
      α⁻¹ ^ a * ((α * n) ^ a * Real.exp (-(α * n))) := by
    rw [Real.rpow_def_of_pos (by norm_num),
      show Real.log 2 * (-c * n) = -(α * n) by dsimp [α]; ring,
      mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα.ne', one_pow, one_mul]
  simp_rw [heq]; simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).comp
    (Filter.Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop)).const_mul (α⁻¹ ^ a)

open Finset in
private lemma eulerian_count_and_partition_quant :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 4 ≤ n →
      |(connEulerianCount n : ℝ) / ((2 : ℝ) ^ (n - 1).choose 2 / (n.factorial : ℝ)) - 1| ≤
        C₁ * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ))) ∧
    (∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ {u v : ℝ}, 0 < u → 0 < v → max u (u * v) ≤ 17 / 4 →
      |eulerianPartitionFn n u v / ((2 : ℝ) ^ (n - 1).choose 2 / (n.factorial : ℝ)) - u| ≤
        2 * (2 : ℝ) ^ (-(n : ℝ) / 70)) := by
  obtain ⟨Cd, hCd0, hCd⟩ := labeled_disconn_eulerian_weighted_le
  obtain ⟨Cb, hCb0, hCb⟩ := burnside_nonid_eulerian_weighted_le
  obtain ⟨n₀, hn₀⟩ := s3_labeled_partition_approx
  let _ (n : ℕ) : Fintype (Quotient (graphIsoSetoid n)) := Fintype.ofFinite _
  let _ (n : ℕ) := Classical.decPred (IsEulerian (V := Fin n))
  have hburn (n) {u v : ℝ} (hn : 4 ≤ n) (hu : 0 < u) (hv : 0 < v) (huv : max u (u * v) ≤ 17 / 4) :
      |eulerianPartitionFn n u v / ((2 : ℝ) ^ (n - 1).choose 2 / n.factorial) -
        (2 : ℝ) ^ (-((n - 1).choose 2 : ℝ)) *
          ∑ G : SimpleGraph (Fin n) with IsEulerian G, u ^ dStar G * v ^ splitCount G| ≤
        (Cd + Cb) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
    let _ : Fintype (Equiv.Perm (Fin n)) := Fintype.ofFinite _
    let _ := Classical.decPred fun G : SimpleGraph (Fin n) => G.Connected ∧ IsEulerian G
    let _ := Classical.decPred fun G : SimpleGraph (Fin n) => IsEulerian G ∧ ¬G.Connected
    let _ (π : Equiv.Perm (Fin n)) := Classical.decPred fun G => permGraph π G = G
    let _ (π : Equiv.Perm (Fin n)) := Classical.decPred fun G => permGraph π G = G ∧ IsEulerian G
    let w (G : SimpleGraph (Fin n)) :=
      if G.Connected ∧ IsEulerian G then u ^ dStar G * v ^ splitCount G else 0
    have hwb := weighted_burnside w fun {_ _} ⟨f⟩ => by
      simp [w, (iso_preserves_conn_eulerian f).1, (iso_preserves_conn_eulerian f).2,
        dStar_of_iso f, splitCount_of_iso f]
    have hlab : (∑ G : SimpleGraph (Fin n), w G) +
        (∑ G : SimpleGraph (Fin n) with IsEulerian G ∧ ¬G.Connected,
          u ^ dStar G * v ^ splitCount G) =
        ∑ G : SimpleGraph (Fin n) with IsEulerian G, u ^ dStar G * v ^ splitCount G := by
      simp_rw [w, sum_filter, ← sum_add_distrib]; exact sum_congr rfl fun G _ => by
        by_cases hE : IsEulerian G <;> by_cases hC : G.Connected <;> simp [hE, hC]
    set D := ∑ G : SimpleGraph (Fin n) with IsEulerian G ∧ ¬G.Connected,
      u ^ dStar G * v ^ splitCount G
    set B := ∑ π ∈ univ.erase (1 : Equiv.Perm (Fin n)), ∑ G with permGraph π G = G, w G
    have hD : 0 ≤ D ∧ D ≤ Cd * (n : ℝ) ^ 2 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) :=
      ⟨sum_nonneg fun _ _ => by positivity,
       (sum_le_sum fun G _ => s3_uv_pow_le G hu.le hv.le huv).trans <| (hCd n hn).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ n ^ 2 by
          nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)]) hCd0.le)
          (by positivity)⟩
    have hB : 0 ≤ B ∧ B ≤ Cb * (n : ℝ) ^ 2 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) :=
      ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => by dsimp [w]; split_ifs <;> positivity,
       (sum_le_sum fun π _ =>
        show _ ≤ ∑ G with permGraph π G = G ∧ IsEulerian G, ((17 : ℝ) / 4) ^ dStar G by
          simp_rw [w, sum_filter]; refine sum_le_sum fun G _ => ?_
          split_ifs with h1 h2 h3
          · exact s3_uv_pow_le G hu.le hv.le huv
          · exact (h3 ⟨h1, h2.2⟩).elim
          · positivity
          · rfl
          · positivity
          · rfl).trans (hCb n hn)⟩
    have hZ : eulerianPartitionFn n u v = ∑ C : Quotient (graphIsoSetoid n), w C.out :=
      (finsum_eq_sum_of_fintype _).trans <| sum_congr rfl fun C _ => by
        by_cases h : C.out.Connected ∧ IsEulerian C.out <;> simp [w, h]
    rw [hZ, show (∑ C : Quotient (graphIsoSetoid n), w C.out) /
        ((2 : ℝ) ^ (n - 1).choose 2 / n.factorial) = (2 : ℝ) ^ (-((n - 1).choose 2 : ℝ)) *
          (n.factorial * ∑ C : Quotient (graphIsoSetoid n), w C.out) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_div_eq_mul_div, mul_div_assoc];
          ring,
      show n.factorial * ∑ C : Quotient (graphIsoSetoid n), w C.out =
        (∑ G : SimpleGraph (Fin n), w G) + B from hwb,
      show (2 : ℝ) ^ (-((n - 1).choose 2 : ℝ)) * ((∑ G : SimpleGraph (Fin n), w G) + B) -
        (2 : ℝ) ^ (-((n - 1).choose 2 : ℝ)) *
          (∑ G : SimpleGraph (Fin n) with IsEulerian G, u ^ dStar G * v ^ splitCount G)
        = (2 : ℝ) ^ (-((n - 1).choose 2 : ℝ)) * (B - D) by rw [← hlab]; ring,
      abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (show |B - D| ≤ (Cd + Cb) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) from
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
      (by positivity)).trans_eq (by rw [mul_left_comm, s3_rpow_add]; congr 2; ring)
  refine ⟨⟨Cd + Cb, by positivity, fun n hn => ?_⟩, ?_⟩
  · have hb := hburn n hn zero_lt_one zero_lt_one (by norm_num)
    simp only [show eulerianPartitionFn n 1 1 = connEulerianCount n by
        let _ := Classical.decPred fun D : Quotient (graphIsoSetoid n) =>
          D.out.Connected ∧ IsEulerian D.out
        rw [eulerianPartitionFn, finsum_eq_sum_of_fintype, connEulerianCount,
          Nat.card_eq_fintype_card, Fintype.card_subtype, ← nsmul_one, ← sum_const, sum_filter]
        exact sum_congr rfl fun C _ => by by_cases h : C.out.Connected ∧ IsEulerian C.out <;>
          simp [h],
      one_pow, mul_one, sum_const, nsmul_eq_mul, s3_card_labeled_eulerian n (by omega),
      Nat.cast_pow, Nat.cast_ofNat] at hb
    rwa [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)] at hb
  · obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp <|
      ((tendsto_pow_mul_two_rpow_neg 2 (c := 69 / 70) (by norm_num)).const_mul (Cd + Cb)).eventually
        (gt_mem_nhds (show (Cd + Cb) * 0 < 1 by norm_num))
    refine ⟨max (max n₀ n₂) 4, fun n hn {u v} hu hv huv =>
      ((abs_sub_le _ _ _).trans (add_le_add ((hburn n (by omega) hu hv huv).trans ?_)
        (by convert hn₀ n (by omega) hu hv huv using 4))).trans_eq (by ring)⟩
    rw [show (Cd + Cb) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) =
      (Cd + Cb) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (-(69 / 70) * (n : ℝ))) * (2 : ℝ) ^ (-(n : ℝ) / 70) by
      simp only [mul_assoc, s3_rpow_add]; congr 3; ring]
    exact mul_le_of_le_one_left (by positivity) (hn₂ n (by omega)).le

private noncomputable abbrev s4_eBase (n : ℕ) : ℝ := (2 : ℝ) ^ (n - 1).choose 2 / n.factorial

private lemma s4_eBase_pos (n : ℕ) : 0 < s4_eBase n :=
  div_pos (by positivity) (Nat.cast_pos.mpr n.factorial_pos)

private lemma s4_eBase_ne : ∀ᶠ n in Filter.atTop, s4_eBase n ≠ 0 :=
  Filter.Eventually.of_forall fun n => (s4_eBase_pos n).ne'

private lemma s4_tendsto_div {f g h : ℕ → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hf : Filter.Tendsto (fun n => f n / h n) Filter.atTop (nhds a))
    (hg : Filter.Tendsto (fun n => g n / h n) Filter.atTop (nhds b))
    (hh : ∀ᶠ n in Filter.atTop, h n ≠ 0) :
    Filter.Tendsto (fun n => f n / g n) Filter.atTop (nhds (a / b)) :=
  (hf.div hg hb).congr' <| hh.mono fun _ h => div_div_div_cancel_right₀ h _ _

private lemma s4_tendsto_div_mul {f g h : ℕ → ℝ} {a b u : ℝ} (hub : u * b ≠ 0)
    (hf : Filter.Tendsto (fun n => f n / h n) Filter.atTop (nhds a))
    (hg : Filter.Tendsto (fun n => g n / h n) Filter.atTop (nhds b))
    (hh : ∀ᶠ n in Filter.atTop, h n ≠ 0) :
    Filter.Tendsto (fun n => f n / (u * g n)) Filter.atTop (nhds (a / (u * b))) :=
  s4_tendsto_div hub hf ((hg.const_mul u).congr fun _ => (mul_div_assoc ..).symm) hh

private lemma s4_add_one_le_rpow {A m : ℕ} (hA : 1 ≤ A) (hm : 16 * A ^ 2 ≤ m) :
    (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((m : ℝ) / A) :=
  (nat_add_one_le_two_pow_div hA hm).trans <| Real.rpow_natCast (2 : ℝ) _ ▸
    Real.rpow_le_rpow_of_exponent_le one_le_two
      ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self m A))

private lemma s4_factorial_le_rpow {A n : ℕ} (hA : 1 ≤ A) (hn : 16 * A ^ 2 ≤ n) :
    (n.factorial : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / A) :=
  (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n).trans <|
    (pow_le_pow_left₀ n.cast_nonneg ((le_add_of_nonneg_right zero_le_one).trans
      (s4_add_one_le_rpow hA hn)) n).trans_eq <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring

private lemma s4_choose_two_step (x : ℕ) : x.choose 2 + x = (x + 1).choose 2 := by
  simpa only [Nat.choose_one_right, add_comm] using (Nat.choose_succ_succ x 1).symm

private noncomputable abbrev s4_euSum (n : ℕ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D | D.out.Connected ∧ IsEulerian D.out} (fun D => f D.out) C

private noncomputable abbrev s4_coEuSum (n : ℕ) (d : SimpleGraph (Fin n) → ℕ) : ℝ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D | D.out.Connected ∧ IsCoEulerian D.out} (fun D => (2 : ℝ) ^ d D.out) C

private lemma s4_euSum_le {n : ℕ} {f g : SimpleGraph (Fin n) → ℝ}
    (h : ∀ G, G.Connected → IsEulerian G → f G ≤ g G) : s4_euSum n f ≤ s4_euSum n g := by
  let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
  simp only [s4_euSum, finsum_eq_sum_of_fintype]; refine Finset.sum_le_sum fun C _ => ?_
  by_cases hc : C.out.Connected ∧ IsEulerian C.out <;> simp [Set.indicator, hc, h]

private lemma s4_euSum_nonneg {n : ℕ} {f : SimpleGraph (Fin n) → ℝ}
    (h : ∀ G, G.Connected → IsEulerian G → 0 ≤ f G) : 0 ≤ s4_euSum n f := by
  let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
  rw [s4_euSum, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun C _ => ind_nonneg (fun D hD => h D.out hD.1 hD.2) C

private lemma s4_euSum_sub (n : ℕ) (f g : SimpleGraph (Fin n) → ℝ) :
    s4_euSum n f - s4_euSum n g = s4_euSum n (fun G => f G - g G) := by
  let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
  simp only [s4_euSum, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun C _ => by
    by_cases hc : C.out.Connected ∧ IsEulerian C.out <;> simp [Set.indicator, hc]

private lemma s4_connEulerian_eq (n : ℕ) : (connEulerianCount n : ℝ) = s4_euSum n fun _ => 1 := by
  let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
  let _ := Classical.decPred fun D : Quotient (graphIsoSetoid n) =>
    D.out.Connected ∧ IsEulerian D.out
  rw [connEulerianCount, s4_euSum, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← nsmul_one, ← Finset.sum_const, Finset.sum_filter]
  exact Finset.sum_congr rfl fun C _ => by
    by_cases hc : C.out.Connected ∧ IsEulerian C.out <;> simp [Set.indicator, hc]

private lemma s4_euBurnside {n : ℕ} (f : SimpleGraph (Fin n) → ℝ)
    (hf : ∀ {G H}, Nonempty (G ≃g H) → f G = f H) :
    let _ := Fintype.ofFinite (Equiv.Perm (Fin n))
    let _ := Classical.decPred fun G : SimpleGraph (Fin n) => G.Connected ∧ IsEulerian G
    let _ (π : Equiv.Perm (Fin n)) := Classical.decPred fun G => permGraph π G = G
    (n.factorial : ℝ) * s4_euSum n f = (∑ G with G.Connected ∧ IsEulerian G, f G) +
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
        ∑ G with permGraph π G = G, if G.Connected ∧ IsEulerian G then f G else 0 := by
  intro _ _ _
  let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
  let w (G : SimpleGraph (Fin n)) : ℝ := if G.Connected ∧ IsEulerian G then f G else 0
  rw [s4_euSum, finsum_eq_sum_of_fintype, show (∑ C : Quotient _, _) = ∑ C, w C.out from
    Finset.sum_congr rfl fun C _ => by
      by_cases hc : C.out.Connected ∧ IsEulerian C.out <;> simp [Set.indicator, w, hc],
    Finset.sum_filter]
  exact weighted_burnside w fun ⟨g⟩ => by
    have p := iso_preserves_conn_eulerian g
    simp only [w, hf ⟨g⟩]; exact if_congr (and_congr p.1 p.2) rfl rfl

private lemma s4_burnNonid_le {n : ℕ} {w : SimpleGraph (Fin n) → ℝ} {B : ℝ}
    (hw : ∀ G, w G ≠ 0 → IsEulerian G ∧ w G ≤ ((17 : ℝ) / 4) ^ dStar G)
    (hB : let _ := Fintype.ofFinite (Equiv.Perm (Fin n))
      let _ (π : Equiv.Perm (Fin n)) := Classical.decPred fun G => permGraph π G = G ∧ IsEulerian G
      (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
        ∑ G with permGraph π G = G ∧ IsEulerian G, ((17 : ℝ) / 4) ^ dStar G) ≤ B) :
    let _ := Fintype.ofFinite (Equiv.Perm (Fin n))
    let _ (π : Equiv.Perm (Fin n)) := Classical.decPred fun G => permGraph π G = G
    (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
      ∑ G with permGraph π G = G, w G) ≤ B := by
  intro _ _; refine (Finset.sum_le_sum fun π _ => ?_).trans hB
  let _ := Classical.decPred fun G => permGraph π G = G ∧ IsEulerian G
  simp only [Finset.sum_filter]; refine Finset.sum_le_sum fun G _ => ?_
  by_cases h1 : permGraph π G = G
  · by_cases hz : w G = 0
    · simp only [h1, hz, ↓reduceIte]; split_ifs <;> positivity
    · simp only [h1, (hw G hz).1, and_self, ↓reduceIte]; exact (hw G hz).2
  · simp [h1]

private lemma s4_coEuSum_nonneg (n : ℕ) (d : SimpleGraph (Fin n) → ℕ) : 0 ≤ s4_coEuSum n d := by
  let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
  rw [s4_coEuSum, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun C _ => ind_nonneg (fun _ _ => by positivity) C

private lemma s4_coEuSum_dStar_le (n : ℕ) : s4_coEuSum n dStar ≤ s4_coEuSum n dTot := by
  let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
  simp only [s4_coEuSum, finsum_eq_sum_of_fintype]; refine Finset.sum_le_sum fun C _ => ?_
  by_cases hc : C.out.Connected ∧ IsCoEulerian C.out
  · have hm : C ∈ {D | D.out.Connected ∧ IsCoEulerian D.out} := hc
    simp only [Set.indicator, hm, ↓reduceIte]
    exact pow_le_pow_right₀ one_le_two (by linarith [(dTot_eq_dStar_add_splitCount C.out).1])
  · simp [Set.indicator, hc]

/-- **Theorem 4:** `e_n ~ 2^{C(n-1,2)} / n!` and `Z_n(u, v) ~ u * e_n` for `max(u, uv) <= 17/4`. -/
theorem eulerian_partition_fn_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => (connEulerianCount n : ℝ) / ((2 : ℝ) ^ (n - 1).choose 2 / (n.factorial : ℝ)))
      Filter.atTop (nhds 1) ∧
    ∀ {u v : ℝ}, 0 < u → 0 < v → max u (u * v) ≤ 17 / 4 →
      Filter.Tendsto
        (fun n : ℕ => eulerianPartitionFn n u v / (u * (connEulerianCount n : ℝ)))
        Filter.atTop (nhds 1) := by
  obtain ⟨⟨C₁, _, hC1⟩, ⟨n₁, hn1⟩⟩ := eulerian_count_and_partition_quant
  have he : Filter.Tendsto (fun n => (connEulerianCount n : ℝ) / s4_eBase n)
      Filter.atTop (nhds 1) := tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((Filter.eventually_ge_atTop 4).mono fun n hn => by
      simpa only [Real.norm_eq_abs, mul_assoc] using hC1 n hn)
    (by simpa using (tendsto_pow_mul_two_rpow_neg 2 (c := 1) one_pos).const_mul C₁)
  refine ⟨he, fun {u v} hu hv huv => ?_⟩
  have hZ : Filter.Tendsto (fun n => eulerianPartitionFn n u v / s4_eBase n)
      Filter.atTop (nhds u) := tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((Filter.eventually_ge_atTop n₁).mono fun n hn => by
      simpa [Real.norm_eq_abs] using hn1 n hn hu hv huv)
    (by simpa [neg_div, div_eq_inv_mul] using
      (tendsto_pow_mul_two_rpow_neg 0 (c := 1 / 70) (by norm_num)).const_mul 2)
  simpa [div_self hu.ne'] using s4_tendsto_div_mul (u := u) (by positivity) hZ he s4_eBase_ne

private lemma s4_connPos : ∀ᶠ n : ℕ in Filter.atTop, 0 < (connEulerianCount n : ℝ) :=
  (eulerian_partition_fn_asymptotic.1.eventually (lt_mem_nhds one_half_lt_one)).mono fun n h =>
    (Nat.cast_nonneg _).lt_of_ne' fun h0 => by
      change (1 : ℝ) / 2 < (connEulerianCount n : ℝ) / _ at h; rw [h0, zero_div] at h; linarith

private lemma s4_coEu_tendsto : Filter.Tendsto
    (fun n => s4_coEuSum n dTot / (2 * (connEulerianCount n : ℝ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n => s4_coEuSum n dTot / s4_eBase n) Filter.atTop (nhds 0) :=
    squeeze_zero' (g := fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ)))
      (Filter.Eventually.of_forall fun n => div_nonneg (s4_coEuSum_nonneg n _) (s4_eBase_pos n).le)
      ((Filter.eventually_ge_atTop 1000000).mono fun n hn =>
        (div_le_div_of_nonneg_right (coEulerian_qlc_class_sum_le n) (s4_eBase_pos n).le).trans <| by
          have hnr : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
          have h2c : (2 : ℝ) * (n - 1).choose 2 = ((n - 1 : ℕ) : ℝ) * (n - 2 : ℕ) := by
            exact_mod_cast (show n - 1 - 1 = n - 2 by omega) ▸ Nat.choose_two_right (n - 1) ▸
              Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at h2c
          push_cast at h2c; rw [s4_eBase, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
          refine (mul_le_mul_of_nonneg_left
            (s4_factorial_le_rpow (A := 250) (by norm_num) (by omega)) (by positivity)).trans ?_
          rw [mul_comm (2 : ℝ), ← Real.rpow_add_one two_pos.ne', ← Real.rpow_add two_pos,
            Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add two_pos]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
      (by simpa using tendsto_pow_mul_two_rpow_neg 0 (c := 1) one_pos)
  simpa using s4_tendsto_div_mul (by norm_num) h1 eulerian_partition_fn_asymptotic.1 s4_eBase_ne

private lemma qlc_totals_decomp (n : ℕ) (hn : 2 ≤ n) :
    (starQLCTotal n : ℝ) = eulerianPartitionFn n 2 1 + s4_coEuSum n dStar ∧
    (totalQLCTotal n : ℝ) = eulerianPartitionFn n 2 2 + s4_coEuSum n dTot := by
  let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
  simp only [starQLCTotal, totalQLCTotal, eulerianPartitionFn, s4_coEuSum,
    finsum_eq_sum_of_fintype, Nat.cast_sum, ← Finset.sum_add_distrib]
  let sC : Set (Quotient (graphIsoSetoid n)) := {D | D.out.Connected}
  refine ⟨Finset.sum_congr rfl fun C _ => ?_, Finset.sum_congr rfl fun C _ => ?_⟩ <;>
    (by_cases hc : C.out.Connected; swap; · simp [Set.indicator_of_notMem, hc])
  · rw [Set.indicator_of_mem (s := sC) hc,
      (qlc_card_classification hc (by rwa [Fintype.card_fin])).2.1, braidingCount]; push_cast
    by_cases h1 : IsEulerian C.out <;> by_cases h2 : IsCoEulerian C.out <;>
      simp [Set.indicator, hc, h1, h2, add_mul]
  · rw [Set.indicator_of_mem (s := sC) hc,
      (qlc_card_classification hc (by rwa [Fintype.card_fin])).1, braidingCount]; push_cast
    by_cases h1 : IsEulerian C.out <;> by_cases h2 : IsCoEulerian C.out <;>
      simp [Set.indicator, hc, h1, h2, add_mul, pow_add, (dTot_eq_dStar_add_splitCount C.out).1]

/-- **Theorem 5 (Conjecture 6.6):** `Q_{*, n} / (2 e_n) -> 1` as `n -> infinity`. -/
theorem star_qlc_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => (starQLCTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hco := squeeze_zero (fun n => div_nonneg (s4_coEuSum_nonneg n _) (by positivity))
    (fun n => div_le_div_of_nonneg_right (s4_coEuSum_dStar_le n) (by positivity)) s4_coEu_tendsto
  simpa using ((eulerian_partition_fn_asymptotic.2 two_pos one_pos (by norm_num)).add hco).congr'
    ((Filter.eventually_ge_atTop 2).mono fun n hn => by rw [← add_div, (qlc_totals_decomp n hn).1])

/-- **Theorem 6a:** `Q_n / (2 e_n) -> 1` as `n -> infinity`. -/
theorem total_qlc_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => (totalQLCTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) := by
  simpa using ((eulerian_partition_fn_asymptotic.2 two_pos two_pos
    (by norm_num)).add s4_coEu_tendsto).congr'
    ((Filter.eventually_ge_atTop 2).mono fun n hn => by rw [← add_div, (qlc_totals_decomp n hn).2])

/-- **Theorem 6b:** `S_n = Q_{*, n} / Q_n -> 1` as `n -> infinity`. -/
theorem star_qlc_fraction_tendsto_one :
    Filter.Tendsto starQLCFraction Filter.atTop (nhds 1) := by
  unfold starQLCFraction
  simpa using s4_tendsto_div one_ne_zero star_qlc_asymptotic total_qlc_asymptotic
    (s4_connPos.mono fun _ h => by positivity)

/-- **Theorem 6c:** `meanSplitCount n -> 0` as `n -> infinity`. -/
theorem mean_split_tendsto_zero :
    Filter.Tendsto meanSplitCount Filter.atTop (nhds 0) := by
  have hZ := eulerian_partition_fn_asymptotic.2 (u := 1) (v := 2) one_pos two_pos (by norm_num)
  refine squeeze_zero' (g := fun n => eulerianPartitionFn n 1 2 / (1 * connEulerianCount n) - 1)
    (Filter.Eventually.of_forall fun n =>
      div_nonneg (s4_euSum_nonneg fun _ _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (s4_connPos.mono fun n hn => by
      rw [one_mul, meanSplitCount, div_sub_one hn.ne']; refine div_le_div_of_nonneg_right ?_ hn.le
      rw [s4_connEulerian_eq, eulerianPartitionFn,
        s4_euSum_sub n (fun G => (1 : ℝ) ^ dStar G * 2 ^ splitCount G) fun _ => 1]
      refine s4_euSum_le (f := fun G => (splitCount G : ℝ)) fun G _ _ => ?_
      have : (splitCount G : ℝ) + 1 ≤ 2 ^ splitCount G :=
        by exact_mod_cast (splitCount G).lt_two_pow_self
      simpa using by linarith)
    (by simpa using hZ.sub_const 1)

/-- **Theorem 6d:** `Q_{*,n}^{Aut} ~ 2 e_n`, `Q_n^{Aut} ~ 2 e_n`, and `S_n^{Aut} -> 1`. -/
theorem aut_quotient_qlc_asymptotics :
    Filter.Tendsto
      (fun n : ℕ => (starQLCAutTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun n : ℕ => (totalQLCAutTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto starQLCAutFraction Filter.atTop (nhds 1) := by
  obtain ⟨Cb, _, hCb⟩ := burnside_nonid_eulerian_weighted_le
  have hdiff (n : ℕ) (hn : 4 ≤ n) :
      (0 ≤ (starQLCTotal n : ℝ) - starQLCAutTotal n ∧
        (starQLCTotal n : ℝ) - starQLCAutTotal n ≤ (totalQLCTotal n : ℝ) - totalQLCAutTotal n) ∧
      (totalQLCTotal n : ℝ) - totalQLCAutTotal n ≤ 2 * s4_coEuSum n dTot +
        2 * Cb * n ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) * s4_eBase n := by
    let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
    have hfin (G : SimpleGraph (Fin n)) : Finite (QLC G) :=
      Finite.of_injective (fun c : QLC G => (⇑c.nabla, ⇑c.sigma))
        fun ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h => by
          cases LinearMap.ext (congrFun (Prod.ext_iff.mp h).1)
          cases LinearMap.ext (congrFun (Prod.ext_iff.mp h).2); rfl
    have hpt (G : SimpleGraph (Fin n)) :
        Nat.card (Quotient (starQLCAutSetoid G)) ≤ Nat.card {c : QLC G // c.IsStarPreserving} ∧
        Nat.card (Quotient (qlcAutSetoid G)) ≤ Nat.card (QLC G) ∧
        Nat.card {c : QLC G // c.IsStarPreserving} - Nat.card (Quotient (starQLCAutSetoid G)) ≤
          Nat.card (QLC G) - Nat.card (Quotient (qlcAutSetoid G)) := by
      have _ := hfin G
      have h1 : Nat.card {q : Quotient (qlcAutSetoid G) // q.out.IsStarPreserving} ≤
          Nat.card (Quotient (starQLCAutSetoid G)) :=
        Nat.card_le_card_of_injective
          (fun q : {q : Quotient (qlcAutSetoid G) // q.out.IsStarPreserving} =>
            Quotient.mk (starQLCAutSetoid G) ⟨q.1.out, q.2⟩)
          fun p q h => Subtype.ext <| by
            have hr : (qlcAutSetoid G).r p.1.out q.1.out :=
              @Quotient.exact _ (starQLCAutSetoid G) _ _ h
            simpa using Quotient.sound hr
      have h2 : Nat.card {q : Quotient (qlcAutSetoid G) // ¬q.out.IsStarPreserving} ≤
          Nat.card {c : QLC G // ¬c.IsStarPreserving} :=
        Nat.card_le_card_of_injective (fun q => ⟨q.1.out, q.2⟩) fun _ _ h =>
          Subtype.ext (Quotient.out_inj.mp (congrArg Subtype.val h))
      have hsp {α : Type} [Finite α] (P : α → Prop) :
          Nat.card {x : α // P x} + Nat.card {x : α // ¬P x} = Nat.card α := by
        let _ := Classical.decPred P; exact Nat.card_sum.symm.trans (Nat.card_congr (.sumCompl P))
      have := hsp fun q : Quotient (qlcAutSetoid G) => q.out.IsStarPreserving
      have := hsp (QLC.IsStarPreserving (G := G))
      have := Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := starQLCAutSetoid G))
      exact ⟨this, by omega, by omega⟩
    simp only [starQLCTotal, starQLCAutTotal, totalQLCTotal, totalQLCAutTotal, s4_coEuSum,
      finsum_eq_sum_of_fintype, Nat.cast_sum, ← Finset.sum_sub_distrib]
    let sC : Set (Quotient (graphIsoSetoid n)) := {D | D.out.Connected}
    let sCo : Set (Quotient (graphIsoSetoid n)) := {D | D.out.Connected ∧ IsCoEulerian D.out}
    refine ⟨⟨Finset.sum_nonneg fun C _ => ?_, Finset.sum_le_sum fun C _ => ?_⟩, ?_⟩
    · by_cases hc : C.out.Connected <;> simp [Set.indicator, hc, (hpt C.out).1]
    · by_cases hc : C.out.Connected
      · obtain ⟨h1, h2, h3⟩ := hpt C.out; have hm : C ∈ {D | D.out.Connected} := hc
        simpa only [Set.indicator, hm, ↓reduceIte, ← Nat.cast_sub h1, ← Nat.cast_sub h2,
          Nat.cast_le] using h3
      · simp [Set.indicator, hc]
    let nr (G : SimpleGraph (Fin n)) : Prop := IsEulerian G ∧ ∃ f : G ≃g G, f ≠ .refl
    let _ := Classical.decPred nr
    let w (G : SimpleGraph (Fin n)) : ℝ := if nr G then (4 : ℝ) ^ dStar G else 0
    have hw0 (G) : 0 ≤ w G := by dsimp only [w]; split_ifs <;> positivity
    have htr {A B} (e : A ≃g B) : nr A → nr B := fun ⟨he, f, hf⟩ =>
      ⟨(iso_preserves_conn_eulerian e).2.mp he, e.symm.trans (f.trans e), fun h =>
        hf (RelIso.ext fun x => e.injective (by simpa using DFunLike.congr_fun h (e x)))⟩
    refine (show _ ≤ 2 * (∑ C, Set.indicator sCo (fun D => (2 : ℝ) ^ dTot D.out) C) +
        ∑ C : Quotient (graphIsoSetoid n), w C.out by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun C _ => ?_
      by_cases hC : C.out.Connected; swap
      · simp [Set.indicator_of_notMem, hC, show C ∉ sCo from fun h => hC h.1, hw0 C.out]
      rw [Set.indicator_of_mem (s := sC) hC, Set.indicator_of_mem (s := sC) hC]
      have hQ := (qlc_card_classification hC (by rw [Fintype.card_fin]; omega)).1
      have hq0 : (0 : ℝ) ≤ Nat.card (Quotient (qlcAutSetoid C.out)) := Nat.cast_nonneg _
      by_cases hco : IsCoEulerian C.out
      · have hb : (braidingCount C.out : ℝ) ≤ 2 := by
          unfold braidingCount; by_cases h1 : IsEulerian C.out <;> simp [Set.indicator, h1, hco]
        rw [Set.indicator_of_mem (s := sCo) ⟨hC, hco⟩, hQ]; push_cast
        linarith [hw0 C.out,
          mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2 ^ dTot C.out)]
      rw [Set.indicator_of_notMem (s := sCo) fun h => hco h.2, mul_zero, zero_add]
      by_cases hnr : nr C.out
      · have : (Nat.card (QLC C.out) : ℝ) ≤ 4 ^ dStar C.out := by
          rw [hQ, show braidingCount C.out = 1 by simp [braidingCount, hnr.1, hco], one_mul,
            show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; push_cast
          exact pow_le_pow_right₀ one_le_two (by have := dTot_eq_dStar_add_splitCount C.out; omega)
        linarith [show w C.out = 4 ^ dStar C.out from if_pos hnr]
      by_cases heu : IsEulerian C.out
      · have _ := hfin C.out
        have : (Nat.card (QLC C.out) : ℝ) ≤ Nat.card (Quotient (qlcAutSetoid C.out)) := by
          exact_mod_cast Nat.card_le_card_of_injective (Quotient.mk _) fun _ _ h => by
            obtain ⟨f, hf⟩ := Quotient.exact h
            rwa [Classical.byContradiction fun h => hnr ⟨heu, f, h⟩, qlcMapIso_refl] at hf
        linarith [hw0 C.out]
      · simp [hQ, braidingCount, heu, hco]; linarith [hw0 C.out]).trans (add_le_add le_rfl ?_)
    have h4 (d : ℕ) : (4 : ℝ) ^ d ≤ (17 / 4) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have hfp : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    refine le_of_mul_le_mul_left ?_ hfp
    let _ := Fintype.ofFinite (Equiv.Perm (Fin n))
    let _ (π : Equiv.Perm (Fin n)) := Classical.decPred fun G => permGraph π G = G
    let _ (π : Equiv.Perm (Fin n)) := Classical.decPred fun G => permGraph π G = G ∧ IsEulerian G
    have hlab : (∑ G, w G) ≤ Cb * n ^ 2 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) :=
      (le_trans (by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun G _ => ?_
        dsimp only [w]; split_ifs with h; swap
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        obtain ⟨heu, f, hf⟩ := h
        have hfix : permGraph f.toEquiv G = G := by
          ext x y; change G.Adj (f.symm x) (f.symm y) ↔ G.Adj x y
          rw [← f.map_rel_iff, f.apply_symm_apply, f.apply_symm_apply]
        have h1 : f.toEquiv ≠ 1 := fun e => hf (RelIso.ext (Equiv.congr_fun e))
        refine (h4 _).trans ((if_pos ⟨hfix, heu⟩).symm.trans_le (Finset.single_le_sum
          (f := fun σ : Equiv.Perm (Fin n) => if permGraph σ G = G ∧ IsEulerian G then
            ((17 : ℝ) / 4) ^ dStar G else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩))))
        (hCb n hn))
    have hnon := s4_burnNonid_le (w := w) (fun G h => by
      dsimp only [w] at h ⊢; split_ifs at h ⊢ with hr
      exacts [⟨hr.1, h4 _⟩, absurd rfl h]) (hCb n hn)
    have hwb := weighted_burnside w fun ⟨g⟩ => by
      simp only [w, dStar_of_iso g]; exact if_congr ⟨htr g, htr g.symm⟩ rfl rfl
    have heq : (n.factorial : ℝ) * (2 * Cb * n ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) * s4_eBase n) =
        2 * (Cb * n ^ 2 * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n)) := by
      rw [s4_eBase, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_neg zero_le_two]
      field_simp [hfp.ne']
    linarith
  have herr_tot : Filter.Tendsto
      (fun n => ((totalQLCTotal n : ℝ) - totalQLCAutTotal n) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_pow_mul_two_rpow_neg 2 (c := 1) one_pos).const_mul (2 * Cb)).congr
      fun n => by simp only [neg_one_mul, ← mul_assoc]; exact
        (mul_div_cancel_right₀ _ (s4_eBase_pos n).ne').symm
    have h2 := s4_tendsto_div_mul (u := 2) (by norm_num) h1 eulerian_partition_fn_asymptotic.1
      s4_eBase_ne
    exact squeeze_zero' ((Filter.eventually_ge_atTop 4).mono fun n hn =>
        div_nonneg ((hdiff n hn).1.1.trans (hdiff n hn).1.2) (by positivity))
      ((Filter.eventually_ge_atTop 4).mono fun n hn => by
        simpa only [add_div, mul_div_assoc (2 : ℝ)] using
          div_le_div_of_nonneg_right (hdiff n hn).2 (by positivity))
      (by simpa using (s4_coEu_tendsto.const_mul 2).add h2)
  have herr_star := squeeze_zero'
    ((Filter.eventually_ge_atTop 4).mono fun n hn =>
      div_nonneg (hdiff n hn).1.1 (by positivity : (0 : ℝ) ≤ 2 * connEulerianCount n))
    ((Filter.eventually_ge_atTop 4).mono fun n hn =>
      div_le_div_of_nonneg_right (hdiff n hn).1.2 (by positivity)) herr_tot
  have hS : Filter.Tendsto (fun n => (starQLCAutTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) := by simpa [sub_div] using star_qlc_asymptotic.sub herr_star
  have hT : Filter.Tendsto (fun n => (totalQLCAutTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) := by simpa [sub_div] using total_qlc_asymptotic.sub herr_tot
  exact ⟨hS, hT, div_one (1 : ℝ) ▸
    s4_tendsto_div one_ne_zero hS hT (s4_connPos.mono fun _ h => by positivity)⟩

private def IsIsolatedTri {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  T.card = 3 ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) ∧
    ∀ z ∉ T, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬(G.Adj z x ∧ G.Adj z y)

private lemma isSplitComponent_of_isolatedTri {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hT : IsIsolatedTri G {a, b, c}) :
    let e := mkTriEdge (hT.2.1 a (by simp) b (by simp) hab) (hT.2.1 b (by simp) c (by simp) hbc)
      (hT.2.1 c (by simp) a (by simp) hca)
    IsSplitComponent ((antiGallai G).connectedComponentMk e) ∧ ∀ e',
      (antiGallai G).connectedComponentMk e' = (antiGallai G).connectedComponentMk e →
        ∀ v ∈ e'.1, v ∈ ({a, b, c} : Finset V) := by
  intro e; let T : Finset V := {a, b, c}
  have htri {x y z} (hx : x ∈ T) (hy : y ∈ T) (hxy : G.Adj x y) (hyz : G.Adj y z)
      (hzx : G.Adj z x) : z ∈ T :=
    Classical.byContradiction fun hz => hT.2.2 _ hz _ hx _ hy (G.ne_of_adj hxy) ⟨hzx, hyz.symm⟩
  have hmem {e'} (hr : (antiGallai G).Reachable e' e) : ∀ v ∈ e'.1, v ∈ T := by
    have hgo {d₁ d₂} (h : (antiGallai G).Reachable d₁ d₂) (hd : ∀ v ∈ d₂.1, v ∈ T) :
        ∀ v ∈ d₁.1, v ∈ T := by
      obtain ⟨wk⟩ := h; induction wk with
      | nil => exact hd
      | cons ha _ ih =>
        obtain ⟨_, x, y, z, h1, h2, hxy, hyz, hzx⟩ := ha; intro v hv
        have hx := ih hd x (h2 ▸ by simp); have := htri (ih hd z (h2 ▸ by simp)) hx hzx hxy hyz
        rcases Sym2.mem_iff.mp (h1 ▸ hv) with rfl | rfl <;> assumption
    exact hgo hr fun _ hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [T]
  let cyc (u v : V) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a)
  have hrot {u v w} (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T) (h1 : G.Adj u v) (h2 : G.Adj v w)
      (h3 : G.Adj w u) : cyc u v ↔ cyc v w := by
    have := G.ne_of_adj h1; have := G.ne_of_adj h2; have := G.ne_of_adj h3
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hv hw
    have := hab.symm; have := hbc.symm; have := hca.symm
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;> (dsimp only [cyc]; tauto)
  have hcyc {α₁ α₂ : TriArrow G} (hr : (derivedCover G).Reachable α₁ α₂) :
      α₁.1.1.1 ∈ T → α₁.1.1.2 ∈ T → (cyc α₁.1.1.1 α₁.1.1.2 ↔ cyc α₂.1.1.1 α₂.1.1.2) := by
    obtain ⟨wk⟩ := hr; induction wk with
    | nil => exact fun _ _ => .rfl
    | @cons p q _ ha _ ih =>
      refine fun hx hy => ?_; rcases ha with ⟨h12, ha'⟩ | ⟨h21, ha'⟩
      · have hx' := htri hx hy p.1.2 ha' (h12 ▸ q.1.2)
        exact (show cyc p.1.1.1 p.1.1.2 ↔ cyc q.1.1.1 q.1.1.2 by
          rw [← h12]; exact (hrot hx' hx hy (h12 ▸ q.1.2) p.1.2 ha').symm).trans (ih hx' (h12 ▸ hx))
      · have hy' := htri hx hy p.1.2 (h21.symm ▸ q.1.2) ha'
        exact (show cyc p.1.1.1 p.1.1.2 ↔ cyc q.1.1.1 q.1.1.2 by
          rw [h21]; exact hrot hx hy hy' p.1.2 (h21.symm ▸ q.1.2) ha').trans (ih (h21 ▸ hy) hy')
  refine ⟨fun a₀ ha₀ hr => ?_, fun _ h => hmem (SimpleGraph.ConnectedComponent.exact h)⟩
  have hm := hmem (SimpleGraph.ConnectedComponent.exact ha₀)
  have h1 := hm a₀.1.1.1 (by simp [projTriArrow]); have h2 := hm a₀.1.1.2 (by simp [projTriArrow])
  have heq : cyc a₀.1.1.1 a₀.1.1.2 ↔ cyc a₀.1.1.2 a₀.1.1.1 := hcyc hr h1 h2
  have hne := G.ne_of_adj a₀.1.2; generalize a₀.1.1.1 = u at h1 heq hne
  generalize a₀.1.1.2 = v at h2 heq hne
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have := hab.symm; have := hbc.symm; have := hca.symm
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    (dsimp only [cyc] at heq; tauto)

private abbrev s4_evCnt {r : ℕ} (s : Fin r → Fin 4) (j : Fin 4) : Prop :=
  Even (Finset.univ.filter fun i => s i = j).card

private lemma card_isoTri_patterns_ge (r : ℕ) (hr : 2 ≤ r) :
    (4 : ℝ) ^ r / 8 ≤ (Finset.card
      {s : Fin r → Fin 4 | s ≠ 0 ∧ s4_evCnt s 1 ∧ s4_evCnt s 2 ∧ s4_evCnt s 3} : ℝ) := by
  let ok (s : Fin r → Fin 4) := s4_evCnt s 1 ∧ s4_evCnt s 2 ∧ s4_evCnt s 3
  let sg (b c : Bool) : ℝ := if b && c then -1 else 1
  let χ (c : Bool × Bool × Bool) (a : Fin 4) : ℝ :=
    sg c.1 (a == 1) * sg c.2.1 (a == 2) * sg c.2.2 (a == 3)
  have hf (s : Fin r → Fin 4) (j : Fin 4) :
      (∑ b, ∏ i, sg b (s i == j)) = if s4_evCnt s j then 2 else 0 := by
    simp only [sg, Fintype.sum_bool, Bool.true_and, Bool.false_and, Bool.false_eq_true,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, beq_iff_eq]
    rcases Nat.even_or_odd (Finset.univ.filter fun i => s i = j).card with h | h
    · rw [if_pos h, h.neg_one_pow]; norm_num
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]; simp
  have hch : 8 * (Finset.card {s : Fin r → Fin 4 | ok s} : ℝ) = 4 ^ r + 3 * 2 ^ r + (-2) ^ r := by
    calc 8 * (Finset.card {s : Fin r → Fin 4 | ok s} : ℝ) =
            ∑ s : Fin r → Fin 4, ∑ c, ∏ i, χ c (s i) := by
          have hi (s : Fin r → Fin 4) : (∑ c, ∏ i, χ c (s i)) = if ok s then 8 else 0 := by
            simp only [χ, Finset.prod_mul_distrib, Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hf]
            dsimp only [ok]; split_ifs <;> first | (norm_num; done) | tauto
          simp_rw [hi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ c, (∑ a, χ c a) ^ r := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Fintype.prod_sum fun (_ : Fin r) a => χ c a, Finset.prod_const, Finset.card_fin]
      _ = _ := by
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, χ, sg,
            Bool.true_and, Bool.false_and]
          norm_num [beq_iff_eq, Fin.ext_iff, zero_pow (by omega : r ≠ 0)]; ring
  have h1 : (Finset.card {s : Fin r → Fin 4 | s ≠ 0 ∧ ok s} : ℝ) + 1 =
      Finset.card {s : Fin r → Fin 4 | ok s} := by
    rw [show ({s | s ≠ 0 ∧ ok s} : Finset _) = ({s | ok s} : Finset _).erase 0 by
      ext; simp [Finset.mem_erase]]
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [ok, s4_evCnt, Fin.ext_iff, Even.zero]⟩)
  have : (4 : ℝ) ≤ 2 ^ r :=
    (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_right₀ one_le_two hr)
  have : -(2 : ℝ) ^ r ≤ (-2) ^ r := by simpa [abs_pow] using neg_abs_le ((-2 : ℝ) ^ r)
  linarith

private lemma connected_of_isCentDense_defect_zero {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hcd : IsCentDense H) (hd0 : pseudoDefect H = 0) (hm : 1000 ≤ Fintype.card W) :
    H.Connected := by
  let _ := Classical.decEq W; let _ := Classical.decRel H.Adj
  have _ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hdeg (u : W) : 3 * Fintype.card W ≤ 10 * (H.neighborFinset u).card :=
    Classical.byContradiction fun h => Finset.notMem_empty u <|
      Finset.card_eq_zero.mp (by unfold pseudoDefect at hd0; omega : (lowDegSet H).card = 0) ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
  refine ⟨fun u v => ?_⟩; have := hdeg u; have := hdeg v
  by_cases hi : (H.neighborFinset u ∩ H.neighborFinset v).Nonempty
  · obtain ⟨w, hw⟩ := hi; simp only [Finset.mem_inter, H.mem_neighborFinset] at hw
    exact hw.1.reachable.trans hw.2.symm.reachable
  have hgt := hcd _ _ (Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.not_nonempty_iff_eq_empty.mp hi)) (by omega) (by omega)
  have : 0 < (H.neighborFinset u).card * (H.neighborFinset v).card :=
    Nat.mul_pos (by omega) (by omega)
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp
    (by omega : 0 < {p ∈ H.neighborFinset u ×ˢ H.neighborFinset v | H.Adj p.1 p.2}.card)
  simp only [Finset.mem_filter, Finset.mem_product, H.mem_neighborFinset] at hab
  exact hab.1.1.reachable.trans (hab.2.reachable.trans hab.1.2.symm.reachable)

private def s4_hasNS {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ IsEulerian G ∧ ∃ C₀ : (antiGallai G).ConnectedComponent, ¬IsSplitComponent C₀

private lemma card_conn_eulerian_isolatedTri_ge :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ T : Finset (Fin n), T.card = 3 →
      let _ : DecidablePred fun G : SimpleGraph (Fin n) => IsIsolatedTri G T ∧ s4_hasNS G :=
        Classical.decPred _
      (1 - (2 : ℝ) ^ (-(n : ℝ) / 100)) * (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) ≤
        (Finset.card {G : SimpleGraph (Fin n) | IsIsolatedTri G T ∧ s4_hasNS G} : ℝ) := by
  refine ⟨16 * 500 ^ 2 + 10, fun n hn T₀ hTc => ?_⟩; intro _
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTc
  set T : Finset (Fin n) := {a, b, c}; set r := n - 3; set m := n - 4
  let eR : Fin r ≃ {x : Fin n // x ∉ T} := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_subtype_compl, Fintype.card_coe, hTc, Fintype.card_fin])).symm
  let _ : DecidablePred fun s : Fin r → Fin 4 =>
    s ≠ 0 ∧ s4_evCnt s 1 ∧ s4_evCnt s 2 ∧ s4_evCnt s 3 := Classical.decPred _
  let Sset : Finset (Fin r → Fin 4) := {s | s ≠ 0 ∧ s4_evCnt s 1 ∧ s4_evCnt s 2 ∧ s4_evCnt s 3}
  have hex0 (s : Sset) : ∃ i, s.1 i ≠ 0 := Classical.byContradiction fun h =>
    (Finset.mem_filter.mp s.2).2.1 (funext fun i => Classical.not_not.mp (not_exists.mp h i))
  let i₀ (s : Sset) : Fin r := (hex0 s).choose
  let eM (s : Sset) : {i : Fin r // i ≠ i₀ s} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [card_compl_singleton_fin]; omega)
  let pOf (s : Fin r → Fin 4) (i : Fin r) : ZMod 2 := if s i = 0 then 0 else 1
  have hpOf (s : Sset) : ∑ i, pOf s.1 i = 0 := by
    obtain ⟨_, h1, h2, h3⟩ := (Finset.mem_filter.mp s.2).2
    have hsp (i) : pOf s.1 i = (if s.1 i = 1 then 1 else 0) + (if s.1 i = 2 then 1 else 0) +
        (if s.1 i = 3 then 1 else 0) := by dsimp [pOf]; generalize s.1 i = v; fin_cases v <;> rfl
    simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_boole]
    simp only [s4_evCnt] at h1 h2 h3
    simp [(zmod2_natCast_eq_zero_iff _).mpr, h1, h2, h3]
  let tP : Fin 4 → Option (Fin n) := ![none, some a, some b, some c]
  have htInj : Function.Injective tP := fun u v _ => by
    fin_cases u <;> fin_cases v <;> simp_all [tP]
  have htEx {v : Fin 4} (hv : v ≠ 0) : ∃ t ∈ T, tP v = some t := by fin_cases v <;> simp_all [tP, T]
  let _ : DecidablePred (IsCentDense (W := Fin m)) := Classical.decPred _
  let Hgood : Finset (SimpleGraph (Fin m)) := {H | IsCentDense H ∧ pseudoDefect H = 0}
  let gr (s : Sset) (H : SimpleGraph (Fin m)) :=
    (parityGraphEquiv (i₀ s) (pOf s.1) (hpOf s)).symm (SimpleGraph.comap (eM s) H)
  let mkG (s : Sset) (H : SimpleGraph (Fin m)) : SimpleGraph (Fin n) :=
    ⟨fun x y => if hx : x ∈ T then if hy : y ∈ T then x ≠ y else tP (s.1 (eR.symm ⟨y, hy⟩)) = some x
        else if hy : y ∈ T then tP (s.1 (eR.symm ⟨x, hx⟩)) = some y
        else (gr s H).1.Adj (eR.symm ⟨x, hx⟩) (eR.symm ⟨y, hy⟩),
      ⟨fun x y h => by
        by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp only [hx, hy, ↓reduceDIte] at h ⊢
        exacts [h.symm, h, h, (gr s H).1.adj_symm h]⟩,
      ⟨fun x h => by by_cases hx : x ∈ T <;> simp [hx] at h⟩⟩
  have hcr (s : Sset) (H : SimpleGraph (Fin m)) {x : Fin n} (hx : x ∈ T) (i : Fin r) :
      (mkG s H).Adj x (eR i).1 ↔ tP (s.1 i) = some x := by simp [mkG, hx, (eR i).2]
  have hRa (s : Sset) (H : SimpleGraph (Fin m)) (i j : Fin r) :
      (mkG s H).Adj (eR i).1 (eR j).1 ↔ (gr s H).1.Adj i j := by simp [mkG, (eR i).2, (eR j).2]
  have hpar (s : Sset) (H : SimpleGraph (Fin m)) :=
    (parityGraphEquiv (i₀ s) (pOf s.1) (hpOf s)).apply_symm_apply (SimpleGraph.comap (eM s) H)
  have hmaps (s : Sset) {H : SimpleGraph (Fin m)} (hH : H ∈ Hgood) :
      IsIsolatedTri (mkG s H) T ∧ s4_hasNS (mkG s H) := by
    have _ : Nonempty (Fin n) := ⟨a⟩
    obtain ⟨hcd, hd0⟩ := (Finset.mem_filter.mp hH).2
    obtain ⟨_, he1, he2, he3⟩ := (Finset.mem_filter.mp s.2).2
    have hi₀ : s.1 (i₀ s) ≠ 0 := (hex0 s).choose_spec; set G := mkG s H
    have hTa (x y : Fin n) (hx : x ∈ T) (hy : y ∈ T) (h : x ≠ y) : G.Adj x y := by
      simp [G, mkG, hx, hy, h]
    have hiso : IsIsolatedTri G T := ⟨hTc, fun x hx y hy => hTa x y hx hy,
      fun z hz x hx y hy hxy h => by
        have hzi : (eR (eR.symm ⟨z, hz⟩)).1 = z := by simp
        exact hxy <| Option.some.inj <| ((hcr s H hx _).mp (hzi.symm ▸ h.1.symm)).symm.trans
          ((hcr s H hy _).mp (hzi.symm ▸ h.2.symm))⟩
    have heu : IsEulerian G := fun x => by
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      rw [← G.coe_neighborFinset, Set.ncard_coe_finset,
        ← Finset.card_filter_add_card_filter_not (· ∈ T),
        show {u ∈ G.neighborFinset x | u ∉ T}.card =
            (Finset.univ.filter fun i => G.Adj x (eR i).1).card by
          rw [← Finset.card_image_of_injective _ fun _ _ h => eR.injective (Subtype.ext h)]
          congr 1; ext u; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨eR.symm ⟨u, h.2⟩, by simpa using h.1, by simp⟩,
            fun h => by obtain ⟨i, ha, rfl⟩ := h; exact ⟨ha, (eR i).2⟩⟩]
      by_cases hx : x ∈ T
      · rw [show {u ∈ G.neighborFinset x | u ∈ T} = T.erase x by
            ext u; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_erase]
            exact ⟨fun h => ⟨(G.ne_of_adj h.1).symm, h.2⟩,
              fun h => ⟨hTa x u hx h.2 h.1.symm, h.2⟩⟩,
          Finset.card_erase_of_mem hx, hTc]; refine Even.add ⟨1, rfl⟩ ?_
        have htf {t} (ht : t ∈ T) (j) (hj : tP j = some t) :
            (Finset.univ.filter fun i => G.Adj t (eR i).1) =
              Finset.univ.filter fun i => s.1 i = j := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hcr s H ht i, ← hj, htInj.eq_iff]
        have hx' := hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        exacts [(htf hx 1 rfl).symm ▸ he1, (htf hx 2 rfl).symm ▸ he2, (htf hx 3 rfl).symm ▸ he3]
      set i := eR.symm ⟨x, hx⟩
      rw [← zmod2_natCast_eq_zero_iff, Nat.cast_add, show x = (eR i).1 by simp [i]]
      have h1 : (({u ∈ G.neighborFinset (eR i).1 | u ∈ T}.card : ℕ) : ZMod 2) = pOf s.1 i := by
        have he : {u ∈ G.neighborFinset (eR i).1 | u ∈ T} = {u ∈ T | tP (s.1 i) = some u} := by
          ext u; simp only [Finset.mem_filter, G.mem_neighborFinset]
          exact ⟨fun h => ⟨h.2, (hcr s H h.2 i).mp h.1.symm⟩,
            fun h => ⟨((hcr s H h.1 i).mpr h.2).symm, h.1⟩⟩
        rw [he]; by_cases h0 : s.1 i = 0
        · simp [pOf, h0, tP]
        · obtain ⟨t, ht, hp⟩ := htEx h0
          rw [show {u ∈ T | tP (s.1 i) = some u} = {t} by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton, hp, Option.some.injEq]
            exact ⟨fun h => h.2.symm, fun h => ⟨h.symm ▸ ht, h.symm⟩⟩]
          simp [pOf, h0]
      have h2 := (gr s H).2 i
      rw [show (gr s H).1.neighborSet i = ↑(Finset.univ.filter fun j => G.Adj (eR i).1 (eR j).1) by
        ext j; simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact (hRa s H i j).symm, Set.ncard_coe_finset] at h2
      rw [h1, ← h2, zmod2_add_self]
    let Ext : Finset (Fin n) := insert (eR (i₀ s)).1 T
    let eExt : {i // i ≠ i₀ s} ≃ {x // x ∉ Ext} :=
      ⟨fun j => ⟨(eR j.1).1, fun h => (Finset.mem_insert.mp h).elim
          (fun e => j.2 (eR.injective (Subtype.ext e))) (eR j.1).2⟩,
       fun x => ⟨eR.symm ⟨x.1, fun h => x.2 (Finset.mem_insert_of_mem h)⟩, fun h => x.2 <|
          (show x.1 = (eR (i₀ s)).1 by simpa using congrArg (Subtype.val ∘ eR) h) ▸
            Finset.mem_insert_self _ _⟩,
       fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩
    let eF : Fin m ≃ {x // x ∉ Ext} := (eM s).symm.trans eExt
    have hco : SimpleGraph.comap (Subtype.val : {x // x ∉ Ext} → Fin n) G =
        SimpleGraph.comap eF.symm H := by
      ext x y; change G.Adj x.1 y.1 ↔ H.Adj (eM s (eExt.symm x)) (eM s (eExt.symm y))
      have he (z) : z.1 = (eR (eExt.symm z).1).1 :=
        congrArg Subtype.val (eExt.apply_symm_apply z).symm
      rw [he x, he y, hRa s H]
      exact Iff.of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (hpar s H)) _) _)
    obtain ⟨_, C₀, _, _, hns, _⟩ := supergraph_dStar_of_centDense G Ext
      (hco ▸ (isCentDense_and_defect_map eF H).1.mpr hcd)
      (by rw [Fintype.card_congr eF.symm, Fintype.card_fin]; omega)
    have hHc := connected_of_isCentDense_defect_zero hcd hd0 (by rw [Fintype.card_fin]; omega)
    have hWr (x y : {u // u ∉ Ext}) : G.Reachable x.1 y.1 := by
      let f : H →g G := ⟨fun u => (eF u).1, fun h => by
        change (SimpleGraph.comap (Subtype.val : {z // z ∉ Ext} → _) G).Adj _ _; rw [hco]; simpa⟩
      simpa [f] using (hHc (eF.symm x) (eF.symm y)).map f
    have hev : s4_evCnt s.1 (s.1 (i₀ s)) := by
      generalize s.1 (i₀ s) = v at hi₀ ⊢; fin_cases v; exacts [absurd rfl hi₀, he1, he2, he3]
    let same := Finset.univ.filter fun i => s.1 i = s.1 (i₀ s)
    have hpos : 0 < same.card := Finset.card_pos.mpr ⟨i₀ s, by simp [same]⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
      (by obtain ⟨k, hk⟩ := hev; change same.card = _ at hk; omega : 1 < same.card)
    obtain ⟨i₂, hi2, hs2⟩ : ∃ i, i ≠ i₀ s ∧ s.1 i ≠ 0 :=
      if h : u ≠ i₀ s then ⟨u, h, (Finset.mem_filter.mp hu).2.symm ▸ hi₀⟩
      else ⟨v, fun h' => huv ((Classical.not_not.mp h).trans h'.symm),
        (Finset.mem_filter.mp hv).2.symm ▸ hi₀⟩
    let w₀ := eExt ⟨i₂, hi2⟩
    have hTW {t} (ht : t ∈ T) : G.Reachable t w₀.1 := by
      obtain ⟨t₀, ht₀, hp⟩ := htEx hs2; have ha := ((hcr s H ht₀ i₂).mpr hp).reachable
      exact if h : t = t₀ then h ▸ ha else (hTa t t₀ ht ht₀ h).reachable.trans ha
    have htoW (x : Fin n) : G.Reachable x w₀.1 :=
      if hxE : x ∈ Ext then (Finset.mem_insert.mp hxE).elim
        (fun h => by obtain ⟨t₀, ht₀, hp⟩ := htEx hi₀
                     exact h ▸ ((hcr s H ht₀ _).mpr hp).symm.reachable.trans (hTW ht₀)) hTW
      else hWr ⟨x, hxE⟩ w₀
    exact ⟨hiso, ⟨fun x y => (htoW x).trans (htoW y).symm⟩, heu, C₀, hns⟩
  have hinj {s₁ H₁ s₂ H₂} (heq : mkG s₁ H₁ = mkG s₂ H₂) : s₁ = s₂ ∧ H₁ = H₂ := by
    have hs : s₁ = s₂ := Subtype.ext <| funext fun i => by
      have hc {t} (ht : t ∈ T) : tP (s₁.1 i) = some t ↔ tP (s₂.1 i) = some t := by
        rw [← hcr s₁ H₁ ht i, heq, hcr s₂ H₂ ht i]
      by_cases h1 : s₁.1 i = 0
      · by_contra h2; obtain ⟨t, ht, hp⟩ := htEx (v := s₂.1 i) fun e => h2 (h1.trans e.symm)
        simpa [h1, tP] using (hc ht).mpr hp
      · obtain ⟨t, ht, hp⟩ := htEx h1; exact htInj (hp.trans ((hc ht).mp hp).symm)
    subst hs; refine ⟨rfl, SimpleGraph.ext <| funext fun u => funext fun w => propext ?_⟩
    have hp (H) :
        (mkG s₁ H).Adj (eR ((eM s₁).symm u).1).1 (eR ((eM s₁).symm w).1).1 ↔ H.Adj u w :=
      (hRa s₁ H _ _).trans <| (Iff.of_eq <|
        congrFun (congrFun (congrArg SimpleGraph.Adj (hpar s₁ H)) _) _).trans (by simp)
    rw [← hp H₁, heq, hp H₂]
  have hHcard : (1 - (2 : ℝ) ^ (-(n : ℝ) / 100)) * (2 : ℝ) ^ m.choose 2 ≤ Hgood.card := by
    let _ := Classical.decEq (SimpleGraph (Fin m))
    have hcR : (2 : ℝ) ^ m.choose 2 ≤ Hgood.card +
        ((Finset.card {H : SimpleGraph (Fin m) | ¬IsCentDense H} : ℝ) +
          Finset.card {H : SimpleGraph (Fin m) | 1 ≤ pseudoDefect H}) := by
      exact_mod_cast (show 2 ^ m.choose 2 ≤ _ by
        rw [← card_simpleGraph_fin m, ← Finset.card_univ,
          ← Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Hgood), add_comm]
        refine Nat.add_le_add_left ((Finset.card_le_card fun H hH => ?_).trans
          (Finset.card_union_le _ _)) _
        simp only [Finset.mem_sdiff, Hgood, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hH ⊢
        exact if h : IsCentDense H then .inr (Nat.pos_of_ne_zero fun e => hH ⟨h, e⟩) else .inl h)
    have hmr : (16 : ℝ) * 500 ^ 2 ≤ m := by exact_mod_cast (by omega : 16 * 500 ^ 2 ≤ m)
    have hnr : (n : ℝ) = m + 4 := by exact_mod_cast (by omega : n = m + 4)
    let ub := 1 / 2 * (2 : ℝ) ^ (-(n : ℝ) / 100) * (2 : ℝ) ^ m.choose 2
    have hcap {x : ℝ} (hx : x ≤ -1 - (n : ℝ) / 100 + m.choose 2) : (2 : ℝ) ^ x ≤ ub :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hx).trans_eq <| by
        simp only [ub, sub_eq_add_neg, neg_div, Real.rpow_add two_pos, Real.rpow_natCast]; norm_num
    have hb1 : (Finset.card {H : SimpleGraph (Fin m) | ¬IsCentDense H} : ℝ) ≤ ub :=
      (card_not_isCentDense_le m).trans <| by
        rw [show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * (m : ℝ)) by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two], ← Real.rpow_add two_pos]; exact hcap (by nlinarith)
    have hb2 : (Finset.card {H : SimpleGraph (Fin m) | 1 ≤ pseudoDefect H} : ℝ) ≤ ub :=
      (card_pseudoDefect_ge_le (m := m) (q := 1) (by omega)).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (s4_add_one_le_rpow (A := 500) (by norm_num) (by omega)) 2) zero_le_two)
          (by positivity)).trans <| by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two, mul_comm (2 : ℝ),
          ← Real.rpow_add_one two_pos.ne', ← Real.rpow_add two_pos]
        push_cast; exact hcap (by linarith)
    dsimp only [ub] at hb1 hb2; linarith
  have hsig : Sset.card * Hgood.card ≤
      Finset.card {G : SimpleGraph (Fin n) | IsIsolatedTri G T ∧ s4_hasNS G} := by
    rw [← Finset.card_attach (s := Sset), ← Finset.card_product]
    exact Finset.card_le_card_of_injOn (fun p => mkG p.1 p.2)
      (fun p h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmaps p.1 (Finset.mem_product.mp h).2⟩)
      fun _ _ _ _ h => Prod.ext_iff.mpr (hinj h)
  have hch : m.choose 2 + 2 * r + n = (n - 1).choose 2 + 3 := by
    rw [show n - 1 = m + 2 + 1 by omega, ← s4_choose_two_step (m + 2),
      show m + 2 = m + 1 + 1 by rfl, ← s4_choose_two_step (m + 1), ← s4_choose_two_step m]; omega
  have hpow : (4 : ℝ) ^ r / 8 * 2 ^ m.choose 2 = (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n) := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, eq_div_iff (by positivity),
      show (4 : ℝ) ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num]
    have : (2 : ℝ) ^ (m.choose 2 + 2 * r + n) = 2 ^ ((n - 1).choose 2 + 3) := by rw [hch]
    simp only [pow_add] at this; norm_num at this; linarith
  have : 0 ≤ 1 - (2 : ℝ) ^ (-(n : ℝ) / 100) := sub_nonneg.mpr <|
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine le_trans (b := (Sset.card : ℝ) * Hgood.card) ?_ <| by
    rw [← Nat.cast_mul]; exact Nat.cast_le.mpr <| hsig.trans_eq <|
      congrArg Finset.card <| Finset.ext fun G => by simp only [Finset.mem_filter]; rfl
  rw [← hpow, mul_left_comm]
  refine mul_le_mul ((card_isoTri_patterns_ge r (by omega)).trans_eq ?_) hHcard
    (by positivity) (by positivity)
  exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun s => by
    simp only [Sset, Finset.mem_filter]))

/-- **Theorem 7:** asymptotic `C(n, 3) * 2^{-n}` isolated-triangle excess lower bounds. -/
theorem isolated_tri_excess_lower_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * isolatedTriRate n ≤
        (starQLCTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)) - 1 ∧
      (3 - ε) * isolatedTriRate n ≤
        (totalQLCTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)) - 1 ∧
      (2 - ε) * isolatedTriRate n ≤ 1 - starQLCFraction n ∧
      (1 - ε) * isolatedTriRate n ≤ meanSplitCount n := by
  set δ : ℝ := min (1 / 4) (ε / 12); have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := card_conn_eulerian_isolatedTri_ge
  obtain ⟨m₂, hm₂⟩ := gnp_nonpseudo_weighted_tail
  let _ (n) (G : SimpleGraph (Fin n)) := Classical.decPred (IsIsolatedTri G)
  have htri_lb {n} (G : SimpleGraph (Fin n))
      (hC : ∃ C₀ : (antiGallai G).ConnectedComponent, ¬IsSplitComponent C₀) :
      let k := {T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 | IsIsolatedTri G T}.card
      k ≤ splitCount G ∧ 1 + k ≤ dStar G := by
    obtain ⟨C₀, hns⟩ := hC
    set Ts := {T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 | IsIsolatedTri G T}
    have hcomp (T : Ts) : ∃ C, IsSplitComponent C ∧
        ∀ e : TriEdge G, (antiGallai G).connectedComponentMk e = C → ∀ v ∈ e.1, v ∈ T.1 := by
      have hi := (Finset.mem_filter.mp T.2).2
      obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp hi.1
      exact he ▸ ⟨_, isSplitComponent_of_isolatedTri hab hbc hac.symm (he ▸ hi)⟩
    let toC (T : Ts) : {C // IsSplitComponent C} := ⟨(hcomp T).choose, (hcomp T).choose_spec.1⟩
    have hinj : Function.Injective toC := fun T₁ T₂ heq => Subtype.ext <| by
      obtain ⟨⟨_, x, y, _, rfl, hadj, _, _⟩, he⟩ := (toC T₁).1.exists_rep
      have m1 := (hcomp T₁).choose_spec.2 _ he
      have m2 := (hcomp T₂).choose_spec.2 _ (he.trans (congrArg Subtype.val heq))
      have hi1 := (Finset.mem_filter.mp T₁.2).2; have hi2 := (Finset.mem_filter.mp T₂.2).2
      by_contra hne; obtain ⟨z, hz2, hz1⟩ := Finset.not_subset.mp fun hs : T₂.1 ⊆ T₁.1 =>
        hne (Finset.eq_of_subset_of_card_le hs (by rw [hi1.1, hi2.1])).symm
      exact hi1.2.2 z hz1 x (m1 x (by simp)) y (m1 y (by simp)) (G.ne_of_adj hadj)
        ⟨hi2.2.1 z hz2 x (m2 x (by simp)) fun h => hz1 (h ▸ m1 x (by simp)),
         hi2.2.1 z hz2 y (m2 y (by simp)) fun h => hz1 (h ▸ m1 y (by simp))⟩
    refine ⟨?_, ?_⟩
    · rw [splitCount, ← Fintype.card_coe Ts, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective toC hinj
    · rw [dStar, show 1 + Ts.card = Nat.card (Unit ⊕ Ts) by simp]
      refine Nat.card_le_card_of_injective (Sum.elim (fun _ => C₀) fun T => (toC T).1) ?_
      rintro (_ | T₁) (_ | T₂) h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      exacts [rfl, absurd (h ▸ (toC T₂).2) hns, absurd (h.symm ▸ (toC T₁).2) hns,
        congrArg Sum.inr (hinj (Subtype.ext h))]
  have ht2 : ∀ᶠ n : ℕ in Filter.atTop,
      (n.factorial : ℝ) * (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ) ^ 2 / 300000000) ≤
        δ * isolatedTriRate n := by
    filter_upwards [Filter.eventually_ge_atTop (16 * 600000000 ^ 2),
      (tendsto_pow_mul_two_rpow_neg 0 (c := 1) one_pos).eventually (gt_mem_nhds hδ)] with n hn hd
    have hnr : (12000000000 : ℝ) ≤ n := by exact_mod_cast (by omega : 12000000000 ≤ n)
    refine (mul_le_mul_of_nonneg_right (s4_factorial_le_rpow (A := 600000000) (by norm_num) hn)
      (by positivity)).trans ((le_trans (b := (2 : ℝ) ^ (-(n : ℝ) + -n)) ?_ ?_))
    · rw [← Real.rpow_add two_pos, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    · rw [Real.rpow_add two_pos, Real.rpow_neg zero_le_two, Real.rpow_natCast, isolatedTriRate,
        div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((by simpa using hd.le : _ ≤ δ).trans
        (le_mul_of_one_le_right hδ.le (by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n))))
        (by positivity)
  filter_upwards [Filter.eventually_ge_atTop (max (max N₁ (m₂ + 2)) 1002),
    eulerian_partition_fn_asymptotic.1.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ)),
    s4_connPos, (total_qlc_asymptotic.mul eulerian_partition_fn_asymptotic.1).eventually
      (gt_mem_nhds (by linarith : (1 : ℝ) * 1 < 1 + δ)),
    (tendsto_pow_mul_two_rpow_neg 0 (c := 1 / 100) (by norm_num)).eventually (gt_mem_nhds hδ),
    ht2] with n hn heu hep hQu h100 hd0s
  simp only [pow_zero, one_mul, one_div, neg_mul, ← div_eq_inv_mul, ← neg_div] at h100
  have hE0 := s4_eBase_pos n; have hfp : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hir : 0 < isolatedTriRate n :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  let _ := Fintype.ofFinite (Quotient (graphIsoSetoid n))
  let _ : DecidablePred (s4_hasNS (n := n)) := Classical.decPred _
  let _ (T : Finset (Fin n)) : DecidablePred fun G => IsIsolatedTri G T ∧ s4_hasNS G :=
    Classical.decPred _
  have hburn (c : ℝ) (f : SimpleGraph (Fin n) → ℝ) (hc : 0 ≤ c) (hf0 : ∀ G, 0 ≤ f G)
      (hfi : ∀ {G H}, Nonempty (G ≃g H) → f G = f H)
      (hfk : ∀ G (k : ℕ), k ≤ splitCount G → 1 + k ≤ dStar G → c * k ≤ f G) :
      c * (1 - δ) * (isolatedTriRate n * s4_eBase n) ≤ s4_euSum n f := by
    let _ : DecidablePred fun G : SimpleGraph (Fin n) => G.Connected ∧ IsEulerian G :=
      Classical.decPred _
    have hks : (1 - δ) * isolatedTriRate n * (2 : ℝ) ^ (n - 1).choose 2 ≤
        ∑ G, if s4_hasNS G then
          ({T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 | IsIsolatedTri G T}.card : ℝ)
        else 0 := by
      rw [show (∑ G : SimpleGraph (Fin n), _) = ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
          (Finset.card {G | IsIsolatedTri G T ∧ s4_hasNS G} : ℝ) by
        simp_rw [Finset.card_filter, Nat.cast_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun G _ => by split_ifs with h <;> simp [h, and_comm]]
      refine le_trans (b := n.choose 3 * ((1 - (2 : ℝ) ^ (-(n : ℝ) / 100)) *
          (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n))) ?_ ?_
      · rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, isolatedTriRate, mul_assoc]
        exact (mul_le_mul_of_nonneg_right (by linarith [h100.le] : 1 - δ ≤
          1 - (2 : ℝ) ^ (-(n : ℝ) / 100)) (by positivity)).trans_eq (by ring)
      · rw [show (n.choose 3 : ℝ) = ((Finset.univ : Finset (Fin n)).powersetCard 3).card by
          rw [Finset.card_powersetCard, Finset.card_fin], ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun T hT => ?_
        have hT' := hN₁ n (by omega) T (Finset.mem_powersetCard.mp hT).2; dsimp only at hT'
        exact hT'.trans_eq (congrArg Nat.cast (congrArg Finset.card
          (Finset.ext fun G => by simp only [Finset.mem_filter])))
    refine le_of_mul_le_mul_left ?_ hfp
    rw [s4_euBurnside f hfi, show (n.factorial : ℝ) * (c * (1 - δ) * (isolatedTriRate n *
      s4_eBase n)) = c * ((1 - δ) * isolatedTriRate n * 2 ^ (n - 1).choose 2) by
        rw [s4_eBase]; field_simp [hfp.ne']]
    refine (mul_le_mul_of_nonneg_left hks hc).trans (le_trans ?_ <| le_add_of_nonneg_right <|
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hf0 _; rfl])
    rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_le_sum fun G _ => ?_
    split_ifs with h1 h2
    exacts [hfk G _ (htri_lb G h1.2.2).1 (htri_lb G h1.2.2).2, absurd ⟨h1.1, h1.2.1⟩ h2,
      by simpa using hf0 G, by simp]
  have hp_in (k : ℕ) : 2 * k + 2 ≤ 2 ^ (1 + k) ∧ 6 * k + 2 ≤ 2 ^ (1 + 2 * k) ∧
      4 * k + 2 ^ (1 + k) ≤ 2 ^ (1 + 2 * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := Nat.pow_le_pow_right two_pos (by omega : 1 + k ≤ 1 + 2 * k)
      have : 2 ≤ 2 ^ (1 + k) := Nat.pow_le_pow_right two_pos (by omega : 1 ≤ 1 + k)
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, show 1 + 2 * (k + 1) = (1 + 2 * k) + 2 by omega,
        pow_succ 2 (1 + k), pow_add 2 (1 + 2 * k) 2]; omega
  let _ := Classical.decPred fun G : SimpleGraph (Fin n) => dStar G = 0
  have hd0C : s4_euSum n (fun G => if dStar G = 0 then 1 else 0) ≤
      δ * (isolatedTriRate n * s4_eBase n) := by
    let _ := Classical.decPred fun C : Quotient (graphIsoSetoid n) =>
      C.out.Connected ∧ IsEulerian C.out ∧ dStar C.out = 0
    let _ := Classical.decPred (IsCentDense (W := Fin (n - 1)))
    let _ := Classical.decPred (IsEulerian (V := Fin n))
    let v₀ : Fin n := ⟨0, by omega⟩
    let eW := Fintype.equivFinOfCardEq (card_compl_singleton_fin v₀)
    let eW' : {x // x ∉ ({v₀} : Finset _)} ≃ Fin (n - 1) :=
      (Equiv.subtypeEquivRight fun _ => Finset.notMem_singleton).trans eW
    let eEu : {G : SimpleGraph (Fin n) // IsEulerian G} ≃ SimpleGraph (Fin (n - 1)) :=
      (Equiv.subtypeEquivRight fun _ =>
        forall_congr' fun _ => (zmod2_natCast_eq_zero_iff _).symm).trans
        ((parityGraphEquiv v₀ 0 (by simp)).trans
          ⟨SimpleGraph.comap eW.symm, SimpleGraph.comap eW,
            fun G => by ext x y; simp, fun G => by ext x y; simp⟩)
    have hcard : ({C : Quotient (graphIsoSetoid n) |
        C.out.Connected ∧ IsEulerian C.out ∧ dStar C.out = 0} : Finset _).card ≤
        ({H : SimpleGraph (Fin (n - 1)) | ¬(IsCentDense H ∧ 4500 * pseudoDefect H ≤ n - 1)} :
          Finset _).card := Finset.card_le_card_of_injOn
      (fun C => if h : IsEulerian C.out then eEu ⟨C.out, h⟩ else ⊥)
      (fun C hC => by
        obtain ⟨_, hE, hd0⟩ := (Finset.mem_filter.mp hC).2; dsimp only; rw [dif_pos hE]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hps => ?_⟩
        have hco : SimpleGraph.comap (Subtype.val : {x // x ∉ ({v₀} : Finset _)} → _) C.out =
            SimpleGraph.comap eW' (eEu ⟨C.out, hE⟩) := by
          ext x y; change C.out.Adj x.1 y.1 ↔
            C.out.Adj (eW.symm (eW ⟨x.1, Finset.notMem_singleton.mp x.2⟩)).1
              (eW.symm (eW ⟨y.1, Finset.notMem_singleton.mp y.2⟩)).1; simp
        obtain ⟨_, C₀, _⟩ := supergraph_dStar_of_centDense C.out {v₀}
          (hco ▸ s3_isCentDense_comap eW'.symm hps.1)
          (by rw [Fintype.card_congr eW', Fintype.card_fin]; omega)
        exact absurd hd0 (@Nat.card_pos _ ⟨C₀⟩ inferInstance).ne')
      fun _ h1 _ h2 h => by
        simp only [dif_pos (Finset.mem_filter.mp h1).2.2.1,
          dif_pos (Finset.mem_filter.mp h2).2.2.1] at h
        exact Quotient.out_inj.mp (congrArg Subtype.val (eEu.injective h))
    have h1 : s4_euSum n (fun G => if dStar G = 0 then 1 else 0) =
        (({C : Quotient (graphIsoSetoid n) |
          C.out.Connected ∧ IsEulerian C.out ∧ dStar C.out = 0} : Finset _).card : ℝ) := by
      rw [s4_euSum, finsum_eq_sum_of_fintype, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun C _ => by
        by_cases h1 : C.out.Connected <;> by_cases h2 : IsEulerian C.out <;>
          by_cases h3 : dStar C.out = 0 <;> simp [Set.indicator, h1, h2, h3]
    refine (h1.trans_le ((Nat.cast_le.mpr hcard).trans (by
      simpa [← Finset.sum_filter] using hm₂ (n - 1) (by omega) 1 one_pos (by norm_num)))).trans
      (le_of_mul_le_mul_left ?_ hfp)
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      ← neg_div, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hd0s (by positivity)).trans_eq
      (by rw [s4_eBase]; field_simp [hfp.ne'])
  have hex (c v : ℝ) (d : SimpleGraph (Fin n) → ℕ) (hc : 0 ≤ c)
      (hdi : ∀ {G H}, Nonempty (G ≃g H) → d G = d H)
      (hdv : ∀ G, (2 : ℝ) ^ d G = 2 ^ dStar G * v ^ splitCount G)
      (hd0 : ∀ G, d G = 0 → dStar G = 0)
      (hdk : ∀ G (k : ℕ), k ≤ splitCount G → 1 + k ≤ dStar G → c * k + 2 ≤ 2 ^ d G) :
      (c * (1 - δ) - δ) * (isolatedTriRate n * s4_eBase n) ≤
        eulerianPartitionFn n 2 v - 2 * connEulerianCount n := by
    have hb := hburn c (fun G => max 0 ((2 : ℝ) ^ d G - 2)) hc (fun _ => le_max_left ..)
      (fun h => by simp [hdi h]) fun G k hs hd => le_max_of_le_right (by linarith [hdk G k hs hd])
    have hup : s4_euSum n (fun G => max 0 ((2 : ℝ) ^ d G - 2) - if dStar G = 0 then 1 else 0) ≤
        s4_euSum n (fun G => (2 : ℝ) ^ dStar G * v ^ splitCount G - (1 + 1)) :=
      s4_euSum_le fun G _ _ => by
        rw [← hdv G]; rcases eq_or_ne (d G) 0 with hz | hz
        · simp [hz, hd0 G hz]
        · have : (2 : ℝ) ≤ 2 ^ d G :=
            (pow_one _).symm.trans_le (pow_le_pow_right₀ one_le_two (by omega))
          rw [max_eq_right (by linarith)]; split_ifs <;> norm_num
    have h2e := s4_euSum_sub n (fun _ => (1 : ℝ) + 1) (fun _ => 1)
    simp only [add_sub_cancel_right, ← s4_connEulerian_eq] at h2e
    rw [← s4_euSum_sub n, ← s4_euSum_sub n] at hup
    change _ ≤ eulerianPartitionFn n 2 v - _ at hup; linarith
  obtain ⟨hSd, hTd⟩ := qlc_totals_decomp n (by omega)
  have hS_ex : (2 * (1 - δ) - δ) * (isolatedTriRate n * s4_eBase n) ≤
      starQLCTotal n - 2 * connEulerianCount n := by
    linarith [hSd, s4_coEuSum_nonneg n dStar, hex 2 1 dStar zero_le_two (fun ⟨f⟩ => dStar_of_iso f)
      (by simp) (fun _ => id) fun _ k _ hd =>
        by exact_mod_cast (hp_in k).1.trans (Nat.pow_le_pow_right two_pos hd)]
  have hT_ex : (6 * (1 - δ) - δ) * (isolatedTriRate n * s4_eBase n) ≤
      totalQLCTotal n - 2 * connEulerianCount n := by
    linarith [hTd, s4_coEuSum_nonneg n dTot, hex 6 2 dTot (by norm_num) (fun ⟨f⟩ => dTot_of_iso f)
      (fun G => by rw [(dTot_eq_dStar_add_splitCount G).1, pow_add])
      (fun G h => by have := dTot_eq_dStar_add_splitCount G; omega) fun G k _ _ => by
        exact_mod_cast (hp_in k).2.1.trans
          (Nat.pow_le_pow_right two_pos (by have := (dTot_eq_dStar_add_splitCount G).1; omega))]
  have hTS_ex : 4 * (1 - δ) * (isolatedTriRate n * s4_eBase n) ≤
      (totalQLCTotal n : ℝ) - starQLCTotal n := by
    have hb := hburn 4 (fun G => (2 : ℝ) ^ dTot G - 2 ^ dStar G) (by norm_num)
      (fun G => sub_nonneg.mpr (pow_le_pow_right₀ one_le_two
        (by linarith [(dTot_eq_dStar_add_splitCount G).1])))
      (fun ⟨f⟩ => by simp [dTot_of_iso f, dStar_of_iso f]) fun G k hs hd => by
        have h : (4 : ℝ) * k + 2 ^ (1 + k) ≤ 2 ^ (1 + k + k) := by
          simpa [two_mul, add_assoc] using (by exact_mod_cast (hp_in k).2.2 :
            (4 : ℝ) * k + 2 ^ (1 + k) ≤ 2 ^ (1 + 2 * k))
        rw [(dTot_eq_dStar_add_splitCount G).1, pow_add, ← mul_sub_one]
        exact (show (4 : ℝ) * k ≤ 2 ^ (1 + k) * (2 ^ k - 1) by
            rw [pow_add 2 (1 + k) k] at h; rw [mul_sub_one]; linarith).trans
          (mul_le_mul (pow_le_pow_right₀ one_le_two hd)
            (sub_le_sub_right (pow_le_pow_right₀ one_le_two hs) 1)
            (sub_nonneg.mpr (one_le_pow₀ one_le_two)) (by positivity))
    have heq : eulerianPartitionFn n 2 2 - eulerianPartitionFn n 2 1 =
        s4_euSum n (fun G => (2 : ℝ) ^ dTot G - 2 ^ dStar G) := by
      rw [eulerianPartitionFn, eulerianPartitionFn,
        s4_euSum_sub n (fun G => (2 : ℝ) ^ dStar G * 2 ^ splitCount G)
          fun G => (2 : ℝ) ^ dStar G * 1 ^ splitCount G]
      congr 1; ext G; simp [(dTot_eq_dStar_add_splitCount G).1, pow_add]
    linarith [hTd, hSd, s4_coEuSum_dStar_le n]
  have hM_ex : (1 - δ) * (isolatedTriRate n * s4_eBase n) ≤
      meanSplitCount n * connEulerianCount n := by
    rw [meanSplitCount, div_mul_cancel₀ _ hep.ne']
    simpa using hburn 1 (fun G => (splitCount G : ℝ)) zero_le_one (fun _ => Nat.cast_nonneg _)
      (fun ⟨f⟩ => by simp [splitCount_of_iso f]) fun _ _ hs _ => by simpa
  have hδ1 : δ ≤ 1 / 4 := min_le_left ..
  have hδε : 12 * δ ≤ ε := by linarith [min_le_right (1 / 4) (ε / 12)]
  have he_le : (connEulerianCount n : ℝ) ≤ (1 + δ) * s4_eBase n := (div_le_iff₀ hE0).mp heu.le
  have hQ_le : (totalQLCTotal n : ℝ) ≤ 2 * (1 + δ) * s4_eBase n := by
    rw [show (totalQLCTotal n : ℝ) / (2 * connEulerianCount n) * (connEulerianCount n / s4_eBase n)
      = totalQLCTotal n / (2 * s4_eBase n) by field_simp [hep.ne', hE0.ne'],
      div_lt_iff₀ (by positivity)] at hQu; linarith
  have hQ_pos : 0 < (totalQLCTotal n : ℝ) := by nlinarith [mul_pos hir hE0]
  set E₀ := s4_eBase n; clear_value δ E₀
  clear * - hε hδ hδ1 hδε hep hE0 hir he_le hQ_le hQ_pos hS_ex hT_ex hTS_ex hM_ex
  have hrat {a b s X Y : ℝ} (hY : 0 < Y) (hYu : Y ≤ s * (1 + δ) * E₀)
      (hX : b * (isolatedTriRate n * E₀) ≤ X) (hb : 0 ≤ b) (hab : s * (a - ε) * (1 + δ) ≤ b) :
      (a - ε) * isolatedTriRate n ≤ X / Y := (le_div_iff₀ hY).mpr <|
    if ha : a - ε ≤ 0 then (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      ha hir.le) hY.le).trans ((mul_nonneg hb (by positivity)).trans hX)
    else (mul_le_mul_of_nonneg_left hYu (mul_nonneg (by linarith) hir.le)).trans <| le_trans (by
      rw [show (a - ε) * isolatedTriRate n * (s * (1 + δ) * E₀) =
        s * (a - ε) * (1 + δ) * (isolatedTriRate n * E₀) by ring]
      exact mul_le_mul_of_nonneg_right hab (by positivity)) hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [div_sub_one (mul_pos two_pos hep).ne'] using
      hrat (s := 2) (by positivity) (by linarith) hS_ex (by linarith) (by nlinarith)
  · simpa only [div_sub_one (mul_pos two_pos hep).ne'] using
      hrat (s := 2) (by positivity) (by linarith) hT_ex (by linarith) (by nlinarith)
  · simpa only [starQLCFraction, one_sub_div hQ_pos.ne'] using
      hrat (s := 2) hQ_pos hQ_le hTS_ex (by linarith) (by nlinarith)
  · simpa only [mul_div_cancel_right₀ _ hep.ne'] using
      hrat (s := 1) hep (by linarith) hM_ex (by linarith) (by nlinarith)

/-! ## Section 6. Binary Scalar Curvature over `F_2`: Exact Lift-Toggling and `1 / 4` Limits -/

/-- Standard embedding `iota : F_2 -> {0, 1} subset R`. -/
noncomputable def zmod2ToReal (z : ZMod 2) : ℝ :=
  Set.indicator {1} 1 z

/-- Star-compatible bimodule lift parameters forming `I_*(G)`. -/
def IsStarLiftCoeff {V : Type*} (G : SimpleGraph V) (lam : V → V → V → ZMod 2) : Prop :=
  (∀ x b v : V, lam x b v ≠ 0 → G.Adj x v ∧ G.Adj v b) ∧
  (∀ x b : V, (∃ v : V, G.Adj x v ∧ G.Adj v b) → (∑ᶠ v : V, lam x b v) = 1) ∧
  (∀ x b v : V, lam x b v = lam b x v)

/-- Binary `F_2`-scalar curvature `Scal_i(y)` for `(G, alpha)` and `lam in I_*(G)`. -/
noncomputable def binaryScalar {V : Type*} (G : SimpleGraph V)
    (α : (antiGallai G).ConnectedComponent → ZMod 2)
    (lam : V → V → V → ZMod 2) (y : V) : ZMod 2 :=
  ∑ᶠ x : {x : V // ∃ e : TriEdge G, e.1 = s(x, y)},
    α ((antiGallai G).connectedComponentMk x.2.choose) *
      ∑ᶠ v : {v : V // G.Adj x.1 v ∧ G.Adj y v}, lam x.1 x.1 v.1

/-- Lift- and vertex-averaged binary scalar curvature `overline{Scal}(G, alpha)`. -/
noncomputable def meanBinaryScalar {V : Type*} (G : SimpleGraph V)
    (α : (antiGallai G).ConnectedComponent → ZMod 2) : ℝ :=
  (∑ᶠ lam : {l : V → V → V → ZMod 2 // IsStarLiftCoeff G l},
    ∑ᶠ y : V, zmod2ToReal (binaryScalar G α lam.1 y)) /
  ((Nat.card V : ℝ) * (Nat.card {l : V → V → V → ZMod 2 // IsStarLiftCoeff G l} : ℝ))

/-- Curvature-activity of `y`: membership in a triangle edge with `alpha = 1`. -/
def IsCurvActive {V : Type*} (G : SimpleGraph V)
    (α : (antiGallai G).ConnectedComponent → ZMod 2) (y : V) : Prop :=
  ∃ e : TriEdge G, y ∈ e.1 ∧ α ((antiGallai G).connectedComponentMk e) = 1

/-- Order-`n` `k`-th moment sum of `overline{Scal}` over connected Eulerian geometries. -/
noncomputable def eulerianScalarMomentSum (n k : ℕ) : ℝ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected ∧ IsEulerian D.out}
      (fun D => ∑ᶠ α : (antiGallai D.out).ConnectedComponent → ZMod 2,
        meanBinaryScalar D.out α ^ k) C

/-- Fixed-order-`n` mean `langle overline{Scal} rangle_n` at `beta = 0`. -/
noncomputable def eulerianScalarMean (n : ℕ) : ℝ :=
  eulerianScalarMomentSum n 1 / eulerianScalarMomentSum n 0

/-- Fixed-order-`n` std dev `Delta_n overline{Scal}` at `beta = 0`. -/
noncomputable def eulerianScalarStdDev (n : ℕ) : ℝ :=
  Real.sqrt (eulerianScalarMomentSum n 2 / eulerianScalarMomentSum n 0 -
    eulerianScalarMean n ^ 2)

/-- Cumulative (`4 <= |G| <= n`) mean `langle overline{Scal} rangle_{<= n}` at `beta = 0`. -/
noncomputable def cumulEulerianScalarMean (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 4 n, eulerianScalarMomentSum k 1) /
  (∑ k ∈ Finset.Icc 4 n, eulerianScalarMomentSum k 0)

/-- Cumulative (`4 <= |G| <= n`) std dev `Delta_{<= n} overline{Scal}` at `beta = 0`. -/
noncomputable def cumulEulerianScalarStdDev (n : ℕ) : ℝ :=
  Real.sqrt ((∑ k ∈ Finset.Icc 4 n, eulerianScalarMomentSum k 2) /
    (∑ k ∈ Finset.Icc 4 n, eulerianScalarMomentSum k 0) -
    cumulEulerianScalarMean n ^ 2)

private lemma nonempty_isStarLiftCoeff {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nonempty {l : V → V → V → ZMod 2 // IsStarLiftCoeff G l} := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  let P (s : Sym2 V) := ∃ v, ∀ u ∈ s, G.Adj u v
  let _ := Classical.decPred P
  let pk (s : Sym2 V) : Option V := if h : P s then some h.choose else none
  refine ⟨⟨fun x b v => if pk s(x, b) = some v then 1 else 0, fun x b v hne => ?_,
    fun x b ⟨v₀, h1, h2⟩ => ?_, fun x b _ => by simp only [pk, Sym2.eq_swap (a := x)]⟩⟩
  · by_cases h : P s(x, b); swap; · simp [pk, h] at hne
    obtain rfl : h.choose = v := by simpa [pk, h] using hne
    exact ⟨h.choose_spec x (by simp), (h.choose_spec b (by simp)).symm⟩
  · have h : P s(x, b) := ⟨v₀, by simp [h1, h2.symm]⟩
    simp [finsum_eq_sum_of_fintype, pk, h]

/-- **Theorem 8a:** `overline{Scal}(G, alpha)` equals half the curvature-active fraction. -/
theorem meanBinaryScalar_eq {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (α : (antiGallai G).ConnectedComponent → ZMod 2) :
    meanBinaryScalar G α =
      (Nat.card {y : V // IsCurvActive G α y} : ℝ) / (2 * (Fintype.card V : ℝ)) := by
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
  let _ := Classical.decPred (IsStarLiftCoeff G); let _ := Classical.decPred (IsCurvActive G α)
  let L := {l : V → V → V → ZMod 2 // IsStarLiftCoeff G l}
  have _ : Nonempty L := nonempty_isStarLiftCoeff G
  have hper (y : V) : (∑ l : L, zmod2ToReal (binaryScalar G α l.1 y)) =
      if IsCurvActive G α y then (Fintype.card L : ℝ) / 2 else 0 := by
    split_ifs with hact; swap
    · refine Finset.sum_eq_zero fun l _ => ?_
      suffices h : binaryScalar G α l.1 y = 0 by simp [h, zmod2ToReal]
      rw [binaryScalar, finsum_eq_sum_of_fintype]; refine Finset.sum_eq_zero fun ix _ => ?_
      rcases zmod2_eq_zero_or_one (α ((antiGallai G).connectedComponentMk ix.2.choose)) with h | h
      exacts [by rw [h, zero_mul], absurd ⟨ix.2.choose, by rw [ix.2.choose_spec]; simp, h⟩ hact]
    obtain ⟨⟨_, a, b, c, rfl, hab, hbc, hca⟩, hye, hα1⟩ := hact
    obtain ⟨x₀, w₀, hyx, hxw, hwy, hx1⟩ : ∃ (x₀ w₀ : V) (h1 : G.Adj y x₀) (h2 : G.Adj x₀ w₀)
        (h3 : G.Adj w₀ y), α ((antiGallai G).connectedComponentMk
          (mkTriEdge h1.symm h3.symm h2.symm)) = 1 := by
      rcases Sym2.mem_iff.mp hye with rfl | rfl
      · exact ⟨b, c, hab, hbc, hca, (congrArg α (triEdge_comp_eq_of_val_eq Sym2.eq_swap)).trans hα1⟩
      · exact ⟨a, c, hab.symm, hca.symm, hbc.symm,
          (congrArg α (triEdge_comp_eq_of_val_eq rfl)).trans hα1⟩
    let δl (x b v : V) : ZMod 2 := if x = x₀ ∧ b = x₀ ∧ (v = y ∨ v = w₀) then 1 else 0
    have hmem (l : L) : IsStarLiftCoeff G (l.1 + δl) :=
      ⟨fun x b v h => by
        dsimp only [Pi.add_apply, δl] at h; split_ifs at h with hc
        · rcases hc with ⟨rfl, rfl, rfl | rfl⟩; exacts [⟨hyx.symm, hyx⟩, ⟨hxw, hxw.symm⟩]
        · exact l.2.1 x b v (by rwa [add_zero] at h),
       fun x b hex => by
        have h0 := l.2.2.1 x b hex; simp only [finsum_eq_sum_of_fintype] at h0 ⊢
        simp only [Pi.add_apply, Finset.sum_add_distrib, h0, add_eq_left, δl]
        by_cases h : x = x₀ ∧ b = x₀; swap; · exact Finset.sum_eq_zero fun _ _ => by simp; tauto
        rcases h with ⟨rfl, rfl⟩; simp only [true_and, Finset.sum_boole,
          show ({v | v = y ∨ v = w₀} : Finset V) = {y, w₀} by ext; simp,
          Finset.card_pair (G.ne_of_adj hwy.symm)]; exact ZMod.natCast_self 2,
       fun x b v => by
        simp only [Pi.add_apply, l.2.2.2 x b v, δl]; exact congrArg _ (if_congr (by tauto) rfl rfl)⟩
    let τ : L ≃ L := ⟨fun l => ⟨_, hmem l⟩, fun l => ⟨_, hmem l⟩,
      fun _ => Subtype.ext (by ext; simp [add_assoc, zmod2_add_self]),
      fun _ => Subtype.ext (by ext; simp [add_assoc, zmod2_add_self])⟩
    have hsc (l : L) : binaryScalar G α (τ l).1 y = binaryScalar G α l.1 y + 1 := by
      simp only [binaryScalar, finsum_eq_sum_of_fintype, τ, Equiv.coe_fn_mk, Pi.add_apply,
        Finset.sum_add_distrib, mul_add, add_right_inj]
      rw [Finset.sum_eq_single ⟨x₀, mkTriEdge hyx.symm hwy.symm hxw.symm, rfl⟩
          (fun _ _ h => mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun _ _ =>
            if_neg fun c => h (Subtype.ext c.1)) (by simp),
        (congrArg α (triEdge_comp_eq_of_val_eq
          (Exists.choose_spec (p := fun e : TriEdge G => e.1 = s(x₀, y)) _))).trans hx1, one_mul,
        Finset.sum_eq_single ⟨w₀, hxw, hwy.symm⟩ (fun v _ h => if_neg fun ⟨_, _, c⟩ =>
          c.elim (fun e => G.ne_of_adj v.2.2 e.symm) fun e => h (Subtype.ext e)) (by simp)]
      exact if_pos ⟨rfl, rfl, .inr rfl⟩
    have hone (z : ZMod 2) : zmod2ToReal z + zmod2ToReal (z + 1) = 1 := by
      rcases zmod2_eq_zero_or_one z with rfl | rfl <;> simp [zmod2ToReal, zmod2_add_self]
    have hτ := Equiv.sum_comp τ fun l : L => zmod2ToReal (binaryScalar G α l.1 y)
    have : (∑ l : L, (zmod2ToReal (binaryScalar G α l.1 y) +
        zmod2ToReal (binaryScalar G α (τ l).1 y))) = Fintype.card L := by simp [hsc, hone]
    rw [Finset.sum_add_distrib, hτ] at this; linarith
  unfold meanBinaryScalar; simp_rw [finsum_eq_sum_of_fintype]
  have hL : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => hper y, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype (IsCurvActive G α),
    ← Nat.card_eq_fintype_card (α := {y // IsCurvActive G α y}),
    Nat.card_eq_fintype_card (α := V), Nat.card_eq_fintype_card (α := L)]; field_simp [hL, hV]

private lemma meanBinaryScalar_bounds {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (α : (antiGallai G).ConnectedComponent → ZMod 2) :
    0 ≤ meanBinaryScalar G α ∧ meanBinaryScalar G α ≤ 1 / 2 := by
  let _ := Fintype.ofFinite V; rw [meanBinaryScalar_eq]
  have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have : (Nat.card {y : V // IsCurvActive G α y} : ℝ) ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
  exact ⟨by positivity, (div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith)⟩

private lemma meanBinaryScalar_of_iso {V W : Type*} [Finite V] [Finite W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (α : (antiGallai H).ConnectedComponent → ZMod 2) :
    meanBinaryScalar G (α ∘ connCompEquivOfIso (antiGallaiIso f)) = meanBinaryScalar H α := by
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  let _ : Nonempty W := f.toEquiv.symm.nonempty
  rw [meanBinaryScalar_eq, meanBinaryScalar_eq, Fintype.card_congr f.toEquiv]
  congr 2; exact Nat.card_congr (Equiv.subtypeEquiv f.toEquiv fun y =>
    ⟨fun ⟨e, hy, hα⟩ => ⟨antiGallaiIso f e, Sym2.mem_map.mpr ⟨y, hy, rfl⟩, hα⟩,
     fun ⟨e, hy, hα⟩ => ⟨(antiGallaiIso f).symm e, Sym2.mem_map.mpr ⟨f y, hy, f.symm_apply_apply y⟩,
       by change α ((antiGallai H).connectedComponentMk (antiGallaiIso f _)) = 1
          rwa [(antiGallaiIso f).apply_symm_apply]⟩⟩)

/-- **Theorem 8b:** fixed-`n` and cumulative means and std devs of `overline{Scal}` -> `1 / 4`. -/
theorem binary_scalar_curvature_limits :
    Filter.Tendsto eulerianScalarMean Filter.atTop (nhds (1 / 4)) ∧
    Filter.Tendsto eulerianScalarStdDev Filter.atTop (nhds (1 / 4)) ∧
    Filter.Tendsto cumulEulerianScalarMean Filter.atTop (nhds (1 / 4)) ∧
    Filter.Tendsto cumulEulerianScalarStdDev Filter.atTop (nhds (1 / 4)) := by
  have hα0 {n} (G : SimpleGraph (Fin n)) :
      (∑ᶠ _ : (antiGallai G).ConnectedComponent → ZMod 2, (1 : ℝ)) = 2 ^ dStar G := by
    let _ := Fintype.ofFinite (antiGallai G).ConnectedComponent
    let _ := Classical.decEq (antiGallai G).ConnectedComponent
    simp only [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
      Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    rw [Fintype.card_eq_nat_card]; rfl
  have hαb {n} [Nonempty (Fin n)] (k : ℕ) (G : SimpleGraph (Fin n)) :
      0 ≤ (∑ᶠ α, meanBinaryScalar G α ^ k) ∧ (∑ᶠ α, meanBinaryScalar G α ^ k) ≤
        ∑ᶠ _ : (antiGallai G).ConnectedComponent → ZMod 2, (1 : ℝ) := by
    let _ := Fintype.ofFinite ((antiGallai G).ConnectedComponent → ZMod 2)
    simp only [finsum_eq_sum_of_fintype]
    exact ⟨Finset.sum_nonneg fun α _ => pow_nonneg (meanBinaryScalar_bounds G α).1 k,
      Finset.sum_le_sum fun α _ => pow_le_one₀ (meanBinaryScalar_bounds G α).1
        ((meanBinaryScalar_bounds G α).2.trans (by norm_num))⟩
  set a := fun n => eulerianScalarMomentSum n 0
  have hm0_lim : Filter.Tendsto (fun n => a n / (2 * connEulerianCount n)) Filter.atTop (nhds 1) :=
    (eulerian_partition_fn_asymptotic.2 two_pos one_pos (by norm_num)).congr fun n => by
      simp [a, eulerianScalarMomentSum, eulerianPartitionFn, hα0]
  have hmk_lim {k : ℕ} (hk1 : k = 1 ∨ k = 2) : Filter.Tendsto
      (fun n => eulerianScalarMomentSum n k / (2 * connEulerianCount n))
      Filter.atTop (nhds ((1 / 2 : ℝ) ^ k / 2)) := by
    obtain ⟨Cd, hCd0, hCd⟩ := labeled_disconn_eulerian_weighted_le
    obtain ⟨Cb, _, hCb⟩ := burnside_nonid_eulerian_weighted_le
    obtain ⟨n₀, hn₀⟩ := labeled_eulerian_obs_approx
    have hunl : Filter.Tendsto (fun n => eulerianScalarMomentSum n k / s4_eBase n)
        Filter.atTop (nhds ((1 / 2 : ℝ) ^ k)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
        (g := fun n : ℕ => (Cd + Cb) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ))) +
          ((k : ℝ) / n + (2 : ℝ) ^ (-(n : ℝ) / 70)))
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((Filter.eventually_ge_atTop (max n₀ 4)).mono fun n hn => by
          rw [Real.norm_eq_abs]; let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          let _ := Fintype.ofFinite (Equiv.Perm (Fin n))
          let _ := Classical.decPred (IsEulerian (V := Fin n))
          let sk (G : SimpleGraph (Fin n)) : ℝ := ∑ᶠ α, meanBinaryScalar G α ^ k
          have hsk (G) : 0 ≤ sk G ∧ sk G ≤ 2 ^ dStar G := ⟨(hαb k G).1, hα0 G ▸ (hαb k G).2⟩
          have hlab := hn₀ n (by omega) sk (Λ := 2) (L := (1 / 2 : ℝ) ^ k) (δ := (k : ℝ) / n)
            one_le_two (by norm_num) (by positivity)
            ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)) (by positivity)
            (fun G _ => hsk G) fun G K _ hK1 hd1 _ htri => by
              let _ := Fintype.ofFinite (antiGallai G).ConnectedComponent
              let _ := Fintype.ofFinite ((antiGallai G).ConnectedComponent → ZMod 2)
              rw [dStar, ← Fintype.card_eq_nat_card] at hd1
              obtain ⟨C₀⟩ := Fintype.card_pos_iff.mp (hd1 ▸ one_pos)
              have hval : sk G = meanBinaryScalar G 1 ^ k := by
                let eB : Bool ≃ ((antiGallai G).ConnectedComponent → ZMod 2) :=
                  ⟨fun b _ => if b then 1 else 0, fun α => if α C₀ = 1 then true else false,
                   fun b => by cases b <;> simp, fun α => funext fun C => by
                    rw [← Fintype.card_le_one_iff.mp hd1.le C₀ C]
                    rcases zmod2_eq_zero_or_one (α C₀) with h | h <;> simp [h]⟩
                dsimp only [sk]; rw [finsum_eq_sum_of_fintype,
                  ← Equiv.sum_comp eB fun α => meanBinaryScalar G α ^ k, Fintype.sum_bool]
                have : IsEmpty {y // IsCurvActive G 0 y} := ⟨fun ⟨_, _, _, h⟩ => by cases h⟩
                have hk0 : k ≠ 0 := by rcases hk1 with rfl | rfl <;> norm_num
                change meanBinaryScalar G 1 ^ k + meanBinaryScalar G 0 ^ k = _
                simp [meanBinaryScalar_eq, zero_pow hk0]
              set b := meanBinaryScalar G 1; have hb := meanBinaryScalar_bounds G 1
              have hlb : ((n : ℝ) - 1) / (2 * n) ≤ b := by
                rw [show b = _ from meanBinaryScalar_eq G 1, Fintype.card_fin]
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                let _ := Classical.decPred (IsCurvActive G 1)
                have hs : n - K.card ≤ Nat.card {y // IsCurvActive G 1 y} := by
                  have hc := Finset.card_sdiff_of_subset (Finset.subset_univ K)
                  rw [Finset.card_fin] at hc; rw [← hc, Nat.card_eq_fintype_card,
                    Fintype.card_subtype]
                  exact Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
                    obtain ⟨u, _, _, _, h1, h2, h3⟩ := htri y (Finset.mem_sdiff.mp hy).2
                    exact ⟨mkTriEdge h1 h3 h2.symm, Sym2.mem_mk_left y u, rfl⟩⟩
                rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]
                exact_mod_cast (by omega : n - 1 ≤ _)
              have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
              have hgap : 1 / 2 - b ≤ 1 / n := by
                rw [sub_div, mul_comm (2 : ℝ), ← div_div, div_self hnp.ne'] at hlb
                linarith [one_div_le_one_div_of_le hnp (by linarith : (n : ℝ) ≤ n * 2)]
              have hpd : (1 / 2 : ℝ) ^ k - b ^ k ≤ k * (1 / 2 - b) := by
                rcases hk1 with rfl | rfl <;> push_cast <;> nlinarith [hb.1, hb.2]
              rw [hval, abs_of_nonpos (by linarith [pow_le_pow_left₀ hb.1 hb.2 k]), neg_sub,
                div_eq_mul_one_div (k : ℝ)]
              exact hpd.trans (mul_le_mul_of_nonneg_left hgap k.cast_nonneg)
          let _ := Classical.decPred fun G : SimpleGraph (Fin n) => G.Connected ∧ IsEulerian G
          let _ := Classical.decPred fun G : SimpleGraph (Fin n) => IsEulerian G ∧ ¬G.Connected
          let _ (π : Equiv.Perm (Fin n)) := Classical.decPred fun G => permGraph π G = G
          have h17 (G) : sk G ≤ ((17 : ℝ) / 4) ^ dStar G :=
            (hsk G).2.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          have hwb := s4_euBurnside sk fun {G H} ⟨f⟩ => by
            let _ := Fintype.ofFinite ((antiGallai G).ConnectedComponent → ZMod 2)
            let _ := Fintype.ofFinite ((antiGallai H).ConnectedComponent → ZMod 2)
            simp only [sk, finsum_eq_sum_of_fintype]
            exact (Equiv.sum_comp (Equiv.arrowCongr (connCompEquivOfIso (antiGallaiIso f))
              (.refl _)).symm fun β => meanBinaryScalar G β ^ k).symm.trans
              (Finset.sum_congr rfl fun α _ => congrArg (· ^ k) (meanBinaryScalar_of_iso f α))
          change (n.factorial : ℝ) * eulerianScalarMomentSum n k = _ at hwb
          set R := (2 : ℝ) ^ (((n - 1).choose 2 : ℝ) - n); set E := ∑ G with IsEulerian G, sk G
          have hspl : E = (∑ G with G.Connected ∧ IsEulerian G, sk G) +
              ∑ G with IsEulerian G ∧ ¬G.Connected, sk G := by
            simp only [E, Finset.sum_filter, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun G _ => by
              by_cases h1 : IsEulerian G <;> by_cases h2 : G.Connected <;> simp [h1, h2]
          have hDu : (∑ G with IsEulerian G ∧ ¬G.Connected, sk G) ≤ Cd * n ^ 2 * R :=
            (Finset.sum_le_sum fun G _ => h17 G).trans <| (hCd n (by omega)).trans <|
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]) hCd0.le)
                (by positivity)
          have hBu := s4_burnNonid_le (w := fun G => if G.Connected ∧ IsEulerian G then sk G else 0)
            (fun G h => by split_ifs at h ⊢ with hc; exacts [⟨hc.2, h17 G⟩, absurd rfl h])
            (hCb n (by omega))
          have hD0 : 0 ≤ ∑ G with IsEulerian G ∧ ¬G.Connected, sk G :=
            Finset.sum_nonneg fun G _ => (hsk G).1
          have hB0 : 0 ≤ ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1, ∑ G with
              permGraph π G = G, if G.Connected ∧ IsEulerian G then sk G else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun G _ => by
              split_ifs <;> [exact (hsk G).1; rfl]
          set q := (2 : ℝ) ^ (-((n - 1).choose 2 : ℝ))
          have hBD : |(n.factorial : ℝ) * eulerianScalarMomentSum n k - E| ≤
              (Cd + Cb) * n ^ 2 * R := abs_sub_le_iff.mpr
            ⟨by rw [add_mul, add_mul]; linarith [show 0 ≤ Cd * (n : ℝ) ^ 2 * R by positivity],
             by rw [add_mul, add_mul]; linarith [show 0 ≤ Cb * (n : ℝ) ^ 2 * R by positivity]⟩
          refine (abs_sub_le _ (q * E) _).trans (add_le_add ?_ hlab)
          rw [show eulerianScalarMomentSum n k / s4_eBase n - q * E =
              q * (n.factorial * eulerianScalarMomentSum n k - E) by
            rw [s4_eBase, div_div_eq_mul_div]; simp only [q, Real.rpow_neg zero_le_two,
              Real.rpow_natCast]; ring, abs_mul, abs_of_pos (by positivity)]
          refine (mul_le_mul_of_nonneg_left hBD (by positivity)).trans_eq ?_
          rw [show q * ((Cd + Cb) * n ^ 2 * R) = (Cd + Cb) * (n ^ 2 * (q * R)) by ring,
            ← Real.rpow_add two_pos]; congr 3; ring)
        (by simpa [neg_div, div_eq_inv_mul] using ((tendsto_pow_mul_two_rpow_neg 2 (c := 1)
              one_pos).const_mul (Cd + Cb)).add ((tendsto_const_nhds.div_atTop
              tendsto_natCast_atTop_atTop).add
              (tendsto_pow_mul_two_rpow_neg 0 (c := 1 / 70) (by norm_num))))
    simpa using s4_tendsto_div_mul (by norm_num) hunl eulerian_partition_fn_asymptotic.1 s4_eBase_ne
  have hcp := s4_connPos.mono fun _ h => (mul_pos two_pos h).ne'
  have hmean : Filter.Tendsto eulerianScalarMean Filter.atTop (nhds (1 / 4)) := by
    unfold eulerianScalarMean
    simpa only [show (1 / 2 : ℝ) ^ 1 / 2 / 1 = 1 / 4 by norm_num] using
      s4_tendsto_div one_ne_zero (hmk_lim (.inl rfl)) hm0_lim hcp
  have hm2 : Filter.Tendsto (fun n => eulerianScalarMomentSum n 2 / a n)
      Filter.atTop (nhds (1 / 8)) := by
    simpa only [show (1 / 2 : ℝ) ^ 2 / 2 / 1 = 1 / 8 by norm_num] using
      s4_tendsto_div one_ne_zero (hmk_lim (.inr rfl)) hm0_lim hcp
  have hstd {m1 m2 : ℕ → ℝ} (h1 : Filter.Tendsto m1 Filter.atTop (nhds (1 / 4)))
      (h2 : Filter.Tendsto m2 Filter.atTop (nhds (1 / 8))) :
      Filter.Tendsto (fun n => Real.sqrt (m2 n - m1 n ^ 2)) Filter.atTop (nhds (1 / 4)) := by
    have hv : Filter.Tendsto (fun n => m2 n - m1 n ^ 2) Filter.atTop (nhds ((1 / 4 : ℝ) ^ 2)) := by
      simpa only [show (1 / 8 : ℝ) - (1 / 4) ^ 2 = (1 / 4) ^ 2 by norm_num] using h2.sub (h1.pow 2)
    have hs := (Real.continuous_sqrt.tendsto _).comp hv
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hs
  have hmb (j k : ℕ) : 0 ≤ eulerianScalarMomentSum k j ∧ eulerianScalarMomentSum k j ≤ a k := by
    rcases k.eq_zero_or_pos with rfl | hkp
    · have hnc (C : Quotient (graphIsoSetoid 0)) : ¬C.out.Connected :=
        fun h => Fin.elim0 h.nonempty.some
      simp [a, eulerianScalarMomentSum, Set.indicator, hnc]
    · let _ : Nonempty (Fin k) := ⟨⟨0, hkp⟩⟩
      exact ⟨s4_euSum_nonneg (f := fun G => ∑ᶠ α, meanBinaryScalar G α ^ j) fun G _ _ =>
          (hαb j G).1,
        s4_euSum_le (f := fun G => ∑ᶠ α, meanBinaryScalar G α ^ j)
          (g := fun G => ∑ᶠ α, meanBinaryScalar G α ^ 0) fun G _ _ => by simpa using (hαb j G).2⟩
  have ha0 (k) : 0 ≤ a k := (hmb 0 k).1
  have ha_g : Filter.Tendsto (fun n => a n / (2 * s4_eBase n)) Filter.atTop (nhds 1) := by
    simpa using (hm0_lim.mul eulerian_partition_fn_asymptotic.1).congr' <|
      s4_connPos.mono fun n h => by field_simp [h.ne', (s4_eBase_pos n).ne']
  have hr_lim : Filter.Tendsto (fun n => a n / a (n + 1)) Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun n => s4_eBase n / s4_eBase (n + 1)) Filter.atTop (nhds 0) :=
      (show Filter.Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 1 * (2 : ℝ) ^ (-(1 : ℝ) * n) +
          (n : ℝ) ^ 0 * (2 : ℝ) ^ (-(1 : ℝ) * n))) Filter.atTop (nhds 0) by
        simpa using ((tendsto_pow_mul_two_rpow_neg 1 (c := 1) one_pos).add
          (tendsto_pow_mul_two_rpow_neg 0 (c := 1) one_pos)).const_mul 2).congr'
        ((Filter.eventually_ge_atTop 1).mono fun n hn => by
          have hc := (show n - 1 + 1 = n by omega) ▸ s4_choose_two_step (n - 1)
          have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ']
          simp only [s4_eBase, Nat.add_sub_cancel, ← hc, pow_add, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one, pow_one, pow_zero, one_mul, neg_one_mul,
            Real.rpow_neg zero_le_two, Real.rpow_natCast, h2]
          field_simp [Nat.cast_ne_zero.mpr n.factorial_pos.ne'])
    have hq := (ha_g.mul hg).div ((Filter.tendsto_add_atTop_iff_nat 1).mpr ha_g) one_ne_zero
    rw [mul_zero, zero_div] at hq
    refine hq.congr' (Filter.Eventually.of_forall fun n => ?_)
    change a n / (2 * s4_eBase n) * (s4_eBase n / s4_eBase (n + 1)) /
      (a (n + 1) / (2 * s4_eBase (n + 1))) = a n / a (n + 1)
    have h1 := (s4_eBase_pos n).ne'; have h2 := (s4_eBase_pos (n + 1)).ne'
    by_cases h : a (n + 1) = 0 <;> [simp [h]; field_simp [h, h1, h2]]
  have hap : ∀ᶠ n in Filter.atTop, 0 < a n := (ha_g.eventually (lt_mem_nhds one_half_lt_one)).mono
    fun n h => (ha0 n).lt_of_ne' fun h0 => by rw [h0, zero_div] at h; linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <|
    (hr_lim.eventually (gt_mem_nhds one_half_pos)).and ((hap.and
      ((Filter.tendsto_add_atTop_nat 1).eventually hap)).and (Filter.eventually_ge_atTop 4))
  let t (n : ℕ) : ℝ := (∑ k ∈ Finset.Icc 4 n, a k) / a (n + 1)
  have ht_rec {n} (hn : N₀ ≤ n) : t (n + 1) = (1 + t n) * (a (n + 1) / a (n + 2)) := by
    dsimp only [t]; rw [show Finset.Icc 4 (n + 1) = insert (n + 1) (Finset.Icc 4 n) by
      have := (hN₀ n hn).2.2; ext; simp; omega, Finset.sum_insert (by simp)]
    field_simp [(hN₀ n hn).2.1.2.ne']
  have ht_bdd {n} (hn : N₀ ≤ n) : t n ≤ max 1 (t N₀) :=
    Nat.le_induction (le_max_right ..) (fun m hm ih => (ht_rec hm).trans_le <| by
      nlinarith [div_nonneg (ha0 (m + 1)) (ha0 (m + 2)), (hN₀ (m + 1) (by omega)).1.le,
        le_max_left 1 (t N₀)]) n hn
  have htail : Filter.Tendsto (fun n => t (n - 1)) Filter.atTop (nhds 0) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).mp <| squeeze_zero'
      (g := fun n => (1 + max 1 (t N₀)) * (a (n + 1) / a (n + 2)))
      (Filter.Eventually.of_forall fun _ => div_nonneg (Finset.sum_nonneg fun k _ => ha0 k) (ha0 _))
      ((Filter.eventually_ge_atTop N₀).mono fun n hn => (ht_rec hn).trans_le <|
        mul_le_mul_of_nonneg_right (by linarith [ht_bdd hn]) (div_nonneg (ha0 _) (ha0 _)))
      (by simpa using (((Filter.tendsto_add_atTop_iff_nat 1).mpr hr_lim).const_mul _))).comp
      (Filter.tendsto_sub_atTop_nat 1)
  have hcumul {f : ℕ → ℝ} {L : ℝ} (hfb : ∀ k, 0 ≤ f k ∧ f k ≤ a k)
      (hfl : Filter.Tendsto (fun n => f n / a n) Filter.atTop (nhds L)) :
      Filter.Tendsto (fun n => (∑ k ∈ Finset.Icc 4 n, f k) / ∑ k ∈ Finset.Icc 4 n, a k)
        Filter.atTop (nhds L) := by
    have hL : 0 ≤ L ∧ L ≤ 1 := ⟨ge_of_tendsto' hfl fun n => div_nonneg (hfb n).1 (ha0 n),
      le_of_tendsto' hfl fun n => if h : a n = 0 then by simp [h]
        else (div_le_one ((ha0 n).lt_of_ne' h)).mpr (hfb n).2⟩
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
      (g := fun n => |f n / a n - L| + t (n - 1))
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((Filter.eventually_ge_atTop (N₀ + 1)).mono fun n hn => ?_)
      (by simpa [Real.norm_eq_abs] using (tendsto_iff_norm_sub_tendsto_zero.mp hfl).add htail)
    have : 4 ≤ n := by have := (hN₀ N₀ le_rfl).2.2; omega
    have ha' : 0 < a n := (hN₀ n (by omega)).2.1.1
    set F' := ∑ k ∈ Finset.Icc 4 (n - 1), f k; set A' := ∑ k ∈ Finset.Icc 4 (n - 1), a k
    have hF' : 0 ≤ F' ∧ F' ≤ A' :=
      ⟨Finset.sum_nonneg fun k _ => (hfb k).1, Finset.sum_le_sum fun k _ => (hfb k).2⟩
    have : 0 ≤ A' := hF'.1.trans hF'.2; have hd : 0 < a n + A' := by linarith
    have hnI : n ∉ Finset.Icc 4 (n - 1) := by simp; omega
    simp only [Real.norm_eq_abs, t, show n - 1 + 1 = n by omega,
      show Finset.Icc 4 n = insert n (Finset.Icc 4 (n - 1)) by ext; simp; omega,
      Finset.sum_insert hnI]
    rw [show (f n + F') / (a n + A') - L = (a n * (f n / a n - L) + (F' - L * A')) / (a n + A') by
      field_simp [ha'.ne', hd.ne']; ring, abs_div, abs_of_pos hd]
    refine (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add
        (by rw [abs_mul, abs_of_pos ha']) (abs_sub_le_iff.mpr ⟨by nlinarith, by nlinarith⟩)))
        hd.le).trans ((div_le_div_of_nonneg_left (by positivity) ha' (by linarith)).trans_eq ?_)
    rw [add_div, mul_div_cancel_left₀ _ ha'.ne']
  have hcmean := hcumul (hmb 1) hmean
  exact ⟨hmean, hstd hmean hm2, hcmean, hstd hcmean (hcumul (hmb 2) hm2)⟩

/-! ## Axiom Verification -/

end Arxiv261139915

end
