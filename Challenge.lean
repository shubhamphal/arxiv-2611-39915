module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace Arxiv261139915

abbrev Arrow {V : Type*} (G : SimpleGraph V) : Type _ :=
  {p : V × V // G.Adj p.1 p.2}

abbrev TwoPath {V : Type*} (G : SimpleGraph V) : Type _ :=
  {p : V × V × V // G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2}

abbrev ThreePath {V : Type*} (G : SimpleGraph V) : Type _ :=
  {p : V × V × V × V // G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2}

abbrev Omega1 {V : Type*} (G : SimpleGraph V) : Type _ :=
  Arrow G → ZMod 2

abbrev Tensor2 {V : Type*} (G : SimpleGraph V) : Type _ :=
  TwoPath G → ZMod 2

abbrev Tensor3 {V : Type*} (G : SimpleGraph V) : Type _ :=
  ThreePath G → ZMod 2

def lmul1 {V : Type*} {G : SimpleGraph V} (f : V → ZMod 2) (ω : Omega1 G) : Omega1 G :=
  fun e => f e.1.1 * ω e

def rmul1 {V : Type*} {G : SimpleGraph V} (ω : Omega1 G) (f : V → ZMod 2) : Omega1 G :=
  fun e => ω e * f e.1.2

def lmul2 {V : Type*} {G : SimpleGraph V} (f : V → ZMod 2) (η : Tensor2 G) : Tensor2 G :=
  fun p => f p.1.1 * η p

def rmul2 {V : Type*} {G : SimpleGraph V} (η : Tensor2 G) (f : V → ZMod 2) : Tensor2 G :=
  fun p => η p * f p.1.2.2

def extDeriv0 {V : Type*} {G : SimpleGraph V} (f : V → ZMod 2) : Omega1 G :=
  fun e => f e.1.2 - f e.1.1

def thetaForm {V : Type*} (G : SimpleGraph V) : Omega1 G :=
  fun _ => 1

def tmul11 {V : Type*} {G : SimpleGraph V} (ω η : Omega1 G) : Tensor2 G :=
  fun p => ω ⟨(p.1.1, p.1.2.1), p.2.1⟩ * η ⟨(p.1.2.1, p.1.2.2), p.2.2⟩

def tmul21 {V : Type*} {G : SimpleGraph V} (η : Tensor2 G) (ω : Omega1 G) : Tensor3 G :=
  fun t => η ⟨(t.1.1, t.1.2.1, t.1.2.2.1), ⟨t.2.1, t.2.2.1⟩⟩ *
    ω ⟨(t.1.2.2.1, t.1.2.2.2), t.2.2.2⟩

def tmul12 {V : Type*} {G : SimpleGraph V} (ω : Omega1 G) (η : Tensor2 G) : Tensor3 G :=
  fun t => ω ⟨(t.1.1, t.1.2.1), t.2.1⟩ *
    η ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), ⟨t.2.2.1, t.2.2.2⟩⟩

noncomputable def basis1 {V : Type*} {G : SimpleGraph V} (e : Arrow G) : Omega1 G :=
  Set.indicator {e} 1

noncomputable def basis2 {V : Type*} {G : SimpleGraph V} (p : TwoPath G) : Tensor2 G :=
  Set.indicator {p} 1

def WedgeEq {V : Type*} {G : SimpleGraph V} (η₁ η₂ : Tensor2 G) : Prop :=
  ∀ p q : TwoPath G, p.1.1 = q.1.1 → p.1.2.2 = q.1.2.2 → η₁ p - η₂ p = η₁ q - η₂ q

def extDeriv1Rep {V : Type*} {G : SimpleGraph V} (ω : Omega1 G) : Tensor2 G :=
  tmul11 (thetaForm G) ω + tmul11 ω (thetaForm G)

def star1 {V : Type*} {G : SimpleGraph V} (ω : Omega1 G) : Omega1 G :=
  fun e => ω ⟨(e.1.2, e.1.1), G.adj_symm e.2⟩

def dagger2 {V : Type*} {G : SimpleGraph V} (η : Tensor2 G) : Tensor2 G :=
  fun p => η ⟨(p.1.2.2, p.1.2.1, p.1.1), ⟨G.adj_symm p.2.2, G.adj_symm p.2.1⟩⟩

noncomputable def euclideanMetric {V : Type*} (G : SimpleGraph V) : Tensor2 G :=
  Set.indicator {p : TwoPath G | p.1.1 = p.1.2.2} 1

noncomputable def sigma12 {V : Type*} {G : SimpleGraph V}
    (sig : Tensor2 G →ₗ[ZMod 2] Tensor2 G) (ξ : Tensor3 G) : Tensor3 G :=
  fun t => ∑ᶠ p : {p : TwoPath G // p.1.2.2 = t.1.2.2.1},
    ξ ⟨(p.1.1.1, p.1.1.2.1, t.1.2.2.1, t.1.2.2.2),
        ⟨p.1.2.1, Eq.ndrec (motive := fun z => G.Adj p.1.1.2.1 z) p.1.2.2 p.2, t.2.2.2⟩⟩ *
      sig (basis2 p.1) ⟨(t.1.1, t.1.2.1, t.1.2.2.1), ⟨t.2.1, t.2.2.1⟩⟩

noncomputable def nablaTensor2 {V : Type*} {G : SimpleGraph V}
    (nab : Omega1 G →ₗ[ZMod 2] Tensor2 G) (sig : Tensor2 G →ₗ[ZMod 2] Tensor2 G)
    (η : Tensor2 G) : Tensor3 G :=
  ∑ᶠ p : TwoPath G, η p •
    (tmul21 (nab (basis1 ⟨(p.1.1, p.1.2.1), p.2.1⟩)) (basis1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩) +
      sigma12 sig
        (tmul12 (basis1 ⟨(p.1.1, p.1.2.1), p.2.1⟩) (nab (basis1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩))))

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

def QLC.IsStarPreserving {V : Type*} {G : SimpleGraph V} (c : QLC G) : Prop :=
  (∀ η : Tensor2 G, dagger2 (c.sigma (dagger2 (c.sigma η))) = η) ∧
    (∀ ω : Omega1 G, c.sigma (dagger2 (c.nabla ω)) = c.nabla (star1 ω))

def graphIsoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) :=
  ⟨fun G H => Nonempty (G ≃g H),
    ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩⟩

def IsEulerian {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x : V, Even (Set.ncard (G.neighborSet x))

def IsCoEulerian {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y : V, x ≠ y → Even (Set.ncard (G.neighborSet x ∩ G.neighborSet y))

noncomputable def connEulerianCount (n : ℕ) : ℕ :=
  Nat.card {C : Quotient (graphIsoSetoid n) // C.out.Connected ∧ IsEulerian C.out}

noncomputable def starQLCTotal (n : ℕ) : ℕ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected}
      (fun D => Nat.card {c : QLC D.out // c.IsStarPreserving}) C

noncomputable def totalQLCTotal (n : ℕ) : ℕ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected}
      (fun D => Nat.card (QLC D.out)) C

noncomputable def starQLCFraction (n : ℕ) : ℝ :=
  (starQLCTotal n : ℝ) / (totalQLCTotal n : ℝ)

abbrev TriEdge {V : Type*} (G : SimpleGraph V) : Type _ :=
  {e : Sym2 V // ∃ x y z : V, e = s(x, y) ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x}

abbrev TriArrow {V : Type*} (G : SimpleGraph V) : Type _ :=
  {a : Arrow G // ∃ w : V, G.Adj a.1.1 w ∧ G.Adj a.1.2 w}

def antiGallaiAdj {V : Type*} (G : SimpleGraph V) (e₁ e₂ : TriEdge G) : Prop :=
  e₁ ≠ e₂ ∧ ∃ x y z : V, e₁.1 = s(x, y) ∧ e₂.1 = s(x, z) ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x

lemma antiGallaiAdj_symm {V : Type*} (G : SimpleGraph V) :
    Std.Symm (antiGallaiAdj G) := by
  sorry

lemma antiGallaiAdj_loopless {V : Type*} (G : SimpleGraph V) :
    Std.Irrefl (antiGallaiAdj G) := by
  sorry

def antiGallai {V : Type*} (G : SimpleGraph V) : SimpleGraph (TriEdge G) where
  Adj := antiGallaiAdj G
  symm := antiGallaiAdj_symm G
  loopless := antiGallaiAdj_loopless G

def derivedCoverAdj {V : Type*} (G : SimpleGraph V) (a₁ a₂ : TriArrow G) : Prop :=
  (a₁.1.1.1 = a₂.1.1.2 ∧ G.Adj a₁.1.1.2 a₂.1.1.1) ∨
    (a₂.1.1.1 = a₁.1.1.2 ∧ G.Adj a₂.1.1.2 a₁.1.1.1)

lemma derivedCoverAdj_symm {V : Type*} (G : SimpleGraph V) :
    Std.Symm (derivedCoverAdj G) := by
  sorry

lemma derivedCoverAdj_loopless {V : Type*} (G : SimpleGraph V) :
    Std.Irrefl (derivedCoverAdj G) := by
  sorry

def derivedCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (TriArrow G) where
  Adj := derivedCoverAdj G
  symm := derivedCoverAdj_symm G
  loopless := derivedCoverAdj_loopless G

def revTriArrow {V : Type*} {G : SimpleGraph V} (a : TriArrow G) : TriArrow G :=
  ⟨⟨(a.1.1.2, a.1.1.1), G.adj_symm a.1.2⟩,
    ⟨a.2.choose, a.2.choose_spec.2, a.2.choose_spec.1⟩⟩

def projTriArrow {V : Type*} {G : SimpleGraph V} (a : TriArrow G) : TriEdge G :=
  ⟨s(a.1.1.1, a.1.1.2), a.1.1.1, a.1.1.2, a.2.choose, rfl, a.1.2,
    a.2.choose_spec.2, G.adj_symm a.2.choose_spec.1⟩

noncomputable def dStar {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card (antiGallai G).ConnectedComponent

noncomputable def dTot {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card (derivedCover G).ConnectedComponent

def IsSplitComponent {V : Type*} {G : SimpleGraph V}
    (C : (antiGallai G).ConnectedComponent) : Prop :=
  ∀ a : TriArrow G, (antiGallai G).connectedComponentMk (projTriArrow a) = C →
    ¬(derivedCover G).Reachable a (revTriArrow a)

noncomputable def splitCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {C : (antiGallai G).ConnectedComponent // IsSplitComponent C}

noncomputable def braidingCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Set.indicator {H : SimpleGraph V | IsEulerian H} 1 G +
    Set.indicator {H : SimpleGraph V | IsCoEulerian H} 1 G

noncomputable def eulerianPartitionFn (n : ℕ) (u v : ℝ) : ℝ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected ∧ IsEulerian D.out}
      (fun D => u ^ dStar D.out * v ^ splitCount D.out) C

theorem dTot_eq_dStar_add_splitCount {V : Type*} [Finite V] (G : SimpleGraph V) :
    dTot G = dStar G + splitCount G ∧ splitCount G ≤ dStar G := by
  sorry

theorem qlc_card_classification {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    Nat.card (QLC G) = braidingCount G * 2 ^ dTot G ∧
      Nat.card {c : QLC G // c.IsStarPreserving} = braidingCount G * 2 ^ dStar G ∧
      dTot G = dStar G + splitCount G ∧
      splitCount G ≤ dStar G := by
  sorry

def pullOmega1 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : Omega1 H →ₗ[ZMod 2] Omega1 G where
  toFun ω e := ω ⟨(f e.1.1, f e.1.2), f.map_rel_iff.mpr e.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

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
  sorry

lemma qlcMapIso_sigma_rmul {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) (η : Tensor2 H) (g : W → ZMod 2) :
    pullTensor2 f.symm (c.sigma (pullTensor2 f (rmul2 η g))) =
      rmul2 (pullTensor2 f.symm (c.sigma (pullTensor2 f η))) g := by
  sorry

lemma qlcMapIso_leibniz_left {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) (g : W → ZMod 2) (ω : Omega1 H) :
    pullTensor2 f.symm (c.nabla (pullOmega1 f (lmul1 g ω))) =
      tmul11 (extDeriv0 g) ω + lmul2 g (pullTensor2 f.symm (c.nabla (pullOmega1 f ω))) := by
  sorry

lemma qlcMapIso_leibniz_right {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) (ω : Omega1 H) (g : W → ZMod 2) :
    pullTensor2 f.symm (c.nabla (pullOmega1 f (rmul1 ω g))) =
      rmul2 (pullTensor2 f.symm (c.nabla (pullOmega1 f ω))) g +
        pullTensor2 f.symm (c.sigma (pullTensor2 f (tmul11 ω (extDeriv0 g)))) := by
  sorry

lemma qlcMapIso_torsion_free {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) (ω : Omega1 H) :
    WedgeEq (pullTensor2 f.symm (c.nabla (pullOmega1 f ω))) (extDeriv1Rep ω) := by
  sorry

lemma qlcMapIso_metric_compat {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : QLC G) :
    nablaTensor2 ((pullTensor2 f.symm).comp (c.nabla.comp (pullOmega1 f)))
      ((pullTensor2 f.symm).comp (c.sigma.comp (pullTensor2 f))) (euclideanMetric H) = 0 := by
  sorry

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

noncomputable def compSize {V : Type*} {G : SimpleGraph V}
    (C : (antiGallai G).ConnectedComponent) : ℕ :=
  Nat.card {e : TriEdge G // (antiGallai G).connectedComponentMk e = C}

noncomputable def smallCompCount {V : Type*} (G : SimpleGraph V) (M : ℕ) : ℕ :=
  Nat.card {C : (antiGallai G).ConnectedComponent // compSize C ≤ M}

noncomputable def largeCompCount {V : Type*} (G : SimpleGraph V) (M : ℕ) : ℕ :=
  Nat.card {C : (antiGallai G).ConnectedComponent // M < compSize C}

theorem antiGallai_small_comp_le {V : Type*} [Fintype V] (G : SimpleGraph V) (M : ℕ) :
    18 * smallCompCount G M ≤ Fintype.card V * (Fintype.card V + M) := by
  sorry

def tripartiteSixAdj (u v : Fin 3 × Fin 3) : Prop :=
  u.1 ≠ v.1 ∧ (v.2 = u.2 ∨ v.2 = u.2 + (v.1 - u.1))

lemma tripartiteSixAdj_symm : Std.Symm tripartiteSixAdj := by
  sorry

lemma tripartiteSixAdj_loopless : Std.Irrefl tripartiteSixAdj := by
  sorry

def tripartiteSixTriangles : SimpleGraph (Fin 3 × Fin 3) where
  Adj := tripartiteSixAdj
  symm := tripartiteSixAdj_symm
  loopless := tripartiteSixAdj_loopless

theorem antiGallai_small_comp_sharp :
    smallCompCount (⊤ : SimpleGraph (Fin 3)) 3 = 1 ∧
      smallCompCount tripartiteSixTriangles 3 = 6 := by
  sorry

theorem dStar_quadratic_le {V : Type*} [Fintype V] (G : SimpleGraph V) (M : ℕ) :
    (dStar G : ℝ) ≤ (1 / 18 + 1 / (2 * ((M : ℝ) + 1))) * (Fintype.card V : ℝ) ^ 2 +
      ((M : ℝ) / 18) * (Fintype.card V : ℝ) := by
  sorry

theorem dStar_le_induce_compl_singleton_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v₀ : V) :
    dStar G ≤ dStar (G.induce {x : V | x ≠ v₀}) + (Fintype.card V - 1) / 2 := by
  sorry

open Finset in
theorem gnp_smallComp_large_dev {m M r : ℕ} (hM : 3 ≤ M) (hm : 3 ≤ m) (hr : 1 ≤ r) :
    (Nat.card {G : SimpleGraph (Fin m) // smallCompCount G M = r} : ℝ) ≤
      ((m : ℝ) + 1) ^ (4 * M * m) *
        (2 : ℝ) ^ ((m.choose 2 : ℝ) - (21 : ℝ) / 10 * (r : ℝ) + 12 * (M : ℝ) * (m : ℝ)) := by
  sorry

noncomputable def meanSplitCount (n : ℕ) : ℝ :=
  (∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected ∧ IsEulerian D.out}
      (fun D => (splitCount D.out : ℝ)) C) / (connEulerianCount n : ℝ)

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

def starQLCAutSetoid {V : Type*} (G : SimpleGraph V) :
    Setoid {c : QLC G // c.IsStarPreserving} :=
  Setoid.comap Subtype.val (qlcAutSetoid G)

noncomputable def starQLCAutTotal (n : ℕ) : ℕ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected}
      (fun D => Nat.card (Quotient (starQLCAutSetoid D.out))) C

noncomputable def totalQLCAutTotal (n : ℕ) : ℕ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected}
      (fun D => Nat.card (Quotient (qlcAutSetoid D.out))) C

noncomputable def starQLCAutFraction (n : ℕ) : ℝ :=
  (starQLCAutTotal n : ℝ) / (totalQLCAutTotal n : ℝ)

noncomputable def isolatedTriRate (n : ℕ) : ℝ :=
  (n.choose 3 : ℝ) / (2 : ℝ) ^ n

theorem eulerian_partition_fn_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => (connEulerianCount n : ℝ) / ((2 : ℝ) ^ (n - 1).choose 2 / (n.factorial : ℝ)))
      Filter.atTop (nhds 1) ∧
    ∀ {u v : ℝ}, 0 < u → 0 < v → max u (u * v) ≤ 17 / 4 →
      Filter.Tendsto
        (fun n : ℕ => eulerianPartitionFn n u v / (u * (connEulerianCount n : ℝ)))
        Filter.atTop (nhds 1) := by
  sorry

theorem star_qlc_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => (starQLCTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

theorem total_qlc_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => (totalQLCTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

theorem star_qlc_fraction_tendsto_one :
    Filter.Tendsto starQLCFraction Filter.atTop (nhds 1) := by
  sorry

theorem mean_split_tendsto_zero :
    Filter.Tendsto meanSplitCount Filter.atTop (nhds 0) := by
  sorry

theorem aut_quotient_qlc_asymptotics :
    Filter.Tendsto
      (fun n : ℕ => (starQLCAutTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun n : ℕ => (totalQLCAutTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto starQLCAutFraction Filter.atTop (nhds 1) := by
  sorry

theorem isolated_tri_excess_lower_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * isolatedTriRate n ≤
        (starQLCTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)) - 1 ∧
      (3 - ε) * isolatedTriRate n ≤
        (totalQLCTotal n : ℝ) / (2 * (connEulerianCount n : ℝ)) - 1 ∧
      (2 - ε) * isolatedTriRate n ≤ 1 - starQLCFraction n ∧
      (1 - ε) * isolatedTriRate n ≤ meanSplitCount n := by
  sorry

noncomputable def zmod2ToReal (z : ZMod 2) : ℝ :=
  Set.indicator {1} 1 z

def IsStarLiftCoeff {V : Type*} (G : SimpleGraph V) (lam : V → V → V → ZMod 2) : Prop :=
  (∀ x b v : V, lam x b v ≠ 0 → G.Adj x v ∧ G.Adj v b) ∧
  (∀ x b : V, (∃ v : V, G.Adj x v ∧ G.Adj v b) → (∑ᶠ v : V, lam x b v) = 1) ∧
  (∀ x b v : V, lam x b v = lam b x v)

noncomputable def binaryScalar {V : Type*} (G : SimpleGraph V)
    (α : (antiGallai G).ConnectedComponent → ZMod 2)
    (lam : V → V → V → ZMod 2) (y : V) : ZMod 2 :=
  ∑ᶠ x : {x : V // ∃ e : TriEdge G, e.1 = s(x, y)},
    α ((antiGallai G).connectedComponentMk x.2.choose) *
      ∑ᶠ v : {v : V // G.Adj x.1 v ∧ G.Adj y v}, lam x.1 x.1 v.1

noncomputable def meanBinaryScalar {V : Type*} (G : SimpleGraph V)
    (α : (antiGallai G).ConnectedComponent → ZMod 2) : ℝ :=
  (∑ᶠ lam : {l : V → V → V → ZMod 2 // IsStarLiftCoeff G l},
    ∑ᶠ y : V, zmod2ToReal (binaryScalar G α lam.1 y)) /
  ((Nat.card V : ℝ) * (Nat.card {l : V → V → V → ZMod 2 // IsStarLiftCoeff G l} : ℝ))

def IsCurvActive {V : Type*} (G : SimpleGraph V)
    (α : (antiGallai G).ConnectedComponent → ZMod 2) (y : V) : Prop :=
  ∃ e : TriEdge G, y ∈ e.1 ∧ α ((antiGallai G).connectedComponentMk e) = 1

noncomputable def eulerianScalarMomentSum (n k : ℕ) : ℝ :=
  ∑ᶠ C : Quotient (graphIsoSetoid n),
    Set.indicator {D : Quotient (graphIsoSetoid n) | D.out.Connected ∧ IsEulerian D.out}
      (fun D => ∑ᶠ α : (antiGallai D.out).ConnectedComponent → ZMod 2,
        meanBinaryScalar D.out α ^ k) C

noncomputable def eulerianScalarMean (n : ℕ) : ℝ :=
  eulerianScalarMomentSum n 1 / eulerianScalarMomentSum n 0

noncomputable def eulerianScalarStdDev (n : ℕ) : ℝ :=
  Real.sqrt (eulerianScalarMomentSum n 2 / eulerianScalarMomentSum n 0 -
    eulerianScalarMean n ^ 2)

noncomputable def cumulEulerianScalarMean (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 4 n, eulerianScalarMomentSum k 1) /
  (∑ k ∈ Finset.Icc 4 n, eulerianScalarMomentSum k 0)

noncomputable def cumulEulerianScalarStdDev (n : ℕ) : ℝ :=
  Real.sqrt ((∑ k ∈ Finset.Icc 4 n, eulerianScalarMomentSum k 2) /
    (∑ k ∈ Finset.Icc 4 n, eulerianScalarMomentSum k 0) -
    cumulEulerianScalarMean n ^ 2)

theorem meanBinaryScalar_eq {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (α : (antiGallai G).ConnectedComponent → ZMod 2) :
    meanBinaryScalar G α =
      (Nat.card {y : V // IsCurvActive G α y} : ℝ) / (2 * (Fintype.card V : ℝ)) := by
  sorry

theorem binary_scalar_curvature_limits :
    Filter.Tendsto eulerianScalarMean Filter.atTop (nhds (1 / 4)) ∧
    Filter.Tendsto eulerianScalarStdDev Filter.atTop (nhds (1 / 4)) ∧
    Filter.Tendsto cumulEulerianScalarMean Filter.atTop (nhds (1 / 4)) ∧
    Filter.Tendsto cumulEulerianScalarStdDev Filter.atTop (nhds (1 / 4)) := by
  sorry

end Arxiv261139915

end
