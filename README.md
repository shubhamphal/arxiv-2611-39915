# arxiv-2611-39915

Lean 4 / Mathlib formalization resolving Conjecture 6.6 and companion
asymptotic enumeration and binary scalar curvature problems posed by Shahn Majid
(*Quantum Riemannian geometries on graphs over F_2*,
[arXiv:2611.39915v1](https://arxiv.org/abs/2611.39915), 2026).

## Main results

For a connected finite simple graph `G` of order `n >= 2` equipped with its
canonical minimal differential calculus and Euclidean metric over `F_2 = ZMod 2`,
let `d^*(G)` and `d(G) = d^*(G) + s(G)` denote the numbers of connected
components of the anti-Gallai triangle graph `D_*(G)` and its derived double
cover `D(G)`, where `s(G)` counts split components. Writing `e_n` for the number
of connected Eulerian isomorphism classes of order `n`, `Q_{*, n}` and `Q_n` for
the total numbers of star-preserving and all quantum Levi-Civita connections
(QLCs) across connected order-`n` isomorphism classes, `S_n = Q_{*, n} / Q_n`,
and `Z_n(u, v) = sum_{[G]} u^{d^*(G)} v^{s(G)}`, the module
`Arxiv261139915.lean` proves:

1. **Derived double cover, QLC classification, and isomorphism transport**
   (`dTot_eq_dStar_add_splitCount`, `qlc_card_classification`,
   `qlcMapIso_sigma_lmul`, `qlcMapIso_sigma_rmul`, `qlcMapIso_leibniz_left`,
   `qlcMapIso_leibniz_right`, `qlcMapIso_torsion_free`,
   `qlcMapIso_metric_compat`): `d(G) = d^*(G) + s(G)` with `s(G) <= d^*(G)`,
   `|QLC(G)| = q_br(G) * 2^{d^*(G) + s(G)}` and
   `|QLC_*(G)| = q_br(G) * 2^{d^*(G)}` with `q_br(G) in {0, 1, 2}` counting the
   Eulerian and co-Eulerian parity predicates, and functorial pushforward of
   QLCs along graph isomorphisms.
2. **Sharp universal anti-Gallai and `G(m, 1/2)` large-deviation bounds**
   (`antiGallai_small_comp_le`, `antiGallai_small_comp_sharp`,
   `dStar_quadratic_le`, `dStar_le_induce_compl_singleton_add`,
   `gnp_smallComp_large_dev`): `18 r_{<= M}(G) <= m(m + M)` for every `m`-vertex
   graph and `M >= 0` (with equality on `K_3` and `K_{3, 3, 3} \ 3 K_3` at
   `M = 3`), together with `|{G on Fin m : r_{<= M}(G) = r}| <=
   (m + 1)^{4 M m} * 2^{C(m, 2) - (21/10) r + 12 M m}` for `M, m >= 3, r >= 1`.
3. **Partition-function theorem, Conjecture 6.6, and isolated-triangle tail**
   (`eulerian_partition_fn_asymptotic`, `star_qlc_asymptotic`,
   `total_qlc_asymptotic`, `star_qlc_fraction_tendsto_one`,
   `mean_split_tendsto_zero`, `aut_quotient_qlc_asymptotics`,
   `isolated_tri_excess_lower_bounds`): `e_n ~ 2^{C(n-1, 2)} / n!` and
   `Z_n(u, v) ~ u e_n` whenever `u, v > 0` and `max(u, u v) <= 17/4`, yielding
   `Q_{*, n} ~ 2 e_n` (Conjecture 6.6), `Q_n ~ 2 e_n`, `S_n -> 1`,
   `E[s(G)] -> 0`, `Q_{*, n}^{Aut} ~ 2 e_n`, `Q_n^{Aut} ~ 2 e_n`,
   `S_n^{Aut} -> 1`, and asymptotic excess lower bounds
   `(1, 3, 2, 1) * C(n, 3) * 2^{-n}`.
4. **Binary scalar curvature at `beta = 0`** (`meanBinaryScalar_eq`,
   `binary_scalar_curvature_limits`): exact lift average
   `|V_act(G, alpha)| / (2 |V|)`, and convergence of both the fixed-order-`n`
   and cumulative (`4 <= k <= n`) star-preserving Eulerian mean and standard
   deviation to `1/4`.

All exported statements depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Repository layout

- `Arxiv261139915.lean` - self-contained definitions and proofs (6,714 lines).
- `Challenge.lean` and `Solution.lean` - statement/solution pair with
  `comparator.json` for kernel-level verification via `comparator`.
- `paper/arxiv_2611_39915.tex` and `paper/arxiv_2611_39915.pdf` - mathematical
  exposition.
- `formalization.yaml` - Palomar metadata (`v0.4`).

## Building

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
