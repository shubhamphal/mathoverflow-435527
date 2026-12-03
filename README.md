# MathOverflow 435527: Vertex-Dependent Bounds for Regular Pairs in Bipartite Graphs

Lean 4 formalization of a negative resolution of Or Meir's
[MathOverflow question 435527](https://mathoverflow.net/questions/435527)
(November 2022) and a quantitative phase-transition analysis for large regular
and hole-free pairs in bipartite graphs, with companion paper in
[`paper/mathoverflow_435527.pdf`](paper/mathoverflow_435527.pdf).

## Main Results

An `(n, n)`-bipartite graph is represented as `E : Finset (Fin n × Fin n)` with
edge density `edgeDensity E X Y` and ambient density `graphDensity E`. All
definitions and theorems are in `Mathoverflow435527.lean` (namespace
`Mathoverflow435527`), importing two Mathlib modules
(`Mathlib.Analysis.SpecialFunctions.Log.Base` and
`Mathlib.Analysis.SpecialFunctions.Log.Deriv`) and depending only on `propext`,
`Classical.choice`, and `Quot.sound`:

- `mathoverflow_435527` and `mathoverflow_435527_density_preserving`: refute
  the existence of constants `κ > 0`, `A ≥ 0`, `B ≥ 0`, and `N₀ ≥ 2` such that
  every `(n, n)`-bipartite graph (`n ≥ N₀`) contains an `ε`-regular pair of
  side lengths at least `κ * n / ((1 / ε) ^ A * (log n) ^ B)` for all
  `ε ∈ (0, 1 / 2)`, both without any edge-density condition on `(X, Y)` and
  with `c * graphDensity E ≤ edgeDensity E X Y`.
- `exists_dense_no_large_holeFree`,
  `exists_complete_bipartite_zarankiewicz`, `exists_large_epsDense_pair`,
  `exists_large_epsRegular_pair`, and `fDense_and_fReg_phase_transition`:
  establish uniform upper and lower bounds across all `(n, ε)`, proving the
  two-regime transition between `n * 2 ^ (-Θ(1 / ε))` and `Θ(log₂ n)` across
  `ε = Θ(1 / log₂ n)` and the sub-logarithmic collapse of `fReg(n, ε, 1 / 2)`
  and `fDense(n, ε, 1 / 2)` for `0 < ε ≤ 1 / (2500 * log₂ n)`.
- `polynomial_regime_critical_exponent`: determines the critical exponent
  `A_* = 1 / α` for density-retaining regular pairs at `ε = n ^ (-α)`
  (`α ∈ (0, 1)`).
- `exists_dense_no_large_epsRegular_any_density` and
  `polylog_regime_unrestricted_superpolylog`: construct majority-of-addressing
  bipartite graphs of density at least `1 / 2` bounding
  `fAny(n, (log n) ^ (-K), 1 / 2) ≤ n * exp(-η / 2000000)` with
  `η = min((log n) ^ (K - 1 / 2), √(log n / log (log n)))` for every
  `K > 1 / 2`.
- `globalEpsRegular_dichotomy`: resolves the global-threshold variant
  `|A|, |B| ≥ ε * n`, pairing vacuous existence at side length `⌈ε * n⌉ - 1`
  with density-retaining and density-free upper bounds.

## Repository Layout

- `Mathoverflow435527.lean`: complete self-contained formalization (11
  definitions and 11 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json`: statement-only
  challenge module, solution entry point, and comparator configuration.
- `formalization.yaml`: project and theorem-alignment metadata.
- `paper/mathoverflow_435527.tex`, `paper/mathoverflow_435527.pdf`: companion
  AMS LaTeX paper.

## Building

Requires Lean `v4.35.0-rc2` (via `elan`):

```sh
lake exe cache get
lake build
```

## License

Apache-2.0 (see `LICENSE`).
