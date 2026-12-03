module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Mathoverflow435527

/-- Number of edges of `E` between vertex subsets `X` and `Y` in an `(n, n)`-bipartite graph. -/
def edgeCount {n : ℕ} (E : Finset (Fin n × Fin n)) (X Y : Finset (Fin n)) : ℕ :=
  ((X ×ˢ Y).filter (· ∈ E)).card

/-- The edge density `|(X × Y) ∩ E| / (|X| * |Y|)` between vertex subsets `X` and `Y` of an
`(n, n)`-bipartite graph with edge set `E`. -/
noncomputable def edgeDensity {n : ℕ} (E : Finset (Fin n × Fin n))
    (X Y : Finset (Fin n)) : ℝ :=
  (((X ×ˢ Y).filter (· ∈ E)).card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

/-- Overall edge density `|E| / n ^ 2` of an `(n, n)`-bipartite graph `E`. -/
noncomputable def graphDensity {n : ℕ} (E : Finset (Fin n × Fin n)) : ℝ :=
  edgeDensity E Finset.univ Finset.univ

/-- Standard relative `ε`-regularity of a pair `(X, Y)` of nonempty subsets: for all nonempty
`A ⊆ X` and `B ⊆ Y` with `|A| ≥ ε * |X|` and `|B| ≥ ε * |Y|`, `|d(A, B) - d(X, Y)| < ε`. -/
def IsEpsRegular {n : ℕ} (E : Finset (Fin n × Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧
    ∀ A ⊆ X, ∀ B ⊆ Y, A.Nonempty → B.Nonempty →
      ε * (X.card : ℝ) ≤ (A.card : ℝ) → ε * (Y.card : ℝ) ≤ (B.card : ℝ) →
        |edgeDensity E A B - edgeDensity E X Y| < ε

/-- One-sided `(ε, σ)`-density of a pair `(X, Y)` (Peng, Rodl, and Rucinski): `X` and `Y` are
nonempty and every pair of nonempty `A ⊆ X`, `B ⊆ Y` with `|A| ≥ ε * |X|`, `|B| ≥ ε * |Y|` has
`d(A, B) ≥ σ`. -/
def IsEpsSigmaDense {n : ℕ} (E : Finset (Fin n × Fin n)) (ε σ : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧
    ∀ A ⊆ X, ∀ B ⊆ Y, A.Nonempty → B.Nonempty →
      ε * (X.card : ℝ) ≤ (A.card : ℝ) → ε * (Y.card : ℝ) ≤ (B.card : ℝ) →
        σ ≤ edgeDensity E A B

/-- A pair `(X, Y)` contains an `ε`-hole if there exist nonempty `A ⊆ X`, `B ⊆ Y` with
`|A| ≥ ε * |X|`, `|B| ≥ ε * |Y|`, and no edges of `E` between `A` and `B`. -/
def HasEpsHole {n : ℕ} (E : Finset (Fin n × Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  ∃ A ⊆ X, ∃ B ⊆ Y, A.Nonempty ∧ B.Nonempty ∧
    ε * (X.card : ℝ) ≤ (A.card : ℝ) ∧ ε * (Y.card : ℝ) ≤ (B.card : ℝ) ∧
    edgeCount E A B = 0

/-- A pair `(X, Y)` is `ε`-hole-free if `X` and `Y` are nonempty and `(X, Y)` has no `ε`-hole. -/
def IsHoleFree {n : ℕ} (E : Finset (Fin n × Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ ¬ HasEpsHole E ε X Y

/-- Global-threshold `ε`-regularity of `(X, Y)` (the literal quantifier in MathOverflow 435527):
`|d(A, B) - d(X, Y)| < ε` for all nonempty `A ⊆ X`, `B ⊆ Y` with `|A| ≥ ε * n`, `|B| ≥ ε * n`. -/
def IsGlobalEpsRegular {n : ℕ} (E : Finset (Fin n × Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧
    ∀ A ⊆ X, ∀ B ⊆ Y, A.Nonempty → B.Nonempty →
      ε * (n : ℝ) ≤ (A.card : ℝ) → ε * (n : ℝ) ≤ (B.card : ℝ) →
        |edgeDensity E A B - edgeDensity E X Y| < ε

/-- Extremal one-sided dense-pair threshold `fDense n ε d`: the largest `m ≤ n` such that every
`(n, n)`-bipartite graph of edge density at least `d` contains an `(ε, d / 2)`-dense pair `(X, Y)`
with `|X| ≥ m` and `|Y| ≥ m`. -/
noncomputable def fDense (n : ℕ) (ε d : ℝ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ E : Finset (Fin n × Fin n), d ≤ graphDensity E →
    ∃ X Y : Finset (Fin n), IsEpsSigmaDense E ε (d / 2) X Y ∧ m ≤ X.card ∧ m ≤ Y.card}

/-- Extremal density-retaining regular-pair threshold `fReg n ε d`: the largest `m ≤ n` such that
every `(n, n)`-bipartite graph of edge density at least `d` contains an `ε`-regular pair `(X, Y)`
with `d(X, Y) ≥ d / 2`, `|X| ≥ m`, and `|Y| ≥ m`. -/
noncomputable def fReg (n : ℕ) (ε d : ℝ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ E : Finset (Fin n × Fin n), d ≤ graphDensity E →
    ∃ X Y : Finset (Fin n),
      IsEpsRegular E ε X Y ∧ d / 2 ≤ edgeDensity E X Y ∧ m ≤ X.card ∧ m ≤ Y.card}

/-- Extremal unrestricted regular-pair threshold `fAny n ε d`: the largest `m ≤ n` such that every
`(n, n)`-bipartite graph of edge density at least `d` contains an `ε`-regular pair `(X, Y)` (of
arbitrary edge density in `[0, 1]`) with `|X| ≥ m` and `|Y| ≥ m`. -/
noncomputable def fAny (n : ℕ) (ε d : ℝ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ E : Finset (Fin n × Fin n), d ≤ graphDensity E →
    ∃ X Y : Finset (Fin n), IsEpsRegular E ε X Y ∧ m ≤ X.card ∧ m ≤ Y.card}

/-- **Universal Sharp Obstruction for Hole-Free and Dense Regular Pairs**: for every `n ≥ 4` and
every `ε ∈ (0, 1 / 2)`, there exists an `(n, n)`-bipartite graph `E` of edge density at least
`1 / 2` in which every `ε`-hole-free pair `(X, Y)` --- and consequently every `(ε, σ)`-dense pair
(`σ > 0`) and every `ε`-regular pair with `d(X, Y) ≥ ε` --- satisfies
`min(|X|, |Y|) ≤ max(⌊6 * n * 2 ^ (-1 / (2500 * ε))⌋, ⌈5620 * log₂ n⌉)`. -/
theorem exists_dense_no_large_holeFree (n : ℕ) (hn : 4 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ E : Finset (Fin n × Fin n),
      (1 / 2 : ℝ) ≤ graphDensity E ∧
      (∀ X Y : Finset (Fin n), IsHoleFree E ε X Y →
        min X.card Y.card ≤
          max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
            (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) ∧
      (∀ X Y : Finset (Fin n), ∀ σ : ℝ, 0 < σ → IsEpsSigmaDense E ε σ X Y →
        min X.card Y.card ≤
          max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
            (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) ∧
      (∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y → ε ≤ edgeDensity E X Y →
        min X.card Y.card ≤
          max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
            (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) := by
  sorry

/-- **Zarankiewicz / Kovari-Sos-Turan Complete Bipartite Pair Lower Bound**: for every `n ≥ 2` and
every `d ∈ (0, 1]`, every `(n, n)`-bipartite graph `E` of edge density at least `d` contains a
complete bipartite pair `(X, Y)` (`d(X, Y) = 1`, hence `ε`-regular for every `ε > 0` and
`(ε, σ)`-dense for every `σ ≤ 1`) with `|X| = |Y| = max(1, ⌊log₂ n / (2 * log₂(2 / d))⌋)`. -/
theorem exists_complete_bipartite_zarankiewicz (n : ℕ) (hn : 2 ≤ n) (d : ℝ)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (E : Finset (Fin n × Fin n)) (hdE : d ≤ graphDensity E) :
    let m : ℕ := max 1 (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d))))
    ∃ X Y : Finset (Fin n),
      X.card = m ∧ Y.card = m ∧ m ≤ n ∧
      (∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ E) ∧
      edgeDensity E X Y = 1 ∧
      (∀ ε : ℝ, 0 < ε → IsEpsRegular E ε X Y) ∧
      (∀ ε σ : ℝ, σ ≤ 1 → IsEpsSigmaDense E ε σ X Y) := by
  sorry

/-- **Matching Universal Lower Bound for One-Sided `(ε, d / 2)`-Dense Pairs**: for every `n ≥ 2`,
`d ∈ (0, 1]`, and `ε ∈ (0, 1 / 2)`, every `(n, n)`-bipartite graph `E` with `d(E) ≥ d` contains an
`(ε, d / 2)`-dense pair `(X, Y)` with
`|X| = |Y| ≥ max(⌊(1 / 2) * n * (min d (1 / 2)) ^ (400 / ε)⌋, ⌊log₂ n / (2 * log₂(2 / d))⌋)`
(sharpening `400 / ε` to `100 / ε` when `ε ≤ 1 / 8`, with `min d (1 / 2) = d` for `d ≤ 1 / 2`). -/
theorem exists_large_epsDense_pair (n : ℕ) (hn : 2 ≤ n) (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (E : Finset (Fin n × Fin n))
    (hdE : d ≤ graphDensity E) :
    (∃ X Y : Finset (Fin n),
      IsEpsSigmaDense E ε (d / 2) X Y ∧ X.card = Y.card ∧
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (min d (1 / 2)) ^ (400 / ε)))
        (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card) ∧
    (ε ≤ 1 / 8 → ∃ X Y : Finset (Fin n),
      IsEpsSigmaDense E ε (d / 2) X Y ∧ X.card = Y.card ∧
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (min d (1 / 2)) ^ (100 / ε)))
        (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card) := by
  sorry

/-- **Matching Universal Lower Bound for Two-Sided Additive `ε`-Regular Pairs**: for every `n ≥ 2`,
`d ∈ (0, 1]`, and `ε ∈ (0, 1 / 2)`, every `(n, n)`-bipartite graph `E` with `d(E) ≥ d` contains a
standard `ε`-regular pair `(X, Y)` with `d(X, Y) ≥ d - ε / 2` and
`|X| = |Y| ≥ max(⌊(1 / 2) * n * 2 ^ (-20000 / ε ^ 2)⌋, ⌊log₂ n / (2 * log₂(2 / d))⌋)`
(and with exponent `-1201 / ε ^ 2` whenever `ε ≤ 1 / 8`). -/
theorem exists_large_epsRegular_pair (n : ℕ) (hn : 2 ≤ n) (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (E : Finset (Fin n × Fin n))
    (hdE : d ≤ graphDensity E) :
    (∃ X Y : Finset (Fin n),
      IsEpsRegular E ε X Y ∧ d - ε / 2 ≤ edgeDensity E X Y ∧ X.card = Y.card ∧
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(20000 : ℝ) / ε ^ 2)))
        (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card) ∧
    (ε ≤ 1 / 8 → ∃ X Y : Finset (Fin n),
      IsEpsRegular E ε X Y ∧ d - ε / 2 ≤ edgeDensity E X Y ∧ X.card = Y.card ∧
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(1201 : ℝ) / ε ^ 2)))
        (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card) := by
  sorry

/-- **Complete Two-Regime Phase Transition for `fDense(n, ε, 1 / 2)` and Exact Sub-Logarithmic
`Θ(log₂ n)` Collapse for `fReg(n, ε, 1 / 2)`**:
1. Uniformly for all `n ≥ 16` and all `ε ∈ (0, 1 / 2)`, `fDense(n, ε, 1 / 2)` is sandwiched between
   `max(⌊(1 / 2) * n * 2 ^ (-400 / ε)⌋, ⌊(1 / 4) * log₂ n⌋)` and
   `max(⌊6 * n * 2 ^ (-1 / (2500 * ε))⌋, ⌈5620 * log₂ n⌉)` (with `-100 / ε` for `ε ≤ 1 / 8`).
2. Uniformly for all `n ≥ 16` and all `0 < ε ≤ 1 / (2500 * log₂ n)` (covering both
   `ε = (log n) ^ (-K)` for every `K > 1` and `ε = n ^ (-α)` for every `α > 0`), both `fReg` and
   `fDense` collapse to `Θ(log₂ n)`:
   `⌊(1 / 4) * log₂ n⌋ ≤ fReg(n, ε, 1 / 2) ≤ fDense(n, ε, 1 / 2) ≤ ⌈5620 * log₂ n⌉`.
3. On the critical curve `ε = γ / log₂ n` (`n ≥ 16`, `0 < γ < (1 / 2) * log₂ n`), `fDense` exhibits
   genuine intermediate power-law scaling `n ^ (1 - Θ(1 / γ))`:
   `⌊(1 / 2) * n ^ (1 - 400 / γ)⌋ ≤ fDense(n, ε, 1 / 2)` and
   `fDense(n, ε, 1 / 2) ≤ max(⌊6 * n ^ (1 - 1 / (2500 * γ))⌋, ⌈5620 * log₂ n⌉)`. -/
theorem fDense_and_fReg_phase_transition :
    (∀ (n : ℕ), 16 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(400 : ℝ) / ε)))
        (Nat.floor (Real.logb 2 (n : ℝ) / 4)) ≤ fDense n ε (1 / 2) ∧
      fDense n ε (1 / 2) ≤
        max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
          (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) ∧
    (∀ (n : ℕ), 16 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2500 * Real.logb 2 (n : ℝ)) →
      Nat.floor (Real.logb 2 (n : ℝ) / 4) ≤ fReg n ε (1 / 2) ∧
      fReg n ε (1 / 2) ≤ Nat.ceil (5620 * Real.logb 2 (n : ℝ)) ∧
      Nat.floor (Real.logb 2 (n : ℝ) / 4) ≤ fDense n ε (1 / 2) ∧
      fDense n ε (1 / 2) ≤ Nat.ceil (5620 * Real.logb 2 (n : ℝ))) ∧
    (∀ (n : ℕ), 16 ≤ n → ∀ γ : ℝ, 0 < γ → γ < Real.logb 2 (n : ℝ) / 2 →
      let ε : ℝ := γ / Real.logb 2 (n : ℝ)
      Nat.floor ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - 400 / γ)) ≤ fDense n ε (1 / 2) ∧
      fDense n ε (1 / 2) ≤
        max (Nat.floor (6 * (n : ℝ) ^ (1 - 1 / (2500 * γ))))
          (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) := by
  sorry

/-- **Sharp Critical Polynomial Exponent at `ε = n ^ (-α)` (`0 < α < 1`, incl. `α = 1 / 100`)**:
1. *Sub-critical refutation (`A < 1 / α`)*: for every `A < 1 / α`, every `B ∈ ℝ`, every `c > 0`,
   and every `κ > 0`, for all sufficiently large `n` there exists an `(n, n)`-bipartite graph `E`
   of edge density at least `1 / 2` containing **no** `n ^ (-α)`-regular pair `(X, Y)` with
   `d(X, Y) ≥ c * d(E)` (indeed, not even `d(X, Y) ≥ n ^ (-α)`) and
   `min(|X|, |Y|) ≥ κ * n / ((1 / ε) ^ A * (log n) ^ B)`.
2. *Super-critical validity (`A > 1 / α`)*: for every `A > 1 / α`, every `B ∈ ℝ`, every
   `c ∈ (0, 1]`, and every `κ > 0`, for all sufficiently large `n` every nonempty `(n, n)`-bipartite
   graph `E` contains an `n ^ (-α)`-regular pair `(X, Y)` with `d(X, Y) = 1 ≥ c * d(E)` and
   `|X| = |Y| ≥ κ * n / ((1 / ε) ^ A * (log n) ^ B)` (and with `|X| = |Y| ≥ ⌊(1 / 4) * log₂ n⌋`
   whenever `d(E) ≥ 1 / 2`). -/
theorem polynomial_regime_critical_exponent (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ (A B c κ : ℝ), A < 1 / α → 0 < c → 0 < κ →
      ∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
        let ε : ℝ := (n : ℝ) ^ (-α)
        0 < ε ∧ ε < 1 / 2 ∧
        ∃ E : Finset (Fin n × Fin n),
          (1 / 2 : ℝ) ≤ graphDensity E ∧
          ∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y →
            c * graphDensity E ≤ edgeDensity E X Y →
            (min X.card Y.card : ℝ) <
              κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B)) ∧
    (∀ (A B c κ : ℝ), 1 / α < A → 0 < c → c ≤ 1 → 0 < κ →
      ∃ N₂ : ℕ, 16 ≤ N₂ ∧ ∀ n : ℕ, N₂ ≤ n →
        let ε : ℝ := (n : ℝ) ^ (-α)
        0 < ε ∧ ε < 1 / 2 ∧
        ∀ E : Finset (Fin n × Fin n), E.Nonempty →
          ∃ X Y : Finset (Fin n),
            IsEpsRegular E ε X Y ∧
            c * graphDensity E ≤ edgeDensity E X Y ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (X.card : ℝ) ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (Y.card : ℝ)) := by
  sorry

/-- **Majority-of-Addressing Density-Free Regularity Obstruction**: for any odd `L ≥ 3`, integers
`k ≥ 2` and `n ≥ k ^ L`, and reals `ε > 0`, `M ≥ 1` satisfying the Fourier-regularity,
Gibbs-Pinsker, and McDiarmid hypotheses, there exists an `(n, n)`-bipartite graph `E` of edge
density at least `1 / 2` containing **no** standard `ε`-regular pair `(X, Y)` --- of **any** edge
density `d(X, Y) ∈ [0, 1]` (including `0` and `1`) --- with `|X| ≥ n / M` and `|Y| ≥ n / M`. -/
theorem exists_dense_no_large_epsRegular_any_density
    (n k L : ℕ) (hL3 : 3 ≤ L) (hLodd : Odd L) (hk2 : 2 ≤ k) (hnk : k ^ L ≤ n)
    (ε M : ℝ) (hε : 0 < ε) (hM : 1 ≤ M)
    (hkε : (k : ℝ) * ε ≤ 1 / (64 * Real.sqrt (L : ℝ)))
    (hLε : ε * Real.sqrt (L : ℝ) ≤ 1 / 128)
    (hkM : 20000 * Real.log (2 * Real.exp 1 * M) ≤ (k : ℝ))
    (hLM : 20000 * (Real.log (2 * Real.exp 1 * M)) ^ 2 ≤ (L : ℝ))
    (hnM : (k : ℝ) * Real.log (n : ℝ) + 1 ≤ (n : ℝ) / (2 * M)) :
    ∃ E : Finset (Fin n × Fin n),
      (1 / 2 : ℝ) ≤ graphDensity E ∧
      ∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y →
        (X.card : ℝ) < (n : ℝ) / M ∨ (Y.card : ℝ) < (n : ℝ) / M := by
  sorry

/-- **Density-Free Polylogarithmic Super-Polynomial Obstruction**: for **every** exponent
`K > 1 / 2` (including `K = 1` and Or Meir's explicit `K = 100`, `ε = (log n) ^ (-100)`),
every `n` above an explicit threshold admits an `(n, n)`-bipartite graph `E` of edge density at
least `1 / 2` in which **every** `(log n) ^ (-K)`-regular pair `(X, Y)` --- of **arbitrary** edge
density `d(X, Y) ∈ [0, 1]` --- satisfies
`min(|X|, |Y|) < κ * n / ((1 / ε) ^ A * (log n) ^ B)` (for any prescribed `κ > 0`, `A, B ≥ 0`),
and quantitatively
`fAny(n, ε, 1 / 2) ≤ n * exp(-min((log n) ^ (K - 1 / 2), √(log n / log(log n))) / 2000000)`. -/
theorem polylog_regime_unrestricted_superpolylog (K : ℝ) (hK : 1 / 2 < K) :
    (∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      let ε : ℝ := (Real.log (n : ℝ)) ^ (-K)
      let η : ℝ := min ((Real.log (n : ℝ)) ^ (K - 1 / 2))
        (Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      ∃ E : Finset (Fin n × Fin n),
        0 < ε ∧ ε < 1 / 2 ∧ (1 / 2 : ℝ) ≤ graphDensity E ∧
        (∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y →
          (min X.card Y.card : ℝ) < (n : ℝ) * Real.exp (-(η / 2000000))) ∧
        (fAny n ε (1 / 2) : ℝ) ≤ (n : ℝ) * Real.exp (-(η / 2000000))) ∧
    (∀ (κ A B : ℝ), 0 < κ → 0 ≤ A → 0 ≤ B →
      ∃ N₂ : ℕ, 16 ≤ N₂ ∧ ∀ n : ℕ, N₂ ≤ n →
        let ε : ℝ := (Real.log (n : ℝ)) ^ (-K)
        0 < ε ∧ ε < 1 / 2 ∧
        ∃ E : Finset (Fin n × Fin n),
          (1 / 2 : ℝ) ≤ graphDensity E ∧
          ∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y →
            (min X.card Y.card : ℝ) <
              κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B)) := by
  sorry

/-- **Strong Negative Resolution of MathOverflow 435527 (Unrestricted Density)**: there do not exist
constants `κ > 0`, `A ≥ 0`, `B ≥ 0`, and `N₀ ≥ 2` such that for every `n ≥ N₀`, every
`ε ∈ (0, 1 / 2)`, and every `(n, n)`-bipartite graph `E`, there is an `ε`-regular pair `(X, Y)`
(even without any lower bound on `d(X, Y)`) with
`|X|, |Y| ≥ κ * n / ((1 / ε) ^ A * (log n) ^ B)`. -/
theorem mathoverflow_435527 :
    ¬ (∃ (κ A B : ℝ) (N₀ : ℕ), 0 < κ ∧ 0 ≤ A ∧ 0 ≤ B ∧ 2 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∀ E : Finset (Fin n × Fin n),
          ∃ X Y : Finset (Fin n),
            IsEpsRegular E ε X Y ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (X.card : ℝ) ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (Y.card : ℝ)) := by
  sorry

/-- **Negative Resolution of MathOverflow 435527 (Density-Preserving Formulation)**: a fortiori,
there do not exist `c > 0`, `κ > 0`, `A ≥ 0`, `B ≥ 0`, and `N₀ ≥ 2` guaranteeing an `ε`-regular
pair `(X, Y)` with `d(X, Y) ≥ c * d(E)` and `|X|, |Y| ≥ κ * n / ((1 / ε) ^ A * (log n) ^ B)`. -/
theorem mathoverflow_435527_density_preserving :
    ¬ (∃ (c κ A B : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < κ ∧ 0 ≤ A ∧ 0 ≤ B ∧ 2 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∀ E : Finset (Fin n × Fin n),
          ∃ X Y : Finset (Fin n),
            IsEpsRegular E ε X Y ∧
            c * graphDensity E ≤ edgeDensity E X Y ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (X.card : ℝ) ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (Y.card : ℝ)) := by
  sorry

/-- **Global-Threshold Dichotomy (`|A|, |B| ≥ ε * n`)**:
1. *Vacuous linear-in-`ε` existence*: for every `n ≥ 2`, every `ε ∈ (1 / n, 1)`, and every
   `(n, n)`-bipartite graph `E`, there exists a (vacuously) globally `ε`-regular pair `(X, Y)` with
   `|X| = |Y| = ⌈ε * n⌉ - 1` and `d(X, Y) ≥ d(E)`.
2. *Near-matching density-retaining barrier*: for every `n ≥ 4` and every `ε ∈ (0, 1 / 400]` with
   `5620 * log₂ n ≤ ε * n`, there exists an `(n, n)`-bipartite graph `E` of edge density at least
   `1 / 2` in which every globally `ε`-regular pair `(X, Y)` with `d(X, Y) ≥ ε` satisfies
   `min(|X|, |Y|) ≤ 2500 * ε * n * log₂(6 / ε)` (within a logarithmic factor in `1 / ε` of the
   vacuity threshold `ε * n`; in particular ruling out `n / poly(log n)` at `ε = n ^ (-α)`).
3. *Density-free polylogarithmic non-vacuous barrier*: for every `K > 1 / 2` (including `K = 100`)
   and every `η ∈ (0, K - 1 / 2)`, for all sufficiently large `n` there exists an `(n, n)`-bipartite
   graph `E` of edge density at least `1 / 2` in which every globally `(log n) ^ (-K)`-regular pair
   `(X, Y)` --- of **arbitrary** density `d(X, Y) ∈ [0, 1]` --- satisfies
   `min(|X|, |Y|) < ε * n * (log n) ^ (1 / 2 + η)` where `ε = (log n) ^ (-K)`. -/
theorem globalEpsRegular_dichotomy :
    (∀ (n : ℕ), 2 ≤ n → ∀ ε : ℝ, 1 / (n : ℝ) < ε → ε ≤ 1 →
      ∀ E : Finset (Fin n × Fin n),
        ∃ X Y : Finset (Fin n),
          IsGlobalEpsRegular E ε X Y ∧
          X.card = Nat.ceil (ε * (n : ℝ)) - 1 ∧
          Y.card = Nat.ceil (ε * (n : ℝ)) - 1 ∧
          graphDensity E ≤ edgeDensity E X Y) ∧
    (∀ (n : ℕ), 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 400 →
      5620 * Real.logb 2 (n : ℝ) ≤ ε * (n : ℝ) →
      ∃ E : Finset (Fin n × Fin n),
        (1 / 2 : ℝ) ≤ graphDensity E ∧
        ∀ X Y : Finset (Fin n), IsGlobalEpsRegular E ε X Y → ε ≤ edgeDensity E X Y →
          (min X.card Y.card : ℝ) ≤ 2500 * ε * (n : ℝ) * Real.logb 2 (6 / ε)) ∧
    (∀ (K η : ℝ), 1 / 2 < K → 0 < η → η < K - 1 / 2 →
      ∃ N₃ : ℕ, 16 ≤ N₃ ∧ ∀ n : ℕ, N₃ ≤ n →
        let ε : ℝ := (Real.log (n : ℝ)) ^ (-K)
        ∃ E : Finset (Fin n × Fin n),
          (1 / 2 : ℝ) ≤ graphDensity E ∧
          ∀ X Y : Finset (Fin n), IsGlobalEpsRegular E ε X Y →
            (min X.card Y.card : ℝ) < ε * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 + η)) := by
  sorry

end Mathoverflow435527

end
