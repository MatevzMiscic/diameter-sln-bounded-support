import DiameterSLn.External.BoundedRankPrime.Defs
import DiameterSLn.External.BoundedRank.Growth.Generic

/-!
# [BDH21] for `SL_N`: the constants

All constants are functions of `N = Fintype.card n` only. Sizes (for the Main Theorem): every
multiplicative constant is `N ^ O(N²)`, every `log m₁ / ε` is `O(N²)`.
-/

namespace BDH21

open BDH

/-- Degree bound for the minor `F` of Lemma 4.2: `(ℓ - 1) dim G` rows, entries of degree `N`
(`v⁻¹ = adj v`). -/
def clDegF (N : ℕ) : ℕ := N ^ 2 * (N ^ 2 - 1)

/-- `m = k` of Cor 3.5 for `V = E = {F = 0}`, `d = N² - 1`, `D = clDegF N` (Thm 4.4). -/
def clM (N : ℕ) : ℕ := escM (N ^ 2 - 1) (clDegF N)

/-- BDH (4.2): `(r!)^ℓ deg G = ((N - 1)!)^(N+1) · N`, the number of isolated points of a fibre of
`clMap`. -/
def clFib (N : ℕ) : ℕ := N * (N - 1).factorial ^ (N + 1)

/-- Slot degree of the minor `F` of Prop 5.4 / Cor 5.2: `dim 𝔱' = N - 2` rows from each slot,
entries of degree `N` (`Ad_y D = y D adj y`). -/
def toDegF (N : ℕ) : ℕ := N * (N - 2)

/-- The escape length of H3 for `D = toDegF N` (`(N² + 1)^D` bounds `dim Pol_{≤D}(Mat_N)`). -/
def toM (N : ℕ) : ℕ := (N ^ 2 + 1) ^ toDegF N

/-- The fibre bound of Thm 5.5': `deg(T'^{N+2}) · mdeg(φ)^{N²} ≤ N^(N+2) (N+2)^(N²)`. -/
def toFib (N : ℕ) : ℕ := N ^ (N + 2) * (N + 2) ^ (N ^ 2)

/-- The lower bound for `q`: Lemma 4.3 needs `(N + 1) · N · clDegF N + N < q`, Thm 5.5' needs
`(N + 1) · toDegF N + N < q`; both hold for `q > N⁷`. -/
def qMin (N : ℕ) : ℕ := N ^ 7

/-- `k` of Prop 6.2: Cor 3.3 for `{disc = 0}`, `d = N² - 1`, `D = N(2N - 1)`. -/
def escRS (N : ℕ) : ℕ := escM (N ^ 2 - 1) (N * (2 * N - 1))

/-- `C₁` of Thm 4.4: `(m + 1) · clFib^(1/ℓ)`. -/
noncomputable def clC₁ (N : ℕ) : ℝ := ((clM N : ℝ) + 1) * (clFib N : ℝ) ^ ((1 : ℝ) / (N + 1))

/-- `C₁` of Thm 5.5': `(|R|^(N+1) · toFib)^(1/(N+2))` with `|R| ≤ toM + 1`. -/
noncomputable def toC₁ (N : ℕ) : ℝ :=
  (((toM N + 1) ^ (N + 1) * toFib N : ℕ) : ℝ) ^ ((1 : ℝ) / (N + 2))

/-- `C₁'` of Cor 5.6: `N² · toC₁` (at most `N²` subtori `T'_{ac}`). -/
noncomputable def torC₁ (N : ℕ) : ℝ := (N : ℝ) ^ 2 * toC₁ N

/-- The additive constant of Cor 5.6 (and of Thm 5.5'): `2 (N + 1) toM`. -/
def torB (N : ℕ) : ℕ := 2 * (N + 1) * toM N

/-- The additive constant of the triples (b), (c) of Thm 6.4: `4 clM + 2 escRS + 4`. -/
def growthBb (N : ℕ) : ℕ := 4 * clM N + 2 * escRS N + 4

/-- The exponents `ε` of the three triples of Thm 6.4. -/
noncomputable def growthEps (N : ℕ) : Fin 3 → ℝ :=
  ![1 / (6 * ((N : ℝ) + 2)), 1 / (2 * ((N : ℝ) + 2) ^ 2), 1 / (6 * ((N : ℝ) + 2))]

/-- The multipliers `m₁` of the three triples of Thm 6.4. -/
def growthM1 (N : ℕ) : Fin 3 → ℕ := ![2 * (N + 2), 8, 8]

/-- The additive constants `m₀` of the three triples of Thm 6.4. -/
def growthM0 (N : ℕ) : Fin 3 → ℕ := ![torB N, growthBb N, growthBb N]

/-- The constants `c` of the three triples of Thm 6.4: `(2 C₁ C₁')²` for (a), (b) and
`3 κ C₁` for (c), `κ = toriConst N = 2^(N-1) N^(N+1)` (Lemma 6.1, D8). -/
noncomputable def growthC (N : ℕ) : Fin 3 → ℝ :=
  ![(2 * clC₁ N * torC₁ N) ^ 2, (2 * clC₁ N * torC₁ N) ^ 2, 3 * (toriConst N : ℝ) * clC₁ N]

/-- The exponent `λ` of the iteration: `log m₁ ≤ λ log(1 + ε/2)` for the three triples. -/
def growthLam (N : ℕ) : ℕ := 12 * (N + 2) ^ 2

end BDH21
