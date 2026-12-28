module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The Interior Problem for sets of uniqueness

A. S. Kechris and A. Louveau, *Descriptive Set Theory and the Structure of Sets of Uniqueness*,
London Math. Soc. Lecture Note Series 128, Cambridge University Press, 1987, Section I.6, p. 47,
call a set `P ⊆ 𝕋` *of interior uniqueness* if every closed subset of `P` is a set of uniqueness,
and ask (the **Interior Problem**; also Problem 3 of their list, p. 349) whether every set of
interior uniqueness is a set of uniqueness. The theorem below says **yes**, for every subset of
the circle, with no condition of definability.

## Vocabulary

* `𝕋` is the circle `ℝ / 2πℤ`, Mathlib's `AddCircle (2 * π)`.
* For `n : ℤ`, Mathlib's `fourier n : C(𝕋, ℂ)` is the character `x ↦ exp (i n x)`.
* `partialSum c N x` is the symmetric partial sum `∑_{|n| ≤ N} c n * exp (i n x)` of the
  trigonometric series with the coefficients `c : ℤ → ℂ`.
* `IsSetOfUniqueness P` is Definition 1 of Section I.2 of the book (p. 24): the only trigonometric
  series that converges to `0` at every point outside `P` is the zero series.
-/

@[expose] public section

namespace SetsOfUniqueness

open Filter Topology

/-- The circle `ℝ / 2πℤ`. -/
abbrev 𝕋 : Type := AddCircle (2 * Real.pi)

/-- The `N`-th symmetric partial sum `∑_{|n| ≤ N} c n * exp (i n x)` of the trigonometric series
with the coefficients `c`. -/
noncomputable def partialSum (c : ℤ → ℂ) (N : ℕ) (x : 𝕋) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourier n x

/-- `P` is a *set of uniqueness*: a trigonometric series whose symmetric partial sums converge to
`0` at every point outside `P` has only zero coefficients. -/
def IsSetOfUniqueness (P : Set 𝕋) : Prop :=
  ∀ c : ℤ → ℂ, (∀ x ∉ P, Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)) → c = 0

/-- **The Interior Problem has a positive answer.** If every closed subset of `P` is a set of
uniqueness, then `P` is a set of uniqueness. Nothing else is assumed about the set `P`. -/
theorem isSetOfUniqueness_of_forall_isClosed_subset (P : Set 𝕋)
    (hP : ∀ F : Set 𝕋, IsClosed F → F ⊆ P → IsSetOfUniqueness F) : IsSetOfUniqueness P := by
  sorry

end SetsOfUniqueness
