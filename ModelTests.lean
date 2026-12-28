module

public import UnionSolution

/-!
# Tests of the definitions in the statement files

Not part of the compared proofs. The definitions are those of `Uniq/Statement.lean`, which has the
text of the two statement files.
-/

@[expose] public section

namespace SetsOfUniqueness

open Filter Topology MeasureTheory Set

/-- The characters are normalized as in the book: `partialSum c N x = ∑_{|n| ≤ N} c n exp (i n x)`
for real `x`. -/
theorem partialSum_coe (c : ℤ → ℂ) (N : ℕ) (x : ℝ) :
    partialSum c N (x : 𝕋) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * Complex.exp (Complex.I * n * x) := by
  unfold partialSum
  refine Finset.sum_congr rfl fun n _ => ?_
  change c n * AddCircle.fourier n (x : 𝕋) = _
  rw [AddCircle.fourier_coe_apply]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- The compared definition in the form of the book: real `x`, symmetric partial sums of
`∑ c n exp (i n x)`. -/
theorem isSetOfUniqueness_iff_real (P : Set 𝕋) :
    IsSetOfUniqueness P ↔ ∀ c : ℤ → ℂ,
      (∀ x : ℝ, (x : 𝕋) ∉ P → Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * Complex.exp (Complex.I * n * x)) atTop (𝓝 0)) →
      ∀ n, c n = 0 := by
  constructor
  · intro h c hc n
    refine congrFun (h c fun x hx => ?_) n
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hc y hx).congr fun N => (partialSum_coe c N y).symm
  · intro h c hc
    exact funext (h c fun x hx => (hc x hx).congr fun N => partialSum_coe c N x)

/-- The points of the circle are the real numbers modulo `2π`. -/
theorem coe_eq_coe_iff (x y : ℝ) : (x : 𝕋) = (y : 𝕋) ↔ ∃ n : ℤ, x - y = n * (2 * Real.pi) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, eq_comm]

/-- The whole circle is not a set of uniqueness: nothing is asked of the series `1`. -/
theorem not_isSetOfUniqueness_univ : ¬ IsSetOfUniqueness univ := by
  intro h
  have := congrFun (h (fun _ => 1) fun x hx => absurd (mem_univ x) hx) 0
  simp at this

/-- Cantor: the empty set is a set of uniqueness. -/
theorem isSetOfUniqueness_empty : IsSetOfUniqueness ∅ := by
  intro c h
  by_contra hc
  obtain ⟨T, F, hT0, -, hF, hT⟩ := Uniq.exists_suppIn_of_tendsto c hc ∅ h
  exact hT0 (Uniq.SuppIn.eq_zero (hT.mono hF))

/-- A closed set of positive measure is not a set of uniqueness. -/
theorem not_isSetOfUniqueness_of_measure_pos (E : Set 𝕋) (hE : IsClosed E) (h : 0 < volume E) :
    ¬ IsSetOfUniqueness E := by
  intro hU
  obtain ⟨T, hT0, hT⟩ := Uniq.exists_suppIn_of_measure_pos E hE h
  exact hT0 (Uniq.eq_zero_of_suppIn T E hE hU hT)

/-- Two Borel sets of uniqueness. -/
theorem isSetOfUniqueness_union (A B : Set 𝕋) (hA : MeasurableSet[borel 𝕋] A)
    (hB : MeasurableSet[borel 𝕋] B) (hUA : IsSetOfUniqueness A) (hUB : IsSetOfUniqueness B) :
    IsSetOfUniqueness (A ∪ B) := by
  have h := isSetOfUniqueness_iUnion_of_borel (fun n => Nat.casesOn n A fun _ => B)
    (by rintro (_ | n) <;> assumption) (by rintro (_ | n) <;> assumption)
  intro c hc
  refine h c fun x hx => hc x fun hx' => hx ?_
  rcases hx' with h' | h'
  · exact mem_iUnion.mpr ⟨0, h'⟩
  · exact mem_iUnion.mpr ⟨1, h'⟩

/-- The stronger form: one of the sets may be arbitrary. -/
theorem isSetOfUniqueness_union_iUnion_of_borel (E' : Set 𝕋) (hE' : IsSetOfUniqueness E')
    (E : ℕ → Set 𝕋) (hB : ∀ n, MeasurableSet[borel 𝕋] (E n))
    (hU : ∀ n, IsSetOfUniqueness (E n)) : IsSetOfUniqueness (E' ∪ ⋃ n, E n) :=
  Uniq.isSetOfUniqueness_union_iUnion_of_borel E' hE' E hB hU

end SetsOfUniqueness
