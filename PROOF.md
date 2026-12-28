# Outline of the Lean proofs

This file describes, step by step, the proofs that are in the folder `Uniq/`. The comments there cite the
section numbers below, for example as "PROOF.md, 7.1" or "(7.1)". All names are in the namespace `Uniq`; the two
solution files deduce the compared theorems, which are in the namespace `SetsOfUniqueness`, from the theorems of the
same names in `Uniq`. The letter C stands for absolute constants, which may differ from one place to the next.

Sections 1 to 8 prove the Interior theorem. The Union theorem uses all of them and Sections 9 and 10.

## Notation

* 𝕋 = ℝ/2πℤ. For coefficients S(n), n ∈ ℤ, the partial sums are S_N(x) = ∑_{|n|≤N} S(n)e^{inx} (`partialSum`).
* A is the Wiener algebra (`Wiener`): the continuous functions f on 𝕋 with ‖f‖_A = ∑|f̂(n)| < ∞ (`wnorm`).
* PF is the space of pseudofunctions (`PF`): the families S with S(n) → 0, with the norm ‖S‖ = sup|S(n)|.
* A acts on PF by formal multiplication: (f·S)(n) = ∑_k f̂(k)S(n−k). The pairing is ⟨f,S⟩ = (f·S)(0) (`pair`).
* S is *supported in* F (`SuppIn S F`) if ⟨f,S⟩ = 0 for every f ∈ A that vanishes near F. "Near F" always means:
  in a neighbourhood of F. A set *carries* S if S is supported in some closed subset of it.

## 1. The Wiener algebra and pseudofunctions

Files `Wiener`, `Pseudofunction`, `Dual`.

* **1.1** `exists_wiener_of_series`. If ∑|a_j| < ∞, then ∑ a_j e^{i n_j x} is in A for arbitrary frequencies n_j ∈ ℤ, with
  norm at most ∑|a_j|. In particular A is an algebra with ‖fg‖_A ≤ ‖f‖_A‖g‖_A.
* **1.2** `exists_wiener_of_tendsto`. A uniform limit of functions in A with norms at most B is in A, with norm at most B.
* **1.3** `exists_wiener_exp`. If a ∈ A, then e^a ∈ A, with norm at most exp(‖a‖_A).
* **1.4** Formal multiplication makes PF a module over A. If ⟨g,S⟩ = 0 for all g ∈ A, then S = 0 (`eq_zero_of_pair`).
* **1.5** (a) `exists_repr`. Every continuous linear functional on PF is S ↦ ⟨f,S⟩ for some f ∈ A. (b) `exists_pair_ne_zero`. So,
  by the Hahn–Banach theorem, if T ∈ PF is not in the closure of a linear subspace V, some f ∈ A has ⟨f,T⟩ ≠ 0 and
  ⟨f,R⟩ = 0 for all R ∈ V.
* **1.6** Rules for supports. Let T ∈ PF be supported in F.
  * **1.6.1** T is supported in every larger set; sums and multiples of pseudofunctions supported in F are supported in F.
  * **1.6.2** u·T is supported in F for every u ∈ A.
  * **1.6.3** If g ∈ A vanishes off a closed set K, then g·T is supported in F ∩ K (`SuppIn.smul_inter`).
  * **1.6.4** Only T = 0 is supported in ∅.
  * **1.6.5** If h ∈ A is 1 near F, then h·T = T.
  * **1.6.6** If T_n → T′, and T_n is supported in F_n for a decreasing sequence of closed sets F_n, then T′ is supported in
    ⋂F_n (`suppIn_iInter_of_tendsto`).

## 2. Window functions and cut-offs

Files `Window`, `WindowRules`, `Cutoff`, `Oscillation`.

A *window function* of height B on [a, a+ℓ] (`IsWindow`) is a C² function f on ℝ that vanishes off this interval and
satisfies |f| ≤ B, |f′| ≤ B/ℓ, |f″| ≤ B/ℓ².

* **2.1** `IsWindow.norm_integral_le`. |∫f(x)e^{iκx}dx| ≤ 4Bℓ/(1+ℓ|κ|)² for real κ. Proof: two integrations by parts.
* **2.2** `tsum_decay_le`. ∑_n ℓ/(1+ℓ|n−κ|)² ≤ 2(1+ℓ) for real κ and ℓ > 0.
* **2.3** `exists_wiener_of_isWindow`. For ℓ ≤ 5 and real κ, the function f(x)e^{iκx}, continued with period 2π, is in A,
  with norm at most CB. The base point of the period may be changed: if f also vanishes off a second
  interval [a′, a′+ℓ′] with ℓ′ ≤ 5, the periods that start at a and at a′ give the same function (`rebase`, in
  `WindowCases`).
* **2.4** `exists_cutoff`. For a closed set K in an open set U there is φ ∈ A with values in [0,1], φ = 1 near K, φ = 0 off U
  and ∑|n||φ̂(n)| < ∞.
* **2.5** `exists_localize`. If R ≠ 0 in PF and δ > 0, some φ ∈ A that vanishes off a closed set of diameter at most δ has
  ⟨φ,R⟩ ≠ 0.
* **2.6** `exists_partition`. For m ≥ 13 there are m window functions of length 4π/m, centred at the points 2πk/m, whose
  continuations with period 2π add up to 1. Their heights have a bound that does not depend on m.
* **2.7** Let osc_v(ρ) = ∑|v̂(n)|min(1,|n|ρ) for v ∈ A (`osc`). It tends to 0 with ρ. For ρ ≤ 1/2 there is χ ∈ A, equal to 1
  for |x−x₀| ≤ ρ, with ‖χ‖_A ≤ C and ‖χ(v−v(x₀))‖_A ≤ C·osc_v(ρ) (`exists_near`).

## 3. The multiplier

Files `MultiplierCap`, `MultiplierMean`, `Multiplier`; the result is `multiplier`.

Let J be a finite set of positive integers and 0 < α_j ≤ 1/10 for j ∈ J. There is Θ ∈ A with ‖Θ‖_A ≤ C such that Θ(z) = 1
where |sin jz| < 2α_j for all j ∈ J, and such that ∫₀^{2π}|Θ(z)|·∑_{j∈J}|sin jz|/α_j dz ≤ C. The constant depends neither
on J nor on the α_j.

Proof. Θ = exp(Q̃−Q)·P², with averages over j ∈ J. Q is the average of t_j(z) = sin²(jz)/α_j². Q̃ is the average of H(t_j(z)),
where H is a C² function with H(t) = t for t ≤ 4 and H(t) = 0 for t ≥ 9. P is the average of r(2jz), where r ∈ A has mean
value 0 and is 1 away from π. The norms: −Q = ∑c_j cos(2jz) − ∑c_j with numbers c_j > 0, so by 1.3 the norm of exp(−Q) is at most
exp(∑c_j)·exp(−∑c_j) = 1. The integral: at a fixed frequency different j use different coefficients of r, and r̂(0) = 0. So
every coefficient of P is at most ‖r‖_A/|J|, and by Parseval ∫|P|² ≤ C/|J|. This pays for the sum over j ∈ J.

## 4. Abel summation

File `Abel`. Let |S_N| ≤ M at the points in question, and let θ be a finitely supported sequence.

* **4.1** `abel_symm`. |∑_{n≥1} θ(n)(S(n)e^{iny}+S(−n)e^{−iny})| ≤ 2M·∑_{n≥1}|θ(n+1)−θ(n)|.
* **4.2** `abel_shift`. If the bound holds at y₀ and at y₁ ≥ y₀, let d = 2(y₁−y₀). Then |∑θ(n)(e^{ind}−1)S(n)e^{iny₀}| ≤
  4M·(∑|θ(n+1)−θ(n)| + d∑|θ(n)|), with sums over n ∈ ℤ. The reason: the translation by d is the composition of the
  reflections in y₀ and y₁, and by 4.1 the series is nearly odd about each of these points.

## 5. The estimate for one window

Files `Cells`, `CellBounds`, `CellSums`, `WindowCases`, `WindowCoefficients`, `WindowParts`, `WindowEstimate`; the result is
`window_estimate`.

Let S ∈ PF, let F be closed with |S_N| ≤ M on F for all N, where M > 0, and let φ be a window function of height B on an interval I of
length ℓ ≤ 1. Then some Φ ∈ A equals φ near F, vanishes off I, and satisfies ‖Φ·S‖ ≤ CBMℓ.

If F meets I in at most one point, a narrow cut-off does it (`one_point`). Otherwise let y₀ < y₁ be the first and the last
point of F in I, and d = 2(y₁−y₀) (`two_point`).

* **5.1** The frequencies are divided into cells; the cell of n is the integer nearest to nd/2π (`cell`). Let W_j(x) be the part
  of the series S in the cell j, and Z_j = W_j(y₀).
* **5.2** `bb_bounds`. b_j(x) = e^{−2πij(x−y₀)/d}W_j(x) satisfies |b_j′| ≤ CM/d, |b_j″| ≤ CM/d² and |b_j−Z_j| ≤ CM for |x−y₀| ≤ d.
  This follows from 4.2.
* **5.3** At the points of F, |W_j+W_{−j}| ≤ 2M for j ≥ 1 (`near_odd`) and |W_0| ≤ M (`centre`).
* **5.4** `sin_bound`. So |Z_j|·|sin(2πj(y−y₀)/d)| ≤ CM for j ≥ 1 and all y ∈ F ∩ I.
* **5.5** `finite_large`. Only finitely many Z_j are large, because S(n) → 0. Let J be the set of the j ≥ 1 with |Z_j| ≥ C₀M, for a
  suitable absolute constant C₀, and α_j = C₀M/(10|Z_j|) for j ∈ J.
* **5.6** For j ∈ J let ω = 2πj(x−y₀)/d. Then W_j + W_{−j} = 2iZ_j sin ω + e^{iω}r_j + e^{−iω}r_{−j}, where r = r_{±j} satisfies
  |r| ≤ CM, |r′| ≤ CM/d and |r″| ≤ CM/d² for |x−y₀| ≤ d. For the other cells W_j = e^{iω}b_j, and b_j has such bounds.
* **5.7** `exists_Phi`. Φ is the product of φ, a cut-off to a neighbourhood of [y₀,y₁], and Θ(2π(x−y₀)/d) with the multiplier Θ
  of Section 3 for J and the α_j. By 5.4 it equals φ near F (`glue`).
* **5.8** The coefficients of Φ·S are sums over the cells (`by_cells`). The large terms are bounded by the integral bound for Θ
  (`large_part`), the rest by 2.1 and 2.2 (`rest_part`, `double_sum`).

## 6. Formal multiplication and square-summable coefficients

Files `Multiplication`, `LocalInverse`, `SquareSummable`.

* **6.1** `rajchman`. If ∑|n||φ̂(n)| < ∞, then (φ·S)_N(x) − φ(x)S_N(x) → 0 at every point x.
* **6.2** `tendsto_partialSum_of_suppIn`. If T is supported in the closed set F, then T_N(x) → 0 at every x ∉ F. So a closed set
  of uniqueness carries only T = 0 (`eq_zero_of_suppIn`, in the file `Interior`).
* **6.3** `local_inverse`. If v ∈ A and v(x₀) ≠ 0, some w ∈ A satisfies wv = 1 near x₀.
* **6.4** `eq_zero_of_summable_sq`. If ∑|T(n)|² < ∞ and T_N → 0 almost everywhere, then T = 0.
* **6.5** `summable_sq_of_pair_le`. If |⟨g,T⟩| ≤ C∫|g| for all g ∈ A, then ∑|T(n)|² < ∞.

## 7. The key estimate and removability

Files `KeyEstimate`, `Removable`. Let S ∈ PF, and let F be closed with |S_N| ≤ M on F for all N.

* **7.1** `key_estimate`. If u ∈ A and u·S is supported in F, then |⟨u,S⟩| ≤ CM∫|u|. Proof: take the partition 2.6 with m windows
  and replace each of its functions by the function Φ of Section 5; this does not change ⟨u,S⟩. On each window u is
  nearly constant by 2.7. Let m → ∞.
* **7.2** `removable`. Suppose also that S_N → 0 almost everywhere on F. If v ∈ A and v·S is supported in F, then v·S = 0. Proof in
  three steps. (1) If φ is a cut-off as in 2.4 and φwv = φ for some w ∈ A, then 7.1 gives |⟨g,φ·S⟩| ≤ C′∫|g| for all g. By
  6.5, 6.1, 6.2 and 6.4, φ·S = 0. (2) With 6.3, v·S vanishes near every point where v is not 0. (3) So for every ε > 0 only
  the part of v·S where |v| ≤ 2ε is left, and by 7.1 |⟨g,v·S⟩| ≤ 2εCM∫|g|. Let ε → 0.

## 8. The Interior theorem

Files `CantorLebesgue`, `PushOff`, `Interior`.

* **8.1** `cantor_lebesgue`. If S_N → 0 almost everywhere, then S(n) → 0.
* **8.2** `exists_suppIn_of_measure_pos`. Every closed set of positive measure carries some T ≠ 0.
* **8.3** `push_off`. Let K_0, K_1, … be sets such that no product v·S ≠ 0 with v ∈ A is supported in any K_j. Then for every ε > 0
  there are T ∈ PF and a closed set F, disjoint from all K_j, such that T is supported in F and ‖T−S‖ ≤ ε. Proof:
  multiply S successively by functions that vanish near K_0, K_1, …; by 1.5 each step can be made as small as we like.
* **8.4** `exists_suppIn_of_tendsto`. If S ≠ 0 is any trigonometric series and S_N(x) → 0 for every x ∉ P, then P carries some
  T ≠ 0. Proof: the points where S_N does not tend to 0 form a measurable subset of P. If it has positive measure, it
  contains a closed set of positive measure, and 8.2 gives T. Otherwise S ∈ PF by 8.1. Let K_j be the set where all
  |S_N| ≤ j. It is closed, and 7.2 gives the hypothesis of 8.3. A point outside P lies in some K_j, so the set F of 8.3
  is contained in P. For ε = ‖S‖/2 the pseudofunction T of 8.3 is not 0.

  With 6.2 this gives the Interior theorem, `isSetOfUniqueness_of_forall_isClosed_subset`: if all closed subsets of P are
  sets of uniqueness, P carries only T = 0.

## 9. The game and the Union theorem

Files `TreeLemma`, `Game`, `PlayerTwo`, `Splitting`, `Union`.

* **9.1** `tree_lemma`. Let every state s have a value val(s) ∈ PF, supported in a closed set H(s), and a set of successors t with
  H(t) ⊆ H(s), and let val(s) be in the closed linear span of the values of its successors. Then for every ε > 0
  there are T and a closed set F with T supported in F and ‖T−val(s₀)‖ ≤ ε, such that every x ∈ F lies in H(s) for
  all states s on some infinite path from s₀.
* **9.2** *The game.* It starts with S ≠ 0 supported in a closed set P: T_0 = S, D_0 = P. In round k player I plays f ∈ A with
  ⟨f,T_k⟩ ≠ 0. Player II answers with a closed set D_{k+1} ⊆ D_k of diameter at most 2^{−k} and some T_{k+1}, supported in
  D_{k+1}, with ⟨f,T_{k+1}⟩ ≠ 0. There is always a legal move (`exists_append_mem_positions`), and the sets D_k of an infinite
  run have exactly one common point (`exists_outcome`). Player I wins if this point is in E.
* **9.3** `measurableSet_winningSet`. If E is a Borel set, the set of the runs that player I wins is Borel.
* **9.4** `dense_split`. Let E be a Borel set that carries no T ≠ 0. If S is supported in the closed set P, then for every ε > 0
  there is T with ‖T−S‖ ≤ ε that is supported in a closed subset of P∖E. Proof: by Section 10 one of the players has a
  winning strategy.
  If player II has one, apply 9.1 to the positions that agree with it (`exists_of_two_wins`): a function that
  separated T_k from all answers of the strategy (1.5) would be a legal move to which the strategy has no legal answer.
  Player I has none (`not_one_wins`). Otherwise apply 9.1 to positions that agree with the strategy, together with an
  additional function g ∈ A by which the moves of player I are multiplied. This gives T ≠ 0 supported in a closed subset
  of E, a contradiction.
* **Union theorem.** `dense_split_iUnion` extends 9.4 to countably many Borel sets E_0, E_1, …: apply 9.4 to one set after
  the other, with errors ε/2, ε/4, …; by 1.6.6 the limit is supported in the intersection of the closed sets. Now let the
  E_n be Borel sets of uniqueness and E′ any set of uniqueness. If a series S ≠ 0 converged to 0 at every point outside E′ ∪
  ⋃E_n, this union would carry some T ≠ 0 by 8.4, and then E′ would carry some T ≠ 0 by `dense_split_iUnion`, which is
  impossible by 6.2. This is `isSetOfUniqueness_union_iUnion_of_borel`. The compared theorem,
  `isSetOfUniqueness_iUnion_of_borel`, is the case E′ = E_0.

## 10. Borel determinacy

File `Determinacy`. `borel_determinacy_interface` is Martin's theorem: in an infinite game of two players, with a legal move
at every position and with a payoff set that is Borel for the product of the discrete topologies, one of the players has a
winning strategy. It is stated with Mathlib notions and `Uniq.seg`, the finite initial segments of a sequence, and is
deduced from `GaleStewartGame.borel_determinacy`, the theorem of Sven Manthe's library, which is in the folder `BorelDet/`
(see `NOTICE` and `provenance/BorelDet/`).
