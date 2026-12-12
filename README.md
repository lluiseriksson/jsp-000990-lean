# JSP-000990: Erdos Problem 1185 (Erdos and Mauldin, arithmetic progressions with difference in B minus B)

Complete, `sorry`-free Lean 4 (`v4.34.1`) + Mathlib (`v4.34.1`) formalization of the **negative answer** to Erdos Problem [#1185](https://www.erdosproblems.com/1185):

> Let `delta > 0` and `k >= 3`. Is there `m >= 1` (depending only on `delta` and `k`) such that for all large `N`, whenever `A, B` are subsets of `{1, ..., N}` with `|A| >= delta N` and `|B| >= m`, the set `A` contains a non-trivial `k`-term arithmetic progression whose common difference lies in `B - B`?

Erdos and Mauldin asked the case `k = 3` (Erdos, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 1980, p. 92). The answer is **no**, already for `k = 3`; the mathematical reason is Furstenberg's skew-shift example [Fu81], which gives an infinite set `B` such that `B - B` is not 2-intersective. This repository contains an independent, self-contained, clean-room Lean proof of an explicit finite-form family of counterexamples, with the uniform density `delta = 1/8`.

## Main theorems

Statements and the auxiliary definition `Erdos1185.HasAPWithStepInDiff` are copied verbatim from [`formal-conjectures/FormalConjectures/ErdosProblems/1185.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1185.lean). They live in `JSP000990/Main.lean`.

- **`Erdos1185.erdos_1185`**: `¬ (∀ δ > 0, ∀ k ≥ 3, ∃ m ≥ 1, ∃ N₀, ∀ N ≥ N₀, ∀ A B ⊆ Icc 1 N, δ N ≤ |A| → m ≤ |B| → HasAPWithStepInDiff k A B)`.
- **`Erdos1185.erdos_1185.variants.k_three`**: there is `δ > 0` such that for every `m ≥ 1` and every `N₀` there are `N ≥ N₀` and `A, B ⊆ Icc 1 N` with `δ N ≤ |A|`, `m ≤ |B|` and no non-trivial 3-term progression of `A` with common difference in `B - B`. (The explicit value is `δ = 1/8`.)
- **`Erdos1185.erdos_1185.variants.all_k`** (bonus): the same `δ` and the same counterexamples work simultaneously for every `k >= 3`.
- **`JSP000990.finite_counterexample`**: the underlying explicit finite construction.

## Proof idea (finite form of the skew-shift obstruction)

1. *Scales.* `r 0 = 8`, `r (k+1) = 8 (r k)^2`. Then `8 (r k)^2 ∣ r l` for `k < l`.
2. *Phase.* For `m` put `R = r m`, `P = 8 R^2`, `p = ∑_{k<m} R^2 / (r k)^2`, so that `p / P = ∑_{k<m} 1 / (8 (r k)^2)`, and consider the quadratic phase `φ(n) = p n^2 mod P`.
3. *Key arithmetic lemma* (`Phase.lean`, `Main.lean`). For `i < j < m` and `d = r j - r i` the integer `2 p d^2` is congruent modulo `P` to a number in `[P/4, 3P/4]`. In rational terms: the fractional part of `∑_{k<m} d^2 / (4 (r k)^2)` lies in `[1/4, 3/4]`. The scale `k = i` contributes exactly `1/4`, the scale `k = j` contributes slightly less than `1/4`, the other scales contribute an integer plus a tail bounded by `1/16`.
4. *Set `B`.* `B = {r 0, ..., r (m-1)}` has `m` elements, and every positive difference of `B` is some `r j - r i` with `i < j < m`.
5. *Set `A`.* Cut `[0, P)` into 8 intervals of length `P/8 = R^2`; by pigeonhole one of the 8 level sets `{n ≤ N : ⌊φ(n) / R^2⌋ = y}` has at least `N/8` elements (take `N = 8 max(N₀, R)`). That is `A`.
6. *No bad progression.* For a 3-term progression `a, a+d, a+2d` we have `φ(a) + φ(a+2d) - 2 φ(a+d) ≡ 2 p d^2 (mod P)`, while three values in one level set force the left side to have absolute value less than `2 R^2 = P/4`. This contradicts step 3.

All verification is exact integer and rational arithmetic; no floating point, no `native_decide`.

## Module layout

| Module | Lines | Contents |
| --- | ---: | --- |
| `JSP000990/Scales.lean` | 64 | the sequence `r`, divisibility and growth lemmas |
| `JSP000990/Phase.lean` | 185 | per scale decomposition `term_decomp`, `phaseSum_frac` (fractional part in `[1/4, 3/4]`) |
| `JSP000990/Main.lean` | 246 | statement of `HasAPWithStepInDiff`, `contra_core`, `no_three_ap`, `finite_counterexample`, final theorems |
| `JSP000990.lean` | 3 | root import |

## Build and verification

Pinned toolchain: `leanprover/lean4:v4.34.1` (see `lean-toolchain`) with Mathlib `v4.34.1` (`lake-manifest.json`).

```bash
lake exe cache get
lake build
```

Axiom audit:

```bash
lake env lean --stdin <<'EOF'
import JSP000990
set_option pp.universes false
#print axioms Erdos1185.erdos_1185
#print axioms Erdos1185.erdos_1185.variants.k_three
#print axioms Erdos1185.erdos_1185.variants.all_k
#print axioms JSP000990.finite_counterexample
EOF
```

Expected output:

```text
'Erdos1185.erdos_1185' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1185.erdos_1185.variants.k_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1185.erdos_1185.variants.all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP000990.finite_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Attribution

- Mathematical result (negative answer): Erdos and Mauldin posed the problem [Er80]; the counterexample mechanism (skew-shift, set of differences not 2-intersective) is due to H. Furstenberg [Fu81]. 
- Lean formalization: Lluis Eriksson (`lluiseriksson`), with AI assistance (Google Gemini / Antigravity agent), disclosed per the contribution guidelines of The Justin Sun Prize awards repository.
- A third-party Lean proof of the same statement exists in [plby/lean-proofs](https://github.com/plby/lean-proofs); it was consulted only for its overall strategy. The proof in this repository was written independently (a different finite construction and different lemmas).

## License

MIT License (see `LICENSE`).
