# Independent Lean verification report: JSP-000990 (Erdos Problem 1185)

**Verdict: Verification passed** (mechanical target checks, with an explicit statement correspondence review by the formalization author; see Limitations).

Checked commit ("Commit A"): `0b2e89d210f3501404a47a72800c2a98954eafb1` of `https://github.com/lluiseriksson/jsp-000990-lean` (branch `main`). This report is added by a later commit that changes no Lean file.

## Four judgments

1. **Does the proof address the specified original problem?** Yes. `Erdos1185.erdos_1185` is the negation of the universal affirmative claim of Erdos Problem 1185 in exactly the form of the `formal-conjectures` file `FormalConjectures/ErdosProblems/1185.lean` (repository commit `9c07ad104a66d835e6318480010d5c17f940adec`; last commit touching that file: `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`). The catalog entry `JSP-000990` (status Solved, answer: no) asks the same question.
2. **Did the specified commit pass verification?** Yes. Clean `lake build` (8928 jobs) succeeded with no errors and no warnings; GitHub Actions `Lean Action CI` run `48915335380` succeeded; `audit.py` returned `standard_axioms_only` with `inputs_stable: true` for all three targets.
3. **Does it fully solve the original problem?** Yes, under the correspondence described below (complete disproof, with an explicit finite family of counterexamples).
4. **Does it meet the Lean completeness requirements?** Meets: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms, only `propext`, `Classical.choice`, `Quot.sound`.

## Statement correspondence

The problem (Erdos and Mauldin, Er80 p. 92; negative answer by the Furstenberg skew-shift construction, Fu81): for `δ > 0` and `k ≥ 3`, is there `m ≥ 1` such that for all large `N`, any `A, B ⊆ {1..N}` with `|A| ≥ δN` and `|B| ≥ m` contain a non-trivial `k`-term AP in `A` whose common difference lies in `B - B`?

| Original requirement | Lean declaration | Notes |
| --- | --- | --- |
| Definition of "AP with difference in `B - B`" | `Erdos1185.HasAPWithStepInDiff k A B := ∃ a d, 0 < d ∧ (∀ j < k, a + j * d ∈ A) ∧ ∃ b₁ ∈ B, ∃ b₂ ∈ B, d = b₁ - b₂` | verbatim from `formal-conjectures`; truncated subtraction on `ℕ` is harmless because `d > 0` forces `b₂ < b₁`; non-trivial means `d > 0` |
| Whole question, answered negatively | `Erdos1185.erdos_1185 : ¬ (∀ δ : ℝ, 0 < δ → ∀ k, 3 ≤ k → ∃ m, 1 ≤ m ∧ ∃ N₀, ∀ N, N₀ ≤ N → ∀ A B, A ⊆ Icc 1 N → B ⊆ Icc 1 N → δ * N ≤ A.card → m ≤ B.card → HasAPWithStepInDiff k A B)` | verbatim; the quantifier order (`m` chosen before `N₀`) follows `formal-conjectures` |
| Finite form of the disproof, `k = 3` | `Erdos1185.erdos_1185.variants.k_three : ∃ δ > 0, ∀ m ≥ 1, ∀ N₀, ∃ N A B, N₀ ≤ N ∧ A ⊆ Icc 1 N ∧ B ⊆ Icc 1 N ∧ δ * N ≤ A.card ∧ m ≤ B.card ∧ ¬ HasAPWithStepInDiff 3 A B` | verbatim; explicit `δ = 1/8` obtained in `JSP000990.finite_counterexample` |
| Same counterexamples for all `k ≥ 3` (bonus) | `Erdos1185.erdos_1185.variants.all_k` | follows since a `k`-term AP contains a 3-term AP with the same difference |

Observations: (a) The set `B` in the counterexample is `{r 0, ..., r (m-1)}`, which has exactly `m` elements (`m ≤ B.card` is an equality in the construction). (b) `A` has density at least `1/8` in `{1..N}` for `N = 8 max(N₀, r m)`. (c) The theorem rules out the universal claim for every `k ≥ 3` already at `k = 3`, as in the source discussion. (d) The page erdosproblems.com/1185 was not retrievable programmatically (a bot challenge page was returned and was not bypassed); the statement was fixed from the `formal-conjectures` docstring and the catalog entry.

## Environment

| Item | Value |
| --- | --- |
| Toolchain | `leanprover/lean4:v4.34.1`; Lake `5.0.0-src+5045d00`; Lean `4.34.1 (commit 5045d0056413266e57c625dcd7c365b10e377c52)` |
| Dependencies | `mathlib` `v4.34.1` at `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lake-manifest.json`, SHA-256 `8b10f2446402e08d869ddb647973b03bb4a3f6111d59c61d42ee1b4081b1941b`) |
| Isolated checkout | fresh `git clone` pinned to Commit A (`git status` empty), prebuilt Mathlib cache shared read only |
| Clean build | `lake build`: 8928 jobs, success, 25 s, 0 warnings |
| CI | GitHub Actions `Lean Action CI`, run `48915335380`, success, including the in-CI `#print axioms` step |
| `audit.py preflight` | exit 0, `ready_for_target_checks: true`, `issues: []`, `git_status: ""` |
| `audit.py run` | exit 0, `mechanical_status: standard_axioms_only`, `inputs_stable: true`, `semantic_verdict: not_determined` (script output; the semantic review is the table above) |
| Awards repository version used for `audit.py` | `TheJustinSunPrize/awards` at `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e` |

Source file SHA-256: `JSP000990/Main.lean` `a9c113afa4398e1668b31cc56d8c4ea8e2d2cacc43613865d7216b0165a474c8`, `JSP000990/Phase.lean` `f2228c60e8cb104b15c8a638c23351d58e9748b469d56af096cc92bfe913d51d`, `JSP000990/Scales.lean` `97d1c4b0ef65d20f37bdd658f2a1c9201b439bfac1f8772544920c32173f61f7`.

## Axiom audit

```text
'Erdos1185.erdos_1185' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1185.erdos_1185.variants.k_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1185.erdos_1185.variants.all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP000990.finite_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Targets checked by `audit.py` (3 of 3 `standard_axioms_only`): `Erdos1185.erdos_1185`, `Erdos1185.erdos_1185.variants.k_three`, `Erdos1185.erdos_1185.variants.all_k`. Each passed `lake build +JSP000990.Main`, `lake env lean JSP000990/Main.lean` (empty output) and the generated audit file. After the run, `HEAD` and all tracked input hashes were unchanged.

## Proof dependencies and gaps

- `sorryAx` / `admit`: none. Custom axioms: none. `Lean.ofReduceBool` / `trustCompiler` (`native_decide`): none. Floating point: none (all arithmetic is over `ℕ`, `ℤ`, `ℚ`).
- Lean source: 498 lines in 4 files (`Scales.lean` 64, `Phase.lean` 185, `Main.lean` 246, root 3).
- Proof architecture: see `README.md` (multi-scale quadratic phase modulo `P = 8 R²`, pigeonhole over 8 level sets, second difference identity).

## Limitations

- Independent kernel replay (`lean4checker`) was not executed; verification relies on Lean 4.34.1's built-in kernel (reproduced locally and on GitHub hosted runners).
- The formalization author performed this check; it is a self check per the lean-verify guidance, not a third party review.
- The mathematical source of the negative answer (Furstenberg, Fu81) was not re-read from the book; the Lean proof does not depend on it, since it proves the finite family of counterexamples directly.
