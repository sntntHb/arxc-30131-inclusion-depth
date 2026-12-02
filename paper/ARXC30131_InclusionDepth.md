# Reductions, Decidable Classes, and Adversarial Traces for the Inclusion Depth of Pattern Languages (ARXC-30131)

> Archival release `v4.0.0`: DOI [`10.5281/zenodo.24740920`](https://doi.org/10.5281/zenodo.24740920) (Concept DOI: [`10.5281/zenodo.24694332`](https://doi.org/10.5281/zenodo.24694332))

## 1. Problem Formulation

For a finite or infinite terminal alphabet $\Sigma$ with $|\Sigma| \ge 2$ and a countable set of variables $X = \{x_0, x_1, \dots\}$, a non-empty **pattern** $p \in (\Sigma \cup X)^+$ defines a **non-erasing pattern language** $L_\Sigma(p)$ consisting of all ground words $\sigma(p)$ obtained by substituting a non-empty string $\sigma(x) \in \Sigma^+$ for each variable $x \in \mathrm{vars}(p)$.

Wei Luo (*COLT 2005*, `arXiv:2605.30389v1`, **ARXC-30131**) defines the **inclusion depth** $\mathrm{ID}_\Sigma(p)$ as the maximum length $k$ of a strict inclusion chain
$$L_\Sigma(x_0) = L_\Sigma(u) \supsetneq L_\Sigma(p_1) \supsetneq \dots \supsetneq L_\Sigma(p_k) = L_\Sigma(p)$$
and introduces the combinatorial potential
$$\phi(p) = 2|p| - \#\mathrm{var}(p),$$
posing:
- **Question 2:** Does $\mathrm{ID}_\Sigma(p) = \phi(p) - 1$ hold for every non-empty pattern $p$ over every alphabet with $|\Sigma| \ge 2$?
- **Conjecture 1:** Whenever $L_\Sigma(p) \subsetneq L_\Sigma(q)$ for non-empty patterns $p, q$, does $\phi(q) < \phi(p)$ hold?

---

## 2. Refuting the Prior Dead-End Claim

The prior graveyard script (`jakeybakeypants-audit-arxc-30131.py`) claimed that every constant-free pattern of length $n$ has inclusion depth $n - 1$. That artifact omitted variable-unlinking steps such as replacing a repeated variable occurrence with a fresh variable at fixed length:
$$L_\Sigma(x_0) \supsetneq L_\Sigma(x_0 x_1) \supsetneq L_\Sigma(x_0 x_0).$$
Here $|x_0 x_0| = 2$, yet $\phi(x_0 x_0) - 1 = 2 \cdot 2 - 1 - 1 = 2 > 1 = n - 1$. Both `InclusionDepth.lean` (`dead_end_bug_witness`) and `verify_adversarial_traces.py` verify this explicit 2-step strict chain over $\{0, 1\}$.

---

## 3. Machine-Checked Lean 4.36.0 Theorems (`InclusionDepth.lean`)

All results are proved in pure Lean 4 core (`leanprover/lean4:v4.36.0`, **10,763 lines**, `0` external imports, `0` `sorry`, standalone `leanchecker` exit `0`), audited by `Lean.collectAxioms` across all **579 non-internal declarations** (`1,922` environment entries) to use only `[propext, Classical.choice, Quot.sound]`.

| Category | Lean Theorem | Formal Statement Summary |
|---|---|---|
| Lower Bound | `unconditional_lower_bound` | Every $p \neq []$ over $a_0 \neq a_1$ admits `StrictChain p (phi p - 1)`. |
| Dead-End Bug | `dead_end_bug_witness` | `StrictChain ([Token.var 0, Token.var 0] : Pattern Bool) 2`. |
| Reduction | `question2_iff_conjecture1` | Exact equivalence `Question2 α ↔ Conjecture1 α` for any $\|\alpha\| \ge 2$. |
| Equal Length | `conjecture1_of_equal_length` | $\|p\| = \|q\| \land \mathrm{LangStrict}\ p\ q \implies \#\mathrm{var}(p) < \#\mathrm{var}(q) \land \phi(q) < \phi(p)$. |
| Substitutions | `conjecture1_of_patSubst` | $\mathrm{PatNonErasing}\ h \land p = \mathrm{applyPat}\ h\ q \land \mathrm{LangStrict}\ p\ q \implies \phi(q) < \phi(p)$. |
| Constants | `constCount_le_of_langSub`, `totalConsts_le_of_langSub` | $\mathrm{LangSub}\ p\ q \implies \mathrm{constCount}\ c\ q \le \mathrm{constCount}\ c\ p$ and $\mathrm{totalConsts}\ q \le \mathrm{totalConsts}\ p$. |
| Regular $q$ | `conjecture1_of_regular` | $\mathrm{IsRegular}\ q \land \mathrm{LangStrict}\ p\ q \implies \phi(q) < \phi(p)$. |
| Length Ratio | `conjecture1_of_length_ge_two_mul` | $2\|q\| \le \|p\| \land \mathrm{LangStrict}\ p\ q \implies \phi(q) < \phi(p)$. |
| Large Alphabet | `patSubst_of_large_alphabet`, `conjecture1_of_large_alphabet` | If fresh constants separate $\mathrm{vars}(p)$, $\mathrm{LangSub}\ p\ q$ forces pattern substitution and $\phi(q) < \phi(p)$. |
| Small Vars / Weights | `conjecture1_of_numVars_le_five`, `conjecture1_of_numVars_q_le_three`, `conjecture1_of_diff_ge_four_numVars_q` | `#var(p) ≤ 5`, `#var(q) ≤ 3`, and `4·#var(q) ≤ |p|-|q|` over any $\|\alpha\| \ge 2$. |
| Block Compression (`T1`) | `alphaWords_card_le_twoBlockBound`, `conjecture1_of_singleBlocks_le_alpha_diff_one` | Exact `#singleBlockHeads(q) ≤ |α|` theorem at $\|p\| - \|q\| = 1$. |
| Binary Two-Block (`T2`–`T5`) | `conjecture1_of_no_singleVars_repVars_le_diff`, `conjecture1_of_singleBlocks_le_one_repVars_le_diff`, `conjecture1_of_singleBlocks_le_one_repVars_le_five`, `conjecture1_of_singleBlocks_le_two_one_repVar`, `conjecture1_of_diff_ge_four_blocks_two_repVars` | Binary bounds `b=0 ∧ r≤d`, `b≤1 ∧ r≤d`, `b≤1 ∧ r≤5`, `b≤2 ∧ r≤1`, and `4(b-1)+2r ≤ d` (`d ≥ 2`). |
| Ternary / Quaternary (`T6a`–`T7c`) | `conjecture1_of_diff_ge_two_blocks_add_repVars_of_alpha_ge_three`, `conjecture1_of_singleBlocks_le_three_repVars_le_eight_of_alpha_ge_three`, `conjecture1_of_two_blocks_add_repVars_le_two_diff_of_alpha_ge_four`, `conjecture1_of_singleBlocks_le_four_repVars_le_23_of_alpha_ge_four`, `conjecture1_of_blocks_add_repVars_le_six_diff_ge_two_of_alpha_ge_four` | Over $\|\alpha\| \ge 3$: `2(b-1)+r ≤ d` and `b≤3 ∧ r≤8`; over $\|\alpha\| \ge 4$: `2(b-1)+r ≤ 2d`, `b≤4 ∧ r≤23`, and `b+r ≤ 6` (`d ≥ 2`). |
| 2-Coloring (`T8`, `T8b`) | `conjecture1_of_one_repVar_constFree_diff_one`, `conjecture1_of_blocks_add_repVars_le_six_constFree_of_alpha_ge_four` | Constant-free `q` (`totalConsts q = 0`): `#repVars(q) = 1` at `d = 1` (arbitrary $\|\alpha\| \ge 2$), and `b+r ≤ 6` for all `d ≥ 1` over $\|\alpha\| \ge 4$. |
| Non-Subst Witness | `non_subst_binary_inclusion` | Over `Bool`, $L(x_0 x_1 x_2 x_3 x_4 x_5) \subsetneq L(x_0 x_1 x_1 x_2)$ has no pattern substitution yet $\phi(q) = 5 < 6 = \phi(p)$. |

---

## 4. Executable Adversarial Trace Verification (`verify_adversarial_traces.py`)

Running `python3 verify_adversarial_traces.py` deterministically verifies all four criteria (`all_criteria_passed: true`, recorded in `trace_report.json`):

1. **Criterion 1 (`criterion_1_dead_end_and_lower_bound`):** Checks the 2-step refutation chain for $x_0 x_0$ and constructs exact-length $\phi(p) - 1$ strict chains for 6 adversarial patterns (`x0 x0`, `x0 x0 x0`, `x0 x1 x0 x1`, `0 x0 1 x0`, `x0 0 x0 1 x1`, `0 1 0 1`), verifying substitution witnesses and separating words at every step.
2. **Criterion 2 (`criterion_2_binary_non_substitution_inclusions`):** Exhaustively verifies 4 binary non-substitution strict inclusion witnesses over $\{0, 1\}$ (`64`, `128`, `64`, and `256` minimal-length words respectively), confirming zero non-erasing pattern substitutions and $\phi(q) < \phi(p)$.
3. **Criterion 3 (`criterion_3_exhaustive_small_and_pigeonhole_boundary`):** Enumerates all **201** canonical binary patterns of length $\le 4$, checks **2,697** strict inclusion pairs, verifies `0` constant-monotonicity violations and `0` Conjecture 1 violations, and verifies the `#var(p) = 5, #var(q) = 3, |p| - |q| = 1` pigeonhole boundary across **5** non-regular templates (`16`–`24` reachable length-$(|q|+1)$ words vs. $2^5 = 32$ required).
4. **Criterion 4 (`criterion_4_open_boundary_honesty`):** Explicitly documents all **39 proved classes/bounds** (including `v4.0.0` Theorems T1–T8b) and marks the narrowed non-regular small-alphabet boundary outside those regimes as open.
5. **Criterion 5 (`criterion_5_extended_frontier_bounds`):** Verifies weighted-composition numerical bounds (`71` pairs), $4k \le d$ linear-ratio checks (`192` pairs), all-distinct `d = 1` separations (`3` pairs), `v3.0.0` frontier checks (`824` checks), and `v4.0.0` block-compressed two-block and constant-free 2-coloring checks (`1,611` checks).
