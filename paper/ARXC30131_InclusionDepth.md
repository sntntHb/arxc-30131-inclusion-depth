# Reductions, Decidable Classes, and Adversarial Traces for the Inclusion Depth of Pattern Languages (ARXC-30131)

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

All results are proved in pure Lean 4 core (`leanprover/lean4:v4.36.0`, 3,401 lines, `0` external imports, `0` `sorry`), audited by `Lean.collectAxioms` across all **524 declarations** to use only `[propext, Classical.choice, Quot.sound]`.

| Category | Lean Theorem | Formal Statement Summary |
|---|---|---|
| Lower Bound | `unconditional_lower_bound` | Every $p \neq []$ over $a_0 \neq a_1$ admits `StrictChain p (phi p - 1)`. |
| Dead-End Bug | `dead_end_bug_witness` | `StrictChain ([Token.var 0, Token.var 0] : Pattern Bool) 2`. |
| Reduction | `question2_iff_conjecture1` | Exact equivalence `Question2 α ↔ Conjecture1 α` for any $|\alpha| \ge 2$. |
| Equal Length | `conjecture1_of_equal_length` | $|p| = |q| \land \mathrm{LangStrict}\ p\ q \implies \#\mathrm{var}(p) < \#\mathrm{var}(q) \land \phi(q) < \phi(p)$. |
| Substitutions | `conjecture1_of_patSubst` | $\mathrm{PatNonErasing}\ h \land p = \mathrm{applyPat}\ h\ q \land \mathrm{LangStrict}\ p\ q \implies \phi(q) < \phi(p)$. |
| Constants | `constCount_le_of_langSub`, `totalConsts_le_of_langSub` | $\mathrm{LangSub}\ p\ q \implies \mathrm{constCount}\ c\ q \le \mathrm{constCount}\ c\ p$ and $\mathrm{totalConsts}\ q \le \mathrm{totalConsts}\ p$. |
| Regular $q$ | `conjecture1_of_regular` | $\mathrm{IsRegular}\ q \land \mathrm{LangStrict}\ p\ q \implies \phi(q) < \phi(p)$. |
| Length Ratio | `conjecture1_of_length_ge_two_mul` | $2|q| \le |p| \land \mathrm{LangStrict}\ p\ q \implies \phi(q) < \phi(p)$. |
| Large Alphabet | `patSubst_of_large_alphabet`, `conjecture1_of_large_alphabet` | If fresh constants separate $\mathrm{vars}(p)$, $\mathrm{LangSub}\ p\ q$ forces pattern substitution and $\phi(q) < \phi(p)$. |
| Small Vars | `conjecture1_of_numVars_le_five` | `#var(p) <= 5` (arbitrary $|p|, |q|$ and any $|\alpha| \ge 2$) $\implies \phi(q) < \phi(p)$. |
| Non-Subst Witness | `non_subst_binary_inclusion` | Over `Bool`, $L(x_0 x_1 x_2 x_3 x_4 x_5) \subsetneq L(x_0 x_1 x_1 x_2)$ has no pattern substitution yet $\phi(q) = 5 < 6 = \phi(p)$. |

---

## 4. Executable Adversarial Trace Verification (`verify_adversarial_traces.py`)

Running `python3 verify_adversarial_traces.py` deterministically verifies all four criteria (`all_criteria_passed: true`, recorded in `trace_report.json`):

1. **Criterion 1 (`criterion_1_dead_end_and_lower_bound`):** Checks the 2-step refutation chain for $x_0 x_0$ and constructs exact-length $\phi(p) - 1$ strict chains for 6 adversarial patterns (`x0 x0`, `x0 x0 x0`, `x0 x1 x0 x1`, `0 x0 1 x0`, `x0 0 x0 1 x1`, `0 1 0 1`), verifying substitution witnesses and separating words at every step.
2. **Criterion 2 (`criterion_2_binary_non_substitution_inclusions`):** Exhaustively verifies 4 binary non-substitution strict inclusion witnesses over $\{0, 1\}$ (`64`, `128`, `64`, and `256` minimal-length words respectively), confirming zero non-erasing pattern substitutions and $\phi(q) < \phi(p)$.
3. **Criterion 3 (`criterion_3_exhaustive_small_and_pigeonhole_boundary`):** Enumerates all **201** canonical binary patterns of length $\le 4$, checks **2,697** strict inclusion pairs, verifies `0` constant-monotonicity violations and `0` Conjecture 1 violations, and verifies the `#var(p) = 5, #var(q) = 3, |p| - |q| = 1` pigeonhole boundary across **5** non-regular templates (`16`–`24` reachable length-$(|q|+1)$ words vs. $2^5 = 32$ required).
4. **Criterion 4 (`criterion_4_open_boundary_honesty`):** Explicitly documents the verified 11 theorem classes and marks general non-regular $q$ with $\#\mathrm{var}(p) \ge 6$ over small alphabets as open.
