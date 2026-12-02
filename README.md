# ARXC-30131 — Formal Lean 4.36.0 Reductions, Decidable Classes & Adversarial Trace Verifier for Pattern Language Inclusion Depth

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/arxc-30131-inclusion-depth/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/arxc-30131-inclusion-depth/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24740920.svg)](https://doi.org/10.5281/zenodo.24740920)

- **Zenodo Archive (`v4.0.0`):** `10.5281/zenodo.24740920` ([https://zenodo.org/records/24740920](https://zenodo.org/records/24740920))
- **Zenodo Archive (`v3.0.0`):** `10.5281/zenodo.24715862` ([https://zenodo.org/records/24715862](https://zenodo.org/records/24715862))
- **Zenodo Archive (`v2.0.0`):** `10.5281/zenodo.24712740` ([https://zenodo.org/records/24712740](https://zenodo.org/records/24712740))
- **Zenodo Archive (`v1.0.0`):** `10.5281/zenodo.24694333` ([https://zenodo.org/records/24694333](https://zenodo.org/records/24694333))
- **Zenodo Concept DOI (all versions):** `10.5281/zenodo.24694332` ([https://doi.org/10.5281/zenodo.24694332](https://doi.org/10.5281/zenodo.24694332))
- **Unsolved Science PR:** [`Okidoki9903/unsolved-science#2675`](https://github.com/Okidoki9903/unsolved-science/pull/2675)

Machine-checked **Lean 4.36.0** formalization ([`InclusionDepth.lean`](InclusionDepth.lean)) and deterministic adversarial trace verifier ([`verify_adversarial_traces.py`](verify_adversarial_traces.py)) addressing Wei Luo's open problem on the inclusion depth of non-erasing pattern languages (**ARXC-30131**):

> Wei Luo, *"The Inclusion Depth of Pattern Languages: An Open Problem in Algorithmic Learning Theory"*, COLT 2005 / [arXiv:2605.30389v1](https://arxiv.org/abs/2605.30389v1)

---

## Summary of Formalized Results

All theorems are proved in pure Lean 4 core (`leanprover/lean4:v4.36.0`, `10,763` lines, zero external imports, zero `sorry`, checked by standalone `leanchecker`, and audited across **579 non-internal declarations** (`1,922` total environment entries) using only standard axioms `propext`, `Classical.choice`, `Quot.sound`), establishing the exact combinatorial measure $\phi(p) = 2|p| - \#\mathrm{var}(p)$ across all alphabets $|\Sigma| \ge 2$:

1. **Unconditional Lower Bound (`unconditional_lower_bound`):**
   - Every non-empty pattern $p$ over any alphabet with $|\Sigma| \ge 2$ (`a₀ ≠ a₁`) admits a strict inclusion chain `StrictChain p (phi p - 1)` from the universal pattern $x_0$ down to $p$.
2. **Exact Bidirectional Equivalence (`question2_iff_conjecture1`):**
   - Proves `Question2 α ↔ Conjecture1 α` (`ID_α(p) = φ(p) - 1` for all non-empty $p$ iff `LangStrict p q → φ(q) < φ(p)`), strengthening the one-way implication by deriving the upper-to-equivalence reduction directly from `unconditional_lower_bound`.
3. **Dead-End Graveyard Bug Witness (`dead_end_bug_witness`):**
   - Proves `StrictChain ([Token.var 0, Token.var 0] : Pattern Bool) 2` ($x_0 \supsetneq x_0 x_1 \supsetneq x_0 x_0$), refuting the prior graveyard script claim (`jakeybakeypants-audit-arxc-30131.py`) that every constant-free pattern of length $n$ has inclusion depth $n - 1$.
4. **Unbounded-Length `Conjecture 1` Theorems (`|\Sigma| \ge 2`, arbitrary $|p|, |q|$):**
   - `conjecture1_of_equal_length`: $|p| = |q| \implies \#\mathrm{var}(p) < \#\mathrm{var}(q) \land \phi(q) < \phi(p)$.
   - `conjecture1_of_patSubst`: non-erasing pattern substitution $p = h(q) \implies \phi(q) < \phi(p)$.
   - `constCount_le_of_langSub` & `totalConsts_le_of_langSub`: every terminal's multiplicity in $q$ is bounded above by its multiplicity in $p$ whenever $L_\alpha(p) \subseteq L_\alpha(q)$.
   - `conjecture1_of_regular`: whenever $q$ is regular (read-once), $L_\alpha(p) \subsetneq L_\alpha(q) \implies \phi(q) < \phi(p)$.
   - `conjecture1_of_length_ge_two_mul`: $2|q| \le |p| \land L_\alpha(p) \subsetneq L_\alpha(q) \implies \phi(q) < \phi(p)$.
   - `patSubst_of_large_alphabet` & `conjecture1_of_large_alphabet`: whenever enough fresh terminals exist to isolate $\mathrm{vars}(p)$, $L_\alpha(p) \subseteq L_\alpha(q)$ forces a non-erasing pattern substitution $p = h(q)$ and hence $\phi(q) < \phi(p)$.
   - `conjecture1_of_numVars_le_five`: for **every** pattern pair over $|\Sigma| \ge 2$ with $\#\mathrm{var}(p) \le 5$ (including the tight $\#\mathrm{var}(p)=5, \#\mathrm{var}(q)=3, |p|-|q|=1$ pigeonhole case via common all-$a_0$ word collision), $L_\alpha(p) \subsetneq L_\alpha(q) \implies \phi(q) < \phi(p)$.
   - `conjecture1_of_singleVars_le_two_diff_one`: for **all** $\#\mathrm{var}(p), \#\mathrm{var}(q)$ when $|p| = |q| + 1$ and $\#\mathrm{singleVars}(q) \le 2$, $L_\alpha(p) \subsetneq L_\alpha(q) \implies \phi(q) < \phi(p)$.
   - `boolWords_card_le_qCompBound` & `conjecture1_of_numVars_q_le_three`: weighted-composition binary image upper bound yielding **unrestricted** $|p|, |q|, \#\mathrm{var}(p)$ proof whenever $\#\mathrm{var}(q) \le 3$, and `conjecture1_of_numVars_p_le_seven_diff_ge_two` ($\#\mathrm{var}(p) \le 7$ at $|p| - |q| \ge 2$).
   - `conjecture1_of_diff_ge_four_numVars_q`: linear length-difference regime $4 \cdot \#\mathrm{var}(q) \le |p| - |q|$ for **unbounded** $\#\mathrm{var}(p)$ and $\#\mathrm{var}(q)$.
   - `conjecture1_of_all_distinct_p_diff_one`: whenever $p$ is constant-free with all-distinct variables ($\#\mathrm{var}(p) = |p|$) and $|p| = |q| + 1$, $L_\alpha(p) \subsetneq L_\alpha(q) \implies \phi(q) < \phi(p)$ for all $|\Sigma| \ge 2$.
   - **`v3.0.0` Frontier Extensions (`#singleVars` strata, `#var(q)` strata & larger alphabets):**
     - `conjecture1_of_no_singleVars_numVars_q_le_seven`: `#singleVars(q) = 0` (`∀ v ∈ q, occ(v) ≥ 2`) with `#var(q) ≤ 7` over any $|\Sigma| \ge 2$.
     - `conjecture1_of_singleVars_le_one_numVars_q_le_six`: `#singleVars(q) ≤ 1` with `#var(q) ≤ 6` over any $|\Sigma| \ge 2$.
     - `conjecture1_of_singleVars_le_one_two_numVars_q_le_diff`: `#singleVars(q) ≤ 2` with `#var(q) ≤ |p| - |q|` over any $|\Sigma| \ge 2$.
     - `conjecture1_of_singleVars_le_alpha_diff_one`: general alphabet `d = 1` pigeonhole theorem for `#singleVars(q) ≤ |Σ|`.
     - `conjecture1_of_numVars_q_le_four_of_alpha_ge_three` & `conjecture1_of_diff_ge_two_numVars_q_of_alpha_ge_three`: complete `#var(q) ≤ 4` and `2 · #var(q) ≤ |p| - |q|` regimes over any $|\Sigma| \ge 3$.
     - `conjecture1_of_numVars_q_le_five_of_alpha_ge_four` & `conjecture1_of_diff_ge_numVars_q_of_alpha_ge_four`: complete `#var(q) ≤ 5` and `#var(q) ≤ |p| - |q|` (`|p| - |q| ≥ 2`) regimes over any $|\Sigma| \ge 4$.
   - **`v4.0.0` Block-Compression, Negative Binomial Two-Block & Constant-Free 2-Coloring Extensions (`Sections 18–20`, T1–T8b):**
     - `alphaWords_card_le_twoBlockBound` & `conjecture1_of_singleBlocks_le_alpha_diff_one` (**T1**): exact maximal single-var block compression forcing `#singleBlockHeads(q) ≤ |Σ|` at $|p| - |q| = 1$.
     - Binary (`|\Sigma| \ge 2`) two-block / Negative Binomial bounds: `conjecture1_of_no_singleVars_repVars_le_diff` (**T2**, `singleVars q = []`, `#var(q) ≤ |p|-|q|`), `conjecture1_of_singleBlocks_le_one_repVars_le_diff` (**T3a**, `#singleBlockHeads ≤ 1 ∧ #repVars ≤ |p|-|q|`), `conjecture1_of_singleBlocks_le_one_repVars_le_five` (**T3b**, `#singleBlockHeads ≤ 1 ∧ #repVars ≤ 5` for all `(p, q)`), `conjecture1_of_singleBlocks_le_two_one_repVar` (**T4**, `#singleBlockHeads ≤ 2 ∧ #repVars ≤ 1` for all `(p, q)`), and `conjecture1_of_diff_ge_four_blocks_two_repVars` (**T5**, $4(b - 1) + 2r \le |p| - |q|$ for $2 \le |p| - |q|$).
     - Ternary (`|\Sigma| \ge 3`) two-block bounds: `conjecture1_of_diff_ge_two_blocks_add_repVars_of_alpha_ge_three` (**T6a**, $2(b - 1) + r \le |p| - |q|$) and `conjecture1_of_singleBlocks_le_three_repVars_le_eight_of_alpha_ge_three` (**T6b**, $b \le 3 \land r \le 8$ for all `(p, q)`).
     - Quaternary (`|\Sigma| \ge 4`) two-block bounds: `conjecture1_of_two_blocks_add_repVars_le_two_diff_of_alpha_ge_four` (**T7a**, $2(b - 1) + r \le 2(|p| - |q|)$), `conjecture1_of_singleBlocks_le_four_repVars_le_23_of_alpha_ge_four` (**T7b**, $b \le 4 \land r \le 23$ for all `(p, q)`), and `conjecture1_of_blocks_add_repVars_le_six_diff_ge_two_of_alpha_ge_four` (**T7c**, $b + r \le 6$ for $2 \le |p| - |q|$).
     - Constant-free `q` structural 2-coloring (`totalConsts q = 0`, arbitrary $|\Sigma| \ge 2$): `conjecture1_of_one_repVar_constFree_diff_one` (**T8**, `#repVars(q) = 1` at $|p| = |q| + 1$ with unbounded `#var(p)` and `#singleVars(q)`) and `conjecture1_of_blocks_add_repVars_le_six_constFree_of_alpha_ge_four` (**T8b**, over $|\Sigma| \ge 4$, $b + r \le 6$ unconditionally for all `(p, q)`).
5. **Concrete Binary Non-Substitution Witness (`non_subst_binary_inclusion`):**
   - Over `Bool`, proves $L(x_0 x_1 x_2 x_3 x_4 x_5) \subsetneq L(x_0 x_1 x_1 x_2)$ has **no** non-erasing pattern substitution $h(q) = p$ (via pigeonhole square presence in `Bool⁴`), yet satisfies $\phi(q) = 5 < 6 = \phi(p)$.

> **Honest Open-Boundary Note (`v4.0.0`):** Conjecture 1 (equivalently Question 2) for general non-regular patterns $q$ over small alphabets ($|\Sigma| < \#\mathrm{var}(p)$) outside the `v4.0.0` covered regimes remains open: (i) binary $|\Sigma|=2$ with `#singleBlockHeads(q) = 1` and `#repVars(q) ≥ 6` (`#repVars(q) > |p|-|q|`), `#singleBlockHeads(q) = 2` and `#repVars(q) ≥ 2`, or `#singleBlockHeads(q) ≥ 3` and `#repVars(q) ≥ 1` when $4(b-1)+2r > |p|-|q|$ (outside `d=1` under `T1`/`T8`); (ii) ternary $|\Sigma|=3$ with `#singleBlockHeads(q) ≥ 4` or `#repVars(q) ≥ 9` when $2(b-1)+r > |p|-|q|$ (outside `T1`/`T8` at `d=1`); and (iii) $|\Sigma| \ge 4$ outside `b ≤ 4 ∧ r ≤ 23`, `b + r ≤ 6 ∧ d ≥ 2`, `b + r ≤ 6 ∧ totalConsts q = 0`, $2(b-1)+r \le 2d$, and `d = 1 ∧ (b ≤ |Σ| ∨ (r = 1 ∧ totalConsts q = 0))`.

---

## Reproduce Locally

```bash
# 1. Compile Lean 4.36.0 proof (zero external dependencies)
lean InclusionDepth.lean

# 2. Run deterministic adversarial trace verifier
python3 verify_adversarial_traces.py
```

## Files

- [`InclusionDepth.lean`](InclusionDepth.lean) — Self-contained Lean 4.36.0 formalization (10,763 lines, 579 non-internal declarations / 1,922 env entries, `leanchecker` clean, zero imports, standard axioms only)
- [`verify_adversarial_traces.py`](verify_adversarial_traces.py) — Deterministic verifier covering 5 criteria across 39 proved classes: dead-end refutation chains, 4 binary non-substitution witnesses, 201 canonical binary patterns, 5 pigeonhole boundary templates, weighted-composition & `v3.0.0` (`824` checks) + `v4.0.0` (`1,611` checks) block/two-block/2-coloring bounds, and all-distinct `d=1` checks
- [`trace_report.json`](trace_report.json) — Deterministic output of `verify_adversarial_traces.py`
- [`paper/ARXC30131_InclusionDepth.md`](paper/ARXC30131_InclusionDepth.md) — Technical report & Lean theorem index
- [`paper/inclusion_depth.tex`](paper/inclusion_depth.tex) — Standalone LaTeX manuscript
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI (Lean 4 static scan + compile + nonce-signed axiom audit + Python adversarial trace verifier)
- [`CITATION.cff`](CITATION.cff) / [`.zenodo.json`](.zenodo.json) — Citation & Zenodo archival metadata
