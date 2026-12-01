# ARXC-30131 — Formal Lean 4.36.0 Reductions, Decidable Classes & Adversarial Trace Verifier for Pattern Language Inclusion Depth

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/arxc-30131-inclusion-depth/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/arxc-30131-inclusion-depth/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24712740.svg)](https://doi.org/10.5281/zenodo.24712740)

- **Zenodo Archive (`v2.0.0`):** `10.5281/zenodo.24712740` ([https://zenodo.org/records/24712740](https://zenodo.org/records/24712740))
- **Zenodo Archive (`v1.0.0`):** `10.5281/zenodo.24694333` ([https://zenodo.org/records/24694333](https://zenodo.org/records/24694333))
- **Zenodo Concept DOI (all versions):** `10.5281/zenodo.24694332` ([https://doi.org/10.5281/zenodo.24694332](https://doi.org/10.5281/zenodo.24694332))
- **Unsolved Science PR:** [`Okidoki9903/unsolved-science#2675`](https://github.com/Okidoki9903/unsolved-science/pull/2675)

Machine-checked **Lean 4.36.0** formalization ([`InclusionDepth.lean`](InclusionDepth.lean)) and deterministic adversarial trace verifier ([`verify_adversarial_traces.py`](verify_adversarial_traces.py)) addressing Wei Luo's open problem on the inclusion depth of non-erasing pattern languages (**ARXC-30131**):

> Wei Luo, *"The Inclusion Depth of Pattern Languages: An Open Problem in Algorithmic Learning Theory"*, COLT 2005 / [arXiv:2605.30389v1](https://arxiv.org/abs/2605.30389v1)

---

## Summary of Formalized Results

All theorems are proved in pure Lean 4 core (`leanprover/lean4:v4.36.0`, zero external imports, zero `sorry`, audited across **354 non-internal declarations** using only standard axioms `propext`, `Classical.choice`, `Quot.sound`), establishing the exact combinatorial measure $\phi(p) = 2|p| - \#\mathrm{var}(p)$ across all alphabets $|\Sigma| \ge 2$:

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
5. **Concrete Binary Non-Substitution Witness (`non_subst_binary_inclusion`):**
   - Over `Bool`, proves $L(x_0 x_1 x_2 x_3 x_4 x_5) \subsetneq L(x_0 x_1 x_1 x_2)$ has **no** non-erasing pattern substitution $h(q) = p$ (via pigeonhole square presence in `Bool⁴`), yet satisfies $\phi(q) = 5 < 6 = \phi(p)$.

> **Honest Open-Boundary Note:** Conjecture 1 (equivalently Question 2) for general non-regular patterns $q$ with $\#\mathrm{var}(q) \ge 4$ and $1 \le |p| - |q| < 4 \cdot \#\mathrm{var}(q)$ over small alphabets ($|\Sigma| < \#\mathrm{var}(p)$, excluding $\#\mathrm{singleVars}(q) \le 2$ at $d=1$ and constant-free all-distinct $p$ at $d=1$) remains open.

---

## Reproduce Locally

```bash
# 1. Compile Lean 4.36.0 proof (zero external dependencies)
lean InclusionDepth.lean

# 2. Run deterministic adversarial trace verifier
python3 verify_adversarial_traces.py
```

## Files

- [`InclusionDepth.lean`](InclusionDepth.lean) — Self-contained Lean 4.36.0 formalization (5,017 lines, 354 non-internal declarations, zero imports, standard axioms only)
- [`verify_adversarial_traces.py`](verify_adversarial_traces.py) — Deterministic verifier covering 5 criteria: dead-end refutation chains, 4 binary non-substitution witnesses, 201 canonical binary patterns, 5 pigeonhole boundary templates, `#var(q)<=3` & `4*#var(q)<=d` composition bounds, and all-distinct `d=1` checks
- [`trace_report.json`](trace_report.json) — Deterministic output of `verify_adversarial_traces.py`
- [`paper/ARXC30131_InclusionDepth.md`](paper/ARXC30131_InclusionDepth.md) — Technical report & Lean theorem index
- [`paper/inclusion_depth.tex`](paper/inclusion_depth.tex) — Standalone LaTeX manuscript
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI (Lean 4 static scan + compile + nonce-signed axiom audit + Python adversarial trace verifier)
- [`CITATION.cff`](CITATION.cff) / [`.zenodo.json`](.zenodo.json) — Citation & Zenodo archival metadata
