# Exact 3-adic valuations of the logarithmic asymptotic coefficients of a Ramanujan q-series

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25425515.svg)](https://doi.org/10.5281/zenodo.25425515)

**JanaHesse580** · [v0.3.0](https://github.com/janahesse580-star/ramanujan-3adic-asymptotics/releases/tag/v0.3.0) · [Paper](paper/ramanujan-3adic.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](Ramanujan.lean) · [中文说明](README.zh-CN.md)

We prove that every positive-order coefficient in the logarithmic expansion below is nonzero. More precisely, its 3-adic valuation depends only on the factorial of its index. The proof gives the residue of each normalized coefficient and is formalized in Lean 4.

## The result

Put $d=\sqrt{5}>0$ and $R=\mathbb Z[d,1/10]$. For real $q\in(0,1)$ define

$$
F(q)=\sum_{n\ge 0}\frac{q^{n(n+1)/2}}{(q;q)_n^2},
\qquad (q;q)_n=\prod_{j=1}^n(1-q^j).
$$

There is a unique sequence $(c_k)$ with $c_0=0$ and $c_1=d/40$ such that, for each fixed $N\ge 0$ as $t\to0^+$,

$$
\log F(e^{-t})-\frac{\pi^2}{5t}-\frac12\log\frac{t}{2\pi d}
=\sum_{k=0}^N c_k t^k+O_N(t^{N+1}).
$$

For all $k\ge1$ we have $k!c_k\in R$ and

$$
v_3(c_k)=-v_3(k!),\qquad
k!c_k\equiv
\begin{cases}
d & k=1,\\
1 & k\ge2\text{ even},\\
-d & k\ge3\text{ odd}
\end{cases}
\pmod{3R}.
$$

Here $v_3(3)=1$ at the unique prime above 3 in $\mathbb Q(\sqrt{5})$. All three residues are nonzero in $R/3R\simeq\mathbb F_9$. Thus $c_k\ne0$ for every $k\ge1$ and the exponent cannot terminate. The theorem concerns asymptotics to any fixed order. It makes no assertion about convergence of the full series.

## How the proof works

1. Watson's transformation and two Rogers–Ramanujan identities give the normalization at the real cusp. The formalization proves the transformations from series identities and Gaussian Poisson summation.
2. An even-moment bound controls the remainder when interpolating the integer shifts at $1/2$. Finite differences produce a unit series $H$ over $R$ in $X=e^{-2t}-1$.
3. Set $D=(1+X)\partial_X$ and $U=H^{-1}DH$. For $k\ge2$, $k!c_k=(-2)^k(D^{k-1}U)(0)$. In the quotient by $(3,X^3)$ we have $D^3=D$, so the first two positive derivatives of $U$ give the entire residue pattern.

## Inspect the formal statements

The following declaration names have the prefix `Ramanujan.Analytic.`.

| Declaration | What to check |
| --- | --- |
| [`explicit_statement`](Ramanujan.lean) | Full sum, quantifiers on each remainder, uniqueness and integer witnesses for the congruences |
| [`positive_orders`](Ramanujan.lean) | Exact valuation and nonvanishing for every positive order |
| [`original_result`](Ramanujan.lean) | Full expansion and arithmetic conclusions for $k\ge2$ |
| [`eta_and_theta`](Ramanujan/Identities.lean) | Euler and theta transformations used to discharge all three analytic hypotheses |

[Order.lean](Ramanujan/Order.lean) proves the uniqueness of valuation certificates. [LinearTerm.lean](Ramanujan/LinearTerm.lean) evaluates the first coefficient separately. The [Chinese guide](README.zh-CN.md) gives a module map.

## Reproduce the verification

Use Bash with Git, elan, Lean 4.19.0 and the tagged mathlib v4.19.0 at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The project pins the full dependency graph. Run the following at the repository root on Linux.

```bash
sha256sum --strict --check SHA256SUMS.txt
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' Ramanujan/*.lean | LC_ALL=C sort -u)
bash verify.sh
```

Alternatively run `lake exe cache get` to get the full cache. With an existing compatible mathlib build, use `bash verify-local.sh "$MATHLIB_DIR"`.

[The verification script](verify.sh) compiles into a fresh directory with warnings treated as errors. [Audit.lean](Audit.lean) checks the union of transitive axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) loads only external dependencies before replaying the project declarations. The [recorded build](logs/clean-build.txt) has 60 project modules and 567 theorem declarations, including generated helpers. Replay covers 659 of 679 constants, including every theorem. The 20 skipped items are compiler-generated helpers. Replay uses the same Lean kernel and does not separately replay mathlib.

A separate [Windows rebuild](logs/windows-build.txt) used the pinned versions with a fresh project output directory and ran the unchanged audit and replay sources. The [comparison](logs/comparison.json) matches the Linux audit and replay output after accounting for the platform, line endings and parallel compilation order.

### Additional checks

With Python 3.12 and `mpmath==1.3.0`, run with assertions enabled.

```bash
python3 checks/exact.py 64
python3 checks/direct.py
python3 checks/identities.py
```

The first script uses exact rational arithmetic. The others evaluate the original sum and compare the analytic identities at high precision. They provide finite checks of constants and signs. For the paper, run `xelatex main.tex` twice inside `paper/` or use `tectonic main.tex`. The published PDF is named `ramanujan-3adic.pdf`.

## Citation and scope

Cite [the archived release on Zenodo](https://doi.org/10.5281/zenodo.25425515) for this exact proof and its accompanying preprint. The [all-versions DOI](https://doi.org/10.5281/zenodo.25425514) follows the latest archived release. See also [CITATION.cff](CITATION.cff).

```bibtex
@software{JanaHesse580_2026_25425515,
  author    = {{JanaHesse580}},
  title     = {Exact 3-adic valuations of the logarithmic asymptotic coefficients of a {Ramanujan} {$q$}-series},
  year      = {2026},
  version   = {v0.3.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25425515},
  url       = {https://doi.org/10.5281/zenodo.25425515}
}
```

Section 6 of the [paper](paper/ramanujan-3adic.pdf) discusses the relation to [Parry, Theorem 3.1](https://arxiv.org/abs/1512.07436), [Zhou, Section 1.1](https://arxiv.org/html/2605.05094v2#S1.SS1), and earlier formulas for Nahm sums.

OpenAI's ChatGPT and Codex assisted with the mathematical derivation, Lean formalization, tests and manuscript. This is a preprint. No priority claim or peer review is implied.

The code and build scripts use the [MIT License](LICENSE). The paper and documentation use [CC BY 4.0](LICENSE-paper.md).
