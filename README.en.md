# Convex order, varentropy and Gaussian limits for information content

[中文](README.md) · [Paper (49 pages)](Manuscript.pdf) · [Download PDF](https://raw.githubusercontent.com/zxc676767/free-peak-stability/main/Manuscript.pdf) · [LaTeX source](Manuscript.tex) · [Collected papers (201 pages)](Research.pdf) · [Download the full project](https://github.com/zxc676767/free-peak-stability/archive/refs/heads/main.zip)

## What can entropy tell us about fluctuations?

If $X$ has density $f$, its information content is $I=-\log f(X)$. Its mean is differential entropy and its variance $v$ is varentropy. How much can the distribution of $I$ vary when the entropy and the peak of $f$ are fixed?

For $s$-concave densities on $\mathbb R^n$ with $s>-1/n$, the paper identifies the two extreme laws in convex order. A truncated profile gives the lower law and a flat top gives the upper law. The same pair bounds the expectation of every convex test function for which the expectations are finite. In particular, the paper determines the full range of varentropy and studies stability in total variation.

## Reading guide

Page numbers refer to the main paper. The [correspondence table](Coverage.md) links all 29 numbered results to Lean declarations.

| Section | First page | Topic | Selected Lean proofs |
|---|---:|---|---|
| 1 | [1](Manuscript.pdf#page=1) | Joint entropy and varentropy region in the log-concave case | [Region](JIRegion.lean) |
| 2 | [3](Manuscript.pdf#page=3) | Level volumes and exponential lifting | [Profiles](BPProfile.lean) |
| 3 | [5](Manuscript.pdf#page=5) | Boundary laws, equality and centered convex order | [Extremal laws](BLExtremal.lean) · [Centered comparison](CenteredInformation.lean) |
| 4 | [9](Manuscript.pdf#page=9) | Unique endpoint profiles under several moment constraints | [Moment theorem](MTConstrained.lean) |
| 5 | [12](Manuscript.pdf#page=12) | Sharp linear control of total variation by the entropy deficit | [Linear bound](TSSharp.lean) |
| 6 | [15](Manuscript.pdf#page=15) | The sharp local exponent $1/(n+1)$ for comparisons at the same peak | [Stability](VSharp.lean) |
| 7 | [17](Manuscript.pdf#page=17) | Gaussian limits, optimal rates and a process counterexample | [Sharp coefficient](Z9Raw.lean) · [Process](Z7PRealize.lean) |
| 8 | [36](Manuscript.pdf#page=36) | The negative-power extension of log-concavity for the normalized Laplace transform | [Classification](Classification.lean) · [Counterexamples](Counterexample.lean) |

## Normal approximation

For a log-concave density in dimension $n\ge 1$ with $v>0$, let $D_{\mathrm K}$ be the Kolmogorov distance between $(I-\mathbb E I)/\sqrt v$ and a standard normal law. [Theorem 7.3, page 21](Manuscript.pdf#page=21) gives

$$
D_{\mathrm K}<C_*\bigl(n^{-1/2}+1-v/n\bigr),\qquad 0.53039086412<C_*<0.53039086413.
$$

Both orders are optimal. The least common coefficient is never attained in finite dimension. The ratio approaches it precisely along sequences with dimensions tending to infinity whose standardized information converges in law to the specified standardized truncated exponential variable. See the [formula and proof guide](SharpConstant.md) and the [Lean classification](Z9Raw.lean).

For each $0<\beta<1$, [Theorem 7.4, page 34](Manuscript.pdf#page=34) constructs a single log-concave process with varentropy exactly $\beta n$ for every prefix of length $n$. Its standardized information has a non-Gaussian subsequential limit.

## Two further results

- For $s>0$, [Section 8](Manuscript.pdf#page=36) establishes the proposed log-concavity extension to $\alpha<1+s$ in dimensions one and two. Counterexamples exist in every dimension $n\ge3$.
- When the comparison peak may vary, [article 21](Mixed.pdf) gives a positive finite variational coefficient for the square-root modulus in every dimension $n\ge2$. The [limit theorem](BEZResult.lean) and [shape criterion](BEZGlobal.lean) use approximation by marked polytopes. The formula does not require a maximizing polytope to exist.

## Reproducing the checks

Run these commands from the extracted project root. The first command uses Python 3.11 or later to check file hashes, theorem inventories, verification records and rational calculations. The remaining commands use Lean 4.19.0 and the dependencies pinned in [lake-manifest.json](lake-manifest.json).

```sh
python -B CheckBundle.py
lake exe cache get
lake build
lake env lean Results.lean
```

[Results.lean](Results.lean) prints selected definitions, statements and axiom dependencies. Its [recorded output](logs/results.log) can be read without Lean. For a fresh project build, all 16 axiom audits and kernel replay, follow [the independent build instructions](Fresh.md). The [batch table](logs/fresh/batches.tsv) records 20,095 theorem declarations across 3,254 proof modules. Six [compiler-generated helpers](logs/fresh/compiler-helpers.txt) were omitted from replay. None were theorems.

The [supplement guide](Extra.md) distinguishes the formal results from additional analytical arguments. Some early geometric reductions require extra assumptions. We found no matching Lean statements for the three numbered results in [HPBounds](HPBounds.tex). The global limit in article 21 uses a different variational formula.

To compile the unsigned paper, run `pdflatex Manuscript.tex` until references stabilize. The figures and bibliography are included in the source. [Assemble.py](Assemble.py) rebuilds the collection from the individual PDFs with Python, pypdf and reportlab.
