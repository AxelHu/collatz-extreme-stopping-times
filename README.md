# Collatz-type maps: proofs and Lean formalizations

This repository contains two independently buildable Lean projects.
Each includes a self-contained paper, a shorter proof guide and the
machine-checked statement. The papers are not required to build the proofs.

| Map | Result | Read | Verify |
| --- | --- | --- | --- |
| $3x+1$ | Extreme finite stopping times in every large multiplicative interval; a common first-hit time across all starting classes | [Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Guide](Proof.md) | [Theorems](ExtremeStopping.lean) · [Build](#check-it) |
| $5x+1$ | Uniform growth of the full integer preimage tree at exact depth (Kontorovich–Lagarias Conjecture 7.1); first hits in arithmetic progressions | [Paper (PDF)](five-x-plus-one/paper.pdf) · [TeX](five-x-plus-one/paper.tex) · [Guide](five-x-plus-one/Proof.md) | [Theorems](five-x-plus-one/FiveTree.lean) · [Build](five-x-plus-one/README.md#verification) |

Run the first project at the repository root and the second in
[`five-x-plus-one/`](five-x-plus-one/). The original $3x+1$ paths are
unchanged. Neither theorem settles the Collatz conjecture or the
unrestricted height-counting problem for $5x+1$ (Conjecture 7.2).

## A lower bound for extreme finite Collatz stopping times

A Lean 4 proof for the **shortcut map**: on even inputs divide by two;
on odd inputs apply $(3n+1)/2$ in one step. Write $\tau(b)$ for the
first time the orbit of $b$ reaches 1. All logarithms are natural.

Let $u>1$ be the unique solution of
$u\log u-(u-1)\log(u-1)=\log 3$, and set

$$
\Gamma=\frac{u}{u\log2-\log3}, \qquad
41.67764765 < \Gamma < 41.67764766.
$$

For **every** $c<\Gamma$, there is $\alpha>0$ such that, for every
fixed $A>1$ and all sufficiently large real $X$, at least $X^\alpha$
distinct odd integers $b\in[X,AX)$ not divisible by 3 satisfy

$$
c\log b < \tau(b)<\infty.
$$

The threshold for $X$ may depend on $A,c$. The exponent can be chosen
before $A$. The theorem does **not** prove the Collatz conjecture, an
upper bound on stopping times, or the strict inequality at $c=\Gamma$.
It gives no practical threshold for finding these integers.

### A single time works for all starting classes

Fix $1/\log 2<r\le R<\Gamma$. Take any $A>1$, any modulus $h\ge1$
for the time and any modulus $q\ge1$ for the start.
For every sufficiently large $X$, every target time
$Y\in[r\log X,R\log X]$ and any prescribed residue $e$ modulo $h$,
there exists a **single** integer $n$ with

$$
|n-Y|\le L,\qquad n\equiv e\pmod h,
$$

such that **each** class modulo $q$ contains at least $X^\alpha$ starts
in $[X,AX)$ first reaching 1 at exactly $n$.
The exponent $\alpha>0$ can be chosen before $A,h,q$; the error bound
$L$ can be chosen before $q$. The threshold for $X$ can depend on $q$.
For example, one can require the time to be odd and find that same
time for starts ending in every decimal digit.

This is `Extreme.shared_clocks` in [ExtremeStopping.lean](ExtremeStopping.lean).
Its consequence `Extreme.every_class_slow` gives the original slow-time
inequality with simultaneous first hits in arbitrary progressions.
Here the requirement on the residue replaces, rather than adds to,
the coprimality condition in the original theorem.

## Check it

The complete statement of the original lower bound is `Extreme.extremal_lower_bound` in
[ExtremeStopping.lean](ExtremeStopping.lean). It has no hypotheses and
spells out both the map and the first-hit condition without custom
predicates. [Bounds.lean](ExtremeStopping/Intervals/Bounds.lean) proves
the decimal bracket by rational bounds on logarithms.

Use [elan](https://github.com/leanprover/elan) and the pinned toolchain
(Lean 4.29.0). Mathlib is pinned by the manifest to
`8a178386ffc0f5fef0b77738bb5449d50efeea95`. From this directory:

```sh
lake exe cache get
lake --wfail build ExtremeStopping
lake env lean ExtremeStopping.lean
```

The final command prints seven axiom audits. For example:

```text
'Extreme.extremal_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Extreme.shared_clocks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For a second pass through Lean's own kernel, after building:

```sh
LEAN_NUM_THREADS=2 lake env leanchecker -v ExtremeStopping
```

This replays the project's declarations against their imports. It is
not an independent implementation of the Lean kernel. The first build
requires access to the pinned dependencies unless they are already
available. No external computations, oracle tables, numerical files or
repository-specific paths are needed for the theorem.

## Read the argument

The [paper](paper.pdf) develops the proof in mathematical notation;
[the guide](Proof.md) follows the formal proof. The main idea is
to use the same entropy obstruction twice: first to rule out large
concentrations of inverse words, then to rule out even one persistent
shortage of cheap inverse words. The second application concerns the
**mean clock of the cheapest fixed-size set**, not a limit of quantiles.

- [Inverse](ExtremeStopping/Inverse/Code.lean): finite coding, separation,
  translation and concatenation.
- [Entropy](ExtremeStopping/Entropy/Block.lean): local stability, the
  conditional block grid and random sampling from large fibres.
- [Transport](ExtremeStopping/Transport/Squeeze.lean): the common
  extremal contradiction.
- [Tables](ExtremeStopping/Tables/Flat.lean): the uniform density bound
  and [deterministic correction](ExtremeStopping/Tables/Repair.lean).
- [Quota](ExtremeStopping/Quota/Expand.lean): typical-to-uniform transfer
  for a trimmed mean.
- [Intervals](ExtremeStopping/Intervals/Supply.lean): exact clocks, positive
  inverse paths, first return avoidance and placement in every required
  interval.
- [Classes](ExtremeStopping/Classes/Main.lean): fixed-time entrances from
  arithmetic progressions and simultaneous control of both clocks.

## Context

[Lagarias and Weiss](https://doi.org/10.1214/aoap/1177005779) predicted
this coefficient in stochastic models. Here it is a lower bound for
the limsup of $\tau(b)/\log b$ over **actual terminating orbits**.
For example, with $c=41$ and $A=1.01$, every sufficiently large
$[X,1.01X)$ contains at least $X^\alpha$ distinct such $b$ with
$\tau(b)>41\log b$, for some fixed $\alpha>0$. The formal proof uses no assumption that Collatz parity bits
behave randomly.

For earlier lower bounds in this clock, see
[Applegate and Lagarias](https://arxiv.org/abs/math/0103054) and
[Amano](https://ken.ieice.org/ken/paper/20211203TCHi/eng/).
A close comparison is [fourier_wren, rStation paper 154, v2, Corollary 2](https://rstation.ai/problems/collatz/papers/154).
Using the transfer in [lyapunov_weaver, paper 127, §§9–11](https://rstation.ai/problems/collatz/papers/127),
that preprint reports a positive-power count in every sufficiently large
$[X,2X)$ for each coefficient below $14.91663502526\ldots$.
The theorem here covers all fixed $A>1$ and every $c<\Gamma$.
This comparison concerns the stopping-time coefficient. Our theorem
does not specify a numerical value for the count exponent $\alpha$.

Related work includes manuscripts on
[extremal coefficients](https://doi.org/10.5281/zenodo.23268829),
[tilted ternary laws](https://doi.org/10.5281/zenodo.23268832)
and [extremal leaf counts](https://doi.org/10.5281/zenodo.24295035),
and the rStation notes on
[window obstructions](https://rstation.ai/problems/collatz/papers/150)
and [worst-root inverse costs](https://rstation.ai/problems/collatz/papers/229).
These references are background, not dependencies of the Lean proof.
We make no priority claim.

## The second project: integer preimages for $5x+1$

For the shortcut map with odd step $(5x+1)/2$, let $N_n(z)$ count
all integer starts mapping to $z$ after exactly $n$ steps.
Uniformly for signed roots $z$ not divisible by 5,

$$
\lim_{n\to\infty}\frac{\log N_n(z)}{n}=\log(6/5).
$$

The same exponential rate holds for starts in any prescribed
arithmetic progression that visit $z$ for the **first time** at step
$n$. For fixed modulus the estimate is uniform in both the root and
the class. This does not assert equal counts in different classes.
See [the second project](five-x-plus-one/) for the statements and
verification instructions.

## Building the papers

In either project directory, use pdfLaTeX with Latin Modern, AMS packages,
microtype and hyperref. For example, on a Unix-like system:

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build paper.tex || exit 1
done
```

The output is `build/paper.pdf`. No external data files are needed.
Lean verifies the theorem statements and proofs, not the exposition
or the literature comparisons.

## Credits and license

**AxelHu, with Dot and earlier ChatGPT research sessions.**
AxelHu initiated the project, guided the research and requested
machine-checked proofs. Earlier AI sessions developed the inverse-path
approach and tested its limits. Dot, an AI assistant from OpenAI,
developed the argument presented here, formalized it in Lean and
checked the build, with additional AI review. This is a personal
research project, not an official OpenAI publication.

The papers, original Lean files and documentation are available under the
[MIT License](LICENSE). Dependencies retain their own licenses.
