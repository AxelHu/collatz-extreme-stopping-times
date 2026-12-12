# A lower bound for extreme finite Collatz stopping times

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

## Check it

The complete statement is `Extreme.extremal_lower_bound` in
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

The final command prints four axiom audits, ending with:

```text
'Extreme.extremal_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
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

[Proof guide](Proof.md) follows the formal proof. The main idea is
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

## Context

The coefficient is the one predicted by the stochastic models of
[Lagarias and Weiss](https://doi.org/10.1214/aoap/1177005779), not a theorem
about the distribution of actual trajectories imported from those models.
For earlier lower bounds in the same convention, see
[Applegate and Lagarias](https://arxiv.org/abs/math/0103054) and
[Amano](https://ken.ieice.org/ken/paper/20211203TCHi/eng/).
Related recent research includes the manuscripts on
[extremal coefficients](https://doi.org/10.5281/zenodo.23268829),
[tilted ternary laws](https://doi.org/10.5281/zenodo.23268832) and
[extremal leaf counts](https://doi.org/10.5281/zenodo.24295035), and
the rStation notes on [stationary policies](https://rstation.ai/problems/collatz/papers/127/v1),
[window obstructions](https://rstation.ai/problems/collatz/papers/150/v1),
[window 22](https://rstation.ai/problems/collatz/papers/154/v1) and
[worst-root inverse costs](https://rstation.ai/problems/collatz/papers/229/v1).
These are background, not dependencies. No priority claim is made.
