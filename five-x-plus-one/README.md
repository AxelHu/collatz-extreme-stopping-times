# Growth of the integer $5x+1$ preimage tree

For $x\in\mathbb Z$, set $T(x)=x/2$ when $x$ is even and
$T(x)=(5x+1)/2$ when $x$ is odd. One application of **either** branch
costs one step. Write $N_n(z)$ for the number of integers $x$ for which
$T^n(x)=z$.

**Theorem.** Uniformly for $z\in\mathbb Z$ with $5\nmid z$,

$$
N_n(z)=\exp\bigl(n\log(6/5)+o(n)\bigr).
$$

In particular the limit of $(\log N_n(z))/n$ exists and is
$\log(6/5)$. This gives the assertion in Kontorovich and Lagarias,
[*Stochastic Models for the 3x+1 and 5x+1 Problems*](https://arxiv.org/pdf/0910.1944#page=43),
Conjecture 7.1, equations (7.9), (7.11) and (7.13). No priority claim
is intended.

## What is counted

* The depth is **exactly** $n$. Revisits to the root are allowed.
  Leaves divisible by five are included. This is not the average of the
  pruned trees in (7.12).
* The root may be positive or negative, even or odd, and may vary with
  $n$. If $5\mid z$ the displayed formula is not asserted: the only
  preimage at depth $n$ is $2^n z$.
* Counting by starting height is a different problem (Conjecture 7.2).
  We make no claim about typical forward divergence, the existence of
  divergent positive trajectories, or convergence of the $3x+1$ map.

## Verification

[FiveTree.lean](FiveTree.lean) contains both theorem statements.
`Five.uniform_fibres` gives a finite set with the exact membership
equivalence and both exponential bounds, with one threshold for all
eligible roots. `Five.growth_limit` states the limit directly, for
every sequence of such roots. The [proof guide](Proof.md) explains
the argument and links to the modules.

Use Lean 4.29.0, with the Mathlib commit pinned in
[lake-manifest.json](lake-manifest.json). From this directory:

```sh
lake exe cache get
lake --wfail build FiveTree
lake env lean FiveTree.lean
lake env leanchecker -v FiveTree
```

The four axiom reports at the entry point list only standard Lean
axioms: propositional extensionality, classical choice and quotient
soundness. The last command replays project declarations using Lean's
own kernel and assumes imported dependencies. It is not a second
independent kernel implementation.

Related work on $3x+1$ includes preprints on
[extremal leaf counts](https://doi.org/10.5281/zenodo.24295035) and
[worst-root inverse costs](https://rstation.ai/problems/collatz/papers/229).
These references are context, not dependencies of the Lean proof.

## Credits and license

AxelHu, with Dot and earlier ChatGPT research sessions. The proof
and formalization were developed with substantial AI assistance,
reusing the finite-entropy argument in the
[extreme stopping-times project](https://github.com/AxelHu/collatz-extreme-stopping-times).
AxelHu initiated the project and requested machine verification. Dot,
an AI assistant from OpenAI, adapted the argument, developed the
weighted upper bound and signed exact-depth bridge, and prepared and
checked the Lean proof. This is a personal research project, not an
OpenAI publication. See [MIT license](LICENSE); dependencies retain
their own licenses.
