# Proof guide: from the mean to every root, in both directions

Write $a_*=\log(6/5)$. We prove that the growth rate of the full
integer inverse tree is $a_*$ at every root coprime to five. Averaging
a tree over all roots cannot, on its own, exclude an exceptional root.
The proof deals with **both** exceptional directions: too few paths
of bounded cost (§§3–5), and too many (§6). The first estimate uses
quotas of legal words; the second uses a geometric tilt. Both use the
same finite entropy obstruction (§2). Section 7 returns to signed integers
and exact depths. Section 8 gives the additional first-hit and
progression results. See also the [standalone paper](paper.pdf).

This guide gives the argument in asymptotic form. The
[entry point](FiveTree.lean) and its imports use finite estimates.
Tolerances can be chosen after fixing a block width and the desired
saving, before choosing a sufficiently long word. All logarithms
are natural.

## 1. Inverse coding

A positive inverse gap of length $g$ takes a base-five unit $z$ to
$(2^g z-1)/5$ when integral. Use an auxiliary alphabet: each positive
integer is uniquely $4k+1+e$ with $e\in\{0,1,2,3\}$. Its value is the clock
cost of the letter $(k,e)$. For a word $w$ of length $l$, write
$S(w)$ for the sum of these costs. Define

$$
D(\varnothing)=0,\qquad
D((k,e)w)=2^{S(w)+1+e}+5D(w).
$$

The word is *legal at* $x$ if

$$
2^{S(w)}(1+5x)\equiv D(w)+5^l\pmod{5^{l+1}}.
$$

This specifies exactly one $l$-digit residue. Digits are read low
first. For a legal prefix the suffix target at $x+5^l y$ is

$$
U_w(x)+2^{S(w)}y\pmod{5^n},\qquad
U_w(x)=\frac{2^{S(w)}(1+5x)-D(w)-5^l}{5^{l+1}}.
$$

Indeed $D(wv)=2^{S(v)}D(w)+5^l D(v)$. At fixed length and clock,
the shifts for distinct legal words are distinct if $2^{S(w)}\le5^n$:
$0\le D(w)<2^{S(w)}5^l$, and the bias and clock recover the word.
For instance, in the expansion of $D$ the powers of two have strictly
decreasing exponents with odd coefficients. Read the last exponent by
the 2-adic valuation, remove that term and continue. Successive exponent
differences determine the intervening $4k+1+e_{\rm previous}$, and the
total clock determines the remaining data. See
[Code](FiveTree/Inverse/Code.lean) and
[Residue](FiveTree/Inverse/Residue.lean).

## 2. One entropy obstruction

Consider scores on base-five strings, possibly indexed by a deterministic
table. A score is determined by the prefix seen so far, starts at zero
and increases by at most a fixed constant per digit. It may drop. Let
$a>0$ be a hypothetical limsup of maximal scores per digit, taking any
allowed lengths. Near-maximal here means **supported** on strings with
score at least $(a-o(1))n$, for one fixed table at each length.

Two properties together exclude this $a$.

1. **Saving.** For arbitrarily small $\epsilon>0$ choose a fixed block
   width $D$. For every history the positive part of the next $D$-digit
   score increment is at most $(a+\epsilon)D$, and its mean over a
   uniform block is at most $(a-g)D$, for some fixed $g>0$.
2. **Expansion.** Split any sufficiently long near-maximal string at a
   proportional cut into low $x$ of length $l$ and high $y$ of length $n$,
   with $l\le n=O(l)$. The low part is near-maximal. After revealing an
   extra label of $o(n)$ bits, the high part is transformed injectively
   into $V$. There is a set of at least $\exp(\kappa n)$ shifts, $\kappa>0$
   fixed, whose sums with $V$ are all near-maximal for a fixed high table.
   This set lies in a menu determined by $x$ and the label, at a loss
   of only $o(n)$ in log cardinality. The retained subset may depend on
   the **whole** string.

To see why, maximize the entropy rate $R$ of near-maximal inputs. This
uses just a supremum over distributions with a decreasing tolerance
and increasing minimum length. Along an attaining subsequence the
full entropy is $R(l+n)+o(n)$, while low and high near-maximal laws have
entropy at most $Rl+o(n)$ and $Rn+o(n)$ respectively. Let $C$ consist
of $x$ and the label. Choose $U$ uniformly from the retained shifts.
Write $Z=U+V$ in the cyclic group of order $5^n$. Then

$$
H(U\mid C)\ge\kappa n,\qquad I(U;V\mid C)=o(n),\qquad
H(Z\mid C)\le H(V\mid C)+o(n).
$$

The second estimate uses the log-cardinality loss, **not** independence.
For the third, $(C,V)$ recovers the input, so $H(V\mid C)\ge Rn-o(n)$.
See [Fibres](FiveTree/Entropy/Fibres.lean) and
[Squeeze](FiveTree/Transport/Squeeze.lean).

For each fixed $D$ these inequalities force a positive fraction
$\rho=\kappa/(8\log5)$ of $D$-digit blocks, averaged over positions and
histories on a suitable grid, to be arbitrarily close to uniform in $Z$.
Here a history includes $C$ and the strictly lower digits of **both**
addends. In more detail:

* Apply the chain rule on disjoint blocks including the end fragments.
  The sum of the local mutual informations of $U_i,V_i$ given their
  histories is at most $I(U;V\mid C)$. The sum of the local entropies
  of $V_i$ is at least $H(V\mid C)-I(U;V\mid C)$, and similarly for
  $U_i$. That of $Z_i$ is at most $H(Z\mid C)$.
* The carry is determined. At each history,
  $I(U_i;Z_i)=I(U_i;V_i)+H(Z_i)-H(V_i)$. Thus both nonnegative
  information losses sum to $o(n)$ on any fixed grid.
* The one-digit estimate for $U$ and averaging over offsets give a grid
  with positive density of first digits of $U_i$ having entropy at least
  $\kappa/4$. The two losses are small outside a negligible fraction.
  At zero losses the independent translates of the law of $V_i$ by the
  support of $U_i$ all agree. Two of the translations differ by a unit,
  which generates the entire cyclic group. The sum is uniform.
  Compactness on the finite alphabet gives the approximate conclusion.

See [Block](FiveTree/Entropy/Block.lean) and
[Grid](FiveTree/Entropy/Grid.lean). The fraction $\rho$ does
not deteriorate as the fixed width is increased. At those blocks the
expected increment therefore saves nearly $gD$; elsewhere it is capped.
The two end fragments cost $O(D)$. Taking $\epsilon$ small compared
with $\rho g$ contradicts near-maximality by telescoping, even with
negative increments discarded. This is the content of
[Price.detect](FiveTree/Transport/Grid.lean).


## 3. Flatness, uniformly over tables

Fix a width $d$, a menu size $M\ge 5^d$ and a clock cap $L$ per menu.
A table is an arbitrary ordered sequence of menus, each consisting
of $M$ distinct words of length $d$, all of the same cost within
that menu. Concatenate one choice from each of the first $b$ menus.
Let $\rho_b(x)$ be the number of legal concatenations at $x$, divided
by $(M/5^d)^b$. This density has mean one. For $l=bd$,

$$
\rho_{b+m}(x+5^l y)=
\rho_b(x)\,\operatorname{avg}_{w}\rho'_m(U_w(x)+2^{S(w)}y),
$$

where the average is over legal low words, the prime means the tail
table and the product is zero for an empty fibre. The multiplier of $y$
is common to the low words. The identity also gives the mean $\rho_b(x)$
over uniform $y$.

Take as score at digit $j$ the quantity
$\log\max(1,\rho_{\lfloor j/d\rfloor})$. Suppose the limsup of maxima
per digit over **all** tables is $a>0$. For large $D=md$ the gain is at
most $(a+\epsilon)D$ by the displayed identity and the bound for a tail
table. The positive gain is bounded by the new density divided by the
larger of one and the old density, so its mean is at most one. If the
history ends inside a menu, conditioning on fewer than $d$ extra digits
can multiply the mean bound by at most $5^d$. The pointwise bound is
unchanged. This gives the saving.

Split at a menu boundary with tail length $n=md$ large enough that
$n\ge Lb$, with both parts still proportional to the full length.
If the full score is near its maximum, the prefix density is
$\exp(al+o(n))$. Its fibre has at least that many elements. The average
tail density in the identity is at least $\exp(an-o(n))$, while each
term is at most $\exp(an+o(n))$. Thus a fraction $\exp(-o(n))$ of the
terms are near-maximal (take a slightly larger tolerance). The shifts
are distinct by §1. This gives the expansion, with no label needed.
Section 2 excludes $a>0$, proving

$$
\sup_{\text{tables},\,x}\log\max(1,\rho_b(x))=o(b).
$$

This [flatness bound](FiveTree/Tables/Flat.lean) holds for fixed
$d,M,L$. In particular one may apply it separately to each output of an
adaptive choice of table. That is **not** a claim that a random output
conditioned on the selected table has the law of a fixed table.

## 4. A deterministic way to pay for repairs

Now take integers $s\ge d\ge2$ such that
$M=\binom{s-2}{d-2}>5^d$. Use all length-$d$, cost-$s$ words whose
first cost is one. An extra cost of $L_0=4\cdot5^d$ buys **any**
translation of the next $d$ digits. Add $4k$ to the first cost and
$4(5^d-k)$ to the second, with $0\le k<5^d$. By §1 the output residue
is translated by

$$
(16^{5^d-k}-1)/5 \pmod{5^d}.
$$

These shifts form a permutation since $v_5(16^j-1)=1+v_5(j)$ for
$j>0$. After a prefix of clock $S$, the difference between residuals
for two next blocks $i,j$ is $2^S(j-i)$, independent of the hidden
prefix word. Thus the **same** corrected menu realizes at $j$ exactly
the uncorrected extension count at $i$. Only this next block is
asserted to be corrected. See [Pay](FiveTree/Tables/Pay.lean).

At a history of positive density let $f(i)$ be the next uncorrected
density divided by the current one. It has mean one over $N=5^d$
blocks. For any $\tau>0$, set
$\kappa=\min(1/(2N),\tau/(4N^2))$, $q=2/\kappa$.
One can choose a source block $g(j)$ for each desired $j$ so that
$f(g(j))>0$ and

$$
\operatorname{avg}_j
\left({\bf1}_{g(j)\ne j}-q\log f(g(j))\right)\le\tau.
$$

Indeed if some value is at least $1+\kappa$, use that source always;
$q\log(1+\kappa)\ge1$. Otherwise leave all blocks alone: now
$|f-1|\le N\kappa\le1/2$ and
$\log f\ge f-1-2(N\kappa)^2$.
This is the [finite repair lemma](FiveTree/Entropy/Repair.lean).

For a uniform target, run this rule successively, allowing a different
table on each path. Let $T_b$ be the resulting clock.
For fixed $H\ge L_0$, telescoping the conditional estimates gives

$$
\mathbb E[T_b-Hq\log\rho_b]\le b(s+H\tau).
$$

The clock cap per menu is $s+L_0$, independent of $H,\tau$.
See [Repair](FiveTree/Tables/Repair.lean).

To set the scale, fix an integer $B\ge1$, and let
$\lambda=6a_* B/(B+1)<\log4$. For large $D$, take $d=D+2$,
$s=6D+2$, $M=\binom{6D}{D}$. The mode of the binomial expansion of
$(1+5)^{6D}$ gives $6^{6D}\le(6D+1)5^{5D}M$. Thus $s/d<6$ but
$h=\log(M/5^d)>\lambda d$ for sufficiently large $D$.
See [Growth](FiveTree/Quota/Growth.lean).

Fix $C\ge\max(77,s+L_0)$ and set $Q_l=\lceil\exp(\lambda l)\rceil$.
Every target of length $l$ has at least $4^l\ge Q_l$ legal words
of clock at most $Cl$. At each digit there are four legal letters
$(c+5i,0)$ with $0\le i<4$ and a suitable $0\le c<5$;
see [Cheap](FiveTree/Quota/Cheap.lean). Write $P_l$ for the **mean**
clock of the cheapest $Q_l$ distinct legal words subject to this cap.

Let $\sigma=(h-\lambda d)/2$. Eventually $\log Q_{bd}\le b(h-\sigma)$.
Take $H\ge L_0$ with $Cd\le H\sigma$. If the repaired fibre misses
the quota then $\log\rho_b<-b\sigma$, so the penalty pays for the entire
fallback price $Cbd$. If it meets the quota, $P_{bd}\le T_b$. In both
cases $P_{bd}\le T_b-Hq\log\rho_b+Hq\log\max(1,\rho_b)$. By uniform
flatness the last term is $o(b)$ for fixed $\tau$, and $\tau$ was
arbitrary. Hence

$$
\limsup_{b\to\infty}\frac{\mathbb E P_{bd}}{bd}\le s/d .
$$

This is the [typical bound](FiveTree/Quota/Typical.lean).

## 5. The exceptional-target problem

The quota is submultiplicative. Take the cheapest quota at $x$, use
the cheapest suffix quota at each residual, concatenate and keep the
cheapest $Q_{l+n}$ of these distinct words. Trimming cannot increase
the average, and the caps add. Thus

$$
P_{l+n}(x+5^l y)-P_l(x)\le
\operatorname{avg}_w P_n(U_w(x)+2^{S(w)}y).
$$

Suppose the limsup $a$ of maximal mean prices per digit is greater
than $s/d$. Every summand on the right is at most $(a+o(1))n$, and
averaging over uniform $y$ gives the unconditional mean at length $n$,
since each multiplier is invertible. Taking $n$ a large multiple of $d$
gives the saving by §4, including for the positive part of the gain.
The one-step gain is bounded by $C$.

Split near-maximal targets with $n\ge Cl$ at a proportional cut.
The low score must be near-maximal and at least half the $Q_l$ residual
scores must be near-maximal with a suitably enlarged tolerance.
Select a common clock among the latter, losing at most a further
factor $Cl+1$. This clock is the extra label in §2. The shifts are
distinct by §1. They form an exponentially large set, and the log loss
relative to the menu of low shifts at that clock is only $O(\log l)$.
Thus the [second expansion](FiveTree/Quota/Expand.lean) holds.

By §2 we conclude $\sup_x P_l(x)\le(s/d+o(1))l$. Choose $s/d<u<6$.
Eventually at least a fraction $(6-u)/6$ of each quota has cost at
most $6l$, by the elementary mean bound. Since $\lambda$ can approach
$6a_*$ from below, for any $r<6a_*$ we get at least $\exp(rl)$ such
words at **every** target once $l$ is large.
See [Reserve](FiveTree/Quota/Reserve.lean) and
[Lower](FiveTree/Quota/Lower.lean).

## 6. A geometric upper bound

Set $t=5/6$. Limit the cost of *each letter* to an arbitrary integer
$k$. Write $\mu_k(l,x)$ for the sum of $t^{S(w)}$ over legal words
of length $l$ at $x$ under this restriction. The unrestricted sum
over all words, legal or not, is at most $5^l$ by the geometric series.
Each word is legal at exactly one residue, so the mean over $x$ is at
most one. By §1 we have the [disintegration](FiveTree/Weighted/Disintegrate.lean)

$$
\mu_k(l+n,x+5^l y)=
\sum_w t^{S(w)}\mu_k(n,U_w(x)+2^{S(w)}y),
$$

where the sum runs over legal prefixes. Take as score
$\log\max(1,\mu_k)$ and suppose the limsup of its maxima per digit
over all $k$ is $a>0$. The gain is bounded by the maximum score at
the increment length; the positive gain has mean at most one over
uniform $y$ by the same ratio estimate as in §3. Thus we have the
[saving](FiveTree/Weighted/Saving.lean).

Split at a proportional cut with $64l\le n=O(l)$. Set $P=al$,
$Q=an$ and $R=\epsilon n$ for small fixed $\epsilon>0$. At a
near-maximal input the whole mass is at least $\exp(P+Q-2R)$, while
prefix and suffix masses are at most $\exp(P+R)$ and $\exp(Q+R)$.
The weight of prefixes with $S>64l$ sums to at most
$(10/11)^{64l}11^l\le1$, by comparison with the geometric series
at $11/12$. Assume $20R\le P$ and $2(64l+1)\le\exp R$. The discarded
prefixes contribute at most half the whole mass. Some common clock
$c\le64l$ therefore contributes at least $\exp(P+Q-3R)$.

For the set $W$ of legal prefixes of that clock, this implies
$|W|\ge\exp(P-4R)$ and an average suffix mass at least $\exp(Q-4R)$,
since $|W|t^c\le\exp(P+R)$. By the cap on each summand a fraction
at least $\exp(-10R)$ has suffix mass at least $\exp(Q-8R)$. This
also forces near-maximal prefix mass. The clock label costs only
$O(\log l)$ bits. The shifts are distinct by §1 and we have the
[expansion](FiveTree/Weighted/Flat.lean), using the
[common-clock estimate](FiveTree/Weighted/Clock.lean).

Section 2 now gives [uniform flatness](FiveTree/Weighted/Flat.lean):
for every $\epsilon>0$ and all sufficiently large $l$, we have
$\mu_k(l,x)\le\exp(\epsilon l)$ for **all** $k,x$. For $l\le n$
each word of total cost at most $n$ occurs at cutoff $k=n$ with
weight at least $t^n$. Using the trivial bound $5^l$ for bounded $l$,
we obtain at most $\exp((a_*+\epsilon)n)$ such words at each target,
uniformly in $l\le n$ for large $n$.
See [Bound](FiveTree/Weighted/Bound.lean).

## 7. Back to exact-depth fibres

For $5\nmid z$ choose $e\in\{0,1,2,3\}$ such that
$2^{1+e}z\equiv1\bmod5$. For a word of length $l$ and integers
$k,r\ge0$, consider

$$
\begin{aligned}
n&=r+4k+S(w)+1+e,\\
2^n z&=5^{l+1}y+2^r\bigl(2^{4k}D(w)+5^l\bigr).
\end{aligned}
$$

An integral solution gives $T^n(y)=z$. For $r>0$ the input $y$ is
even: halve it and reduce $r$ by one. For $r=0$ it is odd. If the
word ends in $(j,f)$, applying $T$ removes that letter and replaces
$(k,r)$ by $(j,4k+f)$. With an empty word and $r=0$, only one odd
step followed by $4k+e$ halvings remains. Conversely every iterate with at
least one odd step admits such a representation: prepend an even
step by increasing $r$; prepend an odd step by appending
$(k,r\bmod4)$ and replacing $(k,r)$ by $(\lfloor r/4\rfloor,0)$.
For the first odd step encountered backwards, divide the preceding
number of doublings by four to get $k,e$. The all-even path gives
$y=2^nz$. These arguments also work for negative integers; see
[Path](FiveTree/Tree/Path.lean) and [Verify](FiveTree/Tree/Verify.lean).

Cancelling $2^{r+4k}$ modulo $5^{l+1}$ shows that a word in the display
is legal at $x=((2^{1+e}z-1)/5)\bmod 5^l$: indeed
$2^{4k}5^l\equiv 5^l\bmod 5^{l+1}$. Conversely legality gives an
integer $y$ for the indicated choices of $k,r$ and corresponding $n$.
See [Root](FiveTree/Tree/Root.lean).

For the lower bound set $l=\lfloor(n-4)/6\rfloor$ and take the words
of §5. With $k=r=0$ each gives an odd endpoint of cost $S(w)+1+e\le n$.
Double the endpoint to make up the missing steps. The resulting starts
are distinct: equal starts force equal amounts of padding by parity,
so the clocks and biases agree, and §1 recovers the word. This yields
the exponent at least $a_*$ uniformly; see [Many](FiveTree/Tree/Many.lean).

For the upper bound use the full cover above. The tuple $(e,k,r,l)$
has at most $4(n+1)^3$ possibilities, and for each tuple the word has
clock at most $n$ and determines $y$. The bound of §6, multiplied by
this polynomial and increased by one for the all-even path, gives
the exponent at most $a_*$; see [Few](FiveTree/Tree/Few.lean).
This proves the [two uniform estimates and the limit](FiveTree.lean).

## 8. Pruning, first hits and a fixed arithmetic progression

For a unit root let $U_n,J_n$ count its unit starts at depth $n$
without and with the first-hit condition, respectively. Doubling
injects unit starts into the next level; for first hits it can fail
only when the doubled start itself is the root. Each node has one
even predecessor, and an odd predecessor only at a unit. Thus
$N_{j+1}\le N_j+U_j$ and $J_j\le J_{j+1}+1$. Classifying unit starts
by their first visit to the root gives

$$
N_n\le (n+1)U_n\le(n+1)^2(J_n+n).
$$

A root divisible by five has only the all-even branch. See
[First](FiveTree/Tree/First.lean).

For any positive modulus $m$ there is a common time $k=k(m)$ for
reaching **every** unit $y$ from **every** class $c\bmod m$.
A [route](FiveTree/Tree/Route.lean) with parameters $(s,d,b)$
guarantees that an integer solution of $2^sy=5^dx+b$ follows $s$
actual steps to $y$. For $m=5^\ell q$, $\gcd(q,10)=1$, take a
common period $h\ge2$ for $2,5\bmod q$. Two routes of length $2h$
with $h$ odd steps can be chosen whose offsets differ by
$2^h\equiv1\bmod q$. Repeat $q$ blocks and append $h$ fixed odd
steps: the resulting offset $w$ can be prescribed modulo $q$ while
its low $h$ base-five digits are fixed
([RouteControl](FiveTree/Tree/RouteControl.lean)).

For this route of length $s$ with $d$ odd steps, append two odd
gaps $j,K-j$, each starting with an odd step. To impose
$x\equiv c\bmod m$ it suffices to have

$$
2^{s+j}\equiv 2^{s+K}y-5^{d+2}c-5\cdot 2^s-25w
\pmod{5^{d+2+\ell}q}.
$$

Take $K$ sufficiently large, depending only on $m$. First match the
low $h+1$ digits using that two generates the units modulo powers of
five. Then choose $w$ to match modulo $q$. Finally increase $j$ by
a multiple of $4h$ to match the longer power of five: equation
$v_5(16^u-1)=1+v_5(u)$ and the Chinese remainder theorem ensure this
is possible even if $5\mid h$. The lift needs only a bounded increase,
so $0<j<K$. See [UnitPower](FiveTree/Tree/UnitPower.lean),
[RefinePower](FiveTree/Tree/RefinePower.lean) and
[OddBridge](FiveTree/Tree/OddBridge.lean). A bridge for $5m$ gives
one for $2m$ by prepending one step, taking the start even or odd
according to $c$.

Let $F_n$ count first hits in the prescribed class. Among the $J_n$
unit first hits discard the at most $k+1$ points in the first $k$
steps of the root's own orbit, including the root. Every other point
has a distinct preimage in the prescribed class at the common time
$k$, and an earlier visit to the root is impossible. Hence
$J_n\le F_{n+k}+k+1$. The upper bound $F_{n+k}\le N_{n+k}$ and the
two polynomial comparisons prove the rate. See
[Bridge](FiveTree/Tree/Bridge.lean), [Transfer](FiveTree/Tree/Transfer.lean)
and [the entry point](FiveTree.lean).
