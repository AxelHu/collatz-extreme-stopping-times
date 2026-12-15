# Proof guide: from a typical ternary residue to every one

The goal is a lower bound for *actual, finite* first hitting times. The
proof runs backwards from 1. A counting average over all targets is
easy; it says almost nothing about an exceptional target like 1. The
point of the proof is to overcome exactly that obstacle.

This guide gives the argument in asymptotic form. The [entry point](ExtremeStopping.lean)
and its imports use finite estimates throughout. In particular, “near”
below means that a tolerance can be chosen **after** fixing the block
width and the desired saving, but **before** choosing a sufficiently long
word. All logarithms are natural.

## 1. Inverse coding

A positive inverse gap of length $g$ takes a ternary unit $z$ to
$(2^g z-1)/3$ when integral. Use an auxiliary alphabet: each positive
integer is uniquely $2k+1+e$ with $e$ a bit. Its value is the clock
cost of the letter $(k,e)$. For a word $w$ of length $l$, write
$S(w)$ for the sum of these costs. Define

$$
D(\varnothing)=0,\qquad
D((k,e)w)=2^{S(w)+1+e}+3D(w).
$$

The word is *legal at* $x$ if

$$
2^{S(w)}(1+3x)\equiv D(w)+3^l\pmod{3^{l+1}}.
$$

This specifies exactly one $l$-trit residue. Digits are read low
first. For a legal prefix the suffix target at $x+3^l y$ is

$$
U_w(x)+2^{S(w)}y\pmod{3^n},\qquad
U_w(x)=\frac{2^{S(w)}(1+3x)-D(w)-3^l}{3^{l+1}}.
$$

Indeed $D(wv)=2^{S(v)}D(w)+3^l D(v)$. At fixed length and clock,
the shifts for distinct legal words are distinct if $2^{S(w)}\le3^n$:
$0\le D(w)<2^{S(w)}3^l$, and the bias and clock recover the word.
For instance, in the expansion of $D$ the powers of two have strictly
decreasing exponents with odd coefficients. Read the last exponent by
the 2-adic valuation, remove that term and continue. Successive exponent
differences determine the intervening $2k+1+e_{\rm previous}$, and the
total clock determines the remaining data. See
[Code](ExtremeStopping/Inverse/Code.lean) and
[Residue](ExtremeStopping/Inverse/Residue.lean).

## 2. One entropy obstruction

Consider scores on ternary strings, possibly indexed by a deterministic
table. A score is determined by the prefix seen so far, starts at zero
and increases by at most a fixed constant per trit. It may drop. Let
$a>0$ be a hypothetical limsup of maximal scores per trit, taking any
allowed lengths. Near-maximal here means **supported** on strings with
score at least $(a-o(1))n$, for one fixed table at each length.

Two properties together exclude this $a$.

1. **Saving.** For arbitrarily small $\epsilon>0$ choose a fixed block
   width $D$. For every history the positive part of the next $D$-trit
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
Write $Z=U+V$ in the cyclic group of order $3^n$. Then

$$
H(U\mid C)\ge\kappa n,\qquad I(U;V\mid C)=o(n),\qquad
H(Z\mid C)\le H(V\mid C)+o(n).
$$

The second estimate uses the log-cardinality loss, **not** independence.
For the third, $(C,V)$ recovers the input, so $H(V\mid C)\ge Rn-o(n)$.
See [Fibres](ExtremeStopping/Entropy/Fibres.lean) and
[Squeeze](ExtremeStopping/Transport/Squeeze.lean).

For each fixed $D$ these inequalities force a positive fraction
$\rho=\kappa/(8\log3)$ of $D$-trit blocks, averaged over positions and
histories on a suitable grid, to be arbitrarily close to uniform in $Z$.
Here a history includes $C$ and the strictly lower trits of **both**
addends. In more detail:

* Apply the chain rule on disjoint blocks including the end fragments.
  The sum of the local mutual informations of $U_i,V_i$ given their
  histories is at most $I(U;V\mid C)$. The sum of the local entropies
  of $V_i$ is at least $H(V\mid C)-I(U;V\mid C)$, and similarly for
  $U_i$. That of $Z_i$ is at most $H(Z\mid C)$.
* The carry is determined. At each history,
  $I(U_i;Z_i)=I(U_i;V_i)+H(Z_i)-H(V_i)$. Thus both nonnegative
  information losses sum to $o(n)$ on any fixed grid.
* The one-trit estimate for $U$ and averaging over offsets give a grid
  with positive density of first trits of $U_i$ having entropy at least
  $\kappa/4$. The two losses are small outside a negligible fraction.
  At zero losses the independent translates of the law of $V_i$ by the
  support of $U_i$ all agree. Two of the translations differ by a unit,
  which generates the entire cyclic group. The sum is uniform.
  Compactness on the finite alphabet gives the approximate conclusion.

See [Block](ExtremeStopping/Entropy/Block.lean) and
[Grid](ExtremeStopping/Entropy/Grid.lean). The fraction $\rho$ does
not deteriorate as the fixed width is increased. At those blocks the
expected increment therefore saves nearly $gD$; elsewhere it is capped.
The two end fragments cost $O(D)$. Taking $\epsilon$ small compared
with $\rho g$ contradicts near-maximality by telescoping, even with
negative increments discarded. This is the content of
[Price.detect](ExtremeStopping/Transport/Grid.lean).


## 3. Flatness, uniformly over tables

Fix a width $d$, a menu size $M\ge 3^d$ and a clock cap $L$ per menu.
A table is an arbitrary ordered sequence of menus, each consisting
of $M$ distinct words of length $d$, all of the same cost within
that menu. Concatenate one choice from each of the first $b$ menus.
Let $\rho_b(x)$ be the number of legal concatenations at $x$, divided
by $(M/3^d)^b$. This density has mean one. For $l=bd$,

$$
\rho_{b+m}(x+3^l y)=
\rho_b(x)\,\operatorname{avg}_{w}\rho'_m(U_w(x)+2^{S(w)}y),
$$

where the average is over legal low words, the prime means the tail
table and the product is zero for an empty fibre. The multiplier of $y$
is common to the low words. The identity also gives the mean $\rho_b(x)$
over uniform $y$.

Take as score at trit $j$ the quantity
$\log\max(1,\rho_{\lfloor j/d\rfloor})$. Suppose the limsup of maxima
per trit over **all** tables is $a>0$. For large $D=md$ the gain is at
most $(a+\epsilon)D$ by the displayed identity and the bound for a tail
table. The positive gain is bounded by the new density divided by the
larger of one and the old density, so its mean is at most one. If the
history ends inside a menu, conditioning on fewer than $d$ extra trits
can multiply the mean bound by at most $3^d$. The pointwise bound is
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

This [flatness bound](ExtremeStopping/Tables/Flat.lean) holds for fixed
$d,M,L$. In particular one may apply it separately to each output of an
adaptive choice of table. That is **not** a claim that a random output
conditioned on the selected table has the law of a fixed table.

## 4. A deterministic way to pay for repairs

Now take integers $s\ge d\ge2$ such that
$M=\binom{s-2}{d-2}>3^d$. Use all length-$d$, cost-$s$ words whose
first cost is one. An extra cost of $L_0=2\cdot3^d$ buys **any**
translation of the next $d$ trits. Add $2k$ to the first cost and
$2(3^d-k)$ to the second, with $0\le k<3^d$. By §1 the output residue
is translated by

$$
(4^{3^d-k}-1)/3 \pmod{3^d}.
$$

These shifts form a permutation since $v_3(4^j-1)=1+v_3(j)$ for
$j>0$. After a prefix of clock $S$, the difference between residuals
for two next blocks $i,j$ is $2^S(j-i)$, independent of the hidden
prefix word. Thus the **same** corrected menu realizes at $j$ exactly
the uncorrected extension count at $i$. Only this next block is
asserted to be corrected. See [Pay](ExtremeStopping/Tables/Pay.lean).

At a history of positive density let $f(i)$ be the next uncorrected
density divided by the current one. It has mean one over $N=3^d$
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
This is the [finite repair lemma](ExtremeStopping/Entropy/Repair.lean).

For a uniform target, run this rule successively, allowing a different
table on each path. Let $T_b$ be the resulting clock.
For fixed $H\ge L_0$, telescoping the conditional estimates gives

$$
\mathbb E[T_b-Hq\log\rho_b]\le b(s+H\tau).
$$

The clock cap per menu is $s+L_0$, independent of $H,\tau$.
See [Repair](ExtremeStopping/Tables/Repair.lean).

Fix $C\ge\max(11,s+L_0)$. At every target of length $l$ there are at
least $2^l$ legal words of clock at most $Cl$: at each trit choose an
odd cost from $1,3,5$ giving the desired digit, or add six to that cost.
Choose a large fixed integer $B_0$ and set $Q_l=2^{\lceil l/B_0\rceil}$.
Write $P_l$ for the **mean** clock of the cheapest $Q_l$ distinct
legal words subject to the cap $Cl$.

Let $h=\log(M/3^d)>0$. Choose $B_0$ so $\log Q_{bd}\le bh/2$ eventually,
and fix $H\ge L_0$ with $Cd\le Hh/2$. If the repaired fibre misses the
quota then $\log\rho_b<-bh/2$, so the penalty pays for the entire
fallback price $Cbd$. If it meets the quota, $P_{bd}\le T_b$. In both
cases $P_{bd}\le T_b-Hq\log\rho_b+Hq\log\max(1,\rho_b)$. By uniform
flatness the last term is $o(b)$ for fixed $\tau$, and $\tau$ was
arbitrary. Hence

$$
\limsup_{b\to\infty}\frac{\mathbb E P_{bd}}{bd}\le s/d .
$$

This is the [typical bound](ExtremeStopping/Quota/Typical.lean).

## 5. The exceptional-target problem

The quota is submultiplicative. Take the cheapest quota at $x$, use
the cheapest suffix quota at each residual, concatenate and keep the
cheapest $Q_{l+n}$ of these distinct words. Trimming cannot increase
the average, and the caps add. Thus

$$
P_{l+n}(x+3^l y)-P_l(x)\le
\operatorname{avg}_w P_n(U_w(x)+2^{S(w)}y).
$$

Suppose the limsup $a$ of maximal mean prices per trit is greater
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
Thus the [second expansion](ExtremeStopping/Quota/Expand.lean) holds.

By §2 we conclude $\sup_x P_l(x)\le(s/d+o(1))l$. For any fixed $v'>s/d$,
a fixed positive fraction of each quota has cost at most $v'l$, by
the elementary mean bound. We have an [exponential reserve](ExtremeStopping/Quota/Reserve.lean)
at **every** target, with a common length and cap. No assumption about
typicality of the residue representing 1 remains.

## 6. Exact clocks and genuine first hits

Put $G(t)=t\log t-(t-1)\log(t-1)$ and let $u>1$ solve $G(u)=\log3$.
This function increases on $t>1$, and $u>\log_2 3$.
Given $c<\Gamma$, choose $v>u$ so close that
$v/(v\log2-\log3)>c$. Choose $s,d$ as in §4 with $s/d<v'<v$:
$\log\binom{s-2}{d-2}/d$ tends to $G(t)$ when $s/d\to t\in(u,v)$.
See [Growth](ExtremeStopping/Intervals/Growth.lean); the
[decimal bounds](ExtremeStopping/Intervals/Bounds.lean) use rational
enclosures of logarithms.

For an odd positive unit $z$ choose $e_0\in\{0,1\}$ with
$2^{1+e_0}z=1+3x$. The legal word with letters $(k_i,e_i)$ gives
actual gaps $2k_i+1+e_{i-1}$, has total clock $S(w)+e_0-e_l$, and
leaves an odd positive unit. This follows by peeling off the congruence
one letter at a time. A single gap can be chosen in any six consecutive
positive times. Two gaps $i,j$ can fill any total $t\ge13$: require
$2^tz\equiv2^j+3\bmod9$ but not modulo 27. Among $i=1,\ldots,12$,
two choices six apart satisfy the first condition and at most one
also gives equality modulo 27.
See [Native](ExtremeStopping/Intervals/Native.lean) and
[Pad](ExtremeStopping/Intervals/Pad.lean).

Fix a large reserve length $l$, put $B=l+2$, and choose a common
integer $H$ with $H/B$ in a fixed closed subinterval of
$(\max(v',\log_2 3),v)$ of positive length. Two padding gaps can
extend each reserve word to clock $H$. There are more than $2(H+1)$
choices, so two agree in pre-padding clock and terminal bit. Distinct
words in this class give distinct pre-padding endpoints by §1, hence
distinct padded endpoints by forward determinism. Thus every odd
positive unit admits [two branches](ExtremeStopping/Intervals/Branch.lean)
of exactly $B$ gaps and clock $H$.

For $m$ large and $n=vm+O(1)$ choose
$p=\lfloor(m-3)/B\rfloor$ and $r=m-3-pB$. Go back from 1 by an
initial gap $q=\epsilon m+O(1)$ with small fixed $\epsilon>0$,
obtaining $(2^q-1)/3$. This is an odd positive unit, and the initial
segment first hits 1 at time $q$. Follow $p$ branching blocks,
$r$ short gaps, and two padding gaps to fill $n$ exactly. There is
room since $H/B<v$. A segment of $k$ gaps and clock $t$ from target
$z$ to inverse endpoint $b$ satisfies

$$
z-3^k\le 3^k b/2^t \le z.
$$

If $z>3^k$, every intermediate forward iterate before returning
to $z$ is at least $z/3^k>1$ (see [Segment](ExtremeStopping/Intervals/Segment.lean)).
The branching blocks have $2^H\ge3^B$, so the accumulated buffer
needed after the initial gap is at most $p3^B+3^{r+2}$, which the
initial exponential height exceeds. Consequently there are $2^p$
distinct starts of **first** hitting time $n$, all satisfying

$$
0\le 1-3^m b/2^n\le 2^{-q}(1+3(p3^B+3^{r+2}))=o(1).
$$

See [Slow](ExtremeStopping/Intervals/Slow.lean) and
[Supply](ExtremeStopping/Intervals/Supply.lean).

Finally the irrationality of $\log_2 3$ allows bounded adjustments
depending on $A$ so that $n\log2-m\log3$ lies strictly inside
$[\log X,\log(AX))$ with a fixed positive margin, while
$m=\log X/(v\log2-\log3)+O_A(1)$ and $n=vm+O_A(1)$.
Indeed one may round $m,n$ first, then add a bounded integer multiple
of a fixed lattice step with phase strictly between $0$ and $\log A/4$. The margin absorbs the preceding error.
Then $n/\log b\to v/(v\log2-\log3)>c$ and $2^p\ge X^\alpha$ for
a fixed $\alpha>0$ chosen before $A$. This
[placement step](ExtremeStopping/Intervals/Octave.lean) completes
the lower bound.

## 7. Prescribing the time and the starting residue

These two requirements can be separated. A
[fixed-time entrance](ExtremeStopping/Classes/Bridge.lean) gives, for
every modulus $q$, an integer $k$ and, for each class $c$, an integer
$d$ such that every positive $y$ not divisible by 3 lifts to a start
$x\equiv c\pmod q$ with

$$
T^k(x)=y,\qquad 3^d x\le 2^k y\le 3^d (x+2^k).
$$

The entrance time $k$ is fixed before the class, and $d$ before $y$.
For odd $q=3^\ell Q$, two equal-length words of the same odd count
have offsets differing by one modulo $Q$. Concatenation lets us
select the desired offset there. A fixed tail and two adjustable gaps
then lift the ternary congruence without changing either clock.
Prepending a step reduces the even-modulus case to one with one less
factor of two.

Fix $1/\log 2<r\le R<\Gamma$. Choose $v>u$ sufficiently close to $u$
that $R<v/(v\log2-\log3)$. Given a requested time
$Y\in[r\log X,R\log X]$, the real clocks

$$
t=(Y\log 2-\log X)/\log 3,\qquad Y
$$

have $t$ and $Y-vt$ both at least a fixed positive multiple of
$\log X$. [Bounded shifts](ExtremeStopping/Classes/Clocks.lean) place
the integer clocks $m,n$ within a bounded distance of $t,Y$, with
$n$ in the chosen time class and $n\log 2-m\log 3$ between
$\log X+(\log A)/4$ and $\log X+(\log A)/2$. This uses no information
about $q$.

For each starting class, use the
[one-sided supply](ExtremeStopping/Intervals/Supply.lean) of section 6
at $m-d,n-k$. The arbitrary extra time fits in the last two gaps.
Lift the resulting $y$ through the entrance. The interval margins
absorb the additive error $2^k$. For large $X$, we have $y>2$, so no
earlier hit of 1 during the entrance is possible. Distinct $y$ give
distinct $x$ since $T^k$ is a function. This proves
[the shared-clock theorem](ExtremeStopping/Classes/Main.lean) with one
exponent for the whole slope range and a threshold that may depend on
the starting modulus.
