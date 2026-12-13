# From modular turns to the Farey helix, 2019–2023

**Robin Miller (hypatiaa) · Early work leading to FVLT**  
Historical note recorded December 12, 2026

On Robin Miller’s 2019 drawing, the numbers 55, 103 and 115 share a ray. One is prime. The other two are composite. What puts them together is the position they reach after a whole number of turns.

That distinction between **how far around** and **how many times around** gives a way to read the drawings that followed. In 2022 Miller built a three-dimensional construction in GeoGebra. The complex exponential formula came in 2023. The order matters because the geometry was already available to explore before Miller wrote that formula.

## 2019 · Counting turns by hand

The sheet headed “MOD 12” identifies the number as $y$, the turn count as $x$, and the remainder as $b$. With twelve positions per turn, the handwritten rule becomes

$$
y=12x+b.
$$

Three examples in the lower right show exactly what the drawing preserves.

| Number | Full turns | Remainder | Factorization |
|---|---:|---:|---|
| 55 | 4 | 7 | $5\times11$ |
| 103 | 8 | 7 | Prime |
| 115 | 9 | 7 | $5\times23$ |

Move from 103 to 115 and the turn count increases by one. The direction stays fixed. The marks for primes and the handwritten products let the reader compare numbers along that same direction.

The four rays carry residues $1,5,7,11$, the classes coprime to 12. Every prime greater than 3 lies on one of them. The examples on the 7 ray show why the converse fails.

## 2022 · Building in three dimensions

Miller recalls beginning in GeoGebra with **“the 6 version.”** The two views shared with this account show a later construction titled *farey sequence helix*, credited to **hypatiaa**. They show the work that followed the first model. The phrase “the 6 version” is retained here without assigning a meaning to the 6.

The oblique view shows two purple points labeled $(1,0,0)$ and $(1,0,1)$. Look straight down the vertical axis and they occupy the same spot. A full turn has carried the path back to its starting direction, one unit higher.

The yellow points make the half-turn visible. The path begins at radius $1/2$ on the positive horizontal axis, crosses to $(-1/2,0,1/2)$, then returns to the positive side at height 1. In the axial view, the yellow path collapses to a diameter. The blue triangle remains visible inside it.

### A reconstruction from the labels

One coordinate rule consistent with these views is

$$
H(p,q)=\left(
\frac{\cos(2\pi p/q)}{q},
\frac{\sin(2\pi p/q)}{q},
\frac pq
\right),\qquad q>0,\quad 0\le p\le q.
$$

This is a reconstruction from the screenshots. The original GeoGebra definitions would be needed to confirm the rule and which pairs Miller plotted.

Under this rule, $p/q$ determines the height and the fraction of a turn, while $q$ sets the radius. A useful test is to compare $1/2$ with $2/4$. If both are plotted, they share a height and direction but sit at radii $1/2$ and $1/4$. The model can therefore distinguish two representations of the same rational number. A Farey sequence in the usual sense keeps only the reduced fraction.

The same example shows where the phase period can shorten. The phase advances by $e^{2\pi i p/q}$ at each step, so it first returns after $q/\gcd(p,q)$ steps. Both $1/2$ and $2/4$ advance by a half-turn and return after two steps. In the reconstructed helix their different radii still record the displayed denominators, 2 and 4.

## 2023 · Writing the rotation as an exponential

Miller dates the factorial-based complex exponential formula to 2023. In the later recording, the controls include *Spin pi*, *Factorial − Naturals*, *Turns* and *Steps*. The displayed expressions for the two points can be written together as

$$
z_j=\bigl(n_6(n_1!-n_7)\bigr)^\alpha
\exp\!\left(\frac{i\pi k_j s}{n_3}\right),
\qquad j\in\{1,2\}.
$$

At the opening setting, the radius is $4!+1=25$. The blue and red coordinates agree, to the displayed precision, with

$$
25e^{\pm18\pi i/25}\approx -15.9356\pm19.2628i.
$$

The two points have the same radius and opposite angles. In the recording, their traces mirror each other across the real axis.

### Why Miller needed the container

Miller identifies $n_3$ as **the container**. Miller needed to keep track of the whole wheel even when a path returned to its starting point after visiting only some of the positions. Reducing a fraction preserves the motion but can erase the size of the wheel on which it took place.

Consider the 35-tooth Vernier. Start at tooth 0 and advance five teeth at a time. The path visits $0,5,10,15,20,25,30$ and returns to 0. Seen only as directions, those seven stops are indistinguishable from single steps around a seven-tooth wheel, since

$$
e^{2\pi i\,5/35}=e^{2\pi i\,1/7}.
$$

Now start at tooth 1. The same step visits $1,6,11,16,21,26,31$. Starting at 2, 3 and 4 gives three more disjoint paths. **The 35 positions split into five cycles of seven positions each.** The reduced phase tells us the length of one cycle. Keeping the container tells us how many such cycles fit in the wheel.

For a wheel with $N$ positions and an integer step $a$, the first return occurs at the smallest positive $T$ for which $N$ divides $aT$. Write $d=\gcd(N,a)$. Dividing both $N$ and $a$ by $d$ leaves coprime integers, so the first return takes exactly $N/d$ steps. Thus

$$
T=\frac{N}{\gcd(N,a)},\qquad
d=\frac{N}{T},\qquad
N=\underbrace{d}_{\text{number of cycles}}
  \times\underbrace{T}_{\text{positions per cycle}}.
$$

Knowing $N=35$ and observing $T=7$ recovers the factor $35/7=5$ that disappeared when the fraction was reduced. A step of one on the same wheel visits all 35 teeth and gives only $35=1\times35$. A single return therefore reveals a nontrivial factor precisely when $1<T<N$. The factors need not be prime.

#### Reading the step in the 2023 formula

The displayed formula measures angles in units of $\pi$. For a fixed $k_j$ and successive integer values of $s$, the phase advances by $k_j/(2n_3)$ of a full turn per step. When $n_3$ is a positive integer and $k_j=2a$ for an integer $a$, the multiplier is

$$
\exp\!\left(\frac{i\pi k_j}{n_3}\right)
=\exp\!\left(\frac{2\pi i a}{n_3}\right).
$$

Here the wheel has $N=n_3$ positions, so the Vernier example corresponds to $n_3=35$ and $k_j=10$. For odd integer $k_j$, the step falls between whole teeth. Counting half-teeth gives $2n_3$ positions and a phase period of $2n_3/\gcd(2n_3,k_j)$. In that case the cycle count factors $2n_3$ directly, and the extra factor of two comes from the angular convention.

### Where the transcendental quantities enter

The opening pair gives a useful surprise. The angles $\pm18\pi/25$ are transcendental, yet **both plotted points have algebraic coordinates**. For either sign, put $u=e^{\pm18\pi i/25}$. Then

$$
u^{25}=e^{\pm18\pi i}=1,\qquad z=25u,\qquad z^{25}=25^{25}.
$$

In fact $u$ has order 25 because $\gcd(9,25)=1$. If this phase is used as the step, it visits every position on a 25-position wheel. Its return alone reveals no proper factor of 25. The radius supplies a different record of the arithmetic, since $25=5^2$.

#### Constants, functions and their values

Write $B=n_6(n_1!-n_7)$ and $r=k_js/n_3$. Assume $n_1$ is a nonnegative integer, the other numbered controls are integers, $n_3>0$ and $B>0$. Use a real exponent $\alpha$ and the positive real power for the radius. These assumptions specify the case being analyzed. The screenshots alone do not determine every permitted slider value.

| Quantity | What can be concluded |
|---|---|
| $i$ and the factorial base $B$ | Both are algebraic. The imaginary unit satisfies $i^2+1=0$, and $B$ is an integer. |
| $\pi$, $i\pi$ and $e$ | All three are transcendental. Multiplying $\pi$ by $i$ preserves transcendence. The number $e=\exp(1)$ is the base of the exponential. Its appearance does not imply that every exponential value is transcendental. |
| $\pi r$ and $i\pi r$ | Both are transcendental for nonzero algebraic $r$. At $r=0$ both vanish. |
| $\exp$, $\sin$ and $\cos$ | These are transcendental functions. At rational multiples of $\pi$ the sine and cosine values are algebraic, as is $\exp(i\pi r)$ for rational $r$. |
| $\log B$ and $B^\alpha$ | The real logarithm is transcendental for $B>1$. Nevertheless $B^\alpha$ is algebraic for rational $\alpha$. When $B=1$ the logarithm is zero and the radius is one. |

Hermite–Lindemann says that the exponential of any nonzero algebraic number is transcendental. This gives the transcendence of $e$ directly. Read in reverse, $e^{i\pi}=-1$ forces $i\pi$ to be transcendental, and dividing by $i$ gives the same conclusion for $\pi$.

To see why the helix coordinates are algebraic, let $u=e^{2\pi i p/q}$ for integers $p,q$ with $q>0$. Since $u^q=1$, both $u$ and $u^{-1}$ are algebraic. The identities

$$
\cos(2\pi p/q)=\frac{u+u^{-1}}2,\qquad
\sin(2\pi p/q)=\frac{u-u^{-1}}{2i}
$$

give algebraic planar coordinates after division by $q$. The height $p/q$ is rational. The same argument applies to the 2023 phase when $r=a/b$ with integers $a,b$ and $b>0$, since $(e^{i\pi r})^{2b}=1$.

#### What changes when a control is irrational?

- For algebraic irrational $\alpha$ and integer $B>1$, the radius $B^\alpha$ is transcendental. With rational $r$, the point is then transcendental as a complex number.
- For algebraic irrational $r$, the phase $e^{i\pi r}$ is a value of $(-1)^r$ and is transcendental. With a nonzero algebraic radius the point is transcendental. For any irrational $r$, repeating that phase has no finite return.
- A transcendental input alone does not settle the output. For example, $2^{\log 3/\log 2}=3$. The exponent is irrational by unique factorization and must be transcendental by Gelfond–Schneider. When both radius and phase vary, classify them separately. A nonzero complex number with algebraic coordinates necessarily has algebraic modulus and algebraic normalized phase.

#### What the logarithm retains

For a chosen real angle, the construction can be written as a complex exponential of a sum. For positive integer $B$, let $v_p(B)$ count the copies of the prime $p$ in $B$. Then

$$
L_j=\alpha\log B+i\pi r
=\alpha\sum_{p\mid B}v_p(B)\log p+i\pi r,
\qquad z_j=\exp(L_j).
$$

Here the sum runs over primes. Each $\log p$ is transcendental, since its exponential is algebraic and different from one. The coefficients before scaling by $\alpha$ record the complete prime factorization of $B$. Extracting those coefficients from the integer uses ordinary factorization. The identity alone gives no shortcut for finding them from a decimal approximation.

For the displayed pair one choice of logarithms is

$$
L_\pm=2\log 5\ \pm\ \frac{18}{25}i\pi.
$$

The average of these lifts is $2\log 5$, and their difference is $(36/25)i\pi$. Both lifts are transcendental. Adding $2m\pi i$ for any integer $m$ gives the same point, so a chosen lift can retain turns that the plotted point loses. Even a lift with the exact angle cannot distinguish $5/35$ from $1/7$. **The original container must be kept separately.** It records the size of the wheel, while the prime coefficients record the factorization of the radial base. These two integers need not coincide.

For rational controls the arithmetic also explains why the logarithmic coefficients are unique once a lift is fixed. In a rational linear relation among $i\pi$ and real prime logarithms, the imaginary part forces the coefficient of $i\pi$ to vanish. Clear denominators in the remaining relation and exponentiate. Unique prime factorization forces every remaining coefficient to vanish. This proves rational linear independence.

The transcendence statements here use the [Hermite–Lindemann theorem](https://mathworld.wolfram.com/Hermite-LindemannTheorem.html) and the [Gelfond–Schneider theorem](https://mathworld.wolfram.com/GelfondsTheorem.html). Individual transcendence does not establish joint algebraic independence. No Schanuel hypothesis or upstream Lean result is needed for these calculations.

## Looking back from FVLT

The three constructions give different answers to a practical question. **What information survives when a path returns to the same direction?**

In the 2019 sketch, the written quotient counts completed turns. In the 2022 helix, height separates points that coincide when viewed from above. In the 2023 expression, adding a full turn to the angle leaves the exponential unchanged. Recovering the turn count from that point alone would require additional information.

The connection to Fourier analysis is clearest in the axial view. In the reconstructed model, multiplying the planar coordinate by $q$ gives $q(x+iy)=e^{2\pi i p/q}$. At fixed $q$, successive steps multiply the point by the same root of unity. That is the operation behind the regular polygons visible from above.

## Source record

Miller supplied the dates and sequence of development. The images and recording document the constructions. Miller identified $n_3$ as the container. The coordinate reconstruction, Vernier comparison, cycle counts, transcendence analysis and Fourier interpretation are retrospective.

- [2019 handwritten modular drawing](https://chatgpt.com/library?file_id=libfile_fde3_f-875b2d90ea1881919c037142f79ce06b_4e743242a4688191b314123c79422b24&account_id=personal)
- GeoGebra, *farey sequence helix*, hypatiaa — [first screenshot](https://chatgpt.com/library?file_id=libfile_fde3_f-d112072a76a881919abb411249b93833_4e743242a4688191b314123c79422b24&account_id=personal) and [second screenshot](https://chatgpt.com/library?file_id=libfile_fde3_f-120147fef64c8191878d2ddda063b05d_4e743242a4688191b314123c79422b24&account_id=personal)
- [GeoGebra recording of the factorial construction](https://chatgpt.com/library?file_id=libfile_fde3_f-85f6ea2f26e08191a93cb8bb82d47734_4e743242a4688191b314123c79422b24&account_id=personal) — blue formula at 00:16 and red formula at 00:20
