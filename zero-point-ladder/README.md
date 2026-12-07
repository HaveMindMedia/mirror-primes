# The prime law of the zero-point ladder

Turaq Rayn-McLean (Jason Weldon Ray)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24883054.svg)](https://doi.org/10.5281/zenodo.24883054)

**DOI: [10.5281/zenodo.24883054](https://doi.org/10.5281/zenodo.24883054)** · published 5 December 2026

## The object

The **zero-point ladder** is the seeded quadratic recurrence

```
W_0 = 1,   W_1 = 5   (seeded),   W_{k+1} = W_k (2 W_k + 1)   for k >= 1
```

giving `1, 5, 55, 6105, 74548155, ...`. The seed `W_1 = 5` is not the recurrence applied to `W_0`,
which would give `3`; it is the zero point's own ratio `2*2+1`. The recurrence is therefore
autonomous only from `k = 1`, and that distinction is load-bearing throughout.

Its **ratios** are `r_k = W_{k+1}/W_k = 2 W_k + 1` for `k >= 1`: `11, 111, 12211, 149096311, ...`

The **pulse** of an integer `q` is the sequence `W_k mod q`. It **dies** if it reaches `0`, that is
if `q` divides some term, and otherwise it **beats**.

## The result

The ladder is defined by a recurrence on its *terms*. Its *ratios* were never given a recurrence,
and they satisfy one anyway:

```
r_{k+1} = r_k^2 - r_k + 1
```

Reading that polynomial as the sixth cyclotomic polynomial converts the recurrence into a
constraint on primes, and yields:

- the ratios are **pairwise coprime**, so each prime occurs at one seat at most;
- every ratio from the third on is **congruent to 1 modulo 6**;
- every prime dividing a term is **3, 5, 11, or congruent to 1 modulo 6**;
- and in particular **every prime congruent to 5 modulo 6, other than 5 and 11, divides no term of
  the ladder**. Half of all primes, settled by one cyclotomic step.

The converse of the third statement is **false**. A finite *beating certificate* (a residue set
holding the first pulse value, closed under `x -> x(2x+1)`, omitting zero) proves it for
**19, 31, 61, 67 and 73**, all of which are `1 mod 6`. The pulse of `61` is a two-cycle,
`5 -> 55 -> 5`, because `6105 = 61*100 + 5`.

A further theorem: **each seat contributes a prime that occurs at no other seat**, so distinct
seats carry distinct primes and no bound on the seats exhausts the supply.

## Formalization

Every numbered result in the paper is machine-checked in **Lean 4** against **mathlib
v4.36.0-rc2**, with no `sorry`, `admit`, `axiom` or `native_decide` in any file.

| file | contents |
|---|---|
| `lean/LadderPrimes.lean` | the ladder, the ratio recurrence, pairwise coprimality, the mod-6 lock |
| `lean/Cyclotomic6.lean` | the polynomial lemma, proved from the order of an element in a finite field |
| `lean/LadderBeats.lean` | the supply corollary and the prime law |
| `lean/LadderUnit.lean` | one prime per seat, and that distinct seats never share one |
| `lean/LadderWitness.lean` | the beating certificate and the five witnesses |

Axiom dependencies are the three standard to mathlib (`propext`, `Classical.choice`, `Quot.sound`);
`LadderPrimes.lean` does not use `Classical.choice`. The `axioms-*.txt` files record them as printed
by Lean.

To build: `cd lean && lake update && lake build`.

## What is the ladder's and what is imported

The objects are the ladder's: the seeded recurrence and its seed, the ratios, the pulse, the notions
of seat, occurrence and entry seat, and the die-or-beat division of the primes. The results are
statements about those objects.

Two standard items are used as tools: the lemma about `x^2 - x + 1` (proved in full rather than
cited, because no criterion for `-3` being a square was available in the formalization library), and
one pigeonhole argument. Neither is a source of the ladder's structure.

## Licence

Paper and proofs: CC BY 4.0.

```
Rayn-McLean, T. (2026). The prime law of the zero-point ladder.
Zenodo. https://doi.org/10.5281/zenodo.24883054
```

## A note on vocabulary

The Lean sources call the ratios *radices* and the terms *weights*, which is the ladder's working
vocabulary; the paper says *ratios* and *terms*. `ratio_self_generates` is the subtractive form the
paper prints, and `radix_phi6` is the same identity stated additively, because natural-number
subtraction truncates.

## How little the tools carry

Of the paper's nine theorems, **six use neither standard tool**: the ratio recurrence, pairwise
coprimality, the mod-6 lock, the beating certificate, the five witnesses, and one prime per seat.
The polynomial lemma enters only at the supply corollary and, through it, the prime law. The
pigeonhole argument enters only at the decidability theorem. Nothing about cyclotomic polynomials
is used beyond the name: the lemma's proof needs only `(x+1)(x^2-x+1) = x^3+1`.

---

# Second paper: a seat form for the Gaussian and Eisenstein Mersenne norms

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24888574.svg)](https://doi.org/10.5281/zenodo.24888574)

**DOI: [10.5281/zenodo.24888574](https://doi.org/10.5281/zenodo.24888574)** · published 6 December 2026
· `paper/seat-form_v1.0_12-06-2026.pdf`

## Seat form

A number `N` is in **seat form** with respect to a construction when that construction presents
`N - 1 = F * C` with every prime divisor of `F` known without search, and `F^2 > N`. The squared
inequality is the hypothesis of Pocklington's criterion (1914); what seat form adds is that `F` must
be **delivered by the construction** rather than recovered from `N`. Where `F` is a power of two the
deciding test is **Proth's (1878)**: one modular exponentiation, no factoring, no chain.

## The result

In `Z[i]` the rational prime 2 is not prime, since `2 = -i(1+i)^2`, so the analogue of a Mersenne
number is `(1+i)^n - 1`. Writing `m = (n-1)/2` and `w = 2^m`, its norm is

```
N = 2w^2 - 2w + 1   (n = 1,7 mod 8)        = w^2 + (w-1)^2
N = 2w^2 + 2w + 1   (n = 3,5 mod 8)        = w^2 + (w+1)^2
```

a sum of two **consecutive** squares. And at both signs,

```
N - 1 = 2^(m+1) * (2^m -+ 1)      cofactor odd, so 2^(m+1) is the FULL two-part
N     < (2^(m+1))^2               so it clears the boundary
```

**Every Gaussian Mersenne norm is in seat form, for every exponent, at both signs.** Proved in Lean,
not computed on a range. This places them in the same class as the rational seats `k*2^n + 1`: each
construction supplies a two-part large enough to certify, and neither was built to.

## The cyclotomic placement

`N + 1 = 2*Phi_6(w)` at the minus sign and `2*Phi_3(w)` at the plus. An identity of that shape is
available for any doubled monic quadratic, so the algebra is generic. **The target is not: there are
exactly three monic quadratic cyclotomic polynomials**, since `deg Phi_n = phi(n)` and `phi(n) = 2`
only at `n = 3, 4, 6`. The construction lands on two of them, which carries a divisor constraint to
the successor: every odd prime factor of `(N+1)/2` is 3 or `1 mod 6` at the minus sign, 3 or
`1 mod 3` at the plus. Checked to `n = 59`, no violation.

## And what the Gaussian side cannot give

`2w^2 - 2w + 1` has discriminant `-4`; `Phi_6` has `-3`. Discriminant scales by a square under
substitution over Q, and `4/3` is not a rational square, so **no substitution connects them**. One
ring over it does: `(1-omega)^n - 1` in `Z[omega]`, where 3 ramifies, has norm `3z^2 -+ 3z + 1`, which
**is** in the `Phi_6` class, with the verified witness

```
3z^2 - 3z + 1 = (2z-1)^2 - (2z-1)z + z^2 = N((2z-1) + z*omega)
```

## Three-digit faces

`2^m - 1 = y^2 + y + 1` holds, for `m <= 130`, only at `m` in `{1,2,3,5,13}`. So among the Mersenne
primes with exponent up to 127, exactly `3, 7, 31, 8191` wear a three-digit face, and the feet of
8191 are 90 and `91 = 7 * 13`. The unbounded form is Ramanujan-Nagell (Nagell 1948) and needs
class-number-one arithmetic in `Z[(1+sqrt(-7))/2]`; the bounded form above needs none, because the
witness is forced: if `x*x = n` then `x = floor(sqrt n)`, so each exponent is one computation. There
is no congruence obstruction to `x^2 + 7 = 2^k` at any of 8, 16, 32, 64, 3, 5, 7, 9, 11, 13, 17, 19,
23, which is why the unbounded statement needs more than a congruence.

## An exact operation on the seat readings

Complement each digit of a `w`-digit `k` and reverse. Then for every width, the image is `-k mod 9`;
and it is `+k mod 11` for even width, `9 - k mod 11` for odd. Two-line proofs from the digit sum and
the alternating sum of `10^w - 1`, and verified exhaustively over every value at every width 1 to 7.
The map is **not** an endomorphism of the odd residues and does **not** act on
`(k mod 7, k mod 13, k mod 19)`; it is exact on 9 and 11, and those are not among the three.

## Formalization

`lean/GaussianSeat.lean`, `lean/FaceBridge.lean`, `lean/RamanujanNagellBounded.lean`, against mathlib
`v4.36.0-rc2`. Every headline theorem has axiom dependency `[propext, Classical.choice, Quot.sound]`
and nothing else: no `sorryAx`, no project axiom.

The finite check behind the face result was tested for vacuity: removing `k = 15` from its conclusion
makes the statement false, since `181^2 + 7 = 2^15`, and the proof then fails at exactly that case and
nowhere else.

## What is excluded

Stated in full in Section 9 of the paper. In short: no parity criterion for `[1 = -1]` (the drafted
argument is circular, its premise asserting `1 != -1`), no characteristic-two reading of it (the ring
statement is correct but is about a different object), no ranking of candidates by heuristic density,
and no claim that any specific large candidate is prime. Two earlier verdicts in this project were
reached on statistical thresholds and have been retracted; one inverted on correction of its null.
**No verdict in this paper rests on a statistical threshold.**

## Credit

The seat framing, the requirement that a construction supply its own factored part, the zero-point
ladder and its `Phi_6` step, and the three-digit face question are the author's. **Proth's criterion
(1878) is Proth's** and is what decides a seat whose factored part is a power of two. Pocklington's
criterion (1914) is Pocklington's and is the general form. Ramanujan-Nagell is Nagell's (1948) and is
used only in the bounded form proved here.
