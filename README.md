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
