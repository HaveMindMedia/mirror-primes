module

public import MirrorPrimesPattern.UnitCountingLaws
public import MirrorPrimesPattern.RatioTwoLine
public import MirrorPrimesPattern.TwoMirrors
public import MirrorPrimesPattern.TurnRoots
public import MirrorPrimesPattern.ManyTurns
public import MirrorPrimesPattern.HandOff
public import MirrorPrimesPattern.WallMirror
public import MirrorPrimesPattern.RuleHierarchy
public import MirrorPrimesPattern.TwoParts
public import MirrorPrimesPattern.NineCubes
public import MirrorPrimesPattern.TwoZero
public import MirrorPrimesPattern.TheSolve
public import MirrorPrimesPattern.UnifiedCode
public import MirrorPrimesPattern.PrimeHandOff
public import MirrorPrimesPattern.Gems
public import MirrorPrimesPattern.WallWalk
public import MirrorPrimesPattern.WallWalkSix
public import MirrorPrimesPattern.MidpointSeat
public import MirrorPrimesPattern.WalkSeating
public import MirrorPrimesPattern.LongHand
public import MirrorPrimesPattern.SeamHands
public import MirrorPrimesPattern.PairLaw
public import MirrorPrimesPattern.SignedHands
public import MirrorPrimesPattern.Upgrades
public import MirrorPrimesPattern.ExactLaws
public import MirrorPrimesPattern.WallFormula
public import MirrorPrimesPattern.WallAnyWidth
public import MirrorPrimesPattern.ClaimsA
public import MirrorPrimesPattern.ClaimsB
public import MirrorPrimesPattern.DigitMirror
public import MirrorPrimesPattern.Periodicity
public import MirrorPrimesPattern.PeriodicityNesting
public import MirrorPrimesPattern.PeriodicityGaps
public import MirrorPrimesPattern.HandDigits
public import MirrorPrimesPattern.SelfProvingSeat
public import MirrorPrimesPattern.SplitLattice
public import MirrorPrimesPattern.HandLine
public import MirrorPrimesPattern.HandWave
public import MirrorPrimesPattern.HandLadderMean
public import MirrorPrimesPattern.MirrorClocks
public import MirrorPrimesPattern.CombLayer
public import MirrorPrimesPattern.GapLaw
public import MirrorPrimesPattern.RungMean
public import MirrorPrimesPattern.HandOffShare
public import MirrorPrimesPattern.SeamMirror

@[expose] public section

/-!
# Mirror numbers, all (tUrUq, Turaq Rayn-McLean, 11-26-2026)

One library for every Lean theorem behind the paper "1 x 1 = 2 and 0/0 = 1" (v5.1).
Each earlier project is one module in its own namespace, proofs unchanged; two new modules
(UnifiedCode, PrimeHandOff) close the checked-to-N claims that are general exact statements;
`Gems` (11-27-2026) proves the PySR gems G1 (two-point law), G2 (block sums) and G4 (gap-class balance).
`WallWalk` (11-27-2026): the wall walk names exactly the primes, for every n. `Upgrades` (11-27-2026): checked
claims proven for every n. `ExactLaws` (11-27-2026): exact laws found by PySR, then proven.
-/
