# Proof

## 1. The problem and the theorem

A building has *n* ≥ 2 floors. On every floor *i* one person waits who wants to go to floor *n* + 1 − *i*. An elevator with *c* ≥ 1 places starts on floor 1. Nobody leaves it before reaching their own floor. Entering and leaving is free, and the elevator may stop anywhere at the end. We count the floors travelled. For odd *n* the middle person is already at home.

Write ⌊*n*/2⌋ = *Qc* + *r* with 1 ≤ *r* ≤ *c*. (So *Q* = ⌊(*n* − 2)/(2*c*)⌋.)

**Theorem.** The smallest number of floors travelled is

    D(n, c) = 2(Q + 1)(n − 1 − Qc) + X,   where X = 0 if Q = 0, and X = (Q − 1)c + min(c, 2r) if Q ≥ 1.

**Corollary.** If *n* ≥ 2*c* + 2 and *c* ≤ 2(⌊*n*/2⌋ − *c*), then D(*n*, *c*) = 2*n* − 2 + *c* + D(*n* − 2*c*, *c*). For *c* = 2 this covers every *n* ≥ 6, and for *c* = 3, 4 every *n* > 2*c* + 3. These are the recursions conjectured by M. F. Hasler in OEIS A162762, A162763 and A162764.

**For every *c* ≥ 5 the same recursion fails at *n* = 2*c* + 4.** There ⌊*n*/2⌋ = *c* + 2, so *Q* = 1 and *r* = 2, and the theorem gives

    D(2c + 4, c) = 4(c + 3) + min(c, 4) = 4c + 16.

With D(4, *c*) = 6 the recursion would give 2*n* − 2 + *c* + D(4, *c*) = (4*c* + 6) + *c* + 6 = 5*c* + 12. This is larger by *c* − 4 > 0. With 14 floors and 5 places it would give 37, but D(14, 5) = 36.

## 2. Words

The **rank** of a person is the smaller of their starting floor and their destination. Ranks go from 1 to *h* = ⌊*n*/2⌋. Each rank has one person going up and one going down.

An **edge** is the space between two neighbouring floors. The left edge of rank *m* lies between the floors *m* and *m* + 1. The right edge of rank *m* is its mirror image, between *n* − *m* and *n* − *m* + 1. (For even *n* and *m* = *h* they are the same edge, the **centre**.) I say left for low and right for high.

    floor   1   2   3   4   5   6   7   8        n = 8
    edge      1   2   3   4   3   2   1          rank of each edge

Exactly the people of ranks 1, …, *m* have to cross an edge of rank *m*: *m* people upwards and *m* downwards. Let *u* and *d* be the numbers of times the elevator crosses an edge upwards and downwards. Then *cu* ≥ *m* and *cd* ≥ *m*, so *u*, *d* ≥ ⌈*m*/*c*⌉. The **extra** of an edge is *u* + *d* − 2⌈*m*/*c*⌉ ≥ 0. The edge is **tight** if its extra is 0.

**Zone** *q* consists of the ranks (*q* − 1)*c* + 1, …, *qc*, for *q* = 1, …, *Q*. There ⌈*m*/*c*⌉ = *q*. The remaining ranks *Qc* + 1, …, *Qc* + *r* form the **rest**, where ⌈*m*/*c*⌉ = *Q* + 1.

Adding 2⌈*m*/*c*⌉ over all edges gives exactly 2(*Q* + 1)(*n* − 1 − *Qc*): for each *q* = 0, …, *Q* there are *n* − 1 − 2*qc* edges of rank more than *qc*, and 2 Σ (*n* − 1 − 2*qc*) = 2(*Q* + 1)(*n* − 1) − 2*cQ*(*Q* + 1). So **the travelled distance is this number plus the sum of all extras**, and for the lower bound we must show

    sum of all extras ≥ X.

If the elevator ends on floor *e*, then *u* − *d* is 1 on the edges below *e* and 0 on the edges above it. Hence if an edge is tight, then *u* = *d* on it and on every edge to its right, and all these edges have an even extra.

## 3. The key lemma

**Lemma.** Let 1 ≤ *q* ≤ *Q*, let *k* = *qc* − *s* with *s* ≥ 0 and 2*s* < *c*, and suppose that both edges of rank *k* are tight. Then every edge of rank *qc* + *t* with *t* ≥ 1 is crossed upwards *u* times with

    s · (u − q) ≥ t.

In particular *s* ≥ 1, and if *t* > *s* then *u* ≥ *q* + 2.

*Proof.* Let *a* and *b* be the left and the right edge of rank *k*. Each is crossed *q* times upwards and *q* times downwards. Call the people of rank at most *k* **outer** and the others **inner**. The *k* outer people going up have to cross *a* and *b* upwards, and there are only *qc* = *k* + *s* places in the *q* crossings. So:

(1) At each upward crossing of *a*, or of *b*, count the places not taken by an outer person going up. The sum over all upward crossings of *a* is at most *s*, and so is the sum for *b*. The same holds downwards with the outer people going down.

*The elevator does not turn back.* Suppose it enters the middle part through *a* and leaves it through *a* again, without crossing *b*. When it enters, at least *c* − *s* outer people going up are inside, by (1). They cannot leave, as their floors lie beyond *b*. When it goes out through *a*, at least *c* − *s* outer people going down are inside, by (1). Together 2(*c* − *s*) ≤ *c*, which contradicts 2*s* < *c*. The same argument excludes entering and leaving through *b*. So each visit to the middle part is either a **right visit** (in through *a*, out through *b*) or a **left visit** (in through *b*, out through *a*). As *u* = *d* on *a*, the elevator ends to the left of *a*, and there are exactly *q* right visits and *q* left visits.

*Free places.* During a whole right visit no outer person enters or leaves. If *f* places were not taken by outer people going up when the visit began, inner people have at most *f* places during that visit. Here *f* ≤ *s*, and the sum of *f* over all right visits is at most *s*. In the same way at most *s* places are free for inner people during any left visit.

*Counting.* Take an edge *j* of rank *qc* + *t*. The inner people of ranks *k* + 1, …, *qc* + *t* who go up must cross it upwards. There are *s* + *t* of them. A right visit crosses *j* upwards once more often than downwards. Set aside one upward crossing for each right visit: these *q* crossings together carry at most *s* inner people. Each of the other *u* − *q* upward crossings, in right or left visits, carries at most *s*. Hence *s* + *t* ≤ *s* + *s*(*u* − *q*), which is the inequality. As *q* ≤ *Q*, there is an edge of rank *qc* + 1. For it *t* = 1, so *s* ≥ 1. If *t* > *s*, then *u* − *q* > 1. ∎

The elevator may go back and forth in the middle as often as it likes, also with people inside. The lemma says what this costs.

## 4. Fewer floors are not enough

If *Q* = 0 then *X* = 0 and there is nothing to show. Let *Q* ≥ 1 and take a zone *q*. Look at the ranks *qc* − *s* for *s* = 0, …, *c* − 1.

**Case A.** For no *s* are both edges of this rank tight. Then the zone has extra at least *c*.

**Case B.** Otherwise take the smallest such *s*. On the *s* ranks *qc* − *s* + 1, …, *qc* one of the two edges is not tight. These edges lie to the right of a tight edge, so their extras are even. The zone has extra at least 2*s*. If 2*s* ≥ *c*, this is at least *c* again.

So a zone with extra less than *c* has an *s* with 2*s* < *c* as in the lemma and extra at least 2*s*. Call it a **cheap** zone.

*After a cheap zone q < Q comes a rich zone.* For *t* = *s* + 1, …, *c* both edges of rank *qc* + *t* have *u* ≥ *q* + 2 by the lemma, and *d* = *u*. As ⌈(*qc* + *t*)/*c*⌉ = *q* + 1, each has extra at least 2. Zone *q* + 1 does not contain the centre, so it has extra at least 4(*c* − *s*) > 2*c*. This is enough for *c* in zone *q* and *c* in zone *q* + 1. As zone *q* + 1 is not cheap, no rich zone is used twice.

*If zone Q is cheap.* For *t* = *s* + 1, …, *r* the edges of rank *Qc* + *t* have extra at least 2 each. There is at least one edge for each such *t*, so the rest has extra at least 2(*r* − *s*) if *s* < *r*. Zone *Q* and the rest together have extra at least 2*s* + 2 max(*r* − *s*, 0) ≥ 2*r*.

So the zones 1, …, *Q* − 1 contribute at least *c* each, and zone *Q* with the rest contributes at least min(*c*, 2*r*). (If zone *Q* − 1 is cheap, zone *Q* is rich, and its extra of more than 2*c* counts *c* for each of the two.) The sum of all extras is at least (*Q* − 1)*c* + min(*c*, 2*r*) = *X*. ∎

## 5. A schedule that reaches the formula

Suppose the people of ranks 1, …, *p* are at home, all others wait, and the elevator is on floor *p* + 1. At the start *p* = 0.

**Round trip.** Go from floor *p* + 1 up to floor *n* − *p* with the next *a* ≤ *c* people going up, picking them up on the way. Go back down to floor *p* + 1 with the *a* people of the same ranks going down. This costs 2(*n* − 1 − 2*p*).

- *Q* = 0: one round trip with *a* = *r* finishes.
- *Q* ≥ 2, or *Q* = 1 and 2*r* ≥ *c*: make a round trip with *a* = *c*, then climb *c* floors, and continue with *p* + *c*. This costs 2(*n* − 1 − 2*p*) + *c*. What remains is the same problem with *n* − 2*c* floors and *Q* − 1.
- *Q* = 1 and 2*r* < *c*: four rides.
  1. Up with the ranks *p* + 1, …, *p* + *c* − *r* and *p* + *c* + 1, …, *p* + *c* + *r*, as far as floor *n* − *p* − *c*. The second group is delivered on the way, the first stays inside.
  2. Down to floor *p* + *c* − *r* + 1 with the *r* innermost people going down, together with the first group.
  3. Up to floor *n* − *p*, collecting the ranks *p* + *c* − *r* + 1, …, *p* + *c*, which were left out in ride 1. Now *c* people are inside.
  4. Down to floor *p* + 1 with the *c* people of ranks *p* + 1, …, *p* + *c* going down.

  With *N* = *n* − 1 − 2*p* the rides cost (*N* − *c*) + (*N* − 2*c* + *r*) + (*N* − *c* + *r*) + *N* = 4(*N* − *c*) + 2*r*.

Adding up gives the formula. For *Q* ≥ 1 write *N* = *n* − 1 − 2*p*. The step in the second case is right because

    2N + c + 2Q(N − 2c − (Q − 1)c) = 2(Q + 1)(N − Qc) + c,

and the last term *c* is what *X* grows by from *Q* − 1 to *Q* (for *Q* = 1 this uses min(*c*, 2*r*) = *c*). The Corollary is this step with *p* = 0. There *n* ≥ 2*c* + 2 means *Q* ≥ 1. If *Q* = 1 then ⌊*n*/2⌋ − *c* = *r*, so its condition is 2*r* ≥ *c*. If *Q* ≥ 2 the condition always holds, because ⌊*n*/2⌋ − *c* > *c*. ∎

## 6. The proof in Lean

The folder `lean` contains the theorem, the general recursion, Hasler's conjecture and its failure for *c* ≥ 5 for Lean 4. Floors and people are numbered from 0 there. The Lean proof follows this text, except that the lemma is proved as an invariant: an inequality that stays true after every single move of the elevator (`Track.key` in `lean/Elevator/Lower.lean`).

| Here | Lean |
|---|---|
| Theorem | `elevator` |
| Corollary, as a statement about the formula | `recursion` |
| Hasler's conjecture for *c* = 2, 3, 4, as a statement about the smallest numbers | `hasler_true` |
| The recursion fails for every *c* ≥ 5 | `recursion_fails` |
| Lemma in Section 3 | `Track.key`, `Track.extra` |
| Section 4 | `zone`, `count`, `lower` |
| Section 5 | `Reach.round`, `Reach.four`, `plan` |
