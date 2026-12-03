# Four same-sense cuts at exact depth three and opposite tail ranks one

**OBSTRUCTION AND AUDIT.** Even with all seven local rises strictly
between the secondary slopes and only one rising slope in either
outer tail, a single same-gap order can admit **four** successful
insertions of the distinguished label, all in the same sense.

Use ten labeled rises in this cyclic order:

~~~text
(8,18), (-34,12), (10,18), (-16,14), (-1,15),
(-74,17), (90,16), (-19,12), (3,17), (30,12).
~~~

Set $L=(40,-10), U=(-43,-10), u=(6,-131)$, so the list closes.
Every rise exceeds 10. Only rise 5 lies below the slope of $L$ and
only rise 6 above that of $U$, in zero-based indexing. Depth is
three: give $L$ rise 5 and a middle rise, give $U$ rise 6 and
another middle rise, and give $u$ two remaining rises straddling
its slope $-6/131$. For example take rising pairs $(5,0),(6,2),(1,8)$
in that order. These disjoint triples strictly enclose the origin.

Start each residual word at rise 0. Test the four shapes near the
gap immediately following it. The table gives all passing cut slots,
numbering a slot by the zero-based position of its successor before
inserting $u$. Signs denote traversal senses, positive for left-odd.

| start of residual word | passing slots and signs |
|---|---|
| $R_0,U,L,R_1$ | none |
| $R_0,L,U,R_1$ | $0^-,1^-,2^-,3^-$ |
| $R_0,U,R_1,L$ | $1^-,8^+$ |
| $R_0,L,R_1,U$ | $2^-,8^+$ |

All four rows continue with $R_2,\ldots,R_9$. Thus the total is
exactly eight across these four placements. The same-gap pair has
counts $0,4$; the zero is important for any proposed local budget.
The middle-sector test alone cannot give two per image even in this
angularly sparse case.

For reproduction, enumerate the 12 rotations of each row preceded
by $u$. Sum integer step vectors to vertices. Reject adjacent
collinear backtracking and any meeting of two nonadjacent closed
segments (overlapping coordinate boxes and both products of opposite
side orientations nonpositive). On survivors take the sign of the
shoelace sum. A separate complete check of $8!$ cycles on each of
the following two nine-label lists audited the last-level signs and
moving-singleton multiplicities. Entries are $u,t_1,t_2$ followed by
the rising labels:

~~~text
(-149,-71),(20,-10),(12,-10),(-79,15),(-59,16),(-10,15),(-5,17),(120,15),(150,13)
(0,-71),(20,-10),(-20,-10),(-50,16),(-15,11),(-9,17),(13,19),(11,12),(50,16)
~~~

They have respectively 5268 and 6144 simple cycles. The first has
240 successful cuts with the four nearest rising slopes in one common
outer sector; all 240 were strictly supporting. Respectively 424
and 504 successes had the first secondary in a bracketing gap
nonneighboring to the second. Grouping by rising cycle, fixed
secondary gap and bracket direction respected the
[moving-singleton bound](2026-12-03-moving-singleton-defect.md)
in every group. These checks use no floating-point slope tests.
