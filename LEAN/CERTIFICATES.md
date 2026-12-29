# Reading the seven proof streams

[BLMachine.lean](BLMachine.lean) is the executable specification. [BLStream.lean](BLStream.lean) proves its soundness. A certificate describes local checks and a traversal order. The proof makes no assumption that the generator found all possibilities. At each expansion the checker derives a list of mandatory children and processes every element of that list.

## Mathematical state

Write $N=2m+e$ for the order of the graph and $r$ for the current number of marks. The field named `n` in the machine is $r$, not the graph order. The state includes the parity $e$, the adjacency masks between the marks, and for each side $z$ a free set $L_z$ represented by its size offset, deficit and contacts. More precisely, [Model](BLMask.lean) requires

$$a_z=m-|L_z|,\qquad f_z=3|L_z|-6-D+e-E(L_z),\qquad c_z(i)=\deg_{L_z}(v_i).$$

Here $D$ is the deficit at a middle maximum and $E(X)$ counts the edges induced by $X$. For a marked subset $B$ the machine computes

$$\operatorname{ex}_z(B)=E(B)+\sum_{i\in B} c_z(i)-3|B|-f_z.$$

This equals $E(Y)-3|Y|+6+D-e$ for $Y=L_z\cup B$. The graph-level definition `Graph.excess` is twice this quantity. Both free sets are 3-degenerate. Their union and the marks partition the graph. The original graph need not have an automorphism.

Marking a real vertex from side $z$ whose degree in $L_z$ is $d$ and whose marked neighbors are $Q$ increases $a_z$ by one and changes $f_z$ by $d-3$. Old contacts on side $z$ decrease by one on $Q$. The new mark has contacts $d$ and $8-d-|Q|$ on the two sides. `Model.step` proves that this update preserves the interpretation.

## Encoding

Each file is an ASCII string, without a trailing line break. A nonnegative integer is represented in base 32, least significant digit first. A byte from 48 to 79 terminates the integer with value byte minus 48. A byte from 80 to 111 contributes byte minus 80 and requires another digit. Reading more than seven digits for a number fails. Masks use bit $i$ for mark $i$, starting at zero. Counts are restricted to the current marked range.

An ordinary node starts with an integer $2t+h$ where $h$ is the bit requesting that the state be saved after successful checking. The following table describes $t$. When a tag is paired, the first tag refers to the first side.

| Tag | Payload | Required check |
|---|---|---|
| 0, 1 | $B$ | Excess exceeds its bound on one side. |
| 2 | $B$ | Too many edges in a marked subset. |
| 3 | $B$ | A marked core violates the complement bound. |
| 4, 5 | empty | The chosen free set is nonempty and 3-degenerate. |
| 6, 7 | $B,W$ | A forced 3-degenerate block contains the chosen remainder and the protected marks $W\subseteq B$. |
| 8 | $B$ | The two candidate blocks are complementary. Protected marks leave at least one free witness. |
| 10, 11 | $B$ | A verified deletion order and cut comparison give a contradiction. |
| 12 | $B,W$ | A core on $B\subseteq W$ forces a free vertex with at least five neighbors in $W$. |

The separate integer 18 is a reference. It is followed by a zero-based index of a previously saved state, a side reversal bit, the lengths of two lists of discarded marks, those two ordered lists, and the new ordering of the retained marks. All indices must be in range. The lengths and the number of retained marks must sum to $r$. `projectionOK` checks the two disjoint masks and all remaining labels, the induced adjacency, the restored contact and deficit equations and the deletion orders. The projected state has already been refuted under the same profile. A state whose descendants are still being checked is unavailable for lookup.

## Coverage instructions

For each requested side, in order, and $d=0,1,2,3$, the checker first applies a necessary degree inequality. The initial interval for the surviving lane is $\varnothing\subseteq Q\subseteq H$, where $H$ is the set of marks with positive contacts into that side. At a general interval $L\subseteq Q\subseteq H$, the checker tests the total degree bound and the low-degree bound on the mandatory contacts. Saturation can remove optional contacts. If a five-contact demand is active, the clipped upper mask must still allow five such contacts. An impossible interval discards no real witness and consumes no instruction.

Each surviving interval reads the following instruction. Here $b$ is a nonnegative integer and can represent either an index or a mask.

| Encoded integer | Action |
|---|---|
| 0 | Retain a row only when the two masks agree. |
| $4b+1$ | Split on index $b<r$. Cover the branch without the bit and then the branch with the bit. |
| $4b+2$ | Apply the lower bound for mask $b$ using $d+\lvert H\cap b\rvert$. A strict shortfall excludes the interval. Equality forces all available contacts in $b$. |
| $4b+3$ | Apply the upper bound for mask $b$ using $\lvert L\cap b\rvert$. Excess excludes the interval. Equality removes all optional contacts in $b$. |
| $4b+4$ | Apply the lower bound with the additional cut test when its checked prerequisites hold. |

The symbol $\cap$ denotes intersection with the set represented by a mask. The lower and upper formulas, including the small-set corrections, are `lowTest` and `upper`. The two bounds are justified for every subset by `Model.valid`. A row can be retained even if it is later found impossible. A failed test in the certificate language aborts the verification. In particular, a bad guess of a pruning instruction cannot delete a branch.

The traversal reads all coverage instructions for a node before processing its child subtrees. Each split appends the two output lists. Sibling subtrees are processed in sequence. The table passed from one sibling to the next satisfies the same invariant, namely that every entry is refuted. Repeated states do not require a fixed global ordering on the vertices of a graph.

## Termination and trust

The traversal starts with depth 24. A lane starts with $r+1$ units of interval recursion. Reaching zero in either recursion fails, even if the file ends there. `accept` requires a successful traversal and the exact final byte position. Bounds on parsing, iteration and depth can therefore prevent success but cannot prove a contradiction through timeout. The external generation limits are unrelated to this argument.

All mathematical inequalities in Lean use natural numbers or integers. Arrays are accessed by checked indices or total operations, and arithmetic in the specified machine has no machine-word wraparound semantics. Native evaluation still requires correct implementation of these operations. The independent evaluator checks its own fixed-width bounds in [Independent/README.md](Independent/README.md). [MaskSample.lean](MaskSample.lean) tests successful and corrupted inputs. [Replay/kernel_cost.txt](Replay/kernel_cost.txt) is only a resource measurement.

