# An independent short check at order sixteen

This local check shares the structural input up to the P10 parameter bounds. It uses neither the row generators nor their extension or symmetry code. Its outcome is auxiliary to the full rerun. It cannot certify any larger order.

## Graph reduction

Suppose that an exception has order 16. Every core has size at least eight by the mass bound. Every eight vertices span at most 18 edges. Indeed one of the two eight-sets of a cut is 3-degenerate, and both span the same number of edges by regularity.

The P10 class bounds force \(N=9,\ s=1\). The frame \(H\) has minimum degree five and 23 edges. In detail the core side has eight vertices and cut 28, hence 18 edges, and its extension adds five. For any core A of order nine or ten with \(e(A)=5|A|-22\), its exterior is 3-degenerate. Choose an exterior vertex of degree at most three in the exterior. It has at least five neighbours in A. The augmented set is still a core and the mass bound with edges gives \(e(A+v)\le5(|A|+1)-22\). Therefore exactly five neighbours lie in A.

Apply this step twice. We get ten vertices D with minimum degree five and 28 edges and a vertex y outside D having exactly five neighbours there. The degree-five vertices in D are independent. If two were adjacent, deleting both would leave 19 edges on eight vertices. There are at least four degree-five vertices by the degree sum 56. There are at most five, since each has five neighbours outside the independent set in D. These claims through the following degree alternatives are proved by BL.Graph.sixteenShape.

* With five low vertices, they see all five others. The other degrees are \(7,6,6,6,6\). The internal degrees of those five high vertices are \(2,1,1,1,1\), forcing a three-vertex path and a separate edge. Select an edge from the path and the separate edge, and add any three low vertices. These seven vertices induce minimum degree at least four, impossible.
* With four low vertices, all six others have degree six. Each low vertex misses exactly one high vertex. Relabel the six high vertices in decreasing order of the number of omissions, and sort the lows by their omitted index. The multiplicities partition four. The complete list of omission words is 0000, 0001, 0011, 0012, 0123 with zero-based indices. Any ties can be resolved arbitrarily. If index i is missed \(c_i\) times, its internal degree among the six is \(2+c_i\). Their internal edges number eight.

## Witness file

In sixteen.json each key gives the ten adjacency masks with the six high vertices first. A number is the mask of a seven-set inducing minimum degree at least four or of an eight-set spanning more than 18 edges. Otherwise the value is a dictionary indexed by every possible five-element neighbourhood of y among the ten. Its values are the same kinds of witnesses on eleven vertices, with y at index 10. Either kind of witness is impossible by the first paragraph.

The producer chooses eight of the fifteen pairs. The verifier fills the six rows by decrementing the remaining degrees, independently generates the integer partitions, reconstructs the edge sets and checks the indicated witnesses directly. When choosing the neighbours in a row, any realization must use exactly the residual degree among later vertices whose residual degrees are positive. All such subsets are tried. Each subsequent row counts only its still unassigned edges. At the final row a positive unmet degree cannot be accepted. Both missing and surplus keys cause failure.

| Word | Matrices | Requiring y | Checked y rows |
|---|---:|---:|---:|
| 0000 | 0 | 0 | 0 |
| 0001 | 6 | 0 | 0 |
| 0011 | 13 | 0 | 0 |
| 0012 | 27 | 0 | 0 |
| 0123 | 54 | 12 | 3024 |

Run the following from the extracted archive for verification. The second command optionally regenerates the JSON in a working copy.

~~~sh
python3 -B REPRODUCIBILITY/sixteen_verify.py
python3 -B REPRODUCIBILITY/sixteen_generate.py
~~~

The witness data and the graph reduction above replace the need to trust the producer. This Python verification documents a separate check. The Lean proof of this order uses its own kernel-checked reduction in BL.internal16. No use is made of the invalid shortcut that every eight-vertex core is optimal. A lower edge count does not justify the exchange rules for optimal cores.
## Rejected local rule

The following ten adjacency masks, in vertex order 0 through 9, isolate the error in a preliminary pruning attempt. They describe a partial graph only.

~~~text
798 869 451 945 457 458 694 636 63 203
~~~

Vertices 0 through 7 span a core with 17 edges. Vertex 9 sees five of them and misses vertices 2, 4 and 5, each of induced degree four. Requiring coverage of all tight vertices here would incorrectly extend a rule about optimal cores. The final verifier uses only explicit seven-vertex cores and eight-vertex sets with more than 18 edges. Neither the exploratory rule nor this example enters the archived searches.
## Kernel check

The separate Lean proof of this order is BL.internal16. Its two local cases use the verified Eleven.checkSound and kernel reductions in ElevenProof.lean. The Python audit of complete cases in this directory is not an input to that theorem. The untrusted proof generator is LEAN/generate_eleven.py. See LEAN/README.md and the internal adversarial audit in EXTERNAL_REVIEW/ADVERSARIAL_LEAN16.md.
