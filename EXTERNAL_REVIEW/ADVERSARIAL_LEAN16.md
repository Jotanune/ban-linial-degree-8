# Adversarial review of the order-16 proof and the P11 amendment

**VALID_WITH_SCOPE.** This is an internal, independent source review by an AI agent. It is not external human review. I checked the order-16 argument, the crossing amendment and the English exposition. I did not rerun searches, rebuild Lean or independently certify the rest of A60 or A61. I used the recorded axiom report in `LEAN/axioms.log`.

## Order 16

1. **Quantifiers and relabelling.** In `BanLinial.lean` the natural-valued adjacency function is bounded by one, symmetric and zero on the diagonal. A core must be nonempty. The definition of an internal partition demands cores on a set and its complement. In `Frontier.lean`, `BL.internal16` takes an arbitrary finite vertex type with decidable equality, a graph, regularity eight and cardinality exactly 16. The bijection with `Fin` preserves degrees by reindexing sums and preserves disjointness and nonemptiness under images. The equivalence between packing and partition applies in both directions. No size balance or connectivity is required.

2. **Completeness of the reduction.** Under failure of packing, the numerical class used in `Sixteen.lean` is (16,9,1). The nine vertices have 23 edges and minimum degree at least five. At each of the two extensions the sparse exterior provides a vertex with at least five neighbours inside. The bound \(e(U)\le5|U|-22\) forces equality at five, since the remaining exterior still has at least three vertices. A seven-set cannot be a core by the mass bound. An eight-set has at most 18 edges by sparsity of at least one side and equality of the two internal edge counts. Thus two adjacent degree-five vertices in the ten-set would leave 19 edges on eight vertices. The degree-five vertices are independent, hence number at most five, and the degree sum 56 forces at least four. The only lists are \(5^4 6^6\) and \(5^5 6^4 7\), with exponents denoting multiplicities. These are degrees before adjoining the eleventh vertex. I checked this distinction against `Transport16.lean`. The two sorted types exhaust the possibilities. The extra vertex is outside the ten-set and is mapped to position 10.

3. **Soundness of the tree.** In `Eleven.lean` the index \(11i+j\) is injective on the square of `Fin 11`. Symmetric updates preserve agreement with the actual graph on its branch. The two children cover adjacency zero and one. Diagonal positions start absent. The lower and upper degree tests on the base count positions 0 through 9. The lexicographic condition uses ordered rows within the prescribed type, excluding the compared pair. A witness for a core on seven or degree sum greater than 36 on eight survives the injective map back to the graph. The no-duplicates condition is necessary here. An unfinished branch cannot certify success. The generated proof in `ElevenProof.lean` combines both children at each split and uses kernel decisions for the pieces of `no4` and `no5`. It does not import a generator verdict as a premise.

The recorded dependencies for the two roots, `real`, `order16`, `internal16` and the crossing results are confined to `propext`, `Classical.choice` and `Quot.sound`. I found no project axiom, admission or native decision in this chain. This does not certify `BL.Target`. In the reviewed version `BL.remaining` still allows orders 17 through 26 with no successful plan, and orders at least 27 with a parameter gap or a live triangle.

## The first defective inference and its repair

**FIRST_PRECISE_GAP in the historical P11 only.** At a strict jump the maximum of the two lower thresholds need not be strictly smaller than both upper thresholds. For \(u=(3,2,2,0)\), \(v=(0,1,3,3)\) and \(j=1\) the maximum is \(2=u(j)\). This refutes the numerical implication. It supplies no graph counterexample.

I checked the following weaker requirements of P12 against `FINAL_PROOF/P11_CORRECTION.md` and `Grid.lean`.

* At a strict jump choose \(i=\min(u(j),v(j+1))-1\). Both terms are positive. Adding the next A vertex creates a core in Z if the minimum is \(u(j)\). Otherwise the next B vertex works because \(u(j+1)\le i\). W loses all cores on deleting that B vertex.
* If \(v(j)\le i\), W contains a core. Otherwise \(i+1=v(j)=v(j+1)\), so W is sparse and adding the next A vertex creates a core. The tie case also uses the latter status for W. The two sets need not share one pivot.
* Write \(w=|W|\), \(t=|W^c|\). In the upper case \(e(W)\le3(w-1)-6+8\) and the complement is sparse. In the lower case W is sparse and \(e(W^c)\le3(t-1)-6+4\), since the added vertex has at least four neighbours in W. Each case gives half-cut at least both \(w+1\) and \(t+5\). The cardinality assumptions of `crossingPenalty` ensure at least three vertices remain after deletion.

I checked downstream references against the two dependency graphs. Exploratory P14 uses the stronger simultaneous pivot and cannot inherit the amendment. Neither retained route includes P14. I found no other retained use requiring that pivot. The amended P11 and the change in case names in P12 suffice for these inferences.

## English manuscript

I found no material omission in the English transfer of the retained proof. All 29 section labels and the displayed formulas match after accounting for translation and punctuation. I specifically checked the P10 witness instructions, the P40 restriction to the union of the two sides, and the separate H97 discussion. The manuscript distinguishes the computer-assisted proof from a complete Lean theorem. The final sentence of the supplement could specify “the full P10 and H97 trees” to avoid obscuring the verified order-16 subproblem. This is an editorial suggestion. This review does not grant publication approval or change project status.

## Reviewed versions

SHA-256 of the principal sources at review time, relative to the project root.

```text
0e8540c4631ee54e99aa7a5cb983ea38706d618ad5753980957710fe7be76093  LEAN/Frontier.lean
5fa6803febe959145199be3decffafcc40cfede6104424f799d2616e75e4f5da  LEAN/Transport16.lean
1700d72ab6facc8bb611cbc58a812a89075d3af539ce46aed458cd579d71b64d  LEAN/Eleven.lean
0c80a2977992488cf7a1aac598bc198770e754566db979816aee055b3da860a3  LEAN/ElevenProof.lean
6276f29cd4a8038b1f927362321216e3bee22abedf8e61731b92760521a4b83f  LEAN/Sixteen.lean
f4aa4f1579a2cdab9b479bf5c4ebfeba5b51d8c2be2658c17c2e1bc9561aa632  LEAN/Grid.lean
f84a9c685ed67fb0e389a9975d69eaaa9eed09baf8d261c5dd58dfa9b92b146a  PAPER/supplement.md
adbcf4df306e10bb7ee1a0b64c71dc2d250089bd44e11f9288876db9212264af  PAPER/main.tex
```
